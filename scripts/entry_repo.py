#!/usr/bin/env python3
"""Write a repository that holds one registry entry and nothing it does not use.

A registry entry is a Challenge module and a Solution module. This script copies, from the
workshop, the import closure of those two modules inside `tau-track`, the project files Lake
needs, and the documents listed for the entry. Every copied file keeps its path and, with one
exception, its bytes, so the result can be compared with the workshop by `diff -r`. The exception
is `tau-track/lakefile.toml`: the setting `allowNonModules`, which the workshop needs for its
files that are not yet modules, is left out.

    entry_repo.py write ENTRY OUT    write the entry's repository into the directory OUT
    entry_repo.py check ENTRY OUT    verify OUT: modules only, line cap, imports resolve, size

`write` replaces the tracked content of OUT and leaves `.git` and `.lake` directories alone.
"""
from __future__ import annotations

import argparse
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_lanes import header_imports  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
ROOT = REPO / "tau-track"
MAX_LINES = 10_000
MAX_BYTES = 500 * 1024 * 1024

ENTRIES = {
    "bsd-families": {
        "roots": ["TauTrack.BSDFamilies.Challenge", "TauTrack.BSDFamilies.Solution"],
        # Copied whole, except Lean files outside the closure.
        "documents": [
            "tau-track/TauTrack/BSDFamilies",
            "tau-track/TauTrack/External/README.md",
            "tau-track/TauTrack/External/docs",
            "tau-track/TauTrack/External/scripts",
            "tau-track/replay-check",
            "scripts/build_lanes.py",
            "scripts/build_lanes.tsv",
            "scripts/entry_repo.py",
            "LICENSE",
        ],
        # Workshop path -> path in the entry's repository.
        "placed": {
            "scripts/entry_repos/bsd-families/README.md": "README.md",
            "scripts/entry_repos/bsd-families/gitignore": ".gitignore",
        },
    },
}
PROJECT_FILES = ["tau-track/lake-manifest.json", "tau-track/lean-toolchain", "tau-track/.gitignore"]


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def closure(roots: list[str]) -> list[str]:
    seen: set[str] = set()
    stack = list(roots)
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        path = module_path(module)
        if not path.is_file():
            continue
        seen.add(module)
        for _, name in header_imports(path.read_text(encoding="utf-8")):
            if name.startswith("TauTrack.") and name not in seen:
                stack.append(name)
    missing = [root for root in roots if root not in seen]
    if missing:
        sys.exit(f"no source file for: {', '.join(missing)}")
    return sorted(seen)


def lakefile_without_plain_files(text: str) -> str:
    """`lakefile.toml` without `allowNonModules` and the comment above it."""
    lines = text.split("\n")
    out: list[str] = []
    for line in lines:
        if line.strip().startswith("allowNonModules"):
            while out and out[-1].startswith("#"):
                out.pop()
            continue
        out.append(line)
    result = "\n".join(out)
    if "allowNonModules" in result or result == text:
        sys.exit("lakefile.toml: expected exactly one allowNonModules setting to leave out")
    return result


def planned_files(entry: dict) -> dict[Path, Path | str]:
    """Relative path in the output -> source path, or text for a generated file."""
    modules = set(closure(entry["roots"]))
    plan: dict[Path, Path | str] = {}
    for module in modules:
        path = module_path(module)
        plan[path.relative_to(REPO)] = path
    for name in PROJECT_FILES:
        plan[Path(name)] = REPO / name
    plan[Path("tau-track/lakefile.toml")] = lakefile_without_plain_files(
        (ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    for name in entry["documents"]:
        source = REPO / name
        if not source.exists():
            sys.exit(f"listed document does not exist: {name}")
        files = [source] if source.is_file() else sorted(p for p in source.rglob("*") if p.is_file())
        for path in files:
            relative = path.relative_to(REPO)
            if "__pycache__" in relative.parts or ".lake" in relative.parts:
                continue
            in_library = path.suffix == ".lean" and path.is_relative_to(ROOT / "TauTrack")
            if in_library and ".".join(path.relative_to(ROOT).with_suffix("").parts) not in modules:
                continue
            plan[relative] = path
    for source_name, target in entry["placed"].items():
        source = REPO / source_name
        if not source.is_file():
            sys.exit(f"missing: {source_name}")
        plan[Path(target)] = source
    return plan


def cmd_write(entry: dict, out: Path) -> None:
    plan = planned_files(entry)
    out.mkdir(parents=True, exist_ok=True)
    for path in sorted(out.rglob("*"), reverse=True):
        relative = path.relative_to(out)
        if ".git" in relative.parts or ".lake" in relative.parts:
            continue
        if path.is_file() or path.is_symlink():
            if relative not in plan:
                path.unlink()
        elif path.is_dir() and not any(path.iterdir()):
            path.rmdir()
    written = 0
    for relative, source in plan.items():
        target = out / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(source, str):
            data = source.encode("utf-8")
        else:
            data = source.read_bytes()
        if not target.is_file() or target.read_bytes() != data:
            target.write_bytes(data)
            if not isinstance(source, str):
                shutil.copymode(source, target)
            written += 1
    lean = sum(1 for relative in plan if relative.suffix == ".lean")
    print(f"{len(plan)} files in {out} ({lean} Lean files), {written} written")


def is_module(text: str) -> bool:
    depth = 0
    for line in text.split("\n"):
        stripped = line.strip()
        if depth > 0 or stripped.startswith("/-"):
            depth += line.count("/-") - line.count("-/")
            continue
        code = line.split("--", 1)[0].strip()
        if not code:
            continue
        return code == "module"
    return False


def cmd_check(entry: dict, out: Path) -> None:
    problems: list[str] = []
    files = [p for p in out.rglob("*")
             if p.is_file() and ".git" not in p.relative_to(out).parts
             and ".lake" not in p.relative_to(out).parts]
    lean = [p for p in files if p.suffix == ".lean"]
    library = out / "tau-track"
    known = {".".join(p.relative_to(library).with_suffix("").parts)
             for p in lean if p.is_relative_to(library / "TauTrack")}
    total = sum(p.stat().st_size for p in files)
    lines_total = 0
    for path in lean:
        text = path.read_text(encoding="utf-8")
        count = text.count("\n") + (0 if text.endswith("\n") else 1)
        lines_total += count
        relative = path.relative_to(out)
        if not is_module(text):
            problems.append(f"{relative}: not a module")
        if count > MAX_LINES:
            problems.append(f"{relative}: {count} lines")
        if path.is_relative_to(library / "TauTrack"):
            for _, name in header_imports(text):
                if name.startswith("TauTrack.") and name not in known:
                    problems.append(f"{relative}: imports {name}, which is not in the repository")
    for root in entry["roots"]:
        if root not in known:
            problems.append(f"{root}: missing")
    if total > MAX_BYTES:
        problems.append(f"repository is {total} bytes, over {MAX_BYTES}")
    plan = planned_files(entry)
    present = {p.relative_to(out) for p in files}
    for relative in sorted(set(plan) - present):
        problems.append(f"{relative}: planned but absent")
    for relative in sorted(present - set(plan)):
        problems.append(f"{relative}: present but not planned")
    for relative, source in plan.items():
        if relative in present and not isinstance(source, str) \
                and (out / relative).read_bytes() != source.read_bytes():
            problems.append(f"{relative}: differs from the workshop")
    if problems:
        sys.exit("\n".join(problems[:60]) + (f"\n… {len(problems)} problems" if len(problems) > 60 else ""))
    print(f"{len(files)} files, {len(lean)} Lean files ({len(known)} library modules, "
          f"{lines_total} lines), {total} bytes: all Lean files are modules of at most "
          f"{MAX_LINES} lines, every project import resolves, and every file matches the workshop")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("command", choices=["write", "check"])
    parser.add_argument("entry", choices=sorted(ENTRIES))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    if out == REPO or REPO in out.parents:
        sys.exit("the output directory must be outside the workshop")
    if args.command == "write":
        cmd_write(ENTRIES[args.entry], out)
    else:
        cmd_check(ENTRIES[args.entry], out)


if __name__ == "__main__":
    main()
