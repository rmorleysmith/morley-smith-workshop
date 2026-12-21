#!/usr/bin/env python3
"""Order the memory-heavy modules of `tau-track` into build lanes.

Lake starts as many module builds at once as there are cores. About a hundred modules of this
project hold one to nine gigabytes each while the kernel evaluates their `decide +kernel`
certificates, and most of them do not import one another, so on a 16-core machine with 32 GB
they are started together and exhaust the memory.

This script reads a table of those modules (`scripts/build_lanes.tsv`: module, peak private
memory in MB, build time in seconds, number of modules imported transitively), splits them into
lanes, and makes Lake build each lane one module at a time. Lanes are formed by peak memory
(`TIERS` below), so the largest modules share a lane and never compile side by side. For
consecutive modules `A`, `B` of a lane it writes a gate module

    TauTrack/BuildOrder/After/<A>.lean      -- `module`, then `import TauTrack.<A>`, no declaration

and adds `import TauTrack.BuildOrder.After.<A>` to `B` below a marker comment. The gate's import
is not public, so `B` is compiled after `A` and sees none of `A`'s declarations: Lean does not
load `A` when it compiles `B`. No declaration of the project changes.

    build_lanes.py rank                  recompute the table's last column (needs `.lake/packages`)
    build_lanes.py plan                  print the lanes and their bounds
    build_lanes.py apply                 write the gates and the ordering imports (idempotent)
    build_lanes.py check                 verify that the files carry exactly the planned ordering
    build_lanes.py clear                 remove every gate and ordering import

Order within and across lanes follows one ranking: the number of modules a module imports
transitively (the table's last column), then its name. Modules that import little come first, so
a lane can start as soon as the build does. Every import strictly lowers that number, so ordering
edges that lower the rank cannot close a cycle; `plan` also checks the combined graph directly.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
ROOT = REPO / "tau-track"
TABLE = REPO / "scripts" / "build_lanes.tsv"
GATE_PREFIX = "TauTrack.BuildOrder.After."
GATE_DIR = ROOT / "TauTrack" / "BuildOrder" / "After"
MARKER = ("-- Build order only (scripts/build_lanes.py): "
          "compiled after the gated module; imports nothing.")
IMPORT_RE = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$"
)
# (least peak memory in MB, number of lanes). A module goes to the first tier whose bound it
# reaches; within a tier the lanes are balanced by build time. With one module per lane compiling
# at a time, the listed modules together hold at most the sum, over lanes, of the lane's largest.
TIERS = [(4000, 1), (2000, 2), (0, 1)]


def path_of(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def gate_of(module: str) -> str:
    assert module.startswith("TauTrack.")
    return GATE_PREFIX + module[len("TauTrack."):]


def gate_text(module: str) -> str:
    return f"""/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import {module}

/-!
# Build order: after `{module}`

This module declares nothing. A module that imports it is compiled after
`{module}`
and sees none of its declarations, because the import above is not public. It keeps two
memory-heavy modules from being compiled at the same time. `scripts/build_lanes.py` writes these
files from `scripts/build_lanes.tsv`.
-/
"""


def read_table() -> list[tuple[str, int, int, int]]:
    rows = []
    for line in TABLE.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) < 4:
            sys.exit(f"{TABLE.name}: no import count for {fields[0]}; run `build_lanes.py rank`")
        rows.append((fields[0], int(fields[1]), int(fields[2]), int(fields[3])))
    return rows


def package_roots() -> list[Path]:
    packages = ROOT / ".lake" / "packages"
    return [ROOT] + (sorted(p for p in packages.iterdir() if p.is_dir()) if packages.is_dir() else [])


def any_imports(module: str, roots: list[Path], cache: dict[str, list[str]]) -> list[str]:
    """Every module imported by `module` whose source is in the project or a package."""
    if module not in cache:
        relative = module.replace(".", "/") + ".lean"
        source = next((root / relative for root in roots if (root / relative).is_file()), None)
        if source is None:
            cache[module] = []
        else:
            text = source.read_text(encoding="utf-8", errors="replace")
            if source.is_relative_to(ROOT / "TauTrack"):
                text = strip_ordering(text)
            cache[module] = [name for _, name in header_imports(text)]
    return cache[module]


def cmd_rank() -> None:
    roots = package_roots()
    if len(roots) < 2:
        sys.exit("no packages under tau-track/.lake/packages: fetch the dependencies first")
    cache: dict[str, list[str]] = {}
    lines = []
    for line in TABLE.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            lines.append(line)
            continue
        fields = line.split("\t")[:3]
        seen = {fields[0]}
        stack = [fields[0]]
        while stack:
            for name in any_imports(stack.pop(), roots, cache):
                if name not in seen:
                    seen.add(name)
                    stack.append(name)
        lines.append("\t".join(fields + [str(len(seen) - 1)]))
    TABLE.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"import counts written for {sum(1 for l in lines if l and not l.startswith('#'))} modules")


def strip_ordering(text: str) -> str:
    """The file without any marker line and the import that follows it."""
    out = []
    skip = False
    for line in text.split("\n"):
        if skip:
            skip = False
            if line.startswith("import "):
                continue
        if line == MARKER:
            skip = True
            continue
        out.append(line)
    return "\n".join(out)


def header_imports(text: str) -> list[tuple[int, str]]:
    """(line index, module) for each import of the file's header."""
    found = []
    depth = 0
    for index, line in enumerate(text.split("\n")):
        stripped = line.strip()
        if depth > 0 or stripped.startswith("/-"):
            depth += line.count("/-") - line.count("-/")
            continue
        code = line.split("--", 1)[0].rstrip()
        if not code.strip() or code.strip() in ("module", "prelude"):
            continue
        match = IMPORT_RE.match(code)
        if match is None:
            break
        found.append((index, match.group(1)))
    return found


def project_imports(module: str, cache: dict[str, list[str]]) -> list[str]:
    """Project modules imported by `module`, ignoring ordering imports."""
    if module not in cache:
        path = path_of(module)
        if not path.is_file():
            cache[module] = []
        else:
            text = strip_ordering(path.read_text(encoding="utf-8"))
            cache[module] = [
                name for _, name in header_imports(text)
                if name.startswith("TauTrack.") and path_of(name).is_file()
            ]
    return cache[module]


def closure(module: str, cache: dict[str, list[str]], memo: dict[str, frozenset[str]]) -> frozenset[str]:
    """Project modules reachable from `module` by imports (iterative: the graph is deep)."""
    stack = [module]
    while stack:
        top = stack[-1]
        if top in memo:
            stack.pop()
            continue
        pending = [name for name in project_imports(top, cache) if name not in memo]
        if pending:
            stack.extend(pending)
            continue
        reach: set[str] = set()
        for name in project_imports(top, cache):
            reach.add(name)
            reach |= memo[name]
        memo[top] = frozenset(reach)
        stack.pop()
    return memo[module]


def plan():
    rows = read_table()
    cache: dict[str, list[str]] = {}
    memo: dict[str, frozenset[str]] = {}
    missing = [row[0] for row in rows if not path_of(row[0]).is_file()]
    if missing:
        sys.exit(f"no source file for: {', '.join(missing)}")
    ranked = sorted(rows, key=lambda row: (row[3], row[0]))
    lane_rows: list[list[tuple[str, int, int, int]]] = []
    lane_seconds: list[int] = []
    upper = None
    for least, lanes in TIERS:
        first = len(lane_rows)
        lane_rows.extend([] for _ in range(lanes))
        lane_seconds.extend(0 for _ in range(lanes))
        for row in ranked:
            if row[1] >= least and (upper is None or row[1] < upper):
                index = min(range(first, first + lanes), key=lambda i: (lane_seconds[i], i))
                lane_rows[index].append(row)
                lane_seconds[index] += row[2]
        upper = least
    edges: dict[str, str] = {}
    for members in lane_rows:
        for before, after in zip(members, members[1:]):
            if before[0] not in closure(after[0], cache, memo):
                edges[after[0]] = before[0]
    # A cycle would need a path from `before` back to `after` through imports and other edges.
    reach: dict[str, set[str]] = {}

    def reachable(start: str) -> set[str]:
        if start not in reach:
            seen = {start}
            stack = [start]
            while stack:
                top = stack.pop()
                nexts = list(project_imports(top, cache))
                if top in edges:
                    nexts.append(edges[top])
                for name in nexts:
                    if name not in seen:
                        seen.add(name)
                        stack.append(name)
            reach[start] = seen
        return reach[start]

    for after, before in edges.items():
        if after in reachable(before):
            sys.exit(f"ordering {after} after {before} would close an import cycle; "
                     f"run `build_lanes.py rank` and plan again")
    return lane_rows, lane_seconds, edges


def cmd_plan() -> None:
    lane_rows, lane_seconds, edges = plan()
    for index, members in enumerate(lane_rows):
        peak = max((row[1] for row in members), default=0)
        print(f"lane {index + 1}: {len(members)} modules, {lane_seconds[index]} s in sequence, "
              f"largest {peak} MB")
        for module, peak_mb, seconds, _ in members:
            if module in edges:
                note = f"  after {edges[module]}"
            elif module == members[0][0]:
                note = ""
            else:
                note = "  (already imports the one before)"
            print(f"  {peak_mb:>6} MB {seconds:>5} s  {module}{note}")
    bound = sum(max((row[1] for row in members), default=0) for members in lane_rows)
    print(f"one module per lane compiles at a time: the listed modules together hold "
          f"at most {bound} MB")
    print(f"{len(edges)} ordering imports, {len(set(edges.values()))} gates")


def marked_files() -> list[str]:
    found = []
    for path in sorted((ROOT / "TauTrack").rglob("*.lean")):
        if MARKER in path.read_text(encoding="utf-8"):
            found.append(".".join(path.relative_to(ROOT).with_suffix("").parts))
    return found


def existing_gates() -> list[Path]:
    return sorted(GATE_DIR.rglob("*.lean")) if GATE_DIR.is_dir() else []


def write_ordering(edges: dict[str, str], modules: list[str]) -> int:
    changed = 0
    for module in modules:
        path = path_of(module)
        original = path.read_text(encoding="utf-8")
        text = strip_ordering(original)
        if module in edges:
            imports = header_imports(text)
            if not imports:
                sys.exit(f"{path}: no import line to place the ordering import after")
            lines = text.split("\n")
            at = imports[-1][0] + 1
            lines[at:at] = [MARKER, f"import {gate_of(edges[module])}"]
            text = "\n".join(lines)
        if text != original:
            path.write_text(text, encoding="utf-8")
            changed += 1
    wanted = {path_of(gate_of(before)): gate_text(before) for before in edges.values()}
    for path in existing_gates():
        if path not in wanted:
            path.unlink()
            changed += 1
    for path, text in wanted.items():
        if not path.is_file() or path.read_text(encoding="utf-8") != text:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
            changed += 1
    if GATE_DIR.is_dir():
        for directory in sorted(GATE_DIR.parent.rglob("*"), reverse=True):
            if directory.is_dir() and not any(directory.iterdir()):
                directory.rmdir()
        if GATE_DIR.parent.is_dir() and not any(GATE_DIR.parent.iterdir()):
            GATE_DIR.parent.rmdir()
    return changed


def cmd_apply() -> None:
    _, _, edges = plan()
    modules = sorted(set(marked_files()) | {row[0] for row in read_table()})
    changed = write_ordering(edges, modules)
    print(f"{changed} files written or removed; {len(edges)} ordering imports, "
          f"{len(set(edges.values()))} gates in place")


def cmd_clear() -> None:
    print(f"{write_ordering({}, marked_files())} files written or removed")


def cmd_check() -> None:
    _, _, edges = plan()
    problems = []
    for module in sorted(set(marked_files()) | set(edges)):
        lines = path_of(module).read_text(encoding="utf-8").split("\n")
        found = [lines[i + 1][len("import "):].strip()
                 for i, line in enumerate(lines[:-1]) if line == MARKER]
        expected = [gate_of(edges[module])] if module in edges else []
        if found != expected:
            problems.append(f"{module}: has {found}, planned {expected}")
    wanted = {path_of(gate_of(before)): gate_text(before) for before in edges.values()}
    for path in existing_gates():
        if path not in wanted:
            problems.append(f"{path.relative_to(REPO)}: gate not in the plan")
    for path, text in wanted.items():
        if not path.is_file():
            problems.append(f"{path.relative_to(REPO)}: gate missing")
        elif path.read_text(encoding="utf-8") != text:
            problems.append(f"{path.relative_to(REPO)}: gate differs from the generated text")
    if problems:
        sys.exit("\n".join(problems))
    print(f"{len(edges)} ordering imports and {len(wanted)} gates match the plan")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("command", choices=["rank", "plan", "apply", "check", "clear"])
    args = parser.parse_args()
    if args.command == "rank":
        cmd_rank()
    elif args.command == "plan":
        cmd_plan()
    elif args.command == "apply":
        cmd_apply()
    elif args.command == "check":
        cmd_check()
    else:
        cmd_clear()


if __name__ == "__main__":
    main()
