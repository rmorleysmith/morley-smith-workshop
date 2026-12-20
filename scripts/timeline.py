#!/usr/bin/env python3
"""Write docs/TIMELINE.md: when each Lean directory and each document first entered the history.

Every date is a git author date read from the history of the current branch; nothing is typed
by hand. Renames are followed, so a file keeps the date of its first version.

Usage: python3 scripts/timeline.py        (from the repository root)
"""
import collections
import datetime
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXCLUDE = ("docs/private/", "docs/GOING-PUBLIC.md")


# The Birch–Swinnerton-Dyer strand: files of tau-track/TauTrack and what each contains.
BSD_STRAND = [
    ("GrossZagier/TunnellCongruentNumber.lean",
     "congruent number curves and Tunnell's criterion from the rank clause"),
    ("GrossZagier/SiegelMetaplecticBSD.lean",
     "the Siegel–metaplectic conjecture and its equivalence with BSD and finiteness of Ш"),
    ("BSDBridge/Statements.lean",
     "the Birch–Swinnerton-Dyer statements of formal-conjectures, restated verbatim"),
    ("BSDBridge/ShaBridge.lean",
     "the isomorphism between the formal-conjectures Ш and Tau Ceti's `E.sha`"),
    ("BSDBridge/Main.lean", "the bridge theorems over ℚ; weak and strong BSD for 11a1"),
    ("BSDBridge/WeakBSDCurves.lean", "weak BSD for 27a3, 32a2, 288a1, 37a1 and 389a1"),
    ("CentralValue32/TunnellAllN.lean", "Tunnell's central value formula for every squarefree n"),
    ("IsogenyBSD/Conductor11_17_19.lean",
     "strong BSD for the ten curves of conductor 11, 17 and 19"),
    ("HeegnerDenom/StrongBSD37b.lean", "strong BSD for 37b1"),
    ("PrimeLevel/Certificate.lean", "the prime-level rule: strong BSD from a finite certificate"),
    ("Level67/StrongBSD67.lean", "strong BSD for 67a1"),
    ("Level73/StrongBSD73.lean", "strong BSD for 73a1 and 73a2"),
    ("Level89/StrongBSD89.lean", "strong BSD for 89b1 and 89b2"),
    ("Level109/StrongBSD109.lean", "strong BSD for 109a1"),
    ("Level113/StrongBSD113.lean", "strong BSD for 113a1 and 113a2"),
    ("Level139/StrongBSD139.lean", "strong BSD for 139a1"),
    ("Level179/StrongBSD179.lean", "strong BSD for 179a1"),
    ("Level233/StrongBSD233.lean", "strong BSD for 233a1 and 233a2"),
    ("Level353/StrongBSD353.lean", "strong BSD for 353a1 and 353a2"),
    ("Corners/InertTwists/OddBSD.lean",
     "the inert twists of 17a1, 73a1, 89b1, 113a1: strong BSD as the order of Ш"),
    ("Corners/InertTwists/TraceStability.lean",
     "finiteness of Ш for infinitely many twists in all four families at once"),
    ("BSDReduction/LeadingTerm.lean",
     "strong BSD as the rank clause, finiteness of Ш and the leading-term identity"),
    ("BSDReduction/CongruentNumbers.lean", "Tunnell's criterion under the rank statement"),
]


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True, capture_output=True,
                          text=True).stdout


def first_dates():
    """Path -> date of first appearance, following renames; and the commits per day.

    A commit is counted when it changes no file at all or changes a file outside EXCLUDE, which
    is the set of non-merge commits of the public mirror (scripts/mirror_public.sh).
    """
    out = git("log", "--reverse", "--no-merges", "-M", "--name-status",
              "--format=@%ad", "--date=short", "HEAD")
    first, per_day = {}, collections.Counter()
    day, paths = None, None

    def close():
        if day is not None and (not paths or any(not p.startswith(EXCLUDE) for p in paths)):
            per_day[day] += 1

    for line in out.splitlines():
        if line.startswith("@"):
            close()
            day, paths = line[1:], []
        elif "\t" in line:
            status, *names = line.split("\t")
            paths.append(names[-1])
            if status == "A":
                first.setdefault(names[0], day)
            elif status.startswith("R"):
                first.setdefault(names[1], first.get(names[0], day))
    close()
    return first, per_day


def title(path):
    for line in (ROOT / path).read_text(encoding="utf-8").splitlines():
        if line.startswith("# "):
            return re.sub(r"[`*_\[\]|]", "", line[2:]).strip()
    return ""


def main():
    first, per_day = first_dates()
    tracked = [p for p in git("ls-files").splitlines() if not p.startswith(EXCLUDE)]

    weeks = collections.Counter()
    for day, n in per_day.items():
        d = datetime.date.fromisoformat(day)
        weeks[d - datetime.timedelta(days=d.weekday())] += n

    lean_dirs = collections.defaultdict(list)
    for p in tracked:
        m = re.match(r"tau-track/TauTrack/([^/]+)/.*\.lean$", p)
        if m:
            lean_dirs[m.group(1)].append(first[p])
    docs = sorted((first[p], p) for p in tracked if re.match(r"docs/[^/]+\.md$", p))
    results = sorted({(first[p], p.split("/")[1]) for p in tracked
                      if re.match(r"Workshop/[^/]+/Solution\.lean$", p)})

    days = sorted(per_day)
    lines = [
        "# Timeline",
        "",
        "Generated by [`scripts/timeline.py`](../scripts/timeline.py) from the git history",
        f"before its own commit: {sum(per_day.values())} commits (merges not counted) on "
        f"{len(days)} days,",
        f"{days[0]} to {days[-1]}.",
        "",
        "Every date is the author date of the commit in which a file first appeared, with",
        "renames followed. To check one: `git log --follow --diff-filter=A --format=%ad",
        "--date=short -- <path> | tail -1`. The order of the tables is the order in which the",
        "work was done; [`STRUCTURES.md`](STRUCTURES.md) records each result as it was reached.",
        "",
        "## Commits by week",
        "",
        "| Week beginning | Commits |",
        "|---|---|",
    ]
    lines += [f"| {w.isoformat()} | {weeks[w]} |" for w in sorted(weeks)]

    lines += ["", "## Comparator-checked results", "",
              "| First commit | Result |", "|---|---|"]
    lines += [f"| {d} | [`Workshop/{r}`](../Workshop/{r}/) |" for d, r in results]

    lines += ["", "## The Birch–Swinnerton-Dyer strand", "",
              "Files of the strand by first commit; the account is "
              "[`BSD-COMBINED.md`](BSD-COMBINED.md).", "",
              "| First commit | File | Contents |", "|---|---|---|"]
    strand = sorted((first["tau-track/TauTrack/" + f], i, f, what)
                    for i, (f, what) in enumerate(BSD_STRAND))
    lines += [f"| {d} | [`{f}`](../tau-track/TauTrack/{f}) | {what} |" for d, _, f, what in strand]

    lines += ["", "## Lean directories", "",
              "Directories of [`tau-track/TauTrack/`](../tau-track/TauTrack/) by the date of "
              "their first file.", "",
              "| First file | Directory | Lean files | Latest new file |", "|---|---|---|---|"]
    for name, ds in sorted(lean_dirs.items(), key=lambda kv: (min(kv[1]), kv[0])):
        lines.append(f"| {min(ds)} | [`{name}/`](../tau-track/TauTrack/{name}/) | {len(ds)} "
                     f"| {max(ds)} |")

    lines += ["", "## Documents", "",
              "Documents of `docs/` by the date of their first version.", "",
              "| First version | Document | Title |", "|---|---|---|"]
    for d, p in docs:
        name = p.split("/", 1)[1]
        lines.append(f"| {d} | [`{name}`]({name}) | {title(p)} |")

    (ROOT / "docs" / "TIMELINE.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
