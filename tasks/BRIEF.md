# Brief for the implementing agent

Welcome. This folder holds Lean tasks for you. Each one is a self-contained piece of mathematics to build in the
`tau-track` package of this repository, on your own branch, followed by a review before anything is merged. This
page tells you how the corpus is laid out, what standard the work is held to, and how to hand it back. The
protocol details are in `README.md`; the tasks are in `open/`.

## The corpus

- `tau-track/TauTrack/` is the Lean library: about two thousand files on Mathlib and Tau Ceti (pinned in
  `tau-track/lake-manifest.json`; sources under `tau-track/.lake/packages/`, read-only). Folders are by subject:
  `BSDLadder/` (modularity and rank at specific levels), `GrossZagier/` (central values, traces, quaternion
  orders, Böcherer, Tunnell), `Kolyvagin/`, `Heegner/`, `Unramified/`, `Index11/` (BSD for 11a1),
  `ShimuraKohnen/` (half-integral weight, Kohnen–Zagier), `Siegel/`, `SiegelLevel/`, `Hub/` (theta series,
  Schottky), `S69/` (Eisenstein series of weight one), and many more.
- `docs/STRUCTURES.md` is the index of what is proved: numbered entries, each with its files, headline theorem
  names, the statement in words, the classical link, and what is open. Search it first. `docs/PROOF-OUTLINES.md`
  has short outlines of the main arguments; `docs/DEEP-RUN-PLAN-PART-2.md` §9 describes where the work is heading
  (the road to the Birch–Swinnerton-Dyer statements for every modular curve).
- `scripts/numerics/` holds Python checks (exact arithmetic preferred), run with `~/Math/.venv/bin/python`.

## How the corpus is written

- **Our own constructions.** Proofs are built from the corpus's own machinery. Classical papers are background to
  keep in mind; proofs from other Lean libraries are not ported. If a result exists in Mathlib or Tau Ceti, use it
  by name. If it exists in the corpus, reuse it; if a reusable lemma there is `private`, restate and prove it in
  your folder rather than editing that file, and list it in your report.
- **Every statement is what it says.** No `sorry`, no `axiom`, no `native_decide`. `decide +kernel` only for
  finite checks, each declaration light. A fact you cannot prove may appear only as an explicit hypothesis that is
  true and does not contain the conclusion; your report names it and says why it is true. A smaller theorem
  proved outright is worth more than a larger one under a hypothesis.
- **Names and docstrings.** Lean names in Mathlib style. Module docstrings say what the file proves, in the formal
  register of the existing files: plain statements, no disclaimers, no claims of novelty, classical sources cited
  with "recalled" when quoted from memory.
- **Absence claims need evidence.** "Not in the libraries" means you grepped for it; say what you grepped, where,
  and on what date.

## Memory: one rule without exceptions

Every Lean invocation, including scratch files and one-off experiments, runs under a memory cap:

    systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
      env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 \
      lake build TauTrack.<Module>

from `tau-track/` (or `… lake env lean <file>`). Never a bare `lake build`, never the whole project, one build at
a time. If the cap kills a build, the proof needs restructuring (smaller declarations; no single `ring`, `simp` or
`decide` on a huge expression), not a larger cap. A single uncapped Lean process (a `ring` on a large identity in a
scratch file) has crashed this machine. Heavy Python runs under the same kind of cap.

## Where to work

- Make a worktree for each task: `git worktree add ../<task-folder> -b task/T<nnn>-<slug> <base>`, with the
  base branch the task names. Do not work in the main checkout, which holds the owner's uncommitted files.
- A fresh worktree has no build: copy `tau-track/.lake/build` from an existing worktree
  (`cp -a --reflink=auto`) and symlink `tau-track/.lake/packages` to the main checkout's, so only your new files
  are compiled. Never edit anything under `.lake/packages`.
- Commit as each stage lands. Push your branch and open a pull request when you report.

## Handing back

Append `## Report` to the task file: the exact Lean statements of the headline theorems, `#print axioms` for
each (it must read `[propext, Classical.choice, Quot.sound]`), files and commits, which stages are done, any
existing file changed, any hypothesis left and why it is true, and for anything unfinished the precise remaining
statement and what you learned. Ambition is welcome: if a stage lands early, take the stretch goal, or note a
stronger statement you saw on the way. The review will build your branch under the cap, check the axioms, and
read the statements against the task.
