# Task queue for delegated Lean work

New here? Read `BRIEF.md` first. Current round: `ROUND-3.md` (previous: `ROUND-2.md`).

Tasks in this folder are written for an implementing agent working on its own branch, and reviewed afterwards
before anything is merged. They are the large, well-specified pieces: infrastructure in the dialect of the corpus,
where the mathematics is settled and the work is in building it.

## Protocol

1. **Open.** A task is a file `open/T<nnn>-<slug>.md` made from `TEMPLATE.md`. It states the goal, the target
   statements, the stages (each worth having on its own), what exists, and the acceptance checks.
2. **Claim.** Move the file to `claimed/` (`git mv`), add a line `Claimed: <agent>, <date>, branch <name>` at the
   top, commit. One task per branch: `task/T<nnn>-<slug>`, cut from the branch the task names as its base.
3. **Work.** New files in the folder the task names. Commit as each stage lands. Existing files are changed only
   where the task allows it; every such change is listed in the report.
4. **Report.** Append a section `## Report` to the task file: the exact Lean statements proved, `#print axioms` for
   each, the files and commits, which stages are done, and, for anything not done, the precise remaining statement
   and what was learned about it. Then open a pull request from the task branch.
5. **Review.** The reviewer builds the branch, checks the axioms and the statements against the task, and merges or
   asks for changes. Accepted tasks move to `done/`.

## Rules that hold for every task

- No `sorry`, no `axiom`, no `native_decide`. `decide +kernel` only for finite checks, each declaration light.
- A statement not proved may appear only as an explicit hypothesis that is true and does not contain the
  conclusion; say so in the report. Stating less and proving it beats stating more under a hypothesis.
- Search before building: `grep -rn` over `tau-track/TauTrack`, `docs/STRUCTURES.md` (the index of everything
  proved), then Tau Ceti under `tau-track/.lake/packages/TauCeti` (read-only), then Mathlib. Reuse what exists;
  do not copy proofs from other Lean libraries.
- **Memory.** Every Lean invocation runs under a cap, scratch files included:
  `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build TauTrack.<Module>`
  from `tau-track/`. Never a bare `lake build`, never the whole project, one build at a time. A build killed by the
  cap means restructuring the proof, not raising the cap. One uncapped Lean process has crashed this machine.
- Work in a separate worktree (`git worktree add`), never in the main checkout; never edit `.lake/packages`.
- Documents in the formal register of `docs/`: no disclaimers, citations from memory marked "recalled".
- Numerical checks go in `scripts/numerics/` with assertions, in exact arithmetic where possible; floats are
  evidence, never a Lean input.
