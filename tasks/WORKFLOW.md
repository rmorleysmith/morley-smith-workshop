# Workflow (from 16 Dec 2026)

- **Base.** Every task starts from the tip of `main`.
- **Branch.** Work on one branch per task, `task/T0xx-<name>`, with new files in the task's folder.
- **Pull request.** Open one pull request per task against `main`, with the report in the task file. Claude reviews
  it and merges it: clean rebuild under a memory cap, the axioms of every theorem, the scripts, and a read of the
  statements.
- **After merge.** The task file moves to `tasks/done/` and the branch is deleted.
- **History.** The integration branch `deep/2026-12-14-part2` was merged into `main` (pull request 21) and retired.
  The `ROUND-*.md` files record the earlier rounds as they were.
