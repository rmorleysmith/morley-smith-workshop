# Goal: tidy the workshop and stage it for the public formal repository

Prepared 28 Nov 2026 at the owner's request. This file is the prompt. Status is kept in
`docs/PROMOTION-STATUS.md` (create it at stage 0; one row per stage: done / in progress / open, with the evidence:
a command and its result, a commit hash, a file).

## The goal, in one sentence

Everything in `~/Math/formal-workshop` that is fit to be public is named well, tidy, easy to navigate, documented
in a plain register, and sits in a staging tree `promote/` that builds from clean and passes a privacy scan, with
a visual overview page that shows how the parts fit together and where the ways forward are; nothing has been
copied to or pushed to a public repository.

## Completion condition (all must hold; then, and only then, output the promise)

1. `docs/PROMOTION-STATUS.md` shows stages 0–8 done, each with evidence.
2. In `promote/tau-track`: a clean `lake build` passes; no `sorry`, `axiom` or `native_decide`;
   `docs/AXIOMS.md` (generated) shows only `propext`, `Classical.choice`, `Quot.sound` for every headline theorem.
3. Every asserting script listed in `promote/scripts/README.md` runs and passes (`scripts/run_all.sh`).
4. `scripts/privacy_scan.sh promote/` exits 0.
5. `promote/docs/overview/index.html` exists, opens offline, and its diagrams match `docs/INVENTORY.md`.
6. A cold-read review by a fresh subagent has been run on `promote/` and every finding is fixed or listed as open
   in the status file.
7. `~/Math/morley-smith-formal` is unchanged (`git -C ~/Math/morley-smith-formal status --short` empty, HEAD at
   `140673b` or wherever the owner has since put it).

Promise for a Ralph loop: `PROMOTION READY`.

## What the owner asked for (paraphrase; his words are in `docs/private/OWNER-WORDS.md`)

- Promote most of the work done since the public repositories were last polished (the public
  `morley-smith-formal/tau-track` stopped at 21 Nov 2026 with 66 files in 10 folders; the workshop has about 411
  files in 34 folders, 57 documents, 137 scripts).
- Correct names; tidy; easy to navigate.
- A visual overview page with diagrams that are easy to understand: how what we have fits together, and the ways
  forward. It is for him as much as for a second reader.
- The documentation is valuable: the progress logs, the roadmap, the notes that explain the approaches taken. Keep
  them. State the results and how we came to them. Pass no judgement on them (no "trivial", "merely",
  "disappointing", "impressive", no ranking of importance; no novelty claims either).
- His verbatim comments stay private. Where they appear in text headed for the public, rephrase them so that they
  describe the concept he was reaching for. An exact quote may be kept, in quotation marks, only where it reads
  well.

## Rules (binding)

- Work only inside `~/Math/formal-workshop`. Commit and push there (private) as you go; `git add` only the files
  you changed; end commit messages with `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>`.
- Never push from the `~/Math` root. Never touch `l-functions-and-physics`, `~/Math/private`, `~/Math/Richard`.
  Do not write to `~/Math/morley-smith-formal`: copying the staging tree into it, pushing it, tagging, Zenodo and
  Palomar all wait for the owner's explicit word.
- Leave the owner's uncommitted edit of `docs/RALPH-S41.md` and his untracked `docs/CATEGORY-TRANSLATION.*`,
  `docs/RH-PROOF-PARALLELS.md`, `docs/TAU-BOSONS-FERMIONS.md` exactly as they are, and out of `promote/`.
- No `sorry`, `axiom`, `native_decide`. Build with
  `systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 lake build …` from `tau-track`, output through
  `grep -v "module system"`.
- Credit libraries and authors exactly (Mathlib, TauCeti, named mathematicians, sources in the `*-SOURCES.md`
  files). The `leanprover-community/riemann-hypothesis` repository has no licence: statements may be cited, no code
  copied; check that none was. A TauCeti pin bump is the owner's decision.
- An "it is not in the libraries" sentence survives only with its listing (octo first, then exact-term grep in
  TauCeti and tau-track, what was listed, the date); otherwise delete the sentence.
- Mathematics is not changed by this goal. A proof may be moved or renamed; a statement may not be altered. If a
  statement looks wrong or a named input looks false, stop work on that file, write it up in the status file under
  "Questions for the owner", and carry on elsewhere.
- Use subagents for bulk reading and for independent pieces (inventory, per-folder docstrings, script runs, the
  cold read); give each its own files; subagents do not commit. End every turn with the shell in
  `~/Math/formal-workshop`.

## Stages

**0. Inventory (read-only).** Generate `docs/INVENTORY.md` by script (`scripts/inventory.py`, kept):
every Lean module (path, lines, module docstring's first line, imports, headline theorems, hypotheses that are
named inputs), every document (title, date range, what it is: plan / progress log / package / notes / sources /
loop prompt), every script (asserting or not, passes or not, runtime). Mark what is already public (compare with
`~/Math/morley-smith-formal` by path and content, read-only). Record totals.

**1. The promotion set.** Decide file by file: promote / keep private / leave. Default is promote. Keep private:
`docs/private/`, loop prompts (`RALPH-*.md`) unless rewritten as "method" notes, anything holding the owner's
unpublished ideas that are not yet results (ask him; list them), the owner's four files above. Conditional
theorems are promoted with their inputs named in `docs/INPUTS.md` (true as stated, a witness lemma each, the input
does not contain the conclusion). Write the decisions to `docs/PROMOTION-SET.md`.

**2. Names.** Folders `S41 … S56` are batch numbers and say nothing to a reader. Propose a map from every folder,
module and misleading declaration name to a descriptive one (for example `S56/Ladder27` → a name that says
"ladder of lattice-point rungs at ρ"); keep the batch number in the module docstring and in the documents, where
it is the key to the logs. Write `docs/NAMING-MAP.md` first, then apply it on a branch `tidy`: `git mv`, imports,
namespaces, every reference in `docs/` and `scripts/`. The full build must pass before the branch is merged. The
map stays in the repository as the concordance between the logs and the code. (Decision taken for the owner,
reversible: descriptive folder names, batch numbers kept in docstrings. He can veto the map; nothing public has
moved.)

**3. Lean hygiene.** Every module has a docstring: what it proves in one paragraph, the headline statements, the
sources and credits, the batch it came from. A root file imports every module. Remove dead code and leftover
scratch; do not weaken linters globally to hide warnings. Generate `docs/AXIOMS.md` (`#print axioms` on every
headline theorem, by script). Run the forbidden-term grep. List duplicates of library results found on the way
(with the library name) in the status file; do not delete them without the owner's word if anything depends on
them.

**4. Scripts.** `scripts/README.md` indexes every script: what it checks, which Lean statement or document it
supports, runtime. `scripts/run_all.sh` runs the asserting ones and reports. Scripts that recompute published
results are labelled calibration.

**5. Documents.** Keep the logs as logs. Target layout in `promote/docs/`:
- `README.md` (front page: what this is, the map, how to build, how AI was used, credits);
- `OVERVIEW.md` and `overview/index.html` (stage 7);
- `ROADMAP.md`; `DICTIONARY.md`; `PROOF-OUTLINES.md`; `PHYSICS-LINKS.md`; `HODGE-STATUS.md`;
- `batches/` with, per batch, plan, progress log, package, sources, notes, renamed consistently
  (`S48-plan.md`, …) and an index page with one paragraph per batch: what was asked, what was shown, by which
  method, what is in Lean / by script / by hand;
- `RESULTS.md`: every headline theorem, in words and in Lean, with its file, grouped by theme, graded
  Lean / script / hand, no adjectives.
Register: formal, plain, slightly curious; results and how they were reached; no disclaimers, no judgement, no
novelty claims; conjectures called conjectures; toy models called toy models; full credit. Session chatter
("main session", "fork", "the loop said") is rewritten as method ("three proofs were written in parallel and
checked") or removed; one section of the README says how AI was used.

**6. Privacy.** Move every verbatim block of the owner's words from tracked documents to
`docs/private/OWNER-WORDS.md` (dated, with the file it came from). In the public text replace each with a
paraphrase of the concept, attributed to "the author". Candidate quotes to keep verbatim go in
`docs/private/QUOTES-KEPT.md` for his approval; until he approves, the public text uses the paraphrase. Remove
email addresses, home paths (`/home/…`, `~/Math/private`, `Richard/`), mentions of the ideas log and of the
handover files. Write `scripts/privacy_scan.sh` (email patterns, `verbatim`, `IDEAS-LOG`, `Richard/`, `private/`,
`/home/`, markdown quote blocks in promoted documents, the owner's surname outside credits) and make it pass on
`promote/`.

**7. The overview page.** `promote/docs/overview/index.html`: one self-contained page (inline SVG, no external
assets beyond what GitHub Pages allows, light and dark), readable by someone who has not followed the work:
- a map of the themes and how they connect: the two CM tori (`ρ`, `i`) and their lattice points; the ladder of
  rungs and the Eisenstein factors; eta quotients and the Dedekind ladder; Hecke on the boundary; Siegel theta and
  the genus-2/3 work; Hodge classes on `Eⁿ` and Weil classes; the BSD ladders (ranks 0–3); the L-functions;
- for each theme: the headline results in one line each, graded Lean / script / hand, linked to file and log;
- the dependency graph of the Lean folders, generated from the imports;
- a timeline of the batches;
- "ways forward": the open items from the roadmap and the status files, as stated there.
  Include the five bridges recorded in `docs/S56-PROGRESS.md` (28 Nov 2026, fifth entry): BSD for 27a3, the
  ladder against the Hodge counts prime by prime, the Siegel–eta sheet, the rungs as cusp forms and `L(ψᵏ, s)`,
  the supersingular `j = 0`, `1728`. Each as stated there, with what is in Lean and what is not.
Every number and status on the page is generated from `docs/INVENTORY.md` and `RESULTS.md` by a script, so that
the page cannot drift from the repository. Also give the owner a private Artifact of the page.

**8. Staging and review.** Build `promote/` as exactly the tree that would be copied to the public repository
(`tau-track/`, `docs/`, `scripts/`, README, LICENSE), with `PROMOTION-MANIFEST.md` (files, hashes, and a summary
of the difference from the current public repository). Check it from a clean copy: build, scripts, privacy scan.
Run the cold read: a fresh subagent with no context reads `promote/` as a sceptical outsider and reports what is
unclear, overstated, unsourced, misnamed or private. Fix the findings. Then stop and report: what is staged, the
checklist for the owner (names map, kept quotes, promotion set exceptions, questions), and the commands that would
perform the copy and push once he says so.

## How to start

As a goal: `/goal docs/PROMOTION-STATUS.md shows stages 0–8 of docs/GOAL-PROMOTION.md done with evidence, promote/ builds clean, scripts/privacy_scan.sh promote/ exits 0, and ~/Math/morley-smith-formal is unchanged`

As a Ralph loop, from `~/Math/formal-workshop`:
`/ralph-loop:ralph-loop "$(cat docs/GOAL-PROMOTION.md)" --completion-promise "PROMOTION READY" --max-iterations 40`
