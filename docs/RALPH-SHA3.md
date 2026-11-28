# Ralph loop: Ш(27a3)[3] = 0 by 3-isogeny descent, in Lean

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do ONE stage or
sub-stage (one result), verify it, commit and push, update the state, stop.

Read first, every iteration: `docs/SHA3-PROGRESS.md` (the stage table, the queue, the notes left by the previous
iteration). Read once: `docs/CS-SHA3-27.md` (objects, interactions, the numbers, the four bridges and what TauCeti
has for each), the ninth entry of `docs/S56-PROGRESS.md` (Ш[2], the pattern of an entry), and
`tau-track/TauTrack/S56/{Descent27Local,Sha27Two,ShaTransfer}.lean` (the pattern of a proof, and the transfer to
`E27Q` that the last stage reuses).

Status: **on the owner's word** (28 Nov 2026), asked whether to run Ш[3] now as its own batch: he said yes. Standing
instruction from 27 Nov 2026 (paraphrase; verbatim in `docs/private/OWNER-WORDS.md`): assume there are no walls
until one presents itself, ask him before declaring one, and build what the libraries do not have with our own
approach.

## Idea in one paragraph

`E = 27a3` has the rational 3-torsion point `T`, so `Φ = ⟨T⟩` gives a 3-isogeny `φ : E → E' = E/Φ` (Vélu) and its
dual `φ̂`. Multiplication by 3 factors as `φ̂ ∘ φ`, so `Ш(E)[3] = 0` follows from `Ш(E)[φ] = 0` and `Ш(E')[φ̂] = 0`.
Each is a Selmer count: `E[φ] = Φ ≅ ℤ/3` is a trivial Galois module and `E'[φ̂] ≅ μ₃` (Weil pairing), so
`Sel_φ̂ ⊆ ℚ^×/ℚ^{×3}` (Kummer) and `Sel_φ ⊆ Hom(G_ℚ, ℤ/3)`. Away from 3 both are unramified; at 3 the local image
decides. By script (`scripts/numerics/s56_isogeny3_27.py`): `E' : y² + y = x³ − 7`, `E'(ℚ) ≅ ℤ/3`, so
`[E'(ℚ) : φE(ℚ)] = 3` and `[E(ℚ) : φ̂E'(ℚ)] = 1`, and the targets are **`#Sel_φ ≤ 3`** and **`#Sel_φ̂ ≤ 1`**.

## Stages (state in `docs/SHA3-PROGRESS.md`; take the first open row of its queue unless it is blocked)

Work on S52's model `W = curve27a3Model : y² = x³ + 1/4` (S52 `Rank27.lean`) unless a stage is easier on another
model; transfer to `E27Q` at the end with `S56/ShaTransfer.lean`.

- **A. Setup.** `T = (0, 1/2)` of order 3 on `W`; `Φ = ⟨T⟩` as TauCeti's finite subgroup; `φ = veluIsogeny W Φ`;
  the coefficients of `veluCurve` computed (expected `y² = x³ − 27/4` up to a change of variables, point `(3, 9/2)`);
  `E(ℚˢ)[φ] = Φ` with trivial Galois action (from `ker_veluIsogeny`); `E'[φ̂] ≅ μ₃` as Galois modules via
  `kerCoeffWeilPairing`; the dual `φ̂` and `φ̂ ∘ φ = [3]`.
- **B. The Kummer side of `Sel_φ̂`.** Under `kummerIso`, a class unramified at every finite `p ≠ 3` lies in
  `ℚ({3}, 3) = ⟨−1, 3⟩ ℚ^{×3}/ℚ^{×3} = {1, 3, 9}` (`−1` is a cube). Uses: the Selmer condition is unramified at good
  `p ∤ 3` (`Selmer/Isogeny/Unramified.lean`), `kummerMap_mem_unramifiedOutsideKummerCohomology_iff` /
  `kummerMap_mem_unramifiedH1_iff`, and `ℤ`'s unit group `{±1}` with class number 1.
- **C. The local fact at `ℚ₃`.** The local image of the Kummer map of `φ̂` at `ℚ₃` misses the classes of 3 and 9.
  Routes: (i) explicit, `δ(P) = f(P)` for the function of `Isogeny/KummerCharacter.lean`, with a valuation or
  congruence argument on `E(ℚ₃)` in our own coordinates (as `Descent27Valuation.lean` did at 2); (ii) an order count,
  `#H¹_φ̂(ℚ₃) = 1` from `natCard_range_kummerMap` and `#E'(ℚ₃)/φE(ℚ₃)`. Check: the product formula
  `#H¹_φ(ℚ₃)·#H¹_φ̂(ℚ₃) = 9`.
- **D. `Sel_φ̂ = 0`**, from B and C; hence `Ш(E')[φ̂] = 0` (`card_selmerGroup` with `[E(ℚ) : φ̂E'(ℚ)] = 1`, or
  directly as `shafarevichTateGroupKer` inside the Selmer group).
- **E. The strict Selmer group `Sel_φ,{3}` is 0.** An everywhere-unramified homomorphism `G_ℚ → ℤ/3` is trivial
  (Minkowski: `NumberField.abs_discr_gt_two`, via the fixed field, a cubic field of discriminant `±1`). Alternative
  if the field passage is long: restriction to `ℚ(√−3)` and corestriction.
- **F. `#Sel_φ ≤ 3`** from TauCeti's orthogonality bound
  (`relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`, `Selmer/Isogeny/Comparison.lean`) at `S = {3}`,
  with E, D and the local index `[H¹(ℚ₃, μ₃) : H¹_φ̂(ℚ₃)] = 9 / 1`. Check which side of the bound is which (the dual
  of `φ̂` is `φ`).
- **G. `Ш(E)[φ] = 0`** from `#Sel_φ ≤ 3` and `[E'(ℚ) : φE(ℚ)] = 3` (`E(ℚ) = Φ`, so `φE(ℚ) = 0`; `#E'(ℚ) ≥ 3` from the
  explicit point).
- **H. `Ш(E)[3] = 0`**: for `3c = 0`, `φ_*c ∈ Ш(E')[φ̂] = 0`, so `c ∈ Ш(E)[φ] = 0` (`shafarevichTateMap_comp`,
  `Hom.ofIsogeny_comp_ofIsogeny`). Then `AddSubgroup.torsionBy E27Q.sha 3 = ⊥` by
  `torsionBy_sha_eq_bot_of_variableChange`; and the BSD input of `birchSwinnertonDyer_27a3_of_sha` restated with
  `Ш[2] = Ш[3] = 0` proved (what remains is `Ш[p^∞] = 0` for `p ≥ 5` and finiteness).
- **I. Records.** Entry in `docs/S56-PROGRESS.md` (tenth), outline in `docs/PROOF-OUTLINES.md`, `docs/CS-SHA3-27.md`
  marked closed (or what is open), `docs/STATUS-2026-11-28.md` row updated, the memory file
  `/home/rms/.claude/projects/-home-rms-Math/memory/s56-lattice-point-path.md` and its line in `MEMORY.md`.

Lean goes in `tau-track/TauTrack/S56/` (files `Sha27Three*.lean`). Each stage may be split into sub-stages in the
progress file; one sub-stage per iteration.

## Rules for every iteration

- **Search first.** Grep earlier batches (`TauTrack/S5*/`) before writing anything: S52 had the model and `η`
  before S56 rebuilt them. Then octo (Mathlib) and an exact-term grep of TauCeti
  (`.lake/packages/TauCeti/`); reuse what exists; record the search in the progress notes.
- **Attempt the wall.** No stage is declared a wall. If an argument fails, change coordinates, change the model,
  find the congruence, or build the missing piece. If after a real attempt the owner's input is needed, write the
  question under "Questions for the owner" in `SHA3-PROGRESS.md`, take the next open stage, and say so in the
  iteration's last line.
- **Fill lemmas as seen.** An easy lemma met on the way is proved now.
- **Verification.** From `tau-track`:
  `systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 env LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build TauTrack.S56.<Module> 2>&1 | grep -v "module system"`;
  no `sorry`, `axiom` or `native_decide` in the new files; `#print axioms` shows only `propext`, `Classical.choice`,
  `Quot.sound`. Scripts: short checks only (under two minutes), labelled calibration, or to find a certificate Lean
  then verifies.
- **Statements.** A named input must not contain its conclusion, must be true as Lean states it, and gets a witness
  lemma. No novelty claims; credit TauCeti, Mathlib, Cassels, Silverman (X.4), Vélu.
- **Register.** Formal, plain, slightly curious; objects and maps defined first, then the result with its Lean
  names, one worked example with numbers, the picture in words. The owner's words verbatim only in
  `docs/private/OWNER-WORDS.md`; public and progress text paraphrases ("the author asked…"). Check
  `~/Math/private/ideas/IDEAS-LOG.md` if an idea seems his; never write to it.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each commit message with
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. **Commit and push as you go** (owner, 27 Nov 2026).
  Never push from the ~/Math root; never touch l-functions-and-physics, private/, Richard/, morley-smith-formal.
  Leave the owner's uncommitted edit of `docs/RALPH-S41.md` and the untracked `docs/CATEGORY-TRANSLATION.*`,
  `docs/RH-PROOF-PARALLELS.md` and `docs/TAU-BOSONS-FERMIONS.md`. The `leanprover-community/riemann-hypothesis`
  repository has no licence: read statements, copy no code. A TauCeti pin bump is the owner's decision.
- **The shell.** End every turn with the shell in ~/Math/formal-workshop (the stop hook reads its state file by a
  relative path). Edit memory files by absolute path, without `cd`.

## Done

Done when `AddSubgroup.torsionBy E27Q.sha 3 = ⊥` is proved in Lean with the standard three axioms only, the build
passes, stage I is recorded, and all of it is committed and pushed. Then send a **short** final message that both
begins and ends with exactly:
<promise>SHA3 27A3 COMPLETE</promise>
(The hook reads only the last block of text, so the completing message must be short.) If the hook does not pick
the promise up after one retry, say so and stop; the owner will run `/ralph-loop:cancel-ralph`.
