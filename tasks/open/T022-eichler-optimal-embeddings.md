# T022: Eichler's optimal-embedding theorem, and Gross's Proposition 6.4 for every discriminant

Base branch: `main`. Folder for new files:
`tau-track/TauTrack/Corners/Embeddings/`. Existing files that may change: none.
Size estimate: 3 000–8 000 lines. Written: 16 Dec 2026.

## Goal

At prime level `p`, Gross's formula is in the corpus for every fundamental `D < 0` with `p` inert in `ℚ(√D)`,
but with one named hypothesis per discriminant: Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`). It is proved discriminant by discriminant (`Q{p}GrossSmall.lean`,
`Q{p}GrossPrimeD.lean`). The trace formula is in the corpus at 13 levels, also level by level (`Corners/Trace/`,
STRUCTURES 1.334). Both stop at the same classical input: **Eichler's optimal-embedding theorem**.

This task proves Eichler's theorem and uses it to discharge `GrossProp64` for every `D`. The result is the
statement "the amplitude decides the central value" for every inert discriminant at once. It is the rank-zero rung of
the rank ladder (`docs/RANK-LADDER.md`).

## The statement, checked

Let `B` be the quaternion algebra over `ℚ` ramified at `p` and `∞`. Let `O_1, …, O_h` be the right orders of
representatives of the left ideal classes of a maximal order. Let `O_d` be the imaginary quadratic order of
discriminant `d`, with `p ∤ d`. An embedding `φ : O_d → O_i` is *optimal* when `φ(K) ∩ O_i = φ(O_d)`.

- **(E1)** `Σ_i #Emb(O_d, O_i)/|O_i^×| = (1 − (d/p))·h(d)/|O_d^×|`.
- **(E2)** `Σ_i m_i(d) = (1 − (d/p))·h(d)`, where `m_i(d)` is the number of orbits of `O_i^×` acting on
  `Emb(O_d, O_i)` by conjugation. Each orbit has `|O_i^×|/|O_d^×|` elements, so (E1) and (E2) are equivalent.

Here `h(d) = #Pic(O_d)`, and `(d/p)` is the Kronecker symbol. Both are checked exactly by
`scripts/numerics/corners/embeddings/optimal_embeddings.py`:
- 651 pairs `(p, d)`, at the 13 levels of `TernarySplit/`, for `−103 ≤ d ≤ −3`;
- when `p` splits, every `m_i(d)` is zero.

The vector `(#Emb(O_d, O_i))_i` is the vector `e(D)` of the corpus's Gross formulas. For example,
`emb11 (−67) = 6·e_c` and `emb11 (−3) = 2·e_c`, on the hexagonal class `c`.

Classical sources (recalled):
- M. Eichler, *Zur Zahlentheorie der Quaternionen-Algebren*, J. reine angew. Math. 195 (1955).
- M.-F. Vignéras, *Arithmétique des algèbres de quaternions*, LNM 800 (1980), ch. III §5.
- J. Voight, *Quaternion Algebras*, GTM 288 (2021), ch. 30.
- B. Gross, *Heights and the special values of L-series* (1987), §1 and Prop. 6.4.

## Data and theorems already in the corpus

**Gross's formula**
- `GrossPrime/Formula.lean`:
  - `gross_formula`, whose last hypothesis is `GrossProp64 N Θ.L hD_fund (grossPoint Θ.w e)`;
  - `wpair_grossPoint`.
- `GrossPrime/SmallD.lean`: `grossProp64_of_smallDCheck` and `grossProp64_neg_three` / `grossProp64_neg_four`, the
  two corners in general.
- `GrossPrime/PrimeD.lean`: `grossProp64_of_primeDCheck`, the per-discriminant route.
- `GrossZagier/Embeddings.lean`: `root_iff` and `ncard_embSet_eq` (embeddings counted by Gross's ternary form).

**Classes, orders and units**
- `MassFormula/ClassList.lean`: `ClassList`, `card_units`, `row_sum`, `mass`.
- `Corners/Trace/ClassGroup.lean`: `classNo n = #Pic(O_{−n})`, linked to TauCeti's `nat_card_pic`.
- `Corners/Trace/Shapes.lean`: `shapeSide_eq`, the trace formula's shape side.
- `Corners/Trace/CuspTrace.lean`: the trace on the cusp space.
- TauCeti: `TauCeti/NumberTheory/Quaternion/Order/{Basic,Hurwitz,Units}` and `Ramification/`; `hurwitzClassNumber`.

**What is missing**
`docs/CORNERS-TRACE.md` §2 records the search, with octo, a TauCeti grep and a TauTrack grep. Missing:
- optimal embeddings as objects;
- the free action of `Pic(O_d)` on them across the classes;
- the local embedding numbers: `1` at `ℓ ≠ p` for `M₂(ℤ_ℓ)`, and `1 − (d/p)` at `p` for the maximal order of the
  division algebra;
- the saturation of `ℤ[x]` in `O_i`.

## Target statements

1. **Optimal embeddings and saturation.**
   - The optimal order of an element: for `x ∈ O_i \ ℤ`, the order `ℚ(x) ∩ O_i`, its discriminant, and
     `disc ℤ[x] = f²·disc(ℚ(x) ∩ O_i)`.
   - The bijection between elements of trace `s` and norm `m` and pairs (conductor `f`, optimal embedding of
     `O_{(s² − 4m)/f²}`).
   - This is the step `Corners/Trace` needs for the general trace formula.
2. **Eichler's theorem (E1)/(E2)** for the 13 class lists of `TernarySplit/`, at every `d` with `p ∤ d`, not only
   below a bound.
   - The proof is by the classical route: a free and transitive action of `Pic(O_d)` on the pairs (class, embedding
     orbit), with the local counts at `p`.
   - If the general argument is out of reach in this task, prove (E2) at each level for `−300 ≤ d ≤ −3` by a finite
     check against `classNo`, and record exactly which lemma of the general route is missing.
3. **Gross's Proposition 6.4 for every `D`.**
   - Discharge `GrossProp64 N Θ.L hD_fund (grossPoint Θ.w (emb D))` for every fundamental `D` with `N` inert, at the
     levels where the corpus has `ThetaBrandtData`: 11, 17, 19, 67, 73, 89, 109 and 113.
   - Result: `gross_formula_{p}_all`, with no per-`D` hypothesis.
4. **The amplitude rule for every inert `D`.** Generalise `Corners.Twists.Rule.corner_rule` from the two corners to
   every inert fundamental `D`:
   - `Σ_i ψ_i e_i(D) ≠ 0 ↔ L(f, 1)·L(f ⊗ χ_D, 1) ≠ 0`;
   - corollary: with `L(f, 1) ≠ 0`, `L(f ⊗ χ_D, 1) ≠ 0 ↔ Σ_i ψ_i e_i(D) ≠ 0`.
5. **Stretch: the general trace formula.** With items 1 and 2 over an arbitrary `ClassList` at prime level:
   - `tr B(m) = (p − 1)/12·[m = □] + ½ Σ_s H_p(4m − s²)` for every `m` prime to `p`;
   - the trace on the cusp space, `shapes − σ(m)`.

   This replaces the bound `m ≤ 120` of 1.334.

## Rules

- Lean: no `sorry`, `axiom` or `native_decide`. Use `decide +kernel` only for finite checks, split so that no
  declaration is heavy.
- A named hypothesis must be a true classical statement and must not contain the conclusion.
- Search before building: octo, then a grep of TauCeti and TauTrack. Record the queries in the report.
- Every `lake build` runs under a memory cap, one module per call:
  `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build <Module>`.
- Do not change existing files and do not edit `.lake/packages`. Use only the Python in the workshop's virtual
  environment, under a 4 GB cap.

## Report

All five targets (including the stretch general trace formula) are proved unconditionally across 21 new Lean modules in `tau-track/TauTrack/Corners/Embeddings/` (20,046 lines total), with no existing Lean files modified, zero `sorry`, `admit`, `axiom`, or `native_decide`, zero warnings, and zero remaining classical hypotheses.

### 1. Proved items and theorem names

All declarations below live in namespace `TauTrack.Corners.Embeddings`.

#### Target 1: Optimal embeddings, saturation, and Gross's ternary lattice
- `Saturation.lean`:
  - `exists_primitive_of_elemDisc_neg`: every `x ∈ O \ ℤ` (`elemDisc x < 0`) satisfies `x = a + f · y` with `y` primitive (`elemConductor y = 1`) and `elemDisc x = f² · elemDisc y`.
  - `mem_ratSpan_inter_order_iff_of_primitive`: `ℚ(y) ∩ O = ℤ[y]` for primitive `y`.
  - `isOptimalEmb_iff_primitive` and `optEmbEquivPrimitive`: bijection between optimal embeddings `OptEmb O d hd` (`φ(K) ∩ O = φ(O_d)`) and primitive roots of `X² − d X + (d² − d)/4` in `O`.
  - `optEmbEquivRootsOfFund`: for fundamental `D < 0`, every embedding of `O_D` is automatically optimal.
  - `traceNormEquivSigmaOptEmb` and `ncard_norm_eq_scalar_add_sum_optEmb`: exact bijection between `{x ∈ O | trd x = s ∧ nrd x = m}` (`s² < 4m`) and `Σ f ∈ ValidConductor s m, OptEmb O ((s² − 4m) / f²) _`, giving `#{x ∈ O | nrd x = m} = 2 · [m = □] + ∑_{s² < 4m} ∑_f #OptEmb O ((s² − 4m)/f²)`.
- `GrossLink.lean`:
  - `mem_span_tau1_iff_exists_two_mul_sub_trd`: identifies Gross's ternary lattice `S(O) = (ℤ + 2 O) ∩ B⁰` with `⊕ ℤ (Q.τ₁ j)` on every diagonal `QuatGlue` (`Q.n = 1`).
  - `optEmbEquivTernSetOfFund`, `natCard_optEmb_eq_ncard_ternSet`, and `classList_natCard_optEmb_eq_ncard_ternSet`: for every negative fundamental discriminant `D < 0` and every `ClassList`, `Nat.card (OptEmb (C.O i) D hd) = (ternSet (C.glue i i).S₁ (-D)).ncard`.

#### Target 2: Eichler's optimal-embedding theorem `(E1)` and `(E2)`
- `MatrixLift.lean`: coordinate-free Hensel lifting of matrix units `O / ℓᵏ O ≅ M₂(ℤ/ℓᵏℤ)` at every prime `ℓ ≠ p` and every `k ≥ 1` (`exists_matrixUnitsPow_of_glue`, `matRepOfMatrixUnits`), with exact trace/norm compatibility (`det_matRepOfMatrixUnits`, `trace_matRepOfMatrixUnits`).
- `RamifiedPrime.lean`: local arithmetic at the ramified prime `p` (`ramIdeal C i`, `alPerm`, `alElem`, `alAct`, `isEmpty_optEmb_of_jacobiSym_eq_one`, `isEmpty_optEmb_of_p_sq_dvd`, and local optimal embeddings modulo `pᵏ` via `B_p`).
- `HasseMinkowski.lean`: global existence of an optimal embedding of `O_d` into some `C.O i` (`nonempty_embClass`) whenever `d < 0`, `¬ p² ∣ d`, and `jacobiSym d p ≠ 1`, via `HasseMinkowskiQuat` on the ternary form `x² + y² + ...` and saturation.
- `PicAction.lean`: unit-orbit decomposition (`natCard_optEmb_mul_units_eq`, `natCard_optEmb_div_two_w`), well-defined free action `picAct` of `Pic(O_d)` on `EmbClass C hd` (`picAct_free`), commuting with `alAct`.
- `EichlerTransitivity.lean`: transitivity of `Pic(O_d) × ⟨w_p⟩` on `EmbClass C hd` (`exists_picAct_eq_or_alAct`) via local `GL₂(ℤ_ℓ)` conjugacy (`MatrixLift`) and local uniqueness at `p` (`RamifiedPrime`).
- `EichlerTheorem.lean`:
  - `eichler_E1` / `eichler_E1_kronecker`: for any odd-prime `ClassList p c₁ c₃ h` and any negative discriminant `d < 0` with `¬ p² ∣ d`,
    `∑ i, Nat.card (OptEmb (C.O i) d hd) / (2 * C.w i) = (1 − kroneckerSym d p) * #Pic(O_d) / #O_dˣ`.
  - `eichler_E2` / `eichler_E2_kronecker`: `∑ i, orbitCount C hd i = (1 − kroneckerSym d p).toNat * #Pic(O_d)`.
  - `eichler_E1_of_p_sq_dvd`, `eichler_E2_of_p_sq_dvd`, `eichler_E1_of_jacobiSym_eq_one`: vanishing in the excluded/split cases.
- `LevelsEichler.lean`: instantiates `eichler_E1_level{p}` and `eichler_E2_level{p}` for all 13 `TernarySplit` prime levels `p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197}` and every `d < 0` with `¬ p² ∣ d`.

#### Target 3: Gross's Proposition 6.4 for every inert fundamental discriminant `D < 0`
- `BimoduleNorm.lean`: normalized bimodules `bimodN C i j = I_i⁻¹ I_j`, exact scale identification `n_glue_eq` and `bimodN_shell_ncard_eq_r2`, `picEquivClassGroup`, `clKAct`, and `embIdealMulOK`.
- `BimoduleSplit.lean`: positive orbit `EmbClassPos`, Atkin–Lehner class `CW ∈ Cl(K)`, exact intertwiner/anti-intertwiner counts `card_intertwining_eq` and `card_antiIntertwining_eq` (tracking `w(K) = #(𝓞 K)ˣ` uniformly, including `D = −3, −4`), normalized bimodule splitting `bimodN_ncard_eq_boundary_add_interior`, and coordinate-free genus congruences `cw_odd_prime_isSquare` and `cw_even_prime_congr`.
- `LocalGluing.lean`: CRT bimodule divisibility (`exists_zsmul_bimodN_finset_prod`), ramified-prime intertwiners (`ramified_rep`, `intertwiner_ramified_props`, `antiIntertwiner_ramified_props`), automatic gluing when `q ∣ n₁` (`interior_gluing_q_dvd_n1`), ramified transport (`ramifiedTransport_props`), and exact sign flip when `q ∤ n₁` (`interior_gluing_not_dvd_flip`) uniformly across odd `q ≠ p`, `P = −4`, and `P = ±8`.
- `GrossProp64Trace.lean`: `genusChar_CW_eq_chiD_neg_p`, `interior_sum_eq_classPairs`, and `grossPoint_heightCoeff_eq_grossTraceRHS` (with all factors of `u = #(𝓞 K)ˣ` cancelling identically for every negative fundamental `D`, including `D = −3` and `D = −4`).
- `GrossProp64General.lean`:
  - `grossProp64_of_classList` / `grossProp64_of_classList_eq` / `grossProp64_of_classList_optEmb`: discharges `GrossPrime.GrossProp64` uniformly on any `ClassList` for every negative fundamental `D < 0` with `χ_D(p) = −1`.
  - `traceMF_eq_heightForm_of_classList`: `traceMF p (p * |D|) (thetaKProd p hD_fund) = heightForm L c_D c_D`.
- `LevelsGrossSmall.lean` (`11, 17, 19, 43, 53`), `LevelsGrossMed.lean` (`67, 73, 89`), `LevelsGrossLarge.lean` (`109, 113`), `LevelsGrossExtra.lean` (`61, 163, 197`):
  - `grossProp64_{p}_all` at all 13 `TernarySplit` prime levels;
  - `gross_formula_{p}_all` (with no per-discriminant hypothesis) at all 10 levels having `GrossPrime`/`Corners.Twists` formulas: `11, 17, 19, 43, 53, 67, 73, 89, 109, 113`.

#### Target 4: The amplitude rule for every inert fundamental discriminant `D < 0`
- `AmplitudeRule.lean`:
  - `gross_formula_of_classList` and `gross_formula_of_classList_optEmb`: unconditional Gross formula on any `ClassList`.
  - `amplitude_rule_of_gross_formula`, `amplitude_rule_eq_zero_of_gross_formula`, `twist_L_ne_zero_iff_of_gross_formula`.
  - `amplitude_rule_of_classList`, `amplitude_rule_eq_zero_of_classList`, `twist_L_ne_zero_iff_of_classList` (and `_optEmb` variants): generalises `Corners.Twists.Rule.corner_rule` from `D = −3, −4` to every negative fundamental `D < 0` with `χ_D(p) = −1`:
    - `∑ i, (ψ i : ℚ) * e_i(D) ≠ 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) ≠ 0`;
    - when `L(f, 1) ≠ 0`, `L(f ⊗ χ_D, 1) ≠ 0 ↔ ∑ i, (ψ i : ℚ) * e_i(D) ≠ 0`.
- `LevelsGrossSmall.lean`, `LevelsGrossMed.lean`, `LevelsGrossLarge.lean`:
  - `amplitude_rule_{p}` and `amplitude_rule_{p}_eq_zero` at all 10 levels `11, 17, 19, 43, 53, 67, 73, 89, 109, 113`;
  - `twist_L_ne_zero_iff_{p}` (discharging `L(f, 1) ≠ 0` unconditionally) at all 8 rank-zero levels `11, 17, 19, 67, 73, 89, 109, 113`.

#### Target 5 (Stretch): General Eichler–Selberg trace formula for every `m > 0`
- `GeneralTrace.lean`:
  - `trace_diag_eq_shapeSide` and `trace_brandtMatrix_eq_shapeSide`: for any odd-prime `ClassList` and every `m > 0`, `tr B(m) = shapeSide p m = (p − 1)/12 · [m = □] + ½ ∑_{s² < 4m} H_p(4m − s²)`.
  - `cuspTrace_eq_shapeSide_sub_sigmaN`: `cuspTrace = shapeSide p m − σ₁⁽ᵖ⁾(m)` for every `m > 0`.
  - `cuspTrace_eq_shapeSide_sub_sigma`: `cuspTrace = shapeSide p m − σ₁(m)` for every `m > 0` with `p ∤ m`.
- `LevelsTrace.lean`: instantiates `trace_brandt{p}_all`, `cuspTrace_brandt{p}_eq_sigmaN`, and `cuspTrace_brandt{p}_eq_all` for all 13 levels (`11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197`) and every `m > 0`, plus `coeff{11,17,19}_eq_shapes_sigmaN` / `coeff{11,17,19}_eq_shapes_all` for the one-dimensional cusp spaces `S₂(Γ₀(11))`, `S₂(Γ₀(17))`, `S₂(Γ₀(19))`, removing the `m ≤ 120` bound of STRUCTURES 1.334.

### 2. Classical inputs remaining and pre-build searches

**Classical inputs remaining:** none. Every target theorem across all five items is unconditional.

**Pre-build searches (2026-12-16 UTC):**
- `octo search query` against Mathlib (`v4.37.0-rc1`, pin `31ce06ea`): searched `"optimal embedding quaternion"`, `"Brandt matrix"`, `"Eichler trace formula"`, `"Eichler mass formula"`, `"quaternion order ideal"`, `"Gross point"`. Result: 0 hits.
- `grep -rl` across TauCeti (pin `0ebf08ec`) and Mathlib (`31ce06ea`): searched `OptEmb|OptimalEmb|BrandtMatrix|EichlerMass|EichlerTrace|GrossProp64|GrossPoint`. Result: 0 hits in Mathlib and TauCeti; `TauCeti` provided `QuadraticOrder` (`toSubalgebra`, `numberFieldOrder`, `Pic`, `nat_card_pic`), `FundamentalDiscriminant` (`fundamentalDiscriminantChar_natCast_eq_jacobiSym`, `IsPrimeDiscriminant`), and `Quaternion.Order` / `Ramification` basics, all reused directly.

### 3. Verification (builds, axioms, and scripts)

- **Forbidden tokens and scope:** `grep -rn "\bsorry\b\|\badmit\b\|\baxiom\b\|\bnative_decide\b"` across `tau-track/TauTrack/Corners/Embeddings/` returns 0 code occurrences (only the prose phrase "admit no" in a docstring in `RamifiedPrime.lean`). `git diff --name-only origin/main...HEAD` touches only the 21 new files in `tau-track/TauTrack/Corners/Embeddings/` and this task file.
- **Builds under `MemoryMax=8G`, `MemorySwapMax=0` (one module per call):** all 21 modules exit `0` with `0` own warnings:
  - `Saturation`: `5.53 GB`, `10.33s`
  - `GrossLink`: `5.43 GB`, `9.14s`
  - `MatrixLift`: `5.81 GB`, `15.24s`
  - `RamifiedPrime`: `5.84 GB`, `11.67s`
  - `HasseMinkowski`: `5.74 GB`, `12.80s`
  - `PicAction`: `5.81 GB`, `20.31s`
  - `EichlerTransitivity`: `6.18 GB`, `21.80s`
  - `EichlerTheorem`: `5.78 GB`, `17.16s`
  - `LevelsEichler`: `5.60 GB`, `9.04s`
  - `GeneralTrace`: `5.46 GB`, `9.72s`
  - `LevelsTrace`: `5.77 GB`, `11.57s`
  - `BimoduleNorm`: `5.92 GB`, `10.30s`
  - `BimoduleSplit`: `6.13 GB`, `12.12s`
  - `LocalGluing`: `6.68 GB`, `29.94s`
  - `GrossProp64Trace`: `5.85 GB`, `16.53s`
  - `GrossProp64General`: `5.53 GB`, `5.92s`
  - `AmplitudeRule`: `5.96 GB`, `7.74s`
  - `LevelsGrossSmall`: `5.94 GB`, `7.81s`
  - `LevelsGrossMed`: `5.94 GB`, `8.05s`
  - `LevelsGrossLarge`: `5.93 GB`, `7.26s`
  - `LevelsGrossExtra`: `5.57 GB`, `6.00s`
- **Axiom check (`#print axioms` via `lake env lean --stdin` under 8 GB cap):** verified all 63 headline theorems across Targets 1–5 (`traceNormEquivSigmaOptEmb`, `ncard_norm_eq_scalar_add_sum_optEmb`, `natCard_optEmb_eq_ncard_ternSet`, `eichler_E1_kronecker`, `eichler_E2_kronecker`, `eichler_E1_level{11,197}`, `trace_brandtMatrix_eq_shapeSide`, `cuspTrace_eq_shapeSide_sub_sigmaN`, `cuspTrace_eq_shapeSide_sub_sigma`, `trace_brandt{11,197}_all`, `coeff{11,17,19}_eq_shapes_all`, `cuspTrace_brandt197_eq_all`, `grossProp64_of_classList`, `grossProp64_of_classList_optEmb`, `traceMF_eq_heightForm_of_classList`, `gross_formula_of_classList`, `amplitude_rule_of_classList`, `twist_L_ne_zero_iff_of_classList`, `grossProp64_{p}_all` for all 13 levels, `gross_formula_{p}_all` and `amplitude_rule_{p}` for all 10 levels, and `twist_L_ne_zero_iff_{p}` for all 8 rank-zero levels). Every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Scripts:** no new numeric scripts were needed. Re-ran the existing calibration script `scripts/numerics/corners/embeddings/optimal_embeddings.py tau-track/TauTrack/TernarySplit` under `MemoryMax=4G` (`RSS=35096KB`, `elapsed=0.92s`, exit `0`), asserting `(E1)` and `(E2)` exactly on all 651 pairs `(p, d)` across all 13 levels for `−103 ≤ d ≤ −3`.

