# S80 Construction Sheet: RH / GRH Analytic Equivalences (Li & Weil Positivity)

**Priority:** High (owner, 10 Dec 2026 — requested via side thread after reviewing
`PALOMAR-2026-12-10-000037`).
**Action for main session:** Fold this entry as **S80** into `docs/ROADMAP.md` (and `docs/S78-THREADS.md`
when work starts) on a clean branch off `main`.

---

## 1. Motivation & relation to `PALOMAR-2026-12-10-000037`

`PALOMAR-2026-12-10-000037` (`ChironTheCentaur/rh-lab-rh-criteria`) formalizes verbatim three `↔`
equivalences to `RiemannHypothesis` from `google-deepmind/formal-conjectures`:
1. `li_criterion` (distinct-zero Bombieri–Lagarias form, counting each distinct zero with `Im ρ > 0`
   once rather than with multiplicity),
2. `beurling_nyman_criterion` (`L²(0, 1)` density of `∑ c_ν {θ_ν / x}`),
3. `weil_positivity_criterion` (non-positivity of the additive Barner–Weil functional on `g ⋆ g*`
   for `g ∈ C_c^∞(ℝ, ℝ)` with `ĝ(0) = ĝ(1) = 0`).

Our `S75` + `TauCeti` infrastructure already proves **more general** explicit-formula and Hadamard
machinery than `ζ` alone. Rather than merely duplicating the `ζ`-only statements, this track targets
both the `ζ` equivalences **and** the substantive generalizations where our framework shines:

- **True multiplicity-weighted Li's criterion** (with the `ξ'/ξ` Taylor formula), plus **GRH Li
  equivalences** across Dedekind, Dirichlet, ray-class, and cusp-form `L`-functions.
- **Weil positivity `↔` RH** for `ζ` (matching `weil_positivity_criterion`) **and** **Weil
  positivity `↔` GRH** uniformly across the `S75` explicit-formula tower (`ζ_K`, `L(s, χ)`,
  `L(s, ψ)`, cusp-form `L`-functions).

---

## 2. Existing assets (do not rebuild)

- **Weil explicit formula + forward positivity (`S75`):**
  - `TauTrack/S75/ExplicitFormula.lean`: `ExplicitFormulaFor`, `bilatFourier`, `weilConv`,
    `weilAdjoint`, `weil_positivity` (`RH → W(u ⋆ ũ) ≥ 0`).
  - `TauTrack/S75/ArchFourier.lean`, `ArchCompare.lean`: unconditional `zetaExplicitFormula` and
    `weil_positivity_of_riemannHypothesis`; Laplace series expansion of `zetaArchSide` matching
    the `e^{x/2} / (e^x - e^{-x})` kernel of `weilArchimedean`.
  - `TauTrack/S75/ArchCompareDedekind.lean`, `ArchCompareDirichlet.lean`,
    `HeckeClassExplicit.lean`, `HeckeRayXi.lean`, `RayExplicit.lean`, `CuspExplicit.lean`:
    unconditional Weil explicit formulas + forward positivity under ERH/GRH for `ζ_K`, primitive
    Dirichlet `L(s, χ)`, ideal class `L(s, χ)`, ramified primitive ray class `L(s, ψ)`, and
    cusp-form `L`-functions.
- **Zero multiset & Hadamard factorization (`TauCeti`):**
  - `TauCeti/NumberTheory/LFunctions/Zeros/Completion/RiemannZeta/Multiplicity.lean`:
    `zetaZeroMult`, symmetries (`1 - ρ`, `conj ρ`, `1 - conj ρ`), finiteness on bounded sets,
    summability `∑ zetaZeroMult ρ / (1 + ‖ρ‖)² < ∞`, `riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero`.
  - `TauCeti/NumberTheory/LFunctions/Zeros/Completion/RiemannZeta/Hadamard.lean`:
    `zetaEntireCompletion_hadamard`, `re_logDeriv_zetaEntireCompletion_zero`,
    `re_logDeriv_zetaEntireCompletion_eq_tsum`.
  - `TauCeti/NumberTheory/LFunctions/Zeros/Completion/GeneralizedRiemannHypothesis.lean` and
    `Zeros/CriticalLine.lean`.

---

## 3. Staged Plan

### Stage L — Li's Criterion (Multiplicity-Weighted, Distinct-Zero, Derivative Formula, and GRH) — **DONE (10 Dec 2026, STRUCTURES 1.235)**
*Complete across all five `S75` families (`TauTrack/S75/LiCriterion.lean`, `LiDerivative.lean`, `LiEquivalence.lean`).*

- **L1 (Zero infinitude / unboundedness) — DONE:** Proved generically via Hadamard partial fractions
  (`unbounded_zeros_of_unbounded_logDeriv` + Gauss digamma bound `re_digamma_nat_add_ge`) and instantiated across all
  five families: `unbounded_zeros_zetaEntireCompletion`, `unbounded_zeros_dedekindXi`, `unbounded_zeros_dirichletXi`,
  `IsRayCompletion.unbounded_zeros`, and `IsCuspCompletion.unbounded_zeros`.
- **L2 (Bombieri–Lagarias / Li `↔` for `ζ`) — DONE:** Generic weighted engine (`liTerm`, `weightedLiCoeff`, `liCoeff`,
  `liCoeffDistinct`, `abs_liTerm_le`, `exists_ge_forall_cos_ge_half`, `forall_re_eq_half_of_weightedLiCoeff_nonneg`)
  yields `riemannHypothesis_iff_li_nonneg`, `riemannHypothesis_iff_li_pos`, and the distinct-zero Bombieri–Lagarias
  equivalence `riemannHypothesis_iff_li_distinct_pos` (matching `PALOMAR-2026-12-10-000037`).
- **L3 (Classical Xian-Jin Li 1997 derivative formula) — DONE (`TauTrack/S75/LiDerivative.lean`):** Term-by-term
  differentiation of `OrderLE.hasSumLocallyUniformlyOn_logDeriv_sub` at `s = 1` + `iteratedDeriv_mul` proves
  `liCoeff ξ n = Re ((1 / (n − 1)!) · (d^n/ds^n)|_{s=1} [s^{n−1} log (ξ(s) / ξ(1))])` for both self-dual and
  conjugate-dual completions, simplifying to `log (ξ s)` on `slitPlane` and to the pure real-variable 1997 Li formula
  `(1 / (n − 1)!) · (d^n/dx^n)|_{x=1} [x^{n−1} Real.log (Re (ξ x))]` for `ζ` (`riemannHypothesis_iff_li_derivative_real_pos`)
  and every Dedekind `ζ_K` (`dedekindERH_iff_li_derivative_real_pos`, via `tendsto_sub_one_mul_dedekindZeta_nhdsGT`).
- **L4 (GRH Li criterion across `S75` families) — DONE (`TauTrack/S75/LiEquivalence.lean`):** Multiplicity-weighted,
  distinct-zero, and 1997 derivative `↔` equivalences instantiated across Dedekind `ζ_K` (`dedekindERH_iff_li_*`),
  primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, real or complex) & global `TauCeti.GRH` (`dirichletGRH_iff_li_*`,
  `grh_iff_li_pos`, `grh_iff_li_derivative_pos`), ideal class & ramified primitive ray class `L(s, ψ)`
  (`IsRayCompletion.heckeGRH_iff_li_*`, `heckeClassGRH_iff_li_*`, `exists_rayCompletion_heckeGRH_iff_li`), and
  automorphic cusp completions (`IsCuspCompletion.grh_iff_li_*`).
- Verified: `lake build TauTrack.S75.LiCriterion TauTrack.S75.LiDerivative TauTrack.S75.LiEquivalence` (0 errors,
  0 warnings), all 87/87 public declarations audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]` only),
  0 forbidden tokens, 0 lines > 100 chars, pure Lean 4.37 `module` system.

### Stage W — Weil's Positivity Criterion (`↔` for `ζ` and across the `S75` tower) — **DONE (10 Dec 2026, STRUCTURES 1.234)**
*Directly builds on our own `S75` explicit-formula proofs.*

- **Pre-work audit (passed):** Verified all six `S75` explicit formulas (`zetaExplicitFormula`,
  `dedekindExplicitFormula`, `dirichletExplicitFormula`, `heckeClassExplicitFormula`,
  `IsRayCompletion.explicitFormula`, `IsCuspCompletion.explicitFormula`) depend only on
  `[propext, Classical.choice, Quot.sound]`, with RH/ERH/GRH never assumed anywhere in the chain.
- **W1 (Bridge `S75` to real-space Barner–Weil functional) — DONE (`TauTrack/S75/WeilEquivalence.lean`):**
  - `barnerArchimedean_eq_neg_zetaArchSide` matches `−zetaArchSide u` to
    `(log(4π) + γ) u(0) + ∫_0^∞ (e^{t/2}(u(t) + u(−t)) − 2 u(0)) / (e^t − e^{−t}) dt` for all
    `u ∈ C²_c(ℝ, ℂ)` via dominated convergence on `hasSum_zetaArchSide` and FTC on `2 / (e^t + 1)`.
  - `tsum_barnerNonArchimedean_eq_primeSide` regroups `primeSide Λ Λ u` into prime powers
    `Σ_p Σ_{k ≥ 1} (log p) p^{−k/2} (u(k log p) + u(−k log p))`.
  - `riemannHypothesis_iff_barnerWeilPositivity` and pure real `riemannHypothesis_iff_barnerWeilPositivity_real`.
- **W2 & W3 (Generic converse `Weil positivity → RH/GRH` and full S75 equivalence tower) — DONE (`TauTrack/S75/WeilConverse.lean`, `WeilEquivalence.lean`):**
  - Uniform 4-step Laplace-transform + polarization proof (`eq_zero_of_bounded_zeroExpSum`,
    `re_eq_half_of_explicitFormula_weil_positivity`, `forall_re_eq_half_iff_explicitFormula_weil_positivity`,
    `re_eq_half_of_orderLE_real_pole_zero_nonneg`), handling both complex `C²_c(ℝ, ℂ)` (no zero symmetry needed)
    and real pole-annihilated `C^∞_c(ℝ, ℝ)` (`ĝ(0) = ĝ(1) = 0`, via `weilLapReal`).
  - Instantiated unconditionally across **all** `S75` families:
    - Riemann `ζ`: `riemannHypothesis_iff_weilPositivity`, `riemannHypothesis_iff_weilPositivity_real_pole_zero`,
      `riemannHypothesis_iff_barnerWeilPositivity{_real}`;
    - Dedekind `ζ_K` (all number fields `K`): `dedekindERH_iff_weilPositivity`,
      `dedekindERH_iff_weilPositivity_real_pole_zero`;
    - Primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, real or complex) & global `TauCeti.GRH`:
      `dirichletGRH_iff_weilPositivity`, `grh_iff_weilPositivity`;
    - Ideal class & ramified primitive ray class `L(s, ψ)`: `heckeClassGRH_iff_weilPositivity`,
      `IsRayCompletion.heckeGRH_iff_weilPositivity`, `rayClassGRH_iff_weilPositivity`;
    - Automorphic cusp-form `L`-functions: `IsCuspCompletion.grh_iff_weilPositivity`,
      `IsCuspCompletion.grh_iff_weilPositivity_real`.
  - Verified: `lake build TauTrack.S75.WeilConverse TauTrack.S75.WeilEquivalence` (0 errors, 0 warnings),
    all 57 public declarations audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]` only),
    0 forbidden tokens, 0 lines > 100 chars, pure Lean 4.37 `module` system.

### Stage BN — Beurling–Nyman (Deferred / Optional)
- Low overlap with current `S75` / `TauCeti` infrastructure (`L²(0, 1)` Mellin / Hardy-space
  machinery would be built from scratch). Defer behind Stages L and W unless specifically desired.

---

## 4. Suggested Workflow & Milestones (PRs against `main`)

1. **PR 1 (S80-W) — DONE (10 Dec 2026, PR #3, merged to `main`):** `TauTrack/S75/WeilConverse.lean` +
   `WeilEquivalence.lean` — Stages W1–W3 (full `RH ↔ Weil positivity` for `ζ` including real-space Barner–Weil,
   and `ERH/GRH ↔ Weil positivity` for Dedekind, Dirichlet / global `GRH`, ray-class, and cusp-form `L`-functions).
2. **PR 2 (S80-L) — DONE (10 Dec 2026, `s80/li-criterion`):** `TauTrack/S75/LiCriterion.lean` +
   `LiDerivative.lean` + `LiEquivalence.lean` — Stages L1–L4 (zero unboundedness, multiplicity-weighted and
   distinct-zero Li's criterion, Xian-Jin Li's 1997 complex & pure real derivative formulas, and GRH Li equivalences
   across all five `S75` families).
