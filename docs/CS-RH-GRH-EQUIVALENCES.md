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

### Stage L — Li's Criterion (Multiplicity-Weighted, Distinct-Zero, and GRH)
*Shortest path to a complete, high-impact `↔` equivalence.*

- **L1 (Zero infinitude / unboundedness):** Prove `ζ` has infinitely many nontrivial zeros (with
  unbounded `|Im ρ|`), e.g. from `zetaEntireCompletion_hadamard` + Stirling growth of `Γ(s/2)` or
  from `zetaExplicitFormula`.
- **L2 (Bombieri–Lagarias / Li `↔` for `ζ`):**
  - Prove summability of `2 Re(1 - (1 - 1/ρ)^n)` (both distinct-zero and `zetaZeroMult`-weighted)
    from `summable_zetaZeroMult_div_one_add_norm_sq`.
  - Forward (`RH → ∀ n > 0, 0 < λ_n`): `|1 - 1/ρ| = 1` on `Re ρ = 1/2`, nonnegativity termwise,
    strict positivity from L1 (`0 < arg(1 - 1/ρ) < π/n` for large `|Im ρ|`).
  - Converse (`(∀ n > 0, 0 < λ_n) → RH`): take the finite nonempty set `S` maximizing
    `R = |1 - 1/ρ| > 1`, apply Mathlib's Dirichlet simultaneous approximation to align `arg(w_ρ^n)`
    for `ρ ∈ S`, dominate the remaining zeros by `O((R')^n) + O(n²)` to get `λ_n < 0`.
- **L3 (Classical Li derivative formula):** Connect the `zetaZeroMult`-weighted `λ_n` to
  `(1 / (n - 1)!) (d/ds)^n [s^{n-1} log ξ(s)]|_{s=1}` via `zetaEntireCompletion_hadamard` (giving
  Li's true 1997 theorem, going beyond the distinct-zero adaptation in `000037`).
- **L4 (GRH Li criterion for `S75` families):** Abstract L2 to any entire completion `F` of order
  `≤ 1` with `F(1 - s) = W conj F(s̄)`, `F(0) ≠ 0`, zeros in `0 < Re s < 1`, and unbounded zeros;
  instantiate for Dedekind `ζ_K`, primitive Dirichlet `L(s, χ)`, ray class `L(s, ψ)`, and
  `L(f₁₆ ⊗ f₂₇, s)` / cusp forms.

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

1. **PR 1 (S80-W) — DONE (10 Dec 2026, `s80/weil-equivalence`):** `TauTrack/S75/WeilConverse.lean` +
   `WeilEquivalence.lean` — Stages W1–W3 (full `RH ↔ Weil positivity` for `ζ` including real-space Barner–Weil,
   and `ERH/GRH ↔ Weil positivity` for Dedekind, Dirichlet / global `GRH`, ray-class, and cusp-form `L`-functions).
2. **PR 2 (S80-L) — NEXT:** `TauTrack/S75/LiCriterion.lean` (and `LiCriterionGRH.lean`) — Stages L1–L2
   (+ L4 abstract GRH form).
3. **PR 3 (S80-L3):** `TauTrack/S75/LiDerivative.lean` — Stage L3 (`ξ'/ξ` Taylor formula via
   `zetaEntireCompletion_hadamard`).
