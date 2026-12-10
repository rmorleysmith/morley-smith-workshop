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

### Stage W — Weil's Positivity Criterion (`↔` for `ζ` and across the `S75` tower)
*Directly builds on our own `S75` explicit-formula proofs.*

- **W1 (Bridge `S75` to real-space Barner–Weil functional):**
  - Match `-(zetaArchSide f)` (from `ArchFourier.lean`) to `weilArchimedean f` and `primeSide` to
    `∑' p, weilNonArchimedean p f` for real `f = g ⋆ g*` with `IsTestFunction g` (killing
    `zetaPoleSide`).
- **W2 (Converse `Weil positivity → RH` for `ζ`):**
  - Using `zetaExplicitFormula`, suppose `ξ` has an off-line zero `ρ₀` (`Re ρ₀ > 1/2`). Construct a
    real smooth compactly supported test function `g` with `ĝ(0) = ĝ(1) = 0` such that
    `zeroSide ξ (g ⋆ g*) < 0` (Weil 1952 / Bombieri 2000; note `g` is real, so `(g ⋆ g*)^(ρ) = ĝ(ρ) ĝ(1 - ρ)`).
  - Combine with `weil_positivity_of_riemannHypothesis` for the unconditional `↔`.
- **W3 (Generic converse `Weil positivity → GRH` for `ExplicitFormulaFor`):**
  - Factor the converse argument W2 cleanly over `ExplicitFormulaFor ξ pole arch a b` (taking care
    of the non-self-dual case where `u` is complex-valued, `ũ(x) = conj u(-x)`, and
    `(u ⋆ ũ)^(ρ) = û(ρ) conj û(1 - conj ρ)`).
  - Instantiate across **all** `S75` families: Dedekind `ζ_K`, primitive Dirichlet `L(s, χ)`,
    ideal & ramified ray class `L(s, ψ)`, and cusp-form `L`-functions (`IsCuspCompletion`).

### Stage BN — Beurling–Nyman (Deferred / Optional)
- Low overlap with current `S75` / `TauCeti` infrastructure (`L²(0, 1)` Mellin / Hardy-space
  machinery would be built from scratch). Defer behind Stages L and W unless specifically desired.

---

## 4. Suggested Workflow & Milestones (PRs against `main`)

1. **PR 1 (S80-L):** `TauTrack/S75/LiCriterion.lean` (and `LiCriterionGRH.lean`) — Stages L1–L2
   (+ L4 abstract GRH form). High payoff, self-contained, immediately Palomar-ready (especially the
   multiplicity-weighted + GRH forms).
2. **PR 2 (S80-L3):** `TauTrack/S75/LiDerivative.lean` — Stage L3 (`ξ'/ξ` Taylor formula via
   `zetaEntireCompletion_hadamard`).
3. **PR 3 (S80-W):** `TauTrack/S75/WeilConverse.lean` + `WeilEquivalence.lean` — Stages W1–W3
   (full `RH ↔ Weil positivity` for `ζ` and `GRH ↔ Weil positivity` for Dedekind, Dirichlet,
   ray-class, and cusp-form `L`-functions).
