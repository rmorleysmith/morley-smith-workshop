# T002: The derivative of the Rankin–Selberg function at s = 1

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`.
Folder for new files: `tau-track/TauTrack/GrossZagier/Derivative/`. Existing files that may change: none.
Size estimate: 800–2 500 lines. Written: 14 Dec 2026.

## Goal

The analytic half of the Gross–Zagier formula, for every level `N`, every fundamental `D < 0` and every cusp
form `f` of weight 2 on `Γ₀(N)`: the derivative at `s = 1` of the Rankin–Selberg function as an integral, and as
the derivative of the product `L(f, s)·L(f ⊗ χ_D, s)`. Together with holomorphic projection (T001) and heights,
this gives the Gross–Zagier derivative formula; see `docs/DEEP-RUN-PLAN-PART-2.md` §9.4–§9.5, item 3.

## Target statements

**Start here (V9, 16 Dec 2026, `docs/V9-REPORT.md` §7).** The Rankin–Selberg identity on `Re s > 0` is already proved,
as the local step `heq_U` inside `petersson_trace_eq_central_L_product` (`GrossZagier/RankinSelbergOne.lean`). Export
it as a theorem, for example `rsLambda_eq_gammaL`: for `0 < re s`, `rsLambda hD_fund f (etaWeightND N hD_fund) s`
equals `2·M^{2s}·(4π²)^{−s}·Γ(s)²·L(f, s)·L(f ⊗ χ_D, s)`, with the constants as in that proof. Then rewrite the old
theorem to use it. Target 2 below then follows for `Re s > 0`, and target 3 follows by differentiating at `s = 1`
(`hasDerivAt_rsLambda_one_of_L_eq_zero`).

1. **Derivative as an integral.** `deriv (rsLambda hD_fund f φ) s = ∫ z in domainN (N·|D|), pairing 1 (thetaK
   hD_fund) f z · y⁻¹ · ∂_s completedTwist (scalePt (N·|D|) z) φ s` for all `s`, in particular `s = 1`: the
   derivative under the integral in `rsLambda_eq_integral`, with the needed bounds.
2. **The factorisation for all `s`.** `rsLambda hD_fund f (etaWeightND N hD_fund) s` equals the explicit
   Γ-factors times `L(f, s)·L(f ⊗ χ_D, s)` (Tau Ceti's entire `ModularForm.L`) for all `s`, when `f` is a Hecke
   eigenform with real coefficients: extend `rsLambda_eq_dirichlet` (valid for `Re s > 7/2`) by the identity
   theorem, after identifying the Dirichlet series `Σ r_K(n) a_n n^{−s}` times `L(2s − 1, χ_D)` with the product
   of the two `L`-series (Euler factors; the corpus proves the matching at `s = 1` in
   `petersson_trace_eq_central_L_product` — read how).
3. **The derivative at 1 in rank one.** If `L(f ⊗ χ_D, 1) ≠ 0` and the sign of `f` is `−1` (so `L(f, 1) = 0`),
   then `deriv (rsLambda …) 1 = c·L′(f, 1)·L(f ⊗ χ_D, 1)` with the explicit constant `c`.
4. Stretch: the Fourier expansion in `x` of `∂_s completedTwist (·) φ s` at `s = 1` (or of its product with
   `Θ_K`), the input holomorphic projection will act on; the coefficients involve the Legendre function of the
   second kind (Tau Ceti: `legendreQ`) and divisor sums.

## What exists

- `GrossZagier/RankinSelbergOne.lean`: `rsLambda` (line ~2843), `differentiable_rsLambda` (entire),
  `rsLambda_eq_integral` (all `s`), `rsLambda_eq_dirichlet` (`Re s > 7/2`),
  `petersson_trace_eq_central_L_product` (at `s = 1`; hypotheses `IsWeightTwoHeckeSeq`, real coefficients).
- `S69/TwistFE.lean`: `completedTwist z φ s` (the non-holomorphic Eisenstein series of weight one with periodic
  weight `φ`), `differentiable_completedTwist`, its functional equation `completedTwist_two_sub`, the Mellin form
  `completedTwist_eq_mellin`.
- Tau Ceti: `ModularForm.L` (entire `L`-function of a cusp form), `legendreQ`
  (`Analysis/SpecialFunctions/Legendre/SecondKind.lean`).
- `docs/CS-GROSS-ZAGIER-G1.md`: the construction sheet for the Gross–Zagier formula (its claim that the weight-one
  Eisenstein series is missing is corrected at its §4).

## Route

Suggested: for (1), the Mellin representation gives `completedTwist` as `∫ t^{s−1} Θ(t) dt` with bounds uniform
on compact sets in `s` (`isBigO_thetaFE`), so `hasDerivAt_integral_of_dominated_loc_of_deriv_le` applies on each
piece of the Mellin split already used in `rsLambda_eq_integral`. For (2), both sides are entire; agreement on
`Re s > 7/2` suffices (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`).

## Acceptance

- `lake build TauTrack.GrossZagier.Derivative.<Top>` under the cap, exit 0.
- `#print axioms` standard for the theorems of targets 1–3.
- `scripts/numerics/rs_derivative_check.py`: for `N = 37`, `D = −7` (`f` = the newform of 37a1, sign `−1`),
  compare the constant of target 3 with numerical values of `L′(f, 1)` and `L(f ⊗ χ_{−7}, 1)`.
