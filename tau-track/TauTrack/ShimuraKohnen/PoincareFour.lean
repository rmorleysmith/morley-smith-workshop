import Mathlib

/-!
# Item 2 of round 12: a Poincaré series `P₄ ∈ S⁺_{19/2}` (construction sheet, first brick)

**Proved here.** **`jacobi_unfold_constant`**:
`∫₀^∞ ∫_ℝ v⁷ e^{−4πv} e^{−4πy²/v} dy dv = Γ(17/2) / (2 (4π)^{17/2})`, the constant `κ_J` in the
unfolding `⟨φ, P^J⟩ = κ_J c_φ(1, 0)` of step (p4) below (`x`, `u` integrate out to `c_φ(1, 0)`;
the `y`-integral is Gaussian, `√v/2`; the `v`-integral is `Γ(17/2)(4π)^{−17/2}`). Mathlib's
`integral_gaussian` and `Real.integral_rpow_mul_exp_neg_mul_Ioi`. No named inputs. No novelty is
claimed.

## Construction sheet

**Route.** The Jacobi side, weight `10`, index `1`, `(n, r) = (1, 0)`, `D = 4n − r² = 4`:
`e^{1,0}(τ, z) = e(τ)`, its Heisenberg translates `e^{1,0}|[λ, 0] = e((1 + λ²)τ + 2λz)`, and
`P^J = Σ_{γ ∈ Γ_∞\SL₂(ℤ)} Σ_{λ ∈ ℤ} (e^{1,0}|[λ, 0])|_{10,1} γ`; then `P₄` is the plus form of
`P^J` (theta decomposition, `Siegel.toPlusCuspForm` and `jacobiCuspCoeffs`, where
`finrank_jacobiCuspCoeffs_ten` already gives `S⁺_{19/2} = ℂh`). Why this and not Kohnen's
projection of the `Γ₀(4)` series: the slash `|_{10,1}` has integer weight and no multiplier, and
plus-ness comes free from the theta decomposition; on `Γ₀(4)` one needs the `θ`-multiplier (the
cocycle is a coboundary, `θ(γτ)/θ(τ)`, so modularity is cheap) but also `W₄`, `U₄` and the
projection `pr` to reach the plus space, none of which is in the corpus.

**Interactions, in order.**
* (p1) Absolute, locally uniform convergence for `k = 10`: majorant
  `Σ_{(c,d)} |cτ + d|^{−10} Σ_λ e^{−2π(1 + λ²) Im γτ + …}`; the `λ`-sum is a theta sum bounded by
  `1 + C/√(Im γτ)` after completing the square with `e^{−2π m y²/v}`, leaving
  `Σ |cτ + d|^{−19/2}`, which converges (`19/2 > 2`; Mathlib's Eisenstein majorants).
* (p2) Holomorphy (Weierstrass), and the `JacobiForm` fields `modular`, `elliptic` by re-indexing
  `Γ_∞\Γ^J` under right multiplication.
* (p3) The field `expansion` with the cusp condition `coef n r ≠ 0 → r² < 4n`: from the bound
  `v⁵ e^{−2πy²/v} |P^J| ≤ C` on `ℍ × ℂ` (term by term, then (p1)), which kills `4n − r² ≤ 0`.
* (p4) Unfolding: `⟨φ, P^J⟩_J = κ_J c_φ(1, 0)` for `φ ∈ J^cusp_{10,1}`, `κ_J` as above (up to the
  factor from `±1 ∈ Γ_∞`).
* (p5) The Jacobi product against the plus product: `⟨φ, ψ⟩_J = c ⟨h_φ, h_ψ⟩` in the
  normalisation of `plusPet` (Eichler–Zagier, Thm. 5.3 `[memory]`).
* (p6) `⟨P₄, Φ*f⟩ = ⟨ΦP₄, f⟩`: `lift_adjoint` with `H := P₄`.
* (p7) Unfolding `P₄` against `Φ*f`: `Ψ = Σ_μ (Φ*f)_μ θ_{1,μ}` is Jacobi-invariant once the
  components `(Φ*f)_μ` transform like `(h_μ)` (the invariance of the kernel, `TwistPoisson`,
  `LiftIntegral`); its `(1, 0)` coefficient at height `v` is `b e^{−2πv}`
  (`AdjointValue.adjFourier_deltaE6`), so `⟨P₄, Φ*f⟩ = κ' b̄`.
* Then `S⁺ = ℂh` gives `P₄ = βh`, `β = κ_J c_h(4)/⟨h, h⟩` (p4, p5), `ΦP₄ = −4096βΔE₆`, and (p6),
  (p7) give `KohnenZagierMinusFour` with no hypothesis.

**What is missing.** All of (p1)–(p7) except the constant above; (p1)–(p3) are the bulk.
Absence check (8 Dec 2026): `octo` "Poincare series of a modular form, sum over Gamma infinity
cosets" (scope everything) returns L-series and `q`-expansion lemmas only; `grep -rli poincare`
over Mathlib `NumberTheory` and TauCeti `NumberTheory` finds only TauCeti's
`normalizedPoincare` (a vector in the GRH reduction, `LFunctions/Zeros/OneSidedBound`); over
`TauTrack/Siegel` and `TauTrack/ShimuraKohnen`, only `LiftAdjoint`'s sheet; morley-smith-formal
`origin/main`: no match.

**The other routes.** Not cheaper. The full Fourier expansion of `Φ*f` needs every coefficient:
for non-square `Δ > 0` these are cycle integrals over closed geodesics (Shintani), with the
classes of each discriminant. The Shintani–Niwa route needs the identity "the `τ`-lowering of the
kernel is a `z`-derivative" for this Gaussian kernel and Stokes on `𝒟` with the boundary terms at
the cusp. The Poincaré series reuses the unfolding of round 12 and the corpus's Jacobi forms.

**Links reached.** None yet beyond the constant.

Sources: Eichler–Zagier, *The theory of Jacobi forms* (1985), §§1–2, 5; Gross–Kohnen–Zagier,
*Math. Ann.* 278 (1987), §II.2; Kohnen, *Math. Ann.* 271 (1985), §§2–4 `[memory]`.
-/

open MeasureTheory Set
open scoped Real

namespace TauTrack.ShimuraKohnen

/-- The Gaussian in `y`: `∫_ℝ e^{−4πy²/v} dy = √v / 2` for `v > 0`. -/
theorem integral_gauss_jacobi {v : ℝ} (hv : 0 < v) :
    ∫ y : ℝ, Real.exp (-(4 * π / v) * y ^ 2) = Real.sqrt v / 2 := by
  rw [integral_gaussian, show π / (4 * π / v) = v / 2 ^ 2 by
    field_simp
    ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

/-- **The Jacobi unfolding constant** for weight `10`, index `1`, `(n, r) = (1, 0)`:
`∫₀^∞ v⁷ e^{−4πv} ∫_ℝ e^{−4πy²/v} dy dv = Γ(17/2) / (2 (4π)^{17/2})`. -/
theorem jacobi_unfold_constant :
    ∫ v in Ioi (0 : ℝ), v ^ ((10 : ℝ) - 3) * Real.exp (-(4 * π * v)) *
      ∫ y : ℝ, Real.exp (-(4 * π / v) * y ^ 2) =
      Real.Gamma (17 / 2) / (2 * (4 * π) ^ ((17 : ℝ) / 2)) := by
  have h : ∀ v ∈ Ioi (0 : ℝ), v ^ ((10 : ℝ) - 3) * Real.exp (-(4 * π * v)) *
      (∫ y : ℝ, Real.exp (-(4 * π / v) * y ^ 2)) =
      1 / 2 * (v ^ ((17 / 2 : ℝ) - 1) * Real.exp (-((4 * π) * v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    rw [integral_gauss_jacobi hv0, Real.sqrt_eq_rpow,
      show (17 / 2 : ℝ) - 1 = ((10 : ℝ) - 3) + 1 / 2 by norm_num,
      Real.rpow_add hv0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity),
    Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  ring

end TauTrack.ShimuraKohnen
