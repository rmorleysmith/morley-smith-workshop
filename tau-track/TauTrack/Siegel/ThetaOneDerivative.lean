import TauTrack.S73.DiagonalOrderTwo

/-!
# Jacobi's derivative formula from a dimension count

S73 (`S73/DiagonalOrderTwo.lean`, `psi_chiTen_two`) proved `∂_z²φ_c(τ, 0) = −8π²Δ(τ)` for the
index-one Fourier–Jacobi coefficient of `χ₁₀`, from `S₁₂ = ℂΔ` and `A(1, ±1, 1) = 1` only. Here that
coefficient is identified with `φ_{10,1} = −η¹⁸ϑ²` (`fjCoeff_chiTen_two_eq_phiTen`), and since
`ϑ(τ, 0) = 0`,

`∂_z²(−η¹⁸ϑ²)(τ, 0) = −2η¹⁸ϑ′(τ, 0)²`,

so **`ϑ′(τ, 0)² = 4π²η(τ)⁶`** (`deriv_thetaOne_zero_sq`) and `ϑ′(τ, 0) = ±2πη(τ)³`
(`deriv_thetaOne_zero_eq_or`). With the corpus's `ϑ = i ϑ₁` (Eichler–Zagier's `ϑ₁`) this is Jacobi's
derivative formula `ϑ₁′(0) = 2πi η³` up to sign.

Classical: Jacobi, *Fundamenta Nova* (1829). Our link to it: the dimension of `S₁₂` and the two
coefficients `A(1, ±1, 1)` of the Maass lift of `φ_{10,1}`; no product formula is used.
-/

open Complex ModularForm
open scoped Real

namespace TauTrack.Siegel

open TauTrack.S73.DiagonalOrderTwo

/-- The index-one Fourier–Jacobi coefficients of `χ₁₀` are those of `φ_{10,1}`. -/
theorem coeff_chiTen_fjMatrix_one (n r : ℤ) : chiTen.coeff (fjMatrix 1 n r) = jc phiC0 n r := by
  have e : chiTen.coeff (fjMatrix 1 n r) = chiTen.coeff₂ (n, r, 1) := rfl
  rw [e, coeff₂_chiTen, maassG, ← jc_discPart]
  split_ifs with hn
  · have h1 : cont3 (n, r, 1) = 1 := by
      unfold cont3; simp
    rw [maassA, h1, Nat.divisors_one, Finset.sum_singleton]
    simp [jc, disc3]
  · rw [jc, discPart_neg phiC0_nonpos]
    push Not at hn
    nlinarith [sq_nonneg r]

/-- **The index-one Fourier–Jacobi coefficient of `χ₁₀` is `φ_{10,1}`.** -/
theorem fjCoeff_chiTen_two_eq_phiTen {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    fjCoeff chiTen 2 τ z = phiTen τ z := by
  have h := hasSum_fjCoeff chiTen 1 hτ z
  simp only [coeff_chiTen_fjMatrix_one, mul_one] at h
  exact h.unique (hasSum_jc_phiC0 τ hτ z)

theorem differentiable_thetaOne {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (thetaOne τ) := by
  intro w
  exact (differentiableAt_thetaOne (τ, w) hτ).comp w (differentiableAt_const _ |>.prodMk
    differentiableAt_id)

/-- `ϑ(τ, 0) = 0`, from `φ_{10,1}(τ, 0) = 0` (S73) and `η ≠ 0`. -/
theorem thetaOne_zero_right {τ : ℂ} (hτ : 0 < τ.im) : thetaOne τ 0 = 0 := by
  have h := chiTen_fj_zero 2 hτ
  rw [fjCoeff_chiTen_two_eq_phiTen hτ, phiTen, neg_eq_zero] at h
  have hη : η τ ^ 18 ≠ 0 := pow_ne_zero _ (eta_ne_zero hτ)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_left hη)

/-- `∂_z²φ_{10,1}(τ, 0) = −2η¹⁸ϑ′(τ, 0)²`. -/
theorem deriv2_phiTen_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (deriv fun w => phiTen τ w) 0 = -(2 * η τ ^ 18 * deriv (thetaOne τ) 0 ^ 2) := by
  have hg := differentiable_thetaOne hτ
  have hφ : (fun w => phiTen τ w) = fun x => -(η τ ^ 18 * thetaOne τ x ^ 2) := rfl
  have h1 : (deriv fun w => phiTen τ w) =
      fun w => -(η τ ^ 18 * (2 * thetaOne τ w * deriv (thetaOne τ) w)) := by
    funext w
    rw [hφ]
    refine ((((hg w).hasDerivAt.pow 2).const_mul (η τ ^ 18)).neg).deriv.trans ?_
    norm_num
  rw [h1]
  have hd : DifferentiableAt ℂ (deriv (thetaOne τ)) 0 :=
    ((hg.analyticAt 0).deriv).differentiableAt
  have h2 := (((((hg 0).hasDerivAt.const_mul 2).mul hd.hasDerivAt).const_mul (η τ ^ 18)).neg)
  refine h2.deriv.trans ?_
  rw [thetaOne_zero_right hτ]
  ring

/-- **`ϑ′(τ, 0)² = 4π²η(τ)⁶`**: Jacobi's derivative formula, squared, from `S₁₂ = ℂΔ`. -/
theorem deriv_thetaOne_zero_sq {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (thetaOne τ) 0 ^ 2 = 4 * π ^ 2 * η τ ^ 6 := by
  have h := psi_chiTen_two ⟨τ, hτ⟩
  have e : (fun w => fjCoeff chiTen 2 τ w) = fun w => phiTen τ w :=
    funext (fjCoeff_chiTen_two_eq_phiTen hτ)
  unfold psi at h
  rw [e, deriv2_phiTen_zero hτ, CuspForm.coe_discriminant] at h
  have hΔ : ModularForm.discriminant ⟨τ, hτ⟩ = η τ ^ 24 := rfl
  rw [hΔ] at h
  have hη : η τ ^ 18 ≠ 0 := pow_ne_zero _ (eta_ne_zero hτ)
  apply mul_left_cancel₀ hη
  linear_combination (-1 / 2 : ℂ) * h

/-- **Jacobi's derivative formula up to sign**: `ϑ′(τ, 0) = ±2πη(τ)³`. -/
theorem deriv_thetaOne_zero_eq_or {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (thetaOne τ) 0 = 2 * π * η τ ^ 3 ∨ deriv (thetaOne τ) 0 = -(2 * π * η τ ^ 3) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [deriv_thetaOne_zero_sq hτ]
  ring

end TauTrack.Siegel
