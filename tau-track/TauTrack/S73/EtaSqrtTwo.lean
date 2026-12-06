import TauTrack.S73.SingularK
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The value of eta at `√−2`, by theta and the complete elliptic integral

Write `ω = i√2` (`BolzaPeriod.ω`), the point of the upper half-plane attached to the lattice
`ℤ[√−2]`. This file computes `η(ω)` from the theta-null values of `ThetaAGM.lean` and the singular
value `K(√2 − 1)` of `SingularK.lean`, in three classical steps.

* `jacobiTheta_two_mul_add_one_mul_eta`: **Jacobi's eta quotient for `θ₄`**,
  `θ₄(2τ) η(2τ) = η(τ)²`. Here `θ₄(2τ) = θ₃(2τ + 1)`. The proof is the triple product
  `θ₃ = ∏(1 + q^{2n+1})² ∏(1 − q^{2n+2})` at `q ↦ −q`, and the split of Euler's product
  `∏(1 − qⁿ)` into its odd and even factors
  (`TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul`).
* `eta_neg_inv_sq`: the **inversion** `η(−1/z)² = −i z η(z)²`, the square of Mathlib's
  `ModularForm.eta_comp_eq_csqrt_I_inv` (squaring removes the choice of square roots).
* `Θ_zero_half_ω_eq_eta`: at `τ = ω/2` the point `−1/ω` is `ω/2` again, so the two steps give
  **`θ₄(ω) = √2 η(ω)`**.

With `θ₄(ω)⁴ = 2(√2 − 1) θ₃(ω)⁴` and `θ₃(ω)² = 2K(√2 − 1)/π` (`ThetaAGM.lean`) and
`K(√2 − 1) = Γ(1/8) Γ(3/8)/(16 sin(π/8) √π)` (`SingularK.lean`):

* `eta_ω_pow_four_legendreK`: `η(ω)⁴ = 2(√2 − 1) K(√2 − 1)² / π²`;
* `eta_ω_pow_four`: **`η(√−2)⁴ = (Γ(1/8) Γ(3/8))² / (32 √2 π³)`**;
* `eta_ω_eq`: **`η(√−2) = (Γ(1/8) Γ(3/8))^{1/2} / (2^{11/8} π^{3/4})`**, a positive real.
* `θv_zero_eq_eta_sq`: with `SingularK.lean`, Bolza's theta-null is
  `θ[00; 00](Ω) = 2^{5/4} e^{πi/8} ((√2 − i)/2)^{1/2} η(√−2)²`.

This is the Chowla–Selberg value of `η` at the CM point of discriminant `−8` (Chowla and Selberg,
1949 and 1967; the elliptic-integral form is classical, after Legendre, Jacobi and Ramanujan's
singular moduli). Here it is reached through the theta-AGM of the Bolza period and the beta
integrals of `SingularK.lean`; `EtaSqrtTwoClassMean.lean` compares it with Tau Ceti's class-mean
Chowla–Selberg formula.
-/

open Complex
open scoped Real ModularForm

namespace TauTrack.S73.EtaSqrtTwo

open BolzaTheta BolzaThetaNull ThetaAGM SingularK

/-- **Jacobi's eta quotient for `θ₄`**: `θ₄(2τ) η(2τ) = η(τ)²` on the upper half-plane, where
`θ₄(2τ) = θ₃(2τ + 1)`. Equivalently `θ₄(τ) = η(τ/2)²/η(τ)`. -/
theorem jacobiTheta_two_mul_add_one_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ + 1) * η (2 * τ) = η τ ^ 2 := by
  set s := cexp (2 * π * I * τ) with hs_def
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have h21 : 0 < (2 * τ + 1).im := by simpa using h2τ
  have hs : ‖s‖ < 1 := by
    simpa [s, mul_assoc, mul_left_comm] using TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one h2τ
  have hsq : cexp (2 * π * I * (2 * τ)) = s ^ 2 := by
    rw [show 2 * π * I * (2 * τ) = ((2 : ℕ) : ℂ) * (2 * π * I * τ) by push_cast; ring,
      Complex.exp_natCast_mul]
  have hq1 : cexp (π * I * (2 * τ + 1)) = -s := by
    rw [show π * I * (2 * τ + 1) = 2 * π * I * τ + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have hq2 : cexp (2 * π * I * (2 * τ + 1)) = s ^ 2 := by
    rw [show 2 * π * I * (2 * τ + 1) = 2 * π * I * (2 * τ) + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one, hsq]
  have hθ : jacobiTheta (2 * τ + 1) =
      (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    rw [TauCeti.jacobiTheta_eq_tprod h21, hq1, hq2]
    congr 2
    exact tprod_congr fun n => by rw [Odd.neg_pow ⟨n, rfl⟩]; ring
  have hη2 : η (2 * τ) = cexp (π * I * τ / 6) * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, hsq,
      show 2 * π * I * (2 * τ) / 24 = π * I * τ / 6 by ring]
  have hη1 : η τ = cexp (2 * π * I * τ / 24) *
      ((∏' n : ℕ, (1 - s ^ (2 * n + 1))) * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1))) := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, ← hs_def,
      TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hs]
  have hexp : cexp (2 * π * I * τ / 24) ^ 2 = cexp (π * I * τ / 6) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hθ, hη2, hη1, mul_pow, hexp]
  ring

/-- `θ₄(2τ) η(2τ) = η(τ)²` with `θ₄ = Θ 0 (1/2)`. -/
theorem Θ_zero_half_two_mul_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 (1 / 2) (2 * τ) * η (2 * τ) = η τ ^ 2 := by
  have h21 : 0 < (2 * τ + 1).im := by simpa using mul_pos two_pos hτ
  rw [Θ_zero_half_eq, Θ_zero_zero_eq_jacobiTheta h21]
  exact jacobiTheta_two_mul_add_one_mul_eta hτ

/-- **The inversion of eta, squared**: `η(−1/z)² = −i z η(z)²` on the upper half-plane. -/
theorem eta_neg_inv_sq {z : ℂ} (hz : 0 < z.im) : η (-1 / z) ^ 2 = -I * z * η z ^ 2 := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have hsq : ∀ a : ℂ, Complex.sqrt a ^ 2 = a := fun a => by
    simp [Complex.sqrt]
  rw [h, mul_pow, mul_pow, inv_pow, hsq, hsq, Complex.inv_I]
  ring

theorem eta_ω_ne_zero : η BolzaPeriod.ω ≠ 0 := ModularForm.eta_ne_zero ω_im_pos

/-- **`θ₄(√−2) = √2 η(√−2)`.** At `τ = ω/2` the point `−1/ω` is `ω/2` again. -/
theorem Θ_zero_half_ω_eq_eta :
    Θ 0 (1 / 2) BolzaPeriod.ω = (Real.sqrt 2 : ℂ) * η BolzaPeriod.ω := by
  have hω0 : BolzaPeriod.ω ≠ 0 := fun h => by simpa [h] using ω_im_pos
  have hS : -1 / BolzaPeriod.ω = BolzaPeriod.ω / 2 := by
    rw [BolzaPeriod.ω] at hω0 ⊢
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    field_simp
    linear_combination (-I ^ 2) * h2 - 2 * I_sq
  have hhalf : 0 < (BolzaPeriod.ω / 2).im := by simpa using ω_im_pos
  have h1 := Θ_zero_half_two_mul_mul_eta hhalf
  rw [show 2 * (BolzaPeriod.ω / 2) = BolzaPeriod.ω by ring, ← hS, eta_neg_inv_sq ω_im_pos] at h1
  have hIω : -I * BolzaPeriod.ω = (Real.sqrt 2 : ℂ) := by
    rw [BolzaPeriod.ω]; linear_combination (-(Real.sqrt 2 : ℂ)) * I_sq
  rw [hIω] at h1
  have h3 := eta_ω_ne_zero
  apply mul_right_cancel₀ h3
  linear_combination h1

/-- `η(√−2) = θ₄(√−2)/√2` is a positive real: `t4 √2 / √2`. -/
theorem eta_ω_eq_t4 : η BolzaPeriod.ω = ((t4 (Real.sqrt 2) / Real.sqrt 2 : ℝ) : ℂ) := by
  have hy : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h := Θ_zero_half_ω_eq_eta
  rw [← I_mul_sqrt_two, Θ_zero_half_eq_t4 hy] at h
  rw [← I_mul_sqrt_two]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  linear_combination -h

theorem eta_ω_re_pos : 0 < t4 (Real.sqrt 2) / Real.sqrt 2 :=
  div_pos (t4_pos (by positivity)) (by positivity)

/-- `η(√−2)⁴ = 2(√2 − 1) K(√2 − 1)²/π²`. -/
theorem eta_ω_pow_four_legendreK :
    η BolzaPeriod.ω ^ 4 =
      2 * (Real.sqrt 2 - 1) * (TauCeti.Real.legendreK (Real.sqrt 2 - 1) : ℂ) ^ 2 / (π : ℂ) ^ 2 := by
  have h4 := Θ_zero_half_ω_pow_four
  have hK := Θ_ω_sq_eq_legendreK
  rw [Θ_zero_half_ω_eq_eta] at h4
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4' : (4 : ℂ) * η BolzaPeriod.ω ^ 4 =
      2 * (Real.sqrt 2 - 1) * (Θ 0 0 BolzaPeriod.ω ^ 2) ^ 2 := by
    linear_combination h4 - ((Real.sqrt 2 : ℂ) ^ 2 + 2) * η BolzaPeriod.ω ^ 4 * h2
  rw [hK] at h4'
  linear_combination h4' / 4

/-- The real identity behind the Gamma value:
`2(√2 − 1) K(√2 − 1)²/π² = (Γ(1/8) Γ(3/8))²/(32 √2 π³)`, by
`K(√2 − 1) = Γ(1/8) Γ(3/8)/(16 sin(π/8) √π)` and `sin²(π/8) = (2 − √2)/4`. -/
theorem legendreK_sq_gamma :
    2 * (Real.sqrt 2 - 1) * TauCeti.Real.legendreK (Real.sqrt 2 - 1) ^ 2 / π ^ 2 =
      (Real.Gamma (1 / 8) * Real.Gamma (3 / 8)) ^ 2 / (32 * Real.sqrt 2 * π ^ 3) := by
  have hk : Real.sqrt 2 - 1 = k₂ := rfl
  rw [hk, legendreK_k₂, Real.sin_pi_div_eight]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h22 : (0 : ℝ) ≤ 2 - Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 := Real.sq_sqrt h22
  have hp : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hs0 : 0 < 2 - Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr0 : 0 < Real.sqrt 2 := by positivity
  rw [k₂]
  field_simp
  rw [hs, hp]
  linear_combination 256 * π * h2

/-- **`η(√−2)⁴ = (Γ(1/8) Γ(3/8))²/(32 √2 π³)`** (Chowla–Selberg at discriminant `−8`). -/
theorem eta_ω_pow_four :
    η BolzaPeriod.ω ^ 4 =
      (((Real.Gamma (1 / 8) * Real.Gamma (3 / 8)) ^ 2 / (32 * Real.sqrt 2 * π ^ 3) : ℝ) : ℂ) := by
  rw [eta_ω_pow_four_legendreK, ← legendreK_sq_gamma]
  push_cast
  ring

/-- **The value of eta at `√−2`**: `η(√−2) = (Γ(1/8) Γ(3/8))^{1/2}/(2^{11/8} π^{3/4})`, a positive
real number. -/
theorem eta_ω_eq :
    η BolzaPeriod.ω = ((Real.sqrt (Real.Gamma (1 / 8) * Real.Gamma (3 / 8)) /
      ((2 : ℝ) ^ (11 / 8 : ℝ) * π ^ (3 / 4 : ℝ)) : ℝ) : ℂ) := by
  rw [eta_ω_eq_t4]
  congr 1
  set G := Real.Gamma (1 / 8) * Real.Gamma (3 / 8) with hG
  have hG0 : 0 < G := mul_pos (Real.Gamma_pos_of_pos (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num))
  have hx4 : (t4 (Real.sqrt 2) / Real.sqrt 2) ^ 4 = G ^ 2 / (32 * Real.sqrt 2 * π ^ 3) := by
    have h := eta_ω_pow_four
    rw [eta_ω_eq_t4, ← ofReal_pow] at h
    exact_mod_cast h
  have hy0 : 0 ≤ Real.sqrt G / ((2 : ℝ) ^ (11 / 8 : ℝ) * π ^ (3 / 4 : ℝ)) := by positivity
  rw [← pow_left_inj₀ eta_ω_re_pos.le hy0 (n := 4) (by norm_num), hx4]
  have hsq : Real.sqrt G ^ 4 = G ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hG0.le]
  have h2 : ((2 : ℝ) ^ (11 / 8 : ℝ)) ^ 4 = 32 * Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (11 / 8 : ℝ) * ((4 : ℕ) : ℝ) = 5 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      ← Real.sqrt_eq_rpow]
    norm_num
  have hπ : (π ^ (3 / 4 : ℝ)) ^ 4 = π ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [div_pow, hsq, mul_pow ((2 : ℝ) ^ (11 / 8 : ℝ)), h2, hπ]

/-- **Bolza's theta-null is eta squared**:
`θ[00; 00](Ω) = 2^{5/4} e^{πi/8} ((√2 − i)/2)^{1/2} η(√−2)²`. The genus-two theta constant at
Bolza's point and `η²` at the CM point `√−2` of its elliptic factor carry the same period
`Γ(1/8)Γ(3/8)/(2π)^{3/2}`. -/
theorem θv_zero_eq_eta_sq :
    BolzaThetaRatio.θv 0 = Complex.exp (((π / 8 : ℝ) : ℂ) * I) *
      ((Real.sqrt 2 - I) / 2) ^ (1 / 2 : ℂ) * (((2 : ℝ) ^ (5 / 4 : ℝ) : ℝ) : ℂ) *
      η BolzaPeriod.ω ^ 2 := by
  rw [θv_zero_chowla_selberg, eta_ω_eq]
  set G := Real.Gamma (1 / 8) * Real.Gamma (3 / 8)
  have hG : 0 < G := mul_pos (Real.Gamma_pos_of_pos (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num))
  have h1 : ((2 : ℝ) ^ (11 / 8 : ℝ)) ^ 2 = (2 : ℝ) ^ (5 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have h2 : (π ^ (3 / 4 : ℝ)) ^ 2 = π ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have h3 : (2 * π) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * π ^ (3 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) Real.pi_pos.le
  have hr : G / (2 * π) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (5 / 4 : ℝ) *
      (Real.sqrt G / ((2 : ℝ) ^ (11 / 8 : ℝ) * π ^ (3 / 4 : ℝ))) ^ 2 := by
    have ha : (0 : ℝ) < (2 : ℝ) ^ (5 / 4 : ℝ) := by positivity
    have hb : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hc : (0 : ℝ) < π ^ (3 / 2 : ℝ) := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt hG.le, h1, h2, h3]
    field_simp
  rw [hr]
  push_cast
  ring

end TauTrack.S73.EtaSqrtTwo
