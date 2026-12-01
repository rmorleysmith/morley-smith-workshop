import TauTrack.Zeros.EisensteinFE
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The theta function of the weight-one Eisenstein series, and its inversion

S69 stage 2 (`docs/S69-RANKIN-SELBERG-P.md`, script `scripts/numerics/s69_stage2_theta.py`).

## One variable

For `b > 0` and real `α`, `β`, Poisson summation for a shifted Gaussian with a phase, with and
without a linear factor (`tsum_shift_phase`, `tsum_shift_phase_lin`):

  `Σ_c e(β(c + α)) e^{−πb(c+α)²} = b^{−1/2} Σ_m e(mα) e^{−π(m−β)²/b}`,
  `Σ_c (c + α) e(β(c + α)) e^{−πb(c+α)²} = b^{−1/2} Σ_m (−i(m − β)/b) e(mα) e^{−π(m−β)²/b}`.

Both come from Mathlib's functional equations of `jacobiTheta₂` and `jacobiTheta₂'` at
`z = β + ibα`, `τ = ib`.
-/

open Complex
open scoped Real

namespace TauTrack.S69.TwistTheta

/-! ### One variable -/

theorem neg_I_mul_I_mul (b : ℂ) : -I * (I * b) = b := by
  rw [← mul_assoc, neg_mul, I_mul_I]; ring

theorem cpow_half_ofReal {b : ℝ} (hb : 0 < b) :
    ((b : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt b : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hb.le]
  norm_num

/-- The term `e(β(c + α)) e^{−πb(c+α)²}` as a multiple of a term of `jacobiTheta₂`. -/
theorem shift_term_eq (b α β : ℝ) (c : ℤ) :
    cexp (2 * π * I * β * ((c : ℂ) + α) - π * b * ((c : ℂ) + α) ^ 2) =
      cexp (2 * π * I * β * α - π * b * α ^ 2) *
        jacobiTheta₂_term c (β + I * b * α) (I * b) := by
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  linear_combination (-(π * b * (c : ℂ) ^ 2 + 2 * π * b * α * c)) * I_sq

/-- The dual term. -/
theorem dual_term_eq {b : ℝ} (hb : 0 < b) (α β : ℝ) (m : ℤ) :
    cexp (2 * π * I * β * α - π * b * α ^ 2) *
        (cexp (-π * I * ((β : ℂ) + I * b * α) ^ 2 / (I * b)) *
          jacobiTheta₂_term m (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b))) =
      cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  linear_combination (-(α : ℂ) ^ 2 * (b : ℂ) ^ 2) * I_sq

theorem im_I_mul_pos {b : ℝ} (hb : 0 < b) : 0 < (I * (b : ℂ)).im := by simpa using hb

theorem im_neg_inv_I_mul_pos {b : ℝ} (hb : 0 < b) : 0 < (-1 / (I * (b : ℂ))).im := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have : -1 / (I * (b : ℂ)) = I * ((1 / b : ℝ) : ℂ) := by
    rw [div_eq_iff (mul_ne_zero I_ne_zero hb')]
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  rw [this]
  simpa using hb

/-- **Poisson summation, shifted and phased**:
`Σ_c e(β(c + α)) e^{−πb(c+α)²} = b^{−1/2} Σ_m e(mα) e^{−π(m−β)²/b}`. -/
theorem hasSum_shift_phase {b : ℝ} (hb : 0 < b) (α β : ℝ) :
    HasSum (fun c : ℤ ↦ cexp (2 * π * I * β * ((c : ℂ) + α) - π * b * ((c : ℂ) + α) ^ 2))
      (((Real.sqrt b)⁻¹ : ℝ) * ∑' m : ℤ, cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b)) := by
  have h1 := (hasSum_jacobiTheta₂_term ((β : ℂ) + I * b * α) (im_I_mul_pos hb)).mul_left
    (cexp (2 * π * I * β * α - π * b * α ^ 2))
  rw [jacobiTheta₂_functional_equation, neg_I_mul_I_mul, cpow_half_ofReal hb] at h1
  have h2 : HasSum (fun m : ℤ ↦ cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b))
      (cexp (2 * π * I * β * α - π * b * α ^ 2) *
        (cexp (-π * I * ((β : ℂ) + I * b * α) ^ 2 / (I * b)) *
          jacobiTheta₂ (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b)))) := by
    have h := (hasSum_jacobiTheta₂_term (((β : ℂ) + I * b * α) / (I * b))
      (im_neg_inv_I_mul_pos hb)).mul_left (cexp (2 * π * I * β * α - π * b * α ^ 2) *
        cexp (-π * I * ((β : ℂ) + I * b * α) ^ 2 / (I * b)))
    convert h using 1
    · funext m
      rw [← dual_term_eq hb α β m]
      ring
    · ring
  convert h1 using 1
  · funext c; exact shift_term_eq b α β c
  · rw [h2.tsum_eq]
    push_cast
    ring

/-- **Poisson summation, shifted and phased, with a linear factor**:
`Σ_c (c + α) e(β(c + α)) e^{−πb(c+α)²} = b^{−1/2} Σ_m (−i(m − β)/b) e(mα) e^{−π(m−β)²/b}`. -/
theorem hasSum_shift_phase_lin {b : ℝ} (hb : 0 < b) (α β : ℝ) :
    HasSum (fun c : ℤ ↦ ((c : ℂ) + α) *
        cexp (2 * π * I * β * ((c : ℂ) + α) - π * b * ((c : ℂ) + α) ^ 2))
      (((Real.sqrt b)⁻¹ : ℝ) * ∑' m : ℤ, (-I * ((m : ℂ) - β) / b) *
        cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b)) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2πI : 2 * (π : ℂ) * I ≠ 0 := by simp [hpi, I_ne_zero]
  have hτ := im_I_mul_pos hb
  have h1 := (((hasSum_jacobiTheta₂'_term ((β : ℂ) + I * b * α) hτ).div_const (2 * π * I)).add
    ((hasSum_jacobiTheta₂_term ((β : ℂ) + I * b * α) hτ).mul_left (α : ℂ))).mul_left
      (cexp (2 * π * I * β * α - π * b * α ^ 2))
  rw [jacobiTheta₂_functional_equation, jacobiTheta₂'_functional_equation, neg_I_mul_I_mul,
    cpow_half_ofReal hb] at h1
  have h2 : HasSum (fun m : ℤ ↦ (-I * ((m : ℂ) - β) / b) *
        cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b))
      (cexp (2 * π * I * β * α - π * b * α ^ 2) *
        cexp (-π * I * ((β : ℂ) + I * b * α) ^ 2 / (I * b)) *
          (-1 / (2 * π * b) * jacobiTheta₂' (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b)) +
            I * β / b * jacobiTheta₂ (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b)))) := by
    have h := (((hasSum_jacobiTheta₂'_term (((β : ℂ) + I * b * α) / (I * b))
      (im_neg_inv_I_mul_pos hb)).mul_left ((-1 / (2 * π * b) : ℂ))).add
      ((hasSum_jacobiTheta₂_term (((β : ℂ) + I * b * α) / (I * b))
        (im_neg_inv_I_mul_pos hb)).mul_left (I * β / b))).mul_left
      (cexp (2 * π * I * β * α - π * b * α ^ 2) *
        cexp (-π * I * ((β : ℂ) + I * b * α) ^ 2 / (I * b)))
    convert h using 1
    funext m
    rw [← dual_term_eq hb α β m, jacobiTheta₂'_term]
    field_simp
    ring
  convert h1 using 1
  · funext c
    rw [shift_term_eq b α β c, jacobiTheta₂'_term]
    field_simp
  · rw [h2.tsum_eq]
    push_cast
    have hI : I ≠ 0 := I_ne_zero
    have hIb : I * (b : ℂ) ≠ 0 := mul_ne_zero hI hb'
    have f1 : 1 / (I * (b : ℂ) * (2 * π * I)) = -1 / (2 * π * b) := by
      rw [div_eq_div_iff (mul_ne_zero hIb h2πI) (by simp [hpi, hb'])]
      linear_combination (2 * π * (b : ℂ)) * I_sq
    have f2 : -((β : ℂ) + I * b * α) / (I * b) + α = I * β / b := by
      rw [div_add' _ _ _ hIb, div_eq_div_iff hIb hb']
      linear_combination (-(β : ℂ) * b) * I_sq
    set T' := jacobiTheta₂' (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b))
    set T := jacobiTheta₂ (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b))
    set K := cexp (2 * π * I * β * α - π * b * α ^ 2)
    set B := cexp (-π * I * ((β : ℂ) + I * b * α) ^ 2 / (I * b))
    have hsb : (Real.sqrt b : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hb).ne'
    have e : K * (1 / (Real.sqrt b : ℂ) * B / (I * b) *
        (T' - 2 * π * I * ((β : ℂ) + I * b * α) * T) / (2 * π * I) +
          α * (1 / (Real.sqrt b : ℂ) * B * T)) =
        K * B / (Real.sqrt b : ℂ) * (T' * (1 / (I * (b : ℂ) * (2 * π * I))) +
          T * (-((β : ℂ) + I * b * α) / (I * b) + α)) := by
      field_simp
      ring
    rw [e, f1, f2]
    field_simp

end TauTrack.S69.TwistTheta
