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

## Two variables

For `z = x + iy` in the upper half-plane put `Q(C, D) = |Cz + D|²/y` (`qf`) and
`P(C, D) = C z̄ + D` (`pf`), so that `|P|² = y Q` (`norm_pf_sq`). The theta function of the
weight-one Eisenstein series, shifted by `α = (α₁, α₂)`, has the terms `P(v + α) e^{−πt Q(v + α)}`
(`twistTerm`); they are absolutely summable over `v ∈ ℤ²` (`summable_norm_pf_gauss`, by Gaussian
domination from `Zeros/EisensteinTheta`). **The inversion** (`tsum_twistTerm_eq`) is

  `Σ_{v ∈ ℤ²} P(v + α) e^{−πt Q(v + α)} = t^{−2} Σ_{(c,d) ∈ ℤ²} e(α₂c − α₁d) P(c, d) e^{−π Q(c, d)/t}`.

It is proved one variable at a time, as `epsteinTheta_inv` is: Poisson summation in `d`
(`hasSum_twistTerm_d`) leaves the kernel `kerTerm`, which is summable on `ℤ²`
(`summable_kerTerm`); after exchanging the sums, Poisson summation in `c` (`hasSum_kerTerm_c`)
gives the dual terms (`dualTerm`). The linear factor turns into `(−i/y)(n − m z̄)`, and the
reflection `n ↦ −n` makes it `P(m, n)`. There is no constant term on either side: `P(0) = 0`.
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

/-- The dual side of `hasSum_shift_phase` as a sum of theta values. -/
theorem hasSum_dual_phase {b : ℝ} (hb : 0 < b) (α β : ℝ) :
    HasSum (fun m : ℤ ↦ cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b))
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

/-- **Poisson summation, shifted and phased**:
`Σ_c e(β(c + α)) e^{−πb(c+α)²} = b^{−1/2} Σ_m e(mα) e^{−π(m−β)²/b}`. -/
theorem hasSum_shift_phase {b : ℝ} (hb : 0 < b) (α β : ℝ) :
    HasSum (fun c : ℤ ↦ cexp (2 * π * I * β * ((c : ℂ) + α) - π * b * ((c : ℂ) + α) ^ 2))
      (((Real.sqrt b)⁻¹ : ℝ) * ∑' m : ℤ, cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b)) := by
  have h1 := (hasSum_jacobiTheta₂_term ((β : ℂ) + I * b * α) (im_I_mul_pos hb)).mul_left
    (cexp (2 * π * I * β * α - π * b * α ^ 2))
  rw [jacobiTheta₂_functional_equation, neg_I_mul_I_mul, cpow_half_ofReal hb] at h1
  have h2 := hasSum_dual_phase hb α β
  convert h1 using 1
  · funext c; exact shift_term_eq b α β c
  · rw [h2.tsum_eq]
    push_cast
    ring

/-- The dual side of `hasSum_shift_phase_lin` as a sum of theta values. -/
theorem hasSum_dual_phase_lin {b : ℝ} (hb : 0 < b) (α β : ℝ) :
    HasSum (fun m : ℤ ↦ (-I * ((m : ℂ) - β) / b) *
      cexp (2 * π * I * m * α - π * ((m : ℂ) - β) ^ 2 / b))
    (cexp (2 * π * I * β * α - π * b * α ^ 2) *
      cexp (-π * I * ((β : ℂ) + I * b * α) ^ 2 / (I * b)) *
        (-1 / (2 * π * b) * jacobiTheta₂' (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b)) +
          I * β / b * jacobiTheta₂ (((β : ℂ) + I * b * α) / (I * b)) (-1 / (I * b)))) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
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
  have h2 := hasSum_dual_phase_lin hb α β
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


/-! ### Corollaries without phase, and summability in one variable -/

theorem hasSum_shift {b : ℝ} (hb : 0 < b) (α : ℝ) :
    HasSum (fun c : ℤ ↦ cexp (-π * b * ((c : ℂ) + α) ^ 2))
      (((Real.sqrt b)⁻¹ : ℝ) * ∑' m : ℤ, cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / b)) := by
  convert hasSum_shift_phase hb α 0 using 1
  · funext c; simp
  · simp

theorem hasSum_shift_lin {b : ℝ} (hb : 0 < b) (α : ℝ) :
    HasSum (fun c : ℤ ↦ ((c : ℂ) + α) * cexp (-π * b * ((c : ℂ) + α) ^ 2))
      (((Real.sqrt b)⁻¹ : ℝ) * ∑' m : ℤ, (-I * m / b) *
        cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / b)) := by
  convert hasSum_shift_phase_lin hb α 0 using 1
  · funext c; simp
  · simp

theorem summable_dual {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable fun m : ℤ ↦ cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / b) := by
  simpa using (hasSum_dual_phase hb α 0).summable

theorem summable_dual_lin {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable fun m : ℤ ↦ (-I * m / b) * cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / b) := by
  simpa using (hasSum_dual_phase_lin hb α 0).summable

theorem norm_cexp_of_eq {w : ℂ} (r s : ℝ) (h : w = (r : ℂ) + (s : ℂ) * I) :
    ‖cexp w‖ = Real.exp r := by
  rw [h, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I,
    mul_one]

theorem summable_gauss_shift {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable fun c : ℤ ↦ Real.exp (-π * b * ((c : ℝ) + α) ^ 2) := by
  refine (summable_norm_iff.mpr (hasSum_shift hb α).summable).congr fun c ↦ ?_
  exact norm_cexp_of_eq (-π * b * ((c : ℝ) + α) ^ 2) 0 (by push_cast; ring)

theorem summable_abs_gauss_shift {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable fun c : ℤ ↦ |(c : ℝ) + α| * Real.exp (-π * b * ((c : ℝ) + α) ^ 2) := by
  refine (summable_norm_iff.mpr (hasSum_shift_lin hb α).summable).congr fun c ↦ ?_
  rw [norm_mul, norm_cexp_of_eq (-π * b * ((c : ℝ) + α) ^ 2) 0 (by push_cast; ring)]
  congr 1
  rw [show ((c : ℂ) + α) = (((c : ℝ) + α : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs]

/-! ### Two variables -/

open scoped UpperHalfPlane

variable (z : ℍ)

/-- `Q_z(C, D) = |C z + D|²/y` for real `C`, `D`. -/
noncomputable def qf (C D : ℝ) : ℝ := (C * z.re + D) ^ 2 / z.im + C ^ 2 * z.im

/-- `P_z(C, D) = C z̄ + D`. -/
noncomputable def pf (C D : ℝ) : ℂ := ((C * z.re + D : ℝ) : ℂ) - I * ((C * z.im : ℝ) : ℂ)

theorem pf_eq (C D : ℝ) : pf z C D = C * (starRingEnd ℂ) (z : ℂ) + D := by
  apply Complex.ext <;> simp [pf]

theorem qf_nonneg (C D : ℝ) : 0 ≤ qf z C D := by
  have := z.im_pos
  unfold qf
  positivity

theorem norm_pf_sq (C D : ℝ) : ‖pf z C D‖ ^ 2 = z.im * qf z C D := by
  have hy := z.im_pos.ne'
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pf, qf, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  field_simp
  ring

theorem norm_pf_le (C D : ℝ) : ‖pf z C D‖ ≤ z.im + qf z C D := by
  have h := norm_pf_sq z C D
  have hy := z.im_pos
  have hq := qf_nonneg z C D
  nlinarith [norm_nonneg (pf z C D), sq_nonneg (z.im - qf z C D)]

theorem qf_le_two_mul (C D α₁ α₂ : ℝ) :
    qf z C D ≤ 2 * qf z (C + α₁) (D + α₂) + 2 * qf z α₁ α₂ := by
  have h : 2 * qf z (C + α₁) (D + α₂) + 2 * qf z α₁ α₂ - qf z C D =
      qf z (C + 2 * α₁) (D + 2 * α₂) := by unfold qf; ring
  linarith [qf_nonneg z (C + 2 * α₁) (D + 2 * α₂)]

theorem mul_exp_neg_le {a Q : ℝ} (ha : 0 < a) : Q * Real.exp (-(a * Q)) ≤ 1 / a := by
  have h := Real.add_one_le_exp (a * Q)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  nlinarith

theorem summable_gauss_qf {s : ℝ} (hs : 0 < s) :
    Summable fun p : ℤ × ℤ ↦ Real.exp (-π * s * qf z p.1 p.2) := by
  have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_epsteinTheta_term z hs)
  refine h.congr fun p ↦ ?_
  simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, epsteinForm_eq, qf]
  simp
  ring_nf

/-- `‖P(v + α)‖ e^{−πt Q(v + α)}` is summable over `v ∈ ℤ²`. -/
theorem summable_norm_pf_gauss {t : ℝ} (ht : 0 < t) (α₁ α₂ : ℝ) :
    Summable fun p : ℤ × ℤ ↦ ‖pf z (p.1 + α₁) (p.2 + α₂)‖ *
      Real.exp (-π * t * qf z (p.1 + α₁) (p.2 + α₂)) := by
  have ha : 0 < π * t / 2 := by positivity
  have hy := z.im_pos
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
    ((summable_gauss_qf z (s := t / 4) (by positivity)).mul_left
      ((z.im + 1 / (π * t / 2)) * Real.exp (π * t / 2 * qf z α₁ α₂)))
  have hQ := qf_nonneg z (p.1 + α₁) (p.2 + α₂)
  have h1 := norm_pf_le z (p.1 + α₁) (p.2 + α₂)
  have h2 := mul_exp_neg_le (Q := qf z (p.1 + α₁) (p.2 + α₂)) ha
  have h3 := qf_le_two_mul z p.1 p.2 α₁ α₂
  set Q := qf z (p.1 + α₁) (p.2 + α₂)
  set E := Real.exp (-(π * t / 2 * Q))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have e1 : Real.exp (-π * t * Q) = E * E := by rw [← Real.exp_add]; congr 1; ring
  have e2 : E ≤ Real.exp (π * t / 2 * qf z α₁ α₂) * Real.exp (-π * (t / 4) * qf z p.1 p.2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (by positivity : 0 < π * t / 4))
    nlinarith
  calc ‖pf z (p.1 + α₁) (p.2 + α₂)‖ * Real.exp (-π * t * Q)
      ≤ (z.im + Q) * (E * E) := by rw [e1]; gcongr
    _ = z.im * E * E + Q * E * E := by ring
    _ ≤ z.im * E * 1 + 1 / (π * t / 2) * E := by
        gcongr
    _ = (z.im + 1 / (π * t / 2)) * E := by ring
    _ ≤ (z.im + 1 / (π * t / 2)) *
          (Real.exp (π * t / 2 * qf z α₁ α₂) * Real.exp (-π * (t / 4) * qf z p.1 p.2)) := by
        gcongr
    _ = _ := by ring

/-- The terms `P(v + α) e^{−πt Q(v + α)}` of the twisted theta function. -/
noncomputable def twistTerm (t α₁ α₂ : ℝ) (p : ℤ × ℤ) : ℂ :=
  pf z (p.1 + α₁) (p.2 + α₂) * cexp ((-π * t * qf z (p.1 + α₁) (p.2 + α₂) : ℝ))

/-- The dual terms `e(α₂c − α₁d) P(c, d) e^{−π Q(c, d)/t}`. -/
noncomputable def dualTerm (t α₁ α₂ : ℝ) (p : ℤ × ℤ) : ℂ :=
  cexp (2 * π * I * ((α₂ * p.1 - α₁ * p.2 : ℝ) : ℂ)) * pf z p.1 p.2 *
    cexp ((-π / t * qf z p.1 p.2 : ℝ))

theorem summable_twistTerm {t : ℝ} (ht : 0 < t) (α₁ α₂ : ℝ) :
    Summable (twistTerm z t α₁ α₂) := by
  refine Summable.of_norm ((summable_norm_pf_gauss z ht α₁ α₂).congr fun p ↦ ?_)
  rw [twistTerm, norm_mul, Complex.norm_exp_ofReal]

theorem summable_dualTerm {t : ℝ} (ht : 0 < t) (α₁ α₂ : ℝ) :
    Summable (dualTerm z t α₁ α₂) := by
  refine Summable.of_norm ((summable_norm_pf_gauss z (one_div_pos.mpr ht) 0 0).congr fun p ↦ ?_)
  rw [dualTerm, norm_mul, norm_mul, Complex.norm_exp_ofReal,
    norm_cexp_of_eq 0 (2 * π * (α₂ * p.1 - α₁ * p.2)) (by push_cast; ring)]
  simp only [add_zero, Real.exp_zero, one_mul]
  congr 2
  ring


/-- The kernel left by Poisson summation in `d`, with `C = c + α₁`:
`e^{−πtyC²} (−im/b − iCy) e(m(Cx + α₂)) e^{−πm²/b}`, `b = t/y`. -/
noncomputable def kerTerm (t α₁ α₂ : ℝ) (c m : ℤ) : ℂ :=
  cexp (-π * ((t * z.im : ℝ) : ℂ) * ((c : ℂ) + α₁) ^ 2) *
    (-I * m / ((t / z.im : ℝ) : ℂ) - I * (((c : ℂ) + α₁) * z.im)) *
    cexp (2 * π * I * m * ((((c : ℝ) + α₁) * z.re + α₂ : ℝ) : ℂ) -
      π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ))

/-- **Poisson summation in `d`**, for fixed `c`. -/
theorem hasSum_twistTerm_d {t : ℝ} (ht : 0 < t) (α₁ α₂ : ℝ) (c : ℤ) :
    HasSum (fun d : ℤ ↦ twistTerm z t α₁ α₂ (c, d))
      (((Real.sqrt (t / z.im))⁻¹ : ℝ) * ∑' m : ℤ, kerTerm z t α₁ α₂ c m) := by
  have hy := z.im_pos
  have hyC : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hb : 0 < t / z.im := div_pos ht hy
  have h1 := hasSum_shift_lin hb (((c : ℝ) + α₁) * z.re + α₂)
  have h0 := hasSum_shift hb (((c : ℝ) + α₁) * z.re + α₂)
  have hs1 := summable_dual_lin hb (((c : ℝ) + α₁) * z.re + α₂)
  have hs0 := summable_dual hb (((c : ℝ) + α₁) * z.re + α₂)
  have h := (h1.sub (h0.mul_left (I * (((c : ℂ) + α₁) * z.im)))).mul_left
    (cexp (-π * ((t * z.im : ℝ) : ℂ) * ((c : ℂ) + α₁) ^ 2))
  convert h using 1
  · funext d
    have hp : pf z ((c : ℝ) + α₁) ((d : ℝ) + α₂) =
        ((d : ℂ) + ((((c : ℝ) + α₁) * z.re + α₂ : ℝ) : ℂ)) - I * (((c : ℂ) + α₁) * z.im) := by
      unfold pf; push_cast; ring
    have he : cexp ((-π * t * qf z ((c : ℝ) + α₁) ((d : ℝ) + α₂) : ℝ)) =
        cexp (-π * ((t * z.im : ℝ) : ℂ) * ((c : ℂ) + α₁) ^ 2) *
          cexp (-π * ((t / z.im : ℝ) : ℂ) *
            ((d : ℂ) + ((((c : ℝ) + α₁) * z.re + α₂ : ℝ) : ℂ)) ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      unfold qf
      push_cast
      field_simp
      ring
    simp only [twistTerm]
    rw [hp, he]
    ring
  · have hk : ∑' m : ℤ, kerTerm z t α₁ α₂ c m =
        cexp (-π * ((t * z.im : ℝ) : ℂ) * ((c : ℂ) + α₁) ^ 2) *
          (∑' m : ℤ, (-I * m / ((t / z.im : ℝ) : ℂ)) *
              cexp (2 * π * I * m * ((((c : ℝ) + α₁) * z.re + α₂ : ℝ) : ℂ) -
                π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) -
            I * (((c : ℂ) + α₁) * z.im) *
              ∑' m : ℤ, cexp (2 * π * I * m * ((((c : ℝ) + α₁) * z.re + α₂ : ℝ) : ℂ) -
                π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ))) := by
      rw [← tsum_mul_left, ← (hs1.tsum_sub (hs0.mul_left _)), ← tsum_mul_left]
      congr 1
      funext m
      unfold kerTerm
      ring
    rw [hk]
    ring

/-- **Poisson summation in `c`**, for fixed `m`. -/
theorem hasSum_kerTerm_c {t : ℝ} (ht : 0 < t) (α₁ α₂ : ℝ) (m : ℤ) :
    HasSum (fun c : ℤ ↦ kerTerm z t α₁ α₂ c m)
      (((1 / t : ℝ) : ℂ) * ((Real.sqrt (t * z.im))⁻¹ : ℝ) *
        ∑' n : ℤ, dualTerm z t α₁ α₂ (m, n)) := by
  have hy := z.im_pos
  have hyC : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hb : 0 < t * z.im := mul_pos ht hy
  have h1 := hasSum_shift_phase_lin hb α₁ (m * z.re)
  have h0 := hasSum_shift_phase hb α₁ (m * z.re)
  have hs1 := (hasSum_dual_phase_lin hb α₁ (m * z.re)).summable
  have hs0 := (hasSum_dual_phase hb α₁ (m * z.re)).summable
  have h := (h1.add (h0.mul_left ((m : ℂ) / t))).mul_left
    (cexp (2 * π * I * m * α₂ - π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) * (-I * z.im))
  convert h using 1
  · funext c
    have hE : cexp (-π * ((t * z.im : ℝ) : ℂ) * ((c : ℂ) + α₁) ^ 2) *
        cexp (2 * π * I * m * ((((c : ℝ) + α₁) * z.re + α₂ : ℝ) : ℂ) -
          π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) =
        cexp (2 * π * I * m * α₂ - π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) *
          cexp (2 * π * I * ((m * z.re : ℝ) : ℂ) * ((c : ℂ) + α₁) -
            π * ((t * z.im : ℝ) : ℂ) * ((c : ℂ) + α₁) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold kerTerm
    push_cast at hE ⊢
    simp only [div_div_eq_mul_div] at hE ⊢
    linear_combination (-I * m * z.im / t - I * (((c : ℂ) + α₁) * z.im)) * hE
  · set L : ℤ → ℂ := fun k ↦ -I * ((k : ℂ) - ((m * z.re : ℝ) : ℂ)) / ((t * z.im : ℝ) : ℂ) *
        cexp (2 * π * I * k * α₁ - π * ((k : ℂ) - ((m * z.re : ℝ) : ℂ)) ^ 2 /
          ((t * z.im : ℝ) : ℂ)) with hL
    set D : ℤ → ℂ := fun k ↦ cexp (2 * π * I * k * α₁ -
        π * ((k : ℂ) - ((m * z.re : ℝ) : ℂ)) ^ 2 / ((t * z.im : ℝ) : ℂ)) with hD
    have hsum : tsum L + (m : ℂ) / t * tsum D =
        ∑' n : ℤ, (L (-n) + (m : ℂ) / t * D (-n)) := by
      rw [← tsum_mul_left, ← hs1.tsum_add (hs0.mul_left _)]
      exact ((Equiv.neg ℤ).tsum_eq (fun k ↦ L k + (m : ℂ) / t * D k)).symm
    have hc (n : ℤ) : (-I * z.im) * (-I * (((-n : ℤ) : ℂ) - ((m * z.re : ℝ) : ℂ)) /
        ((t * z.im : ℝ) : ℂ) + (m : ℂ) / t) = ((1 / t : ℝ) : ℂ) * pf z m n := by
      unfold pf
      push_cast
      field_simp
      linear_combination (-(n : ℂ) - m * z.re) * I_sq
    have hE (n : ℤ) : cexp (2 * π * I * m * α₂ - π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) * D (-n) =
        cexp (2 * π * I * ((α₂ * m - α₁ * n : ℝ) : ℂ)) * cexp ((-π / t * qf z m n : ℝ)) := by
      simp only [hD]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      unfold qf
      push_cast
      field_simp
      ring
    have hterm (n : ℤ) : cexp (2 * π * I * m * α₂ - π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) *
        (-I * z.im) * (L (-n) + (m : ℂ) / t * D (-n)) =
        ((1 / t : ℝ) : ℂ) * dualTerm z t α₁ α₂ (m, n) := by
      calc _ = ((-I * z.im) * (-I * (((-n : ℤ) : ℂ) - ((m * z.re : ℝ) : ℂ)) /
            ((t * z.im : ℝ) : ℂ) + (m : ℂ) / t)) *
            (cexp (2 * π * I * m * α₂ - π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) * D (-n)) := by
            simp only [hL, hD]
            ring
        _ = (((1 / t : ℝ) : ℂ) * pf z m n) * (cexp (2 * π * I * ((α₂ * m - α₁ * n : ℝ) : ℂ)) *
            cexp ((-π / t * qf z m n : ℝ))) := by rw [hc n, hE n]
        _ = _ := by simp only [dualTerm]; ring
    have hfin : ∑' n : ℤ, cexp (2 * π * I * m * α₂ - π * (m : ℂ) ^ 2 / ((t / z.im : ℝ) : ℂ)) *
        (-I * z.im) * (L (-n) + (m : ℂ) / t * D (-n)) =
        ((1 / t : ℝ) : ℂ) * ∑' n : ℤ, dualTerm z t α₁ α₂ (m, n) := by
      simp_rw [hterm]
      rw [tsum_mul_left]
    rw [tsum_mul_left, ← hsum] at hfin
    linear_combination (-(((Real.sqrt (t * z.im))⁻¹ : ℝ) : ℂ)) * hfin


/-- The kernel is summable on `ℤ²`, so the two sums can be exchanged. -/
theorem summable_kerTerm {t : ℝ} (ht : 0 < t) (α₁ α₂ : ℝ) :
    Summable (Function.uncurry (kerTerm z t α₁ α₂)) := by
  have hy := z.im_pos
  have hyC : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hb : 0 < t * z.im := mul_pos ht hy
  have hb' : 0 < z.im / t := div_pos hy ht
  have s1 := ((summable_gauss_shift hb α₁).mul_of_nonneg (summable_abs_gauss_shift hb' 0)
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity)).mul_left (z.im / t)
  have s2 := ((summable_abs_gauss_shift hb α₁).mul_of_nonneg (summable_gauss_shift hb' 0)
    (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)).mul_left z.im
  refine Summable.of_norm_bounded (s1.add s2) fun p ↦ ?_
  obtain ⟨c, m⟩ := p
  simp only [Function.uncurry_apply_pair, kerTerm]
  rw [norm_mul, norm_mul,
    norm_cexp_of_eq (-π * (t * z.im) * ((c : ℝ) + α₁) ^ 2) 0 (by push_cast; ring),
    norm_cexp_of_eq (-π * (z.im / t) * ((m : ℝ) + 0) ^ 2)
      (2 * π * m * (((c : ℝ) + α₁) * z.re + α₂)) (by push_cast; field_simp; ring)]
  have hcoef : (-I * m / ((t / z.im : ℝ) : ℂ) - I * (((c : ℂ) + α₁) * z.im)) =
      -I * (((m : ℝ) * (z.im / t) + ((c : ℝ) + α₁) * z.im : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [hcoef, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have habs : |(m : ℝ) * (z.im / t) + ((c : ℝ) + α₁) * z.im| ≤
      |(m : ℝ) + 0| * (z.im / t) + |(c : ℝ) + α₁| * z.im := by
    rw [add_zero]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_pos hb', abs_of_pos hy]
  calc Real.exp (-π * (t * z.im) * ((c : ℝ) + α₁) ^ 2) *
        |(m : ℝ) * (z.im / t) + ((c : ℝ) + α₁) * z.im| *
          Real.exp (-π * (z.im / t) * ((m : ℝ) + 0) ^ 2)
      ≤ Real.exp (-π * (t * z.im) * ((c : ℝ) + α₁) ^ 2) *
        (|(m : ℝ) + 0| * (z.im / t) + |(c : ℝ) + α₁| * z.im) *
          Real.exp (-π * (z.im / t) * ((m : ℝ) + 0) ^ 2) := by gcongr
    _ = _ := by ring

/-- **The inversion of the twisted theta function**: for `t > 0` and real `α₁`, `α₂`,

  `Σ_{v ∈ ℤ²} P(v + α) e^{−πt Q(v + α)} = t^{−2} Σ_{(c, d) ∈ ℤ²} e(α₂c − α₁d) P(c, d) e^{−π Q(c, d)/t}`,

with `P(c, d) = c z̄ + d` and `Q(c, d) = |cz + d|²/y`. -/
theorem tsum_twistTerm_eq {t : ℝ} (ht : 0 < t) (α₁ α₂ : ℝ) :
    ∑' p : ℤ × ℤ, twistTerm z t α₁ α₂ p =
      (((t ^ 2)⁻¹ : ℝ) : ℂ) * ∑' p : ℤ × ℤ, dualTerm z t α₁ α₂ p := by
  have hy := z.im_pos
  rw [(summable_twistTerm z ht α₁ α₂).tsum_prod,
    tsum_congr fun c ↦ (hasSum_twistTerm_d z ht α₁ α₂ c).tsum_eq, tsum_mul_left,
    ← (summable_kerTerm z ht α₁ α₂).tsum_comm,
    tsum_congr fun m ↦ (hasSum_kerTerm_c z ht α₁ α₂ m).tsum_eq, tsum_mul_left,
    ← (summable_dualTerm z ht α₁ α₂).tsum_prod]
  have hc : (Real.sqrt (t / z.im))⁻¹ * ((1 / t) * (Real.sqrt (t * z.im))⁻¹) = (t ^ 2)⁻¹ := by
    have h1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h2 : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr hy
    rw [Real.sqrt_div ht.le, Real.sqrt_mul ht.le]
    field_simp
    rw [Real.sq_sqrt ht.le]
  rw [← hc]
  push_cast
  ring

end TauTrack.S69.TwistTheta
