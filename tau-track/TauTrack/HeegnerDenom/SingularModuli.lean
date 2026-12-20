/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.PhiTwo
public import TauTrack.Heegner.Level11
public import TauTrack.HeegnerBridge.Instances.SplitNeg2

/-!
# Singular moduli `j((1 + √−7)/2) = −3375` and `j(i√2) = 8000`

Evaluates the classical `j`-invariant at the two class-number-one CM base points used for levels
`109` (`K = ℚ(√−7)`) and `67` (`K = ℚ(√−2)`) directly from `PhiTwo.j_eq_haupt2`:

* `j_tau0_eq`: at `τ₀ = (1 + i√7)/2`, `2 • (S • τ₀) = T⁻¹ • τ₀` forces
  `haupt2 (S • τ₀) = Δ(S • τ₀) / Δ(τ₀) = τ₀¹²`, whence `j(τ₀) = (τ₀¹² + 256)³ / (τ₀¹²)² = −3375`
  purely algebraically.
* `j_tau0Neg2_eq`: at `w = S • (i√2) = i/√2`, `S • (2 • w) = w`, so `haupt2_mul_S_scale` gives
  `haupt2 w ^ 2 = 4096`. Since `Δ(i y) ∈ ℝ_{> 0}` for every `y > 0`, `haupt2 w = 64`, whence
  `j(i√2) = (64 + 256)³ / 64² = 8000`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex ModularForm ModularGroup Matrix.SpecialLinearGroup
open TauCeti TauCeti.ModularForm
open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)
open TauTrack.HeegnerBridge.Instances (s2C s2C_sq tau0Neg2 coe_tau0Neg2)
open scoped MatrixGroups Real

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## `j((1 + √−7)/2) = −3375` -/

private theorem discriminant_S_smul' (τ : ℍ) :
    ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 * ModularForm.discriminant τ := by
  have h := (CuspForm.toModularFormₗ CuspForm.discriminant).slash_action_eq'
    (mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h τ
  rw [ModularForm.SL_slash_apply] at h2
  change ModularForm.discriminant (ModularGroup.S • τ) * denom ModularGroup.S τ ^ (-12 : ℤ) =
    ModularForm.discriminant τ at h2
  have hden : denom ModularGroup.S τ = (τ : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.S]
  rw [hden, zpow_neg] at h2
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [← h2]
  field_simp [hτ0]

private def tNegOne : SL(2, ℤ) := ⟨!![1, -1; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem discriminant_tNegOne_smul (τ : ℍ) :
    ModularForm.discriminant (tNegOne • τ) = ModularForm.discriminant τ := by
  have h := (CuspForm.toModularFormₗ CuspForm.discriminant).slash_action_eq'
    (mapGL ℝ tNegOne) ⟨tNegOne, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h τ
  rw [ModularForm.SL_slash_apply] at h2
  change ModularForm.discriminant (tNegOne • τ) * denom tNegOne τ ^ (-12 : ℤ) =
    ModularForm.discriminant τ at h2
  have hden : denom tNegOne τ = 1 := by
    rw [ModularGroup.denom_apply]; simp [tNegOne]
  rw [hden, one_zpow, mul_one] at h2
  exact h2

private theorem scale2_S_tau0 : scaleGL 2 • (ModularGroup.S • tau0) = tNegOne • tau0 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, UpperHalfPlane.modular_S_smul, coe_specialLinearGroup_apply]
  simp only [tNegOne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast, coe_tau0]
  push_cast
  have hne : ((1 + s7) / 2 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  have hne2 : (1 + s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  field_simp [hne, hne2]
  linear_combination -s7_sq

/-- **`j((1 + √−7)/2) = −3375`**. -/
theorem j_tau0_eq : TauCeti.ModularForm.j tau0 = (-3375 : ℂ) := by
  have hhaupt : haupt2 (ModularGroup.S • tau0) = (tau0 : ℂ) ^ 12 := by
    rw [haupt2, scale2_S_tau0, discriminant_S_smul', discriminant_tNegOne_smul]
    exact mul_div_cancel_right₀ _ (ModularForm.discriminant_ne_zero tau0)
  have hj : j tau0 = j (ModularGroup.S • tau0) := (j_smul_SL2Z ModularGroup.S tau0).symm
  rw [hj, j_eq_haupt2, hhaupt, coe_tau0]
  have ht12 : ((1 + s7) / 2 : ℂ) ^ 12 = (-47 + 45 * s7) / 2 := by
    have h2 : ((1 + s7) / 2 : ℂ) ^ 2 = (-3 + s7) / 2 := by linear_combination (1 / 4 : ℂ) * s7_sq
    have h4 : ((1 + s7) / 2 : ℂ) ^ 4 = (1 - 3 * s7) / 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; linear_combination (1 / 4 : ℂ) * s7_sq
    have h6 : ((1 + s7) / 2 : ℂ) ^ 6 = (9 + 5 * s7) / 2 := by
      rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, h4, h2]; linear_combination -(3 / 4 : ℂ) * s7_sq
    rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, h6]
    linear_combination (25 / 4 : ℂ) * s7_sq
  rw [ht12]
  have hne : ((-47 + 45 * s7) / 2 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this)
  rw [div_eq_iff hne]
  linear_combination (16493625 / 8 + 91125 / 8 * s7) * s7_sq

/-- **`E₄((1 + √−7)/2) ≠ 0`**, directly from `j(τ₀) = −3375 ≠ 0`. -/
theorem E₄_tau0_ne_zero_of_j : ModularForm.E₄ tau0 ≠ 0 := by
  intro h0
  have hj := j_tau0_eq
  rw [TauCeti.ModularForm.j_apply, h0] at hj
  norm_num at hj

/-! ## `j(i√2) = 8000` -/

private theorem ofReal_tprod_eq (f : ℕ → ℝ) :
    (∏' n : ℕ, ((f n : ℝ) : ℂ)) = ((∏' n : ℕ, f n : ℝ) : ℂ) := by
  by_cases hm : Multipliable f
  · exact (hm.hasProd.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal).tprod_eq
  · have hmC : ¬ Multipliable (fun n ↦ ((f n : ℝ) : ℂ)) := by
      rintro ⟨z, hz⟩
      have hre : HasProd f z.re :=
        (Filter.Tendsto.comp (Complex.continuous_re.tendsto z) hz).congr fun s ↦ by
          change (∏ x ∈ s, ((f x : ℝ) : ℂ)).re = ∏ x ∈ s, f x
          rw [← Complex.ofReal_prod, Complex.ofReal_re]
      exact hm ⟨z.re, hre⟩
    rw [tprod_eq_one_of_not_multipliable hm, tprod_eq_one_of_not_multipliable hmC, Complex.ofReal_one]

private theorem discriminant_pure_imag_pos (y : ℝ) (hy : 0 < y) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.discriminant ⟨Complex.I * (y : ℂ), by simp [hy]⟩ = (r : ℂ) := by
  set τ : ℍ := ⟨Complex.I * (y : ℂ), by simp [hy]⟩
  have hq : Function.Periodic.qParam 1 (τ : ℂ) = ((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_one, div_one, τ]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * hI2
  set q : ℝ := Real.exp (-(2 * Real.pi * y))
  have hΔ : ModularForm.discriminant τ =
      ((q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24 : ℝ) : ℂ) := by
    rw [TauCeti.ModularForm.discriminant_eq_qParam_mul_tprod_pow, hq]
    have hterm : (fun n : ℕ ↦ 1 - eta_q n (τ : ℂ)) = fun n : ℕ ↦ ((1 - q ^ (n + 1) : ℝ) : ℂ) := by
      funext n
      rw [eta_q_eq_cexp]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) =
          (((n + 1 : ℕ) : ℂ) * (-(2 * Real.pi * y) : ℝ)) := by
        simp only [τ]; push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination 2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (y : ℂ) * hI2
      rw [harg, Complex.exp_natCast_mul, ← Complex.ofReal_exp]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      rfl
    rw [hterm, ofReal_tprod_eq]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  refine ⟨q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24, ?_, hΔ⟩
  have hnn : 0 ≤ q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24 := by
    have hq0 : 0 < q := Real.exp_pos _
    have hp : 0 ≤ (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24 := by
      rw [show (24 : ℕ) = 12 * 2 from rfl, pow_mul]
      exact sq_nonneg _
    exact mul_nonneg hq0.le hp
  have hne : q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24 ≠ 0 := by
    intro h0
    have hΔ0 := ModularForm.discriminant_ne_zero τ
    rw [hΔ, h0, Complex.ofReal_zero] at hΔ0
    exact hΔ0 rfl
  exact lt_of_le_of_ne hnn hne.symm

/-- **`j(i√2) = 8000`**. -/
theorem j_tau0Neg2_eq : TauCeti.ModularForm.j tau0Neg2 = (8000 : ℂ) := by
  set w : ℍ := ModularGroup.S • tau0Neg2
  have hw_coe : (w : ℂ) = Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    simp only [w, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_tau0Neg2,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2C : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [inv_neg, neg_eq_iff_eq_neg, inv_eq_iff_eq_inv]
    field_simp [hs2C, Complex.I_ne_zero]
    linear_combination -hsq - 2 * Complex.I_sq + (2 + ((Real.sqrt 2 : ℝ) : ℂ) ^ 2) * Complex.I_sq
  have h2w : scaleGL 2 • w = tau0Neg2 := by
    apply UpperHalfPlane.ext
    rw [coe_scaleGL_smul, hw_coe, coe_tau0Neg2]
    push_cast; ring
  have hsq : haupt2 w ^ 2 = 4096 := by
    have h := haupt2_mul_S_scale w
    rw [h2w] at h
    linear_combination h
  have hw_eq : w = ⟨Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ), by
      simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩ := UpperHalfPlane.ext hw_coe
  have htau_eq : tau0Neg2 = ⟨Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), by
      simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩ := UpperHalfPlane.ext coe_tau0Neg2
  obtain ⟨r₁, hr₁, hΔ₁⟩ := discriminant_pure_imag_pos (Real.sqrt 2 / 2)
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))
  obtain ⟨r₂, hr₂, hΔ₂⟩ := discriminant_pure_imag_pos (Real.sqrt 2)
    (Real.sqrt_pos.mpr (by norm_num))
  have hhaupt_pos : haupt2 w = ((r₁ / r₂ : ℝ) : ℂ) := by
    rw [haupt2, h2w, hw_eq, htau_eq, hΔ₁, hΔ₂]
    push_cast; rfl
  have hhaupt64 : haupt2 w = 64 := by
    have hfac : (haupt2 w - 64) * (haupt2 w + 64) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hre := congrArg Complex.re (add_eq_zero_iff_eq_neg.mp h2)
      rw [hhaupt_pos] at hre
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat] at hre
      have hpos : 0 < r₁ / r₂ := div_pos hr₁ hr₂
      linarith
  have hj : j tau0Neg2 = j w := (j_smul_SL2Z ModularGroup.S tau0Neg2).symm
  rw [hj, j_eq_haupt2, hhaupt64]
  norm_num

end TauTrack.HeegnerDenom
