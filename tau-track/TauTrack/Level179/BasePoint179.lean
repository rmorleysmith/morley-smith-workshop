/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Instance179
import TauTrack.Level179.BaseCert179
import TauTrack.HeegnerDenom.SingularModuli
import TauTrack.HeegnerBridge.Instances.SplitNeg2

/-!
# Conductor-1 CM base point `yK179` and `heckeBaseOne179` for `179a1` over `Kneg2`
-/

open UpperHalfPlane hiding I
open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve
open CongruenceSubgroup ModularForm
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve TauTrack.HeegnerDenom.WeightTwelveInstance
open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.HeegnerDenom.CmIdealFourteen
open TauTrack.Kolyvagin TauTrack.PeriodBridge
open scoped MatrixGroups PeriodPair Real NumberField

noncomputable section

namespace TauTrack.Level179

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/

def H179 : HeegnerPrime Kneg2 179 :=
  heegnerPrime_Kneg2_of_split prime_179 (9) (7) (by norm_num) (by norm_num)
theorem H179_mul : H179.𝔫 * H179.𝔫' = Ideal.span {(179 : 𝓞 Kneg2)} :=
  heegnerPrime_Kneg2_mul prime_179 (9) (7) (by norm_num) (by norm_num)
theorem H179_ne : H179.𝔫 ≠ H179.𝔫' :=
  heegnerPrime_Kneg2_ne prime_179 (by norm_num) (9) (7) (by norm_num) (by norm_num)

def tau179 : ℍ :=
  ⟨(-78 + s2C) / 179, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
@[simp] theorem coe_tau179 : (tau179 : ℂ) = (-78 + s2C) / 179 := rfl

theorem hlat_top_179 :
    ((scaleGL 179 • tau179).periodPair.lattice : Set ℂ) =
      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 78 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 78 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau179]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 78 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2); rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau179]
    push_cast; ring

theorem hlat_bot_179 :
    (((Units.mk0 (179 : ℂ) (by norm_num)) • tau179.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H179.𝔫' : Set (𝓞 Kneg2))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 := ⟨⟨(((9) * n + (-4) * m : ℤ) : ℚ), (((7) * n + (-3) * m : ℤ) : ℚ)⟩,
      isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(intKneg2 (9) (-7) * c : 𝓞 Kneg2),
      ⟨intKneg2 (9) (-7) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((intKneg2 (9) (-7) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((179 * n - 78 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨(9 : ℚ), (-7 : ℚ)⟩ : Kneg2) * ⟨(((9) * n + (-4) * m : ℤ) : ℚ), (((7) * n + (-3) * m : ℤ) : ℚ)⟩ = _
      ext
      · change (9 : ℚ) * ((9) * n + (-4) * m : ℤ) + (-2) * (-7 : ℚ) * ((7) * n + (-3) * m : ℤ) = (179 * n - 78 * m : ℤ)
        push_cast; ring
      · change (9 : ℚ) * ((7) * n + (-3) * m : ℤ) + (-7 : ℚ) * ((9) * n + (-4) * m : ℤ) + 0 * (-7 : ℚ) * ((7) * n + (-3) * m : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg2 ((intKneg2 (9) (-7) * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau179]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨(9) * b - (7) * a, (-3) * a - (-4) * b, ?_⟩
    have hpc : ((intKneg2 (9) (-7) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨(((9) * a + (14) * b : ℤ) : ℚ), (((9) * b - (7) * a : ℤ) : ℚ)⟩ := by
      change (⟨(9 : ℚ), (-7 : ℚ)⟩ : Kneg2) * (c : Kneg2) = _; rw [hab]; ext
      · change (9 : ℚ) * a + (-2) * (-7 : ℚ) * b = ((9) * a + (14) * b : ℤ); push_cast; ring
      · change (9 : ℚ) * b + (-7 : ℚ) * a + 0 * (-7 : ℚ) * b = ((9) * b - (7) * a : ℤ); push_cast; ring
    change _ = ιKneg2 ((intKneg2 (9) (-7) * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau179]
    push_cast; ring

/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/

private def gamma1_179 : SL(2, ℤ) := ⟨!![-3, -4; 7, 9], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaN_179 : SL(2, ℤ) := ⟨!![1, -78; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaJ_179 : SL(2, ℤ) := ⟨!![7, 3; -537, -230], by norm_num [Matrix.det_fin_two_of]⟩

private theorem gammaJ_179_mem : gammaJ_179 ∈ Gamma0 179 := by
  rw [Gamma0_mem]; change ((-537 : ℤ) : ZMod 179) = 0; decide

private theorem piC_179_ne_zero : ((9 : ℂ) + (7 : ℂ) * s2C) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [s2C] at him

private theorem tau179_eq_smul : tau179 = gamma1_179 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau179]
  simp only [gamma1_179, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hd : (7 : ℂ) * s2C + (9 : ℂ) ≠ 0 := by convert piC_179_ne_zero using 1; ring
  rw [div_eq_div_iff (by norm_num) hd]
  have hsq : s2C ^ 2 = -2 := s2C_sq
  linear_combination (7 : ℂ) * hsq

private theorem scale179_smul_tau179 : scaleGL 179 • tau179 = gammaN_179 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau179]
  simp only [gammaN_179, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast; ring

private theorem denom_gamma1_179 :
    denom gamma1_179 tau0Neg2 = ιKneg2 (⟨(9 : ℚ), (7 : ℚ)⟩ : Kneg2) * denom gammaN_179 tau0Neg2 := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_tau0Neg2, ιKneg2_mk]
  simp only [gamma1_179, gammaN_179, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast; ring

private theorem j_tau179 : j tau179 = (8000 : ℂ) := by
  rw [tau179_eq_smul, j_smul_SL2Z, j_tau0Neg2_eq]

private theorem fricke_gammaJ_179 : fricke 179 (gammaJ_179 • tau179) = UpperHalfPlane.J • tau179 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau179]
  simp only [gammaJ_179, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hden1 : (179 : ℂ) * ((7 : ℂ) * ((-78 + s2C) / 179) + (3 : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [s2C] at him
  have hconj : starRingEnd ℂ ((-78 + s2C) / 179) = (-78 - s2C) / 179 := by
    simp [s2C, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring
  rw [hconj]
  have hstep : (-1 : ℂ) / (179 * (((7 : ℂ) * ((-78 + s2C) / 179) + (3 : ℂ)) / ((-537 : ℂ) * ((-78 + s2C) / 179) + (-230 : ℂ)))) =
      -((-(78 : ℂ) - s2C) / 179) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (179 : ℂ) ≠ 0)]
    linear_combination (-(7 : ℂ)) * s2C_sq
  simpa only [neg_div] using hstep

/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/

theorem nonsingular_yK179 : (E179Q⁄Kneg2).toAffine.Nonsingular (⟨(1 / 2), 0⟩ : Kneg2) (⟨(-1 / 2), (3 / 4)⟩ : Kneg2) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def], Or.inr ?_⟩
  intro h; have := congrArg QuadraticAlgebra.im h; simp at this; norm_num [QuadraticAlgebra.norm_def] at this

def yK179 : (E179Q⁄Kneg2).toAffine.Point := .some (⟨(1 / 2), 0⟩ : Kneg2) (⟨(-1 / 2), (3 / 4)⟩ : Kneg2) nonsingular_yK179

private theorem hω_sq_179 : (s2C) ^ 2 = ((-2) : ℂ) + (0 : ℂ) * (s2C) := by
  linear_combination s2C_sq

private theorem hπ4_179 : (ιKneg2 (⟨(9 : ℚ), (7 : ℚ)⟩ : Kneg2)) ^ 4 = ((-31463) : ℂ) + ((-4284) : ℂ) * (s2C) := by
  have hK : (⟨(9 : ℚ), (7 : ℚ)⟩ : Kneg2) ^ 4 = ⟨(-31463 : ℚ), (-4284 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem hπ6_179 : (ιKneg2 (⟨(9 : ℚ), (7 : ℚ)⟩ : Kneg2)) ^ 6 = (1614439 : ℂ) + ((-3891510) : ℂ) * (s2C) := by
  have hK : (⟨(9 : ℚ), (7 : ℚ)⟩ : Kneg2) ^ 6 = ⟨(1614439 : ℚ), (-3891510 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem cm_179_F : F179_fd.form tau179 * ModularForm.E₄ tau179 = ιKneg2 (⟨(-80 / 179), (-360 / 1253)⟩ : Kneg2) * ModularForm.E₆ tau179 := by
  rw [F179_fd_form]; rw [cm_eval_179_F tau179_eq_smul scale179_smul_tau179 denom_gamma1_179 hπ4_179 hπ6_179 hω_sq_179 j_tau179, ιKneg2_mk]
  push_cast; ring

private theorem cm_179_G : G179_fd.form tau179 * ModularForm.E₄ tau179 = ιKneg2 (⟨(-40 / 179), (-180 / 1253)⟩ : Kneg2) * ModularForm.E₆ tau179 := by
  rw [G179_fd_form]; rw [cm_eval_179_G tau179_eq_smul scale179_smul_tau179 denom_gamma1_179 hπ4_179 hπ6_179 hω_sq_179 j_tau179, ιKneg2_mk]
  push_cast; ring

private theorem cm_179_phi : phi179MF tau179 * ModularForm.E₄ tau179 = ιKneg2 (⟨(15 / 179), (135 / 2506)⟩ : Kneg2) * ModularForm.E₆ tau179 := by
  rw [cm_eval_179_phi tau179_eq_smul scale179_smul_tau179 denom_gamma1_179 hπ4_179 hπ6_179 hω_sq_179 j_tau179, ιKneg2_mk]
  push_cast; ring

private theorem cm_179_H : h179MF tau179 = ιKneg2 (⟨(-1104192 / 40147373), (-83520 / 5735339)⟩ : Kneg2) * ModularForm.E₆ tau179 := by
  rw [cm_eval_179_H tau179_eq_smul scale179_smul_tau179 denom_gamma1_179 hπ4_179 hπ6_179 hω_sq_179 j_tau179, ιKneg2_mk]
  push_cast; ring

private theorem hd_tau179_ne_zero : denom179.d tau179 ≠ 0 := by
  rw [denom179_d]
  have hE6 : ModularForm.E₆ tau179 ≠ 0 := E6_ne_zero_of_j_eq j_tau179 (by norm_num)
  have hfK : (⟨(-80 / 179), (-360 / 1253)⟩ : Kneg2) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this
  have hF_ne : F179_fd.form tau179 ≠ 0 := by
    intro h0; have h := cm_179_F; rw [h0, zero_mul] at h
    exact mul_ne_zero ((map_ne_zero ιKneg2).mpr hfK) hE6 h.symm
  exact div_ne_zero (pow_ne_zero 12 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero 179 (by norm_num) tau179))

private theorem hconj_tau179 :
    conjPointC E179Q (denom179.base.param tau179) =
      (-1 : ℤ) • denom179.base.param tau179 + ratPointC E179Q fricke179_fd.T₀ :=
  hconj_of_fricke_gammaJ denom179 fricke179_fd hd_tau179_ne_zero gammaJ_179 gammaJ_179_mem fricke_gammaJ_179

/-- **Conductor-1 CM `HeckeBaseOne` for `179a1` over `Kneg2`**. -/
def heckeBaseOne179 : HeckeBaseOne denom179 fricke179_fd Kneg2 finrank_Kneg2 :=
  heckeBaseOne_of_wt2_cm_eval (by norm_num : 179 ≠ 2) denom179 fricke179_fd
    F179_fd.form G179_fd.form phi179MF h179MF denom179_d denom179_A
    (U_dom F179_fd.form phi179MF h179MF)
    (mem_closure_U_dom F179_fd.form phi179MF h179MF (by rw [F179_fd_form]; exact qExpansion_F179MF_ne_zero)
      qExpansion_phi179MF_ne_zero qExpansion_h179MF_ne_zero)
    (hU_lift_of_weight_eq (by norm_num : 179 ≠ 2) denom179 cusp179 denom179_base_f
      F179_fd.form G179_fd.form phi179MF h179MF denom179_d hφ_eq_179
      (by rw [F179_fd_form, G179_fd_form]; exact hh_eq_179)
      (by rw [F179_fd_form]; exact qExpansion_F179MF_ne_zero)
      qExpansion_phi179MF_ne_zero qExpansion_h179MF_ne_zero
      (by rw [F179_fd_form]; exact coeff_zero_F179MF)
      (by rw [G179_fd_form]; exact coeff_zero_G179MF_ne_zero)
      (fun τ ↦ by rw [F179_fd_form, G179_fd_form]; exact hweq_179 τ))
    finrank_Kneg2 hdiscr_Kneg2 hCl_Kneg2 H179 H179_mul H179_ne
    ιKneg2 tau0Neg2 tau179 gamma1_179 gammaN_179 tau179_eq_smul scale179_smul_tau179
    (⟨(9 : ℚ), (7 : ℚ)⟩ : Kneg2) denom_gamma1_179
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (8000 : ℚ) j_tau179 (by norm_num) (by norm_num)
    hlat_top_179 hlat_bot_179 hconj_tau179
    (⟨(-80 / 179), (-360 / 1253)⟩ : Kneg2) (⟨(-40 / 179), (-180 / 1253)⟩ : Kneg2) (⟨(15 / 179), (135 / 2506)⟩ : Kneg2) (⟨(-1104192 / 40147373), (-83520 / 5735339)⟩ : Kneg2)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    cm_179_F cm_179_G cm_179_phi cm_179_H
    (⟨(1 / 2), 0⟩ : Kneg2) (⟨(-1 / 2), (3 / 4)⟩ : Kneg2) nonsingular_yK179
    (by simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])
    (by simp only [sq, WeierstrassCurve.baseChange, map_a₁, map_a₃]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])

@[simp] theorem heckeBaseOne179_yK : heckeBaseOne179.yK = yK179 := rfl

end TauTrack.Level179
