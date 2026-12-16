/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Instance139
import TauTrack.Level139.BaseCert139
import TauTrack.HeegnerDenom.SingularModuli
import TauTrack.HeegnerBridge.Instances.SplitNeg2

/-!
# Conductor-1 CM base point `yK139` and `heckeBaseOne139` for `139a1` over `Kneg2`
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

namespace TauTrack.Level139

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/

def H139 : HeegnerPrime Kneg2 139 :=
  heegnerPrime_Kneg2_of_split prime_139 (11) (3) (by norm_num) (by norm_num)
theorem H139_mul : H139.𝔫 * H139.𝔫' = Ideal.span {(139 : 𝓞 Kneg2)} :=
  heegnerPrime_Kneg2_mul prime_139 (11) (3) (by norm_num) (by norm_num)
theorem H139_ne : H139.𝔫 ≠ H139.𝔫' :=
  heegnerPrime_Kneg2_ne prime_139 (by norm_num) (11) (3) (by norm_num) (by norm_num)

def tau139 : ℍ :=
  ⟨(-50 + s2C) / 139, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
@[simp] theorem coe_tau139 : (tau139 : ℂ) = (-50 + s2C) / 139 := rfl

theorem hlat_top_139 :
    ((scaleGL 139 • tau139).periodPair.lattice : Set ℂ) =
      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 50 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 50 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau139]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 50 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2); rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau139]
    push_cast; ring

theorem hlat_bot_139 :
    (((Units.mk0 (139 : ℂ) (by norm_num)) • tau139.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H139.𝔫' : Set (𝓞 Kneg2))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 := ⟨⟨(((11) * n + (-4) * m : ℤ) : ℚ), (((3) * n + (-1) * m : ℤ) : ℚ)⟩,
      isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(intKneg2 (11) (-3) * c : 𝓞 Kneg2),
      ⟨intKneg2 (11) (-3) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((intKneg2 (11) (-3) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((139 * n - 50 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨(11 : ℚ), (-3 : ℚ)⟩ : Kneg2) * ⟨(((11) * n + (-4) * m : ℤ) : ℚ), (((3) * n + (-1) * m : ℤ) : ℚ)⟩ = _
      ext
      · change (11 : ℚ) * ((11) * n + (-4) * m : ℤ) + (-2) * (-3 : ℚ) * ((3) * n + (-1) * m : ℤ) = (139 * n - 50 * m : ℤ)
        push_cast; ring
      · change (11 : ℚ) * ((3) * n + (-1) * m : ℤ) + (-3 : ℚ) * ((11) * n + (-4) * m : ℤ) + 0 * (-3 : ℚ) * ((3) * n + (-1) * m : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg2 ((intKneg2 (11) (-3) * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau139]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨(11) * b - (3) * a, (-1) * a - (-4) * b, ?_⟩
    have hpc : ((intKneg2 (11) (-3) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨(((11) * a + (6) * b : ℤ) : ℚ), (((11) * b - (3) * a : ℤ) : ℚ)⟩ := by
      change (⟨(11 : ℚ), (-3 : ℚ)⟩ : Kneg2) * (c : Kneg2) = _; rw [hab]; ext
      · change (11 : ℚ) * a + (-2) * (-3 : ℚ) * b = ((11) * a + (6) * b : ℤ); push_cast; ring
      · change (11 : ℚ) * b + (-3 : ℚ) * a + 0 * (-3 : ℚ) * b = ((11) * b - (3) * a : ℤ); push_cast; ring
    change _ = ιKneg2 ((intKneg2 (11) (-3) * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau139]
    push_cast; ring

/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/

private def gamma1_139 : SL(2, ℤ) := ⟨!![-1, -4; 3, 11], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaN_139 : SL(2, ℤ) := ⟨!![1, -50; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaJ_139 : SL(2, ℤ) := ⟨!![3, 1; -139, -46], by norm_num [Matrix.det_fin_two_of]⟩

private theorem gammaJ_139_mem : gammaJ_139 ∈ Gamma0 139 := by
  rw [Gamma0_mem]; change ((-139 : ℤ) : ZMod 139) = 0; decide

private theorem piC_139_ne_zero : ((11 : ℂ) + (3 : ℂ) * s2C) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [s2C] at him

private theorem tau139_eq_smul : tau139 = gamma1_139 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau139]
  simp only [gamma1_139, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hd : (3 : ℂ) * s2C + (11 : ℂ) ≠ 0 := by convert piC_139_ne_zero using 1; ring
  rw [div_eq_div_iff (by norm_num) hd]
  have hsq : s2C ^ 2 = -2 := s2C_sq
  linear_combination (3 : ℂ) * hsq

private theorem scale139_smul_tau139 : scaleGL 139 • tau139 = gammaN_139 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau139]
  simp only [gammaN_139, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast; ring

private theorem denom_gamma1_139 :
    denom gamma1_139 tau0Neg2 = ιKneg2 (⟨(11 : ℚ), (3 : ℚ)⟩ : Kneg2) * denom gammaN_139 tau0Neg2 := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_tau0Neg2, ιKneg2_mk]
  simp only [gamma1_139, gammaN_139, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast; ring

private theorem j_tau139 : j tau139 = (8000 : ℂ) := by
  rw [tau139_eq_smul, j_smul_SL2Z, j_tau0Neg2_eq]

private theorem fricke_gammaJ_139 : fricke 139 (gammaJ_139 • tau139) = UpperHalfPlane.J • tau139 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau139]
  simp only [gammaJ_139, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hden1 : (139 : ℂ) * ((3 : ℂ) * ((-50 + s2C) / 139) + (1 : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [s2C] at him
  have hconj : starRingEnd ℂ ((-50 + s2C) / 139) = (-50 - s2C) / 139 := by
    simp [s2C, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring
  rw [hconj]
  have hstep : (-1 : ℂ) / (139 * (((3 : ℂ) * ((-50 + s2C) / 139) + (1 : ℂ)) / ((-139 : ℂ) * ((-50 + s2C) / 139) + (-46 : ℂ)))) =
      -((-(50 : ℂ) - s2C) / 139) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (139 : ℂ) ≠ 0)]
    linear_combination (-(3 : ℂ)) * s2C_sq
  simpa only [neg_div] using hstep

/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/

theorem nonsingular_yK139 : (E139Q⁄Kneg2).toAffine.Nonsingular (⟨(-7 / 4), 0⟩ : Kneg2) (⟨(7 / 8), (3 / 8)⟩ : Kneg2) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def], Or.inr ?_⟩
  intro h; have := congrArg QuadraticAlgebra.im h; simp at this; norm_num [QuadraticAlgebra.norm_def] at this

def yK139 : (E139Q⁄Kneg2).toAffine.Point := .some (⟨(-7 / 4), 0⟩ : Kneg2) (⟨(7 / 8), (3 / 8)⟩ : Kneg2) nonsingular_yK139

private theorem hω_sq_139 : (s2C) ^ 2 = ((-2) : ℂ) + (0 : ℂ) * (s2C) := by
  linear_combination s2C_sq

private theorem hπ4_139 : (ιKneg2 (⟨(11 : ℚ), (3 : ℚ)⟩ : Kneg2)) ^ 4 = (1897 : ℂ) + (13596 : ℂ) * (s2C) := by
  have hK : (⟨(11 : ℚ), (3 : ℚ)⟩ : Kneg2) ^ 4 = ⟨(1897 : ℚ), (13596 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem hπ6_139 : (ιKneg2 (⟨(11 : ℚ), (3 : ℚ)⟩ : Kneg2)) ^ 6 = ((-1599281) : ℂ) + (1525590 : ℂ) * (s2C) := by
  have hK : (⟨(11 : ℚ), (3 : ℚ)⟩ : Kneg2) ^ 6 = ⟨(-1599281 : ℚ), (1525590 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem cm_139_F : F139_fd.form tau139 * ModularForm.E₄ tau139 = ιKneg2 (⟨(120 / 973), (220 / 973)⟩ : Kneg2) * ModularForm.E₆ tau139 := by
  rw [F139_fd_form]; rw [cm_eval_139_F tau139_eq_smul scale139_smul_tau139 denom_gamma1_139 hπ4_139 hπ6_139 hω_sq_139 j_tau139, ιKneg2_mk]
  push_cast; ring

private theorem cm_139_G : G139_fd.form tau139 * ModularForm.E₄ tau139 = ιKneg2 (⟨(-30 / 139), (-55 / 139)⟩ : Kneg2) * ModularForm.E₆ tau139 := by
  rw [G139_fd_form]; rw [cm_eval_139_G tau139_eq_smul scale139_smul_tau139 denom_gamma1_139 hπ4_139 hπ6_139 hω_sq_139 j_tau139, ιKneg2_mk]
  push_cast; ring

private theorem cm_139_phi : phi139MF tau139 * ModularForm.E₄ tau139 = ιKneg2 (⟨(-30 / 973), (-55 / 973)⟩ : Kneg2) * ModularForm.E₆ tau139 := by
  rw [cm_eval_139_phi tau139_eq_smul scale139_smul_tau139 denom_gamma1_139 hπ4_139 hπ6_139 hω_sq_139 j_tau139, ιKneg2_mk]
  push_cast; ring

private theorem cm_139_H : h139MF tau139 = ιKneg2 (⟨(-35376 / 18799333), (49680 / 18799333)⟩ : Kneg2) * ModularForm.E₆ tau139 := by
  rw [cm_eval_139_H tau139_eq_smul scale139_smul_tau139 denom_gamma1_139 hπ4_139 hπ6_139 hω_sq_139 j_tau139, ιKneg2_mk]
  push_cast; ring

private theorem hd_tau139_ne_zero : denom139.d tau139 ≠ 0 := by
  rw [denom139_d]
  have hE6 : ModularForm.E₆ tau139 ≠ 0 := E6_ne_zero_of_j_eq j_tau139 (by norm_num)
  have hfK : (⟨(120 / 973), (220 / 973)⟩ : Kneg2) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this
  have hF_ne : F139_fd.form tau139 ≠ 0 := by
    intro h0; have h := cm_139_F; rw [h0, zero_mul] at h
    exact mul_ne_zero ((map_ne_zero ιKneg2).mpr hfK) hE6 h.symm
  exact div_ne_zero (pow_ne_zero 12 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero 139 (by norm_num) tau139))

private theorem hconj_tau139 :
    conjPointC E139Q (denom139.base.param tau139) =
      (-1 : ℤ) • denom139.base.param tau139 + ratPointC E139Q fricke139_fd.T₀ :=
  hconj_of_fricke_gammaJ denom139 fricke139_fd hd_tau139_ne_zero gammaJ_139 gammaJ_139_mem fricke_gammaJ_139

/-- **Conductor-1 CM `HeckeBaseOne` for `139a1` over `Kneg2`**. -/
def heckeBaseOne139 : HeckeBaseOne denom139 fricke139_fd Kneg2 finrank_Kneg2 :=
  heckeBaseOne_of_wt2_cm_eval (by norm_num : 139 ≠ 2) denom139 fricke139_fd
    F139_fd.form G139_fd.form phi139MF h139MF denom139_d denom139_A
    (U_dom F139_fd.form phi139MF h139MF)
    (mem_closure_U_dom F139_fd.form phi139MF h139MF (by rw [F139_fd_form]; exact qExpansion_F139MF_ne_zero)
      qExpansion_phi139MF_ne_zero qExpansion_h139MF_ne_zero)
    (hU_lift_of_weight_eq (by norm_num : 139 ≠ 2) denom139 cusp139 denom139_base_f
      F139_fd.form G139_fd.form phi139MF h139MF denom139_d hφ_eq_139
      (by rw [F139_fd_form, G139_fd_form]; exact hh_eq_139)
      (by rw [F139_fd_form]; exact qExpansion_F139MF_ne_zero)
      qExpansion_phi139MF_ne_zero qExpansion_h139MF_ne_zero
      (by rw [F139_fd_form]; exact coeff_zero_F139MF)
      (by rw [G139_fd_form]; exact coeff_zero_G139MF_ne_zero)
      (fun τ ↦ by rw [F139_fd_form, G139_fd_form]; exact hweq_139 τ))
    finrank_Kneg2 hdiscr_Kneg2 hCl_Kneg2 H139 H139_mul H139_ne
    ιKneg2 tau0Neg2 tau139 gamma1_139 gammaN_139 tau139_eq_smul scale139_smul_tau139
    (⟨(11 : ℚ), (3 : ℚ)⟩ : Kneg2) denom_gamma1_139
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (8000 : ℚ) j_tau139 (by norm_num) (by norm_num)
    hlat_top_139 hlat_bot_139 hconj_tau139
    (⟨(120 / 973), (220 / 973)⟩ : Kneg2) (⟨(-30 / 139), (-55 / 139)⟩ : Kneg2) (⟨(-30 / 973), (-55 / 973)⟩ : Kneg2) (⟨(-35376 / 18799333), (49680 / 18799333)⟩ : Kneg2)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    cm_139_F cm_139_G cm_139_phi cm_139_H
    (⟨(-7 / 4), 0⟩ : Kneg2) (⟨(7 / 8), (3 / 8)⟩ : Kneg2) nonsingular_yK139
    (by simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])
    (by simp only [sq, WeierstrassCurve.baseChange, map_a₁, map_a₃]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])

@[simp] theorem heckeBaseOne139_yK : heckeBaseOne139.yK = yK139 := rfl

end TauTrack.Level139
