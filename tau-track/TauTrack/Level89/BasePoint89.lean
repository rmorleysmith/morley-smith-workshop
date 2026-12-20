/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Instance89
public import TauTrack.Level89.BaseCert89
public import TauTrack.HeegnerDenom.SingularModuli
public import TauTrack.HeegnerBridge.Instances.SplitNeg2

/-!
# Conductor-1 CM base point `yK89` and `heckeBaseOne89` for `89b1` over `Kneg2`
-/

@[expose] public section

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

namespace TauTrack.Level89

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/

def H89 : HeegnerPrime Kneg2 89 :=
  heegnerPrime_Kneg2_of_split prime_89 (-9) (2) (by norm_num) (by norm_num)
theorem H89_mul : H89.𝔫 * H89.𝔫' = Ideal.span {(89 : 𝓞 Kneg2)} :=
  heegnerPrime_Kneg2_mul prime_89 (-9) (2) (by norm_num) (by norm_num)
theorem H89_ne : H89.𝔫 ≠ H89.𝔫' :=
  heegnerPrime_Kneg2_ne prime_89 (by norm_num) (-9) (2) (by norm_num) (by norm_num)

def tau89 : ℍ :=
  ⟨(-40 + s2C) / 89, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
@[simp] theorem coe_tau89 : (tau89 : ℂ) = (-40 + s2C) / 89 := rfl

theorem hlat_top_89 :
    ((scaleGL 89 • tau89).periodPair.lattice : Set ℂ) =
      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 40 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 40 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau89]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 40 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2); rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau89]
    push_cast; ring

theorem hlat_bot_89 :
    (((Units.mk0 (89 : ℂ) (by norm_num)) • tau89.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H89.𝔫' : Set (𝓞 Kneg2))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 := ⟨⟨(((-9) * n + (4) * m : ℤ) : ℚ), (((2) * n + (-1) * m : ℤ) : ℚ)⟩,
      isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(intKneg2 (-9) (-2) * c : 𝓞 Kneg2),
      ⟨intKneg2 (-9) (-2) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((intKneg2 (-9) (-2) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((89 * n - 40 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨(-9 : ℚ), (-2 : ℚ)⟩ : Kneg2) * ⟨(((-9) * n + (4) * m : ℤ) : ℚ), (((2) * n + (-1) * m : ℤ) : ℚ)⟩ = _
      ext
      · change (-9 : ℚ) * ((-9) * n + (4) * m : ℤ) + (-2) * (-2 : ℚ) * ((2) * n + (-1) * m : ℤ) = (89 * n - 40 * m : ℤ)
        push_cast; ring
      · change (-9 : ℚ) * ((2) * n + (-1) * m : ℤ) + (-2 : ℚ) * ((-9) * n + (4) * m : ℤ) + 0 * (-2 : ℚ) * ((2) * n + (-1) * m : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg2 ((intKneg2 (-9) (-2) * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau89]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨(-9) * b - (2) * a, (-1) * a - (4) * b, ?_⟩
    have hpc : ((intKneg2 (-9) (-2) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨(((-9) * a + (4) * b : ℤ) : ℚ), (((-9) * b - (2) * a : ℤ) : ℚ)⟩ := by
      change (⟨(-9 : ℚ), (-2 : ℚ)⟩ : Kneg2) * (c : Kneg2) = _; rw [hab]; ext
      · change (-9 : ℚ) * a + (-2) * (-2 : ℚ) * b = ((-9) * a + (4) * b : ℤ); push_cast; ring
      · change (-9 : ℚ) * b + (-2 : ℚ) * a + 0 * (-2 : ℚ) * b = ((-9) * b - (2) * a : ℤ); push_cast; ring
    change _ = ιKneg2 ((intKneg2 (-9) (-2) * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau89]
    push_cast; ring

/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/

private def gamma1_89 : SL(2, ℤ) := ⟨!![-1, 4; 2, -9], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaN_89 : SL(2, ℤ) := ⟨!![1, -40; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaJ_89 : SL(2, ℤ) := ⟨!![2, 1; -89, -44], by norm_num [Matrix.det_fin_two_of]⟩

private theorem gammaJ_89_mem : gammaJ_89 ∈ Gamma0 89 := by
  rw [Gamma0_mem]; change ((-89 : ℤ) : ZMod 89) = 0; decide

private theorem piC_89_ne_zero : ((-9 : ℂ) + (2 : ℂ) * s2C) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [s2C] at him

private theorem tau89_eq_smul : tau89 = gamma1_89 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau89]
  simp only [gamma1_89, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hd : (2 : ℂ) * s2C + (-9 : ℂ) ≠ 0 := by convert piC_89_ne_zero using 1; ring
  rw [div_eq_div_iff (by norm_num) hd]
  have hsq : s2C ^ 2 = -2 := s2C_sq
  linear_combination (2 : ℂ) * hsq

private theorem scale89_smul_tau89 : scaleGL 89 • tau89 = gammaN_89 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau89]
  simp only [gammaN_89, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast; ring

private theorem denom_gamma1_89 :
    denom gamma1_89 tau0Neg2 = ιKneg2 (⟨(-9 : ℚ), (2 : ℚ)⟩ : Kneg2) * denom gammaN_89 tau0Neg2 := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_tau0Neg2, ιKneg2_mk]
  simp only [gamma1_89, gammaN_89, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast; ring

private theorem j_tau89 : j tau89 = (8000 : ℂ) := by
  rw [tau89_eq_smul, j_smul_SL2Z, j_tau0Neg2_eq]

private theorem fricke_gammaJ_89 : fricke 89 (gammaJ_89 • tau89) = UpperHalfPlane.J • tau89 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau89]
  simp only [gammaJ_89, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hden1 : (89 : ℂ) * ((2 : ℂ) * ((-40 + s2C) / 89) + (1 : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [s2C] at him
  have hconj : starRingEnd ℂ ((-40 + s2C) / 89) = (-40 - s2C) / 89 := by
    simp [s2C, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring
  rw [hconj]
  have hstep : (-1 : ℂ) / (89 * (((2 : ℂ) * ((-40 + s2C) / 89) + (1 : ℂ)) / ((-89 : ℂ) * ((-40 + s2C) / 89) + (-44 : ℂ)))) =
      -((-(40 : ℂ) - s2C) / 89) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (89 : ℂ) ≠ 0)]
    linear_combination (-(2 : ℂ)) * s2C_sq
  simpa only [neg_div] using hstep

/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/

theorem nonsingular_yK89 : (E89Q⁄Kneg2).toAffine.Nonsingular (⟨(1 / 18), (-25 / 18)⟩ : Kneg2) (⟨(11 / 27), (25 / 108)⟩ : Kneg2) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num, Or.inr ?_⟩
  intro h; have := congrArg QuadraticAlgebra.re h; simp at this; norm_num at this

def yK89 : (E89Q⁄Kneg2).toAffine.Point := .some (⟨(1 / 18), (-25 / 18)⟩ : Kneg2) (⟨(11 / 27), (25 / 108)⟩ : Kneg2) nonsingular_yK89

private theorem hω_sq_89 : (s2C) ^ 2 = ((-2) : ℂ) + (0 : ℂ) * (s2C) := by
  linear_combination s2C_sq

private theorem hπ4_89 : (ιKneg2 (⟨(-9 : ℚ), (2 : ℚ)⟩ : Kneg2)) ^ 4 = (2737 : ℂ) + ((-5256) : ℂ) * (s2C) := by
  have hK : (⟨(-9 : ℚ), (2 : ℚ)⟩ : Kneg2) ^ 4 = ⟨(2737 : ℚ), (-5256 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem hπ6_89 : (ιKneg2 (⟨(-9 : ℚ), (2 : ℚ)⟩ : Kneg2)) ^ 6 = ((-178631) : ℂ) + ((-482220) : ℂ) * (s2C) := by
  have hK : (⟨(-9 : ℚ), (2 : ℚ)⟩ : Kneg2) ^ 6 = ⟨(-178631 : ℚ), (-482220 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem cm_89_F : F89_fd.form tau89 = ιKneg2 (⟨(-3820908 / 7921), (-8740428 / 39605)⟩ : Kneg2) * ModularForm.E₄ tau89 := by
  rw [F89_fd_form]; rw [cm_eval_89_F tau89_eq_smul scale89_smul_tau89 denom_gamma1_89 hπ4_89 hπ6_89 hω_sq_89 j_tau89, ιKneg2_mk]
  push_cast; ring

private theorem cm_89_G : G89_fd.form tau89 = ιKneg2 (⟨(-5068066 / 7921), (26048504 / 39605)⟩ : Kneg2) * ModularForm.E₄ tau89 := by
  rw [G89_fd_form]; rw [cm_eval_89_G tau89_eq_smul scale89_smul_tau89 denom_gamma1_89 hπ4_89 hπ6_89 hω_sq_89 j_tau89, ιKneg2_mk]
  push_cast; ring

private theorem cm_89_phi : phi89MF tau89 * ModularForm.E₄ tau89 = ιKneg2 (⟨(10 / 623), (-45 / 1246)⟩ : Kneg2) * ModularForm.E₆ tau89 := by
  rw [cm_eval_89_phi tau89_eq_smul scale89_smul_tau89 denom_gamma1_89 hπ4_89 hπ6_89 hω_sq_89 j_tau89, ιKneg2_mk]
  push_cast; ring

private theorem cm_89_H : h89MF tau89 = ιKneg2 (⟨(13786785623544 / 2195978435), (-2749380091962 / 313711205)⟩ : Kneg2) * (ModularForm.E₄ tau89 * ModularForm.E₆ tau89) := by
  rw [cm_eval_89_H tau89_eq_smul scale89_smul_tau89 denom_gamma1_89 hπ4_89 hπ6_89 hω_sq_89 j_tau89, ιKneg2_mk]
  push_cast; ring

private theorem hd_tau89_ne_zero : denom89.d tau89 ≠ 0 := by
  rw [denom89_d]
  have hE4 : ModularForm.E₄ tau89 ≠ 0 := E4_ne_zero_of_j_eq j_tau89 (by norm_num)
  have hfK : (⟨(-3820908 / 7921), (-8740428 / 39605)⟩ : Kneg2) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this
  have hF_ne : F89_fd.form tau89 ≠ 0 := by
    rw [cm_89_F]; exact mul_ne_zero ((map_ne_zero ιKneg2).mpr hfK) hE4
  exact div_ne_zero (pow_ne_zero 6 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero 89 (by norm_num) tau89))

private theorem hconj_tau89 :
    conjPointC E89Q (denom89.base.param tau89) =
      (-1 : ℤ) • denom89.base.param tau89 + ratPointC E89Q fricke89_fd.T₀ :=
  hconj_of_fricke_gammaJ denom89 fricke89_fd hd_tau89_ne_zero gammaJ_89 gammaJ_89_mem fricke_gammaJ_89

/-- **Conductor-1 CM `HeckeBaseOne` for `89b1` over `Kneg2`**. -/
def heckeBaseOne89 : HeckeBaseOne denom89 fricke89_fd Kneg2 finrank_Kneg2 :=
  heckeBaseOne_of_wt4_cm_eval (by norm_num : 89 ≠ 2) denom89 fricke89_fd
    F89_fd.form G89_fd.form phi89MF h89MF denom89_d denom89_A
    (U_dom F89_fd.form phi89MF h89MF)
    (mem_closure_U_dom F89_fd.form phi89MF h89MF (by rw [F89_fd_form]; exact qExpansion_F89MF_ne_zero)
      qExpansion_phi89MF_ne_zero qExpansion_h89MF_ne_zero)
    (hU_lift_of_weight_eq (by norm_num : 89 ≠ 2) denom89 cusp89 denom89_base_f
      F89_fd.form G89_fd.form phi89MF h89MF denom89_d hφ_eq_89
      (by rw [F89_fd_form, G89_fd_form]; exact hh_eq_89)
      (by rw [F89_fd_form]; exact qExpansion_F89MF_ne_zero)
      qExpansion_phi89MF_ne_zero qExpansion_h89MF_ne_zero
      (by rw [F89_fd_form]; exact coeff_zero_F89MF)
      (by rw [G89_fd_form]; exact coeff_zero_G89MF_ne_zero)
      (fun τ ↦ by rw [F89_fd_form, G89_fd_form]; exact hweq_89 τ))
    finrank_Kneg2 hdiscr_Kneg2 hCl_Kneg2 H89 H89_mul H89_ne
    ιKneg2 tau0Neg2 tau89 gamma1_89 gammaN_89 tau89_eq_smul scale89_smul_tau89
    (⟨(-9 : ℚ), (2 : ℚ)⟩ : Kneg2) denom_gamma1_89
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (8000 : ℚ) j_tau89 (by norm_num) (by norm_num)
    hlat_top_89 hlat_bot_89 hconj_tau89
    (⟨(-3820908 / 7921), (-8740428 / 39605)⟩ : Kneg2) (⟨(-5068066 / 7921), (26048504 / 39605)⟩ : Kneg2) (⟨(10 / 623), (-45 / 1246)⟩ : Kneg2) (⟨(13786785623544 / 2195978435), (-2749380091962 / 313711205)⟩ : Kneg2)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    cm_89_F cm_89_G cm_89_phi cm_89_H
    (⟨(1 / 18), (-25 / 18)⟩ : Kneg2) (⟨(11 / 27), (25 / 108)⟩ : Kneg2) nonsingular_yK89
    (by ext <;> simp <;> norm_num)
    (by simp only [sq, WeierstrassCurve.baseChange, map_a₁, map_a₃]; ext <;> simp <;> norm_num)

@[simp] theorem heckeBaseOne89_yK : heckeBaseOne89.yK = yK89 := rfl

end TauTrack.Level89
