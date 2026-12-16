/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Instance353
import TauTrack.Level353.BaseCert353
import TauTrack.HeegnerDenom.SingularModuli
import TauTrack.HeegnerBridge.Instances.SplitNeg2

/-!
# Conductor-1 CM base point `yK353` and `heckeBaseOne353` for `353a1` over `Kneg2`
-/

open UpperHalfPlane hiding I
open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve
open CongruenceSubgroup ModularForm
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.HeegnerDenom.CmIdealFourteen
open TauTrack.Kolyvagin TauTrack.PeriodBridge TauTrack.PrimeLevel
open scoped MatrixGroups PeriodPair Real NumberField

namespace TauTrack.Level353

noncomputable section

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
private theorem fact_prime_bp_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_bp_353

/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/

def H353 : HeegnerPrime Kneg2 353 := heegnerPrime_Kneg2_of_split prime_353 (15) (8) (by norm_num) (by norm_num)
theorem H353_mul : H353.𝔫 * H353.𝔫' = Ideal.span {(353 : 𝓞 Kneg2)} := heegnerPrime_Kneg2_mul prime_353 (15) (8) (by norm_num) (by norm_num)
theorem H353_ne : H353.𝔫 ≠ H353.𝔫' := heegnerPrime_Kneg2_ne prime_353 (by norm_num) (15) (8) (by norm_num) (by norm_num)

def tau353 : ℍ := ⟨(-46 + s2C) / 353, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
@[simp] theorem coe_tau353 : (tau353 : ℂ) = (-46 + s2C) / 353 := rfl

theorem hlat_top_353 :
    ((scaleGL 353 • tau353).periodPair.lattice : Set ℂ) = ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 46 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 46 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau353]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 46 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2); rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau353]
    push_cast; ring

theorem hlat_bot_353 :
    (((Units.mk0 (353 : ℂ) (by norm_num)) • tau353.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H353.𝔫' : Set (𝓞 Kneg2))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 := ⟨⟨(((15) * n + (-2) * m : ℤ) : ℚ), (((8) * n + (-1) * m : ℤ) : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(intKneg2 (15) (-8) * c : 𝓞 Kneg2),
      ⟨intKneg2 (15) (-8) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((intKneg2 (15) (-8) * c : 𝓞 Kneg2) : Kneg2) = ⟨((353 * n - 46 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨(15 : ℚ), (-8 : ℚ)⟩ : Kneg2) * ⟨(((15) * n + (-2) * m : ℤ) : ℚ), (((8) * n + (-1) * m : ℤ) : ℚ)⟩ = _
      ext
      · change (15 : ℚ) * ((15) * n + (-2) * m : ℤ) + (-2) * (-8 : ℚ) * ((8) * n + (-1) * m : ℤ) = (353 * n - 46 * m : ℤ); push_cast; ring
      · change (15 : ℚ) * ((8) * n + (-1) * m : ℤ) + (-8 : ℚ) * ((15) * n + (-2) * m : ℤ) + (0) * (-8 : ℚ) * ((8) * n + (-1) * m : ℤ) = (m : ℤ); push_cast; ring
    change ιKneg2 ((intKneg2 (15) (-8) * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau353]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨(-8) * a + (15) * b, (-1) * a + (2) * b, ?_⟩
    have hpc : ((intKneg2 (15) (-8) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨(((15) * a + (16) * b : ℤ) : ℚ), (((-8) * a + (15) * b : ℤ) : ℚ)⟩ := by
      change (⟨(15 : ℚ), (-8 : ℚ)⟩ : Kneg2) * (c : Kneg2) = _; rw [hab]; ext
      · change (15 : ℚ) * a + (-2) * (-8 : ℚ) * b = ((15) * a + (16) * b : ℤ); push_cast; ring
      · change (15 : ℚ) * b + (-8 : ℚ) * a + (0) * (-8 : ℚ) * b = ((-8) * a + (15) * b : ℤ); push_cast; ring
    change _ = ιKneg2 ((intKneg2 (15) (-8) * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau353]
    push_cast; ring

/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/

private def gamma1_353 : SL(2, ℤ) := ⟨!![-1, -2; 8, 15], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaN_353 : SL(2, ℤ) := ⟨!![1, -46; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaJ_353 : SL(2, ℤ) := ⟨!![8, 1; -353, -44], by norm_num [Matrix.det_fin_two_of]⟩

private theorem gammaJ_353_mem : gammaJ_353 ∈ Gamma0 353 := by
  rw [Gamma0_mem]; change ((-353 : ℤ) : ZMod 353) = 0; decide

private theorem piC_353_ne_zero : ((15 : ℂ) + (8 : ℂ) * (s2C)) ≠ 0 := by
  intro h; have him := congrArg Complex.im h; simp [s2C] at him

private theorem tau353_eq_smul : tau353 = gamma1_353 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau353]
  simp only [gamma1_353, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hd : (8 : ℂ) * (s2C) + (15 : ℂ) ≠ 0 := by convert piC_353_ne_zero using 1; ring
  rw [div_eq_div_iff (by norm_num) hd]
  linear_combination (8 : ℂ) * (1 : ℂ) * s2C_sq

private theorem scale353_smul_tau353 : scaleGL 353 • tau353 = gammaN_353 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau353]
  simp only [gammaN_353, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast; ring

private theorem denom_gamma1_353 :
    denom gamma1_353 tau0Neg2 = ιKneg2 (⟨(15 : ℚ), (8 : ℚ)⟩ : Kneg2) * denom gammaN_353 tau0Neg2 := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_tau0Neg2, ιKneg2_mk]
  simp only [gamma1_353, gammaN_353, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast; ring

private theorem j_tau353 : j tau353 = (8000 : ℂ) := by
  rw [tau353_eq_smul, j_smul_SL2Z, j_tau0Neg2_eq]

private theorem fricke_gammaJ_353 : fricke 353 (gammaJ_353 • tau353) = UpperHalfPlane.J • tau353 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau353]
  simp only [gammaJ_353, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hden1 : (353 : ℂ) * ((8 : ℂ) * ((-46 + s2C) / 353) + (1 : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [s2C] at him
  have hconj : starRingEnd ℂ ((-46 + s2C) / 353) = (-46 - s2C) / 353 := by
    simp [s2C, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring
  rw [hconj]
  have hstep : (-1 : ℂ) / (353 * (((8 : ℂ) * ((-46 + s2C) / 353) + (1 : ℂ)) / ((-353 : ℂ) * ((-46 + s2C) / 353) + (-44 : ℂ)))) =
      -((-(46 : ℂ) - s2C) / 353) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (353 : ℂ) ≠ 0)]
    linear_combination (-(8 : ℂ)) * s2C_sq
  simpa only [neg_div] using hstep

/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/

theorem nonsingular_yK353 : (E353Q⁄Kneg2).toAffine.Nonsingular (⟨(8 / 1089), (-1528 / 1089)⟩ : Kneg2) (⟨(-18677 / 35937), (31324 / 35937)⟩ : Kneg2) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def], Or.inr ?_⟩
  intro h; have := congrArg QuadraticAlgebra.re h; simp at this; norm_num [QuadraticAlgebra.norm_def] at this

def yK353 : (E353Q⁄Kneg2).toAffine.Point := .some (⟨(8 / 1089), (-1528 / 1089)⟩ : Kneg2) (⟨(-18677 / 35937), (31324 / 35937)⟩ : Kneg2) nonsingular_yK353

private theorem hω_sq_353 : (s2C) ^ 2 = ((-2) : ℂ) + (0 : ℂ) * (s2C) := by
  linear_combination s2C_sq

private theorem hπ4_353 : (ιKneg2 (⟨(15 : ℚ), (8 : ℚ)⟩ : Kneg2)) ^ 4 = ((-105791) : ℂ) + (46560 : ℂ) * (s2C) := by
  have hK : (⟨(15 : ℚ), (8 : ℚ)⟩ : Kneg2) ^ 4 = ⟨(-105791 : ℚ), (46560 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem hπ6_353 : (ιKneg2 (⟨(15 : ℚ), (8 : ℚ)⟩ : Kneg2)) ^ 6 = ((-32610527) : ℂ) + ((-20873520) : ℂ) * (s2C) := by
  have hK : (⟨(15 : ℚ), (8 : ℚ)⟩ : Kneg2) ^ 6 = ⟨(-32610527 : ℚ), (-20873520 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem cm_353_phi : phi353MF tau353 * ModularForm.E₄ tau353 = ιKneg2 (⟨(-160 / 2471), (-150 / 2471)⟩ : Kneg2) * ModularForm.E₆ tau353 := by
  rw [cm_eval_353_phi tau353_eq_smul scale353_smul_tau353 denom_gamma1_353 hπ4_353 hπ6_353 hω_sq_353 j_tau353, ιKneg2_mk]; push_cast; ring

private theorem cm_353_D : D353MF tau353 = ιKneg2 (⟨(-30118628799 / 623045), (54183278169 / 623045)⟩ : Kneg2) * ModularForm.E₄ tau353 := by
  rw [cm_eval_353_F tau353_eq_smul scale353_smul_tau353 denom_gamma1_353 hπ4_353 hπ6_353 hω_sq_353 j_tau353, ιKneg2_mk]; push_cast; ring
private theorem cm_353_A : A353MF tau353 = ιKneg2 (⟨(151830256248 / 623045), (42658155216 / 623045)⟩ : Kneg2) * ModularForm.E₄ tau353 := by
  rw [cm_eval_353_G tau353_eq_smul scale353_smul_tau353 denom_gamma1_353 hπ4_353 hπ6_353 hω_sq_353 j_tau353, ιKneg2_mk]; push_cast; ring
private theorem cm_353_H : h353MF tau353 = ιKneg2 (⟨(-190115762735485440216 / 543459100835), (-55459835075744948178 / 77637014405)⟩ : Kneg2) * (ModularForm.E₄ tau353 * ModularForm.E₆ tau353) := by
  rw [cm_eval_353_h tau353_eq_smul scale353_smul_tau353 denom_gamma1_353 hπ4_353 hπ6_353 hω_sq_353 j_tau353, ιKneg2_mk]; push_cast; ring

private theorem hd_tau353_ne_zero : denom353.d tau353 ≠ 0 := by
  rw [denom353_d]
  have hE4 : ModularForm.E₄ tau353 ≠ 0 := E4_ne_zero_of_j_eq j_tau353 (by norm_num)
  have hfK : (⟨(-30118628799 / 623045), (54183278169 / 623045)⟩ : Kneg2) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this
  have hF_ne : D353MF tau353 ≠ 0 := by rw [cm_353_D]; exact mul_ne_zero ((map_ne_zero ιKneg2).mpr hfK) hE4
  exact div_ne_zero (pow_ne_zero 6 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero 353 (by norm_num) tau353))

private theorem hconj_tau353 :
    conjPointC E353Q (denom353.base.param tau353) =
      (-1 : ℤ) • denom353.base.param tau353 + ratPointC E353Q fricke353.T₀ :=
  hconj_of_fricke_gammaJ denom353 fricke353 hd_tau353_ne_zero gammaJ_353 gammaJ_353_mem fricke_gammaJ_353

def heckeBaseOne353 : HeckeBaseOne denom353 fricke353 Kneg2 finrank_Kneg2 :=
  heckeBaseOne_of_wt4_cm_eval (by norm_num : 353 ≠ 2) denom353 fricke353
    D353MF A353MF phi353MF h353MF denom353_d denom353_A
    (U_dom D353MF phi353MF h353MF)
    (mem_closure_U_dom D353MF phi353MF h353MF qExpansion_F353MF_ne_zero qExpansion_phi353MF_ne_zero qExpansion_h353MF_ne_zero)
    (hU_lift_of_weight_eq (by norm_num : 353 ≠ 2) denom353 cusp353 denom353_base_f
      D353MF A353MF phi353MF h353MF denom353_d hφ_eq_353 hh_eq_353
      qExpansion_F353MF_ne_zero qExpansion_phi353MF_ne_zero qExpansion_h353MF_ne_zero
      coeff_zero_F353MF coeff_zero_A353MF_ne_zero hweq_353)
    finrank_Kneg2 hdiscr_Kneg2 hCl_Kneg2 H353 H353_mul H353_ne
    ιKneg2 tau0Neg2 tau353 gamma1_353 gammaN_353 tau353_eq_smul scale353_smul_tau353
    (⟨(15 : ℚ), (8 : ℚ)⟩ : Kneg2) denom_gamma1_353
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (8000 : ℚ) j_tau353 (by norm_num) (by norm_num)
    hlat_top_353 hlat_bot_353 hconj_tau353
    (⟨(-30118628799 / 623045), (54183278169 / 623045)⟩ : Kneg2) (⟨(151830256248 / 623045), (42658155216 / 623045)⟩ : Kneg2) (⟨(-160 / 2471), (-150 / 2471)⟩ : Kneg2) (⟨(-190115762735485440216 / 543459100835), (-55459835075744948178 / 77637014405)⟩ : Kneg2)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    cm_353_D cm_353_A cm_353_phi cm_353_H
    (⟨(8 / 1089), (-1528 / 1089)⟩ : Kneg2) (⟨(-18677 / 35937), (31324 / 35937)⟩ : Kneg2) nonsingular_yK353
    (by simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])
    (by simp only [pow_succ, pow_zero, one_mul, WeierstrassCurve.baseChange, map_a₁, map_a₃]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])

@[simp] theorem heckeBaseOne353_yK : heckeBaseOne353.yK = yK353 := rfl

end

end TauTrack.Level353
