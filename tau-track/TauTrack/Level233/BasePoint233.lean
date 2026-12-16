/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Instance233
import TauTrack.Level233.BaseCert233
import TauTrack.HeegnerDenom.SingularModuli
import TauTrack.HeegnerBridge.Instances.SplitNeg2

/-!
# Conductor-1 CM base point `yK233` and `heckeBaseOne233` for `233a1` over `Kneg2`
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

namespace TauTrack.Level233

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/

def H233 : HeegnerPrime Kneg2 233 :=
  heegnerPrime_Kneg2_of_split prime_233 (-15) (2) (by norm_num) (by norm_num)
theorem H233_mul : H233.𝔫 * H233.𝔫' = Ideal.span {(233 : 𝓞 Kneg2)} :=
  heegnerPrime_Kneg2_mul prime_233 (-15) (2) (by norm_num) (by norm_num)
theorem H233_ne : H233.𝔫 ≠ H233.𝔫' :=
  heegnerPrime_Kneg2_ne prime_233 (by norm_num) (-15) (2) (by norm_num) (by norm_num)

def tau233 : ℍ :=
  ⟨(-109 + s2C) / 233, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
@[simp] theorem coe_tau233 : (tau233 : ℂ) = (-109 + s2C) / 233 := rfl

theorem hlat_top_233 :
    ((scaleGL 233 • tau233).periodPair.lattice : Set ℂ) =
      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 109 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 109 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau233]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 109 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2); rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau233]
    push_cast; ring

theorem hlat_bot_233 :
    (((Units.mk0 (233 : ℂ) (by norm_num)) • tau233.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H233.𝔫' : Set (𝓞 Kneg2))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 := ⟨⟨(((-15) * n + (7) * m : ℤ) : ℚ), (((2) * n + (-1) * m : ℤ) : ℚ)⟩,
      isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(intKneg2 (-15) (-2) * c : 𝓞 Kneg2),
      ⟨intKneg2 (-15) (-2) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((intKneg2 (-15) (-2) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((233 * n - 109 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨(-15 : ℚ), (-2 : ℚ)⟩ : Kneg2) * ⟨(((-15) * n + (7) * m : ℤ) : ℚ), (((2) * n + (-1) * m : ℤ) : ℚ)⟩ = _
      ext
      · change (-15 : ℚ) * ((-15) * n + (7) * m : ℤ) + (-2) * (-2 : ℚ) * ((2) * n + (-1) * m : ℤ) = (233 * n - 109 * m : ℤ)
        push_cast; ring
      · change (-15 : ℚ) * ((2) * n + (-1) * m : ℤ) + (-2 : ℚ) * ((-15) * n + (7) * m : ℤ) + 0 * (-2 : ℚ) * ((2) * n + (-1) * m : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg2 ((intKneg2 (-15) (-2) * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau233]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨(-15) * b - (2) * a, (-1) * a - (7) * b, ?_⟩
    have hpc : ((intKneg2 (-15) (-2) * c : 𝓞 Kneg2) : Kneg2) =
        ⟨(((-15) * a + (4) * b : ℤ) : ℚ), (((-15) * b - (2) * a : ℤ) : ℚ)⟩ := by
      change (⟨(-15 : ℚ), (-2 : ℚ)⟩ : Kneg2) * (c : Kneg2) = _; rw [hab]; ext
      · change (-15 : ℚ) * a + (-2) * (-2 : ℚ) * b = ((-15) * a + (4) * b : ℤ); push_cast; ring
      · change (-15 : ℚ) * b + (-2 : ℚ) * a + 0 * (-2 : ℚ) * b = ((-15) * b - (2) * a : ℤ); push_cast; ring
    change _ = ιKneg2 ((intKneg2 (-15) (-2) * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau233]
    push_cast; ring

/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/

private def gamma1_233 : SL(2, ℤ) := ⟨!![-1, 7; 2, -15], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaN_233 : SL(2, ℤ) := ⟨!![1, -109; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaJ_233 : SL(2, ℤ) := ⟨!![2, 1; -233, -116], by norm_num [Matrix.det_fin_two_of]⟩

private theorem gammaJ_233_mem : gammaJ_233 ∈ Gamma0 233 := by
  rw [Gamma0_mem]; change ((-233 : ℤ) : ZMod 233) = 0; decide

private theorem piC_233_ne_zero : ((-15 : ℂ) + (2 : ℂ) * s2C) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [s2C] at him

private theorem tau233_eq_smul : tau233 = gamma1_233 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau233]
  simp only [gamma1_233, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hd : (2 : ℂ) * s2C + (-15 : ℂ) ≠ 0 := by convert piC_233_ne_zero using 1; ring
  rw [div_eq_div_iff (by norm_num) hd]
  have hsq : s2C ^ 2 = -2 := s2C_sq
  linear_combination (2 : ℂ) * hsq

private theorem scale233_smul_tau233 : scaleGL 233 • tau233 = gammaN_233 • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau233]
  simp only [gammaN_233, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast; ring

private theorem denom_gamma1_233 :
    denom gamma1_233 tau0Neg2 = ιKneg2 (⟨(-15 : ℚ), (2 : ℚ)⟩ : Kneg2) * denom gammaN_233 tau0Neg2 := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_tau0Neg2, ιKneg2_mk]
  simp only [gamma1_233, gammaN_233, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast; ring

private theorem j_tau233 : j tau233 = (8000 : ℂ) := by
  rw [tau233_eq_smul, j_smul_SL2Z, j_tau0Neg2_eq]

private theorem fricke_gammaJ_233 : fricke 233 (gammaJ_233 • tau233) = UpperHalfPlane.J • tau233 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau233]
  simp only [gammaJ_233, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hden1 : (233 : ℂ) * ((2 : ℂ) * ((-109 + s2C) / 233) + (1 : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [s2C] at him
  have hconj : starRingEnd ℂ ((-109 + s2C) / 233) = (-109 - s2C) / 233 := by
    simp [s2C, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring
  rw [hconj]
  have hstep : (-1 : ℂ) / (233 * (((2 : ℂ) * ((-109 + s2C) / 233) + (1 : ℂ)) / ((-233 : ℂ) * ((-109 + s2C) / 233) + (-116 : ℂ)))) =
      -((-(109 : ℂ) - s2C) / 233) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (233 : ℂ) ≠ 0)]
    linear_combination (-(2 : ℂ)) * s2C_sq
  simpa only [neg_div] using hstep

/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/

theorem nonsingular_yK233 : (E233Q⁄Kneg2).toAffine.Nonsingular (⟨(1 / 2), (-1 / 2)⟩ : Kneg2) (⟨(7 / 2), (-1 / 4)⟩ : Kneg2) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def], Or.inr ?_⟩
  intro h; have := congrArg QuadraticAlgebra.re h; simp at this; norm_num [QuadraticAlgebra.norm_def] at this

def yK233 : (E233Q⁄Kneg2).toAffine.Point := .some (⟨(1 / 2), (-1 / 2)⟩ : Kneg2) (⟨(7 / 2), (-1 / 4)⟩ : Kneg2) nonsingular_yK233

private theorem hω_sq_233 : (s2C) ^ 2 = ((-2) : ℂ) + (0 : ℂ) * (s2C) := by
  linear_combination s2C_sq

private theorem hπ4_233 : (ιKneg2 (⟨(-15 : ℚ), (2 : ℚ)⟩ : Kneg2)) ^ 4 = (39889 : ℂ) + ((-26040) : ℂ) * (s2C) := by
  have hK : (⟨(-15 : ℚ), (2 : ℚ)⟩ : Kneg2) ^ 4 = ⟨(39889 : ℚ), (-26040 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem hπ6_233 : (ιKneg2 (⟨(-15 : ℚ), (2 : ℚ)⟩ : Kneg2)) ^ 6 = (5531113 : ℂ) + ((-8044020) : ℂ) * (s2C) := by
  have hK : (⟨(-15 : ℚ), (2 : ℚ)⟩ : Kneg2) ^ 6 = ⟨(5531113 : ℚ), (-8044020 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg2_mk]; push_cast; ring

private theorem cm_233_F : F233_fd.form tau233 = ιKneg2 (⟨(11435152511451331152 / 271445), (206411922831998902032 / 271445)⟩ : Kneg2) * ModularForm.E₄ tau233 := by
  rw [F233_fd_form]; rw [cm_eval_233_F tau233_eq_smul scale233_smul_tau233 denom_gamma1_233 hπ4_233 hπ6_233 hω_sq_233 j_tau233, ιKneg2_mk]
  push_cast; ring

private theorem cm_233_G : G233_fd.form tau233 = ιKneg2 (⟨(212129499087724567608 / 271445), (19497677032054757088 / 54289)⟩ : Kneg2) * ModularForm.E₄ tau233 := by
  rw [G233_fd_form]; rw [cm_eval_233_G tau233_eq_smul scale233_smul_tau233 denom_gamma1_233 hπ4_233 hπ6_233 hω_sq_233 j_tau233, ιKneg2_mk]
  push_cast; ring

private theorem cm_233_phi : phi233MF tau233 * ModularForm.E₄ tau233 = ιKneg2 (⟨(50 / 1631), (-375 / 3262)⟩ : Kneg2) * ModularForm.E₆ tau233 := by
  rw [cm_eval_233_phi tau233_eq_smul scale233_smul_tau233 denom_gamma1_233 hπ4_233 hπ6_233 hω_sq_233 j_tau233, ιKneg2_mk]
  push_cast; ring

private theorem cm_233_H : h233MF tau233 = ιKneg2 (⟨(168596558411845043331340640662059835776 / 2947295521), (1519303590382964063919112029209898246624 / 2947295521)⟩ : Kneg2) * (ModularForm.E₄ tau233 * ModularForm.E₆ tau233) := by
  rw [cm_eval_233_H tau233_eq_smul scale233_smul_tau233 denom_gamma1_233 hπ4_233 hπ6_233 hω_sq_233 j_tau233, ιKneg2_mk]
  push_cast; ring

private theorem hd_tau233_ne_zero : denom233.d tau233 ≠ 0 := by
  rw [denom233_d]
  have hE4 : ModularForm.E₄ tau233 ≠ 0 := E4_ne_zero_of_j_eq j_tau233 (by norm_num)
  have hfK : (⟨(11435152511451331152 / 271445), (206411922831998902032 / 271445)⟩ : Kneg2) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this
  have hF_ne : F233_fd.form tau233 ≠ 0 := by
    rw [cm_233_F]; exact mul_ne_zero ((map_ne_zero ιKneg2).mpr hfK) hE4
  exact div_ne_zero (pow_ne_zero 6 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero 233 (by norm_num) tau233))

private theorem hconj_tau233 :
    conjPointC E233Q (denom233.base.param tau233) =
      (-1 : ℤ) • denom233.base.param tau233 + ratPointC E233Q fricke233_fd.T₀ :=
  hconj_of_fricke_gammaJ denom233 fricke233_fd hd_tau233_ne_zero gammaJ_233 gammaJ_233_mem fricke_gammaJ_233

/-- **Conductor-1 CM `HeckeBaseOne` for `233a1` over `Kneg2`**. -/
def heckeBaseOne233 : HeckeBaseOne denom233 fricke233_fd Kneg2 finrank_Kneg2 :=
  heckeBaseOne_of_wt4_cm_eval (by norm_num : 233 ≠ 2) denom233 fricke233_fd
    F233_fd.form G233_fd.form phi233MF h233MF denom233_d denom233_A
    (U_dom F233_fd.form phi233MF h233MF)
    (mem_closure_U_dom F233_fd.form phi233MF h233MF (by rw [F233_fd_form]; exact qExpansion_F233MF_ne_zero)
      qExpansion_phi233MF_ne_zero qExpansion_h233MF_ne_zero)
    (hU_lift_of_weight_eq (by norm_num : 233 ≠ 2) denom233 cusp233 denom233_base_f
      F233_fd.form G233_fd.form phi233MF h233MF denom233_d hφ_eq_233
      (by rw [F233_fd_form, G233_fd_form]; exact hh_eq_233)
      (by rw [F233_fd_form]; exact qExpansion_F233MF_ne_zero)
      qExpansion_phi233MF_ne_zero qExpansion_h233MF_ne_zero
      (by rw [F233_fd_form]; exact coeff_zero_F233MF)
      (by rw [G233_fd_form]; exact coeff_zero_G233MF_ne_zero)
      (fun τ ↦ by rw [F233_fd_form, G233_fd_form]; exact hweq_233 τ))
    finrank_Kneg2 hdiscr_Kneg2 hCl_Kneg2 H233 H233_mul H233_ne
    ιKneg2 tau0Neg2 tau233 gamma1_233 gammaN_233 tau233_eq_smul scale233_smul_tau233
    (⟨(-15 : ℚ), (2 : ℚ)⟩ : Kneg2) denom_gamma1_233
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (8000 : ℚ) j_tau233 (by norm_num) (by norm_num)
    hlat_top_233 hlat_bot_233 hconj_tau233
    (⟨(11435152511451331152 / 271445), (206411922831998902032 / 271445)⟩ : Kneg2) (⟨(212129499087724567608 / 271445), (19497677032054757088 / 54289)⟩ : Kneg2) (⟨(50 / 1631), (-375 / 3262)⟩ : Kneg2) (⟨(168596558411845043331340640662059835776 / 2947295521), (1519303590382964063919112029209898246624 / 2947295521)⟩ : Kneg2)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    cm_233_F cm_233_G cm_233_phi cm_233_H
    (⟨(1 / 2), (-1 / 2)⟩ : Kneg2) (⟨(7 / 2), (-1 / 4)⟩ : Kneg2) nonsingular_yK233
    (by simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])
    (by simp only [sq, WeierstrassCurve.baseChange, map_a₁, map_a₃]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])

@[simp] theorem heckeBaseOne233_yK : heckeBaseOne233.yK = yK233 := rfl

end TauTrack.Level233
