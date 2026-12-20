/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Instance113
public import TauTrack.Level113.BaseCert113
public import TauTrack.HeegnerDenom.SingularModuli
public import TauTrack.HeegnerDenom.SplitNeg7

/-!
# Conductor-1 CM base point `yK113` and `heckeBaseOne113` for `113a1` over `Kneg7`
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

namespace TauTrack.Level113

attribute [local instance] TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/

def H113 : HeegnerPrime Kneg7 113 :=
  heegnerPrime_Kneg7_of_split prime_113 (3) (-8) (by norm_num) (by norm_num)
theorem H113_mul : H113.𝔫 * H113.𝔫' = Ideal.span {(113 : 𝓞 Kneg7)} :=
  heegnerPrime_Kneg7_mul prime_113 (3) (-8) (by norm_num) (by norm_num)
theorem H113_ne : H113.𝔫 ≠ H113.𝔫' :=
  heegnerPrime_Kneg7_ne prime_113 (by norm_num) (3) (-8) (by norm_num) (by norm_num)

def tau113 : ℍ :=
  ⟨(-85 + s7) / 226, by simp [s7, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]⟩
@[simp] theorem coe_tau113 : (tau113 : ℂ) = (-85 + s7) / 226 := rfl

theorem hlat_top_113 :
    ((scaleGL 113 • tau113).periodPair.lattice : Set ℂ) =
      ιKneg7 '' (Set.range (algebraMap (𝓞 Kneg7) Kneg7)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((-43 * m + n : ℤ) : ℚ), (m : ℚ)⟩ : Kneg7),
      ⟨⟨⟨((-43 * m + n : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg7 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau113]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 43 * b, ?_⟩
    change _ = ιKneg7 (y : Kneg7); rw [hab]
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau113]
    push_cast; ring

theorem hlat_bot_113 :
    (((Units.mk0 (113 : ℂ) (by norm_num)) • tau113.periodPair).lattice : Set ℂ) =
      ιKneg7 '' (algebraMap (𝓞 Kneg7) Kneg7 '' (H113.𝔫' : Set (𝓞 Kneg7))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg7 := ⟨⟨(((3) * n + (-1) * m : ℤ) : ℚ), (((-8) * n + (3) * m : ℤ) : ℚ)⟩,
      isIntegral_mk_int_Kneg7 _ _⟩
    refine ⟨(intKneg7 (-5) (8) * c : 𝓞 Kneg7),
      ⟨intKneg7 (-5) (8) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((intKneg7 (-5) (8) * c : 𝓞 Kneg7) : Kneg7) =
        ⟨((113 * n - 43 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨(-5 : ℚ), (8 : ℚ)⟩ : Kneg7) * ⟨(((3) * n + (-1) * m : ℤ) : ℚ), (((-8) * n + (3) * m : ℤ) : ℚ)⟩ = _
      ext
      · change (-5 : ℚ) * ((3) * n + (-1) * m : ℤ) + (-2) * (8 : ℚ) * ((-8) * n + (3) * m : ℤ) = (113 * n - 43 * m : ℤ)
        push_cast; ring
      · change (-5 : ℚ) * ((-8) * n + (3) * m : ℤ) + (8 : ℚ) * ((3) * n + (-1) * m : ℤ) + 1 * (8 : ℚ) * ((-8) * n + (3) * m : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg7 ((intKneg7 (-5) (8) * c : 𝓞 Kneg7) : Kneg7) = _
    rw [hpc]
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau113]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 c
    refine PeriodPair.mem_lattice.mpr ⟨(3) * b - (-8) * a, (3) * a - (-1) * b, ?_⟩
    have hpc : ((intKneg7 (-5) (8) * c : 𝓞 Kneg7) : Kneg7) =
        ⟨(((-5) * a + (-16) * b : ℤ) : ℚ), (((3) * b - (-8) * a : ℤ) : ℚ)⟩ := by
      change (⟨(-5 : ℚ), (8 : ℚ)⟩ : Kneg7) * (c : Kneg7) = _; rw [hab]; ext
      · change (-5 : ℚ) * a + (-2) * (8 : ℚ) * b = ((-5) * a + (-16) * b : ℤ); push_cast; ring
      · change (-5 : ℚ) * b + (8 : ℚ) * a + 1 * (8 : ℚ) * b = ((3) * b - (-8) * a : ℤ); push_cast; ring
    change _ = ιKneg7 ((intKneg7 (-5) (8) * c : 𝓞 Kneg7) : Kneg7)
    rw [hpc]
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau113]
    push_cast; ring

/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/

private def gamma1_113 : SL(2, ℤ) := ⟨!![3, -1; -8, 3], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaN_113 : SL(2, ℤ) := ⟨!![1, -43; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩
private def gammaJ_113 : SL(2, ℤ) := ⟨!![8, 3; -339, -127], by norm_num [Matrix.det_fin_two_of]⟩

private theorem gammaJ_113_mem : gammaJ_113 ∈ Gamma0 113 := by
  rw [Gamma0_mem]; change ((-339 : ℤ) : ZMod 113) = 0; decide

private theorem piC_113_ne_zero : ((3 : ℂ) + (-8 : ℂ) * ((1 + s7) / 2)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [s7] at him

private theorem tau113_eq_smul : tau113 = gamma1_113 • tau0 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau113]
  simp only [gamma1_113, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hd : (-8 : ℂ) * ((1 + s7) / 2) + (3 : ℂ) ≠ 0 := by convert piC_113_ne_zero using 1; ring
  rw [div_eq_div_iff (by norm_num) hd]
  have hsq : s7 ^ 2 = -7 := s7_sq
  linear_combination (((-8 : ℂ) / 2)) * hsq

private theorem scale113_smul_tau113 : scaleGL 113 • tau113 = gammaN_113 • tau0 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau113]
  simp only [gammaN_113, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast; ring

private theorem denom_gamma1_113 :
    denom gamma1_113 tau0 = ιKneg7 (⟨(3 : ℚ), (-8 : ℚ)⟩ : Kneg7) * denom gammaN_113 tau0 := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_tau0, ιKneg7_mk]
  simp only [gamma1_113, gammaN_113, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast; ring

private theorem j_tau113 : j tau113 = (-3375 : ℂ) := by
  rw [tau113_eq_smul, j_smul_SL2Z, j_tau0_eq]

private theorem fricke_gammaJ_113 : fricke 113 (gammaJ_113 • tau113) = UpperHalfPlane.J • tau113 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau113]
  simp only [gammaJ_113, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hden1 : (113 : ℂ) * ((8 : ℂ) * ((-85 + s7) / 226) + (3 : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [s7] at him
  have hconj : starRingEnd ℂ ((-85 + s7) / 226) = (-85 - s7) / 226 := by
    simp [s7, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring
  rw [hconj]
  have hstep : (-1 : ℂ) / (113 * (((8 : ℂ) * ((-85 + s7) / 226) + (3 : ℂ)) / ((-339 : ℂ) * ((-85 + s7) / 226) + (-127 : ℂ)))) =
      -((-(85 : ℂ) - s7) / 226) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (226 : ℂ) ≠ 0)]
    linear_combination (-(8 : ℂ) / 2) * s7_sq
  simpa only [neg_div] using hstep

/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/

theorem nonsingular_yK113 : (E113Q⁄Kneg7).toAffine.Nonsingular (⟨1, 2⟩ : Kneg7) (⟨(-2), 3⟩ : Kneg7) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num, Or.inr ?_⟩
  intro h; have := congrArg QuadraticAlgebra.re h; simp at this; norm_num at this

def yK113 : (E113Q⁄Kneg7).toAffine.Point := .some (⟨1, 2⟩ : Kneg7) (⟨(-2), 3⟩ : Kneg7) nonsingular_yK113

private theorem hω_sq_113 : (((1 + s7) / 2)) ^ 2 = ((-2) : ℂ) + (1 : ℂ) * (((1 + s7) / 2)) := by
  linear_combination s7_sq / 4

private theorem hπ4_113 : (ιKneg7 (⟨(3 : ℚ), (-8 : ℚ)⟩ : Kneg7)) ^ 4 = (13649 : ℂ) + ((-3552) : ℂ) * (((1 + s7) / 2)) := by
  have hK : (⟨(3 : ℚ), (-8 : ℚ)⟩ : Kneg7) ^ 4 = ⟨(13649 : ℚ), (-3552 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg7_mk]; push_cast; ring

private theorem hπ6_113 : (ιKneg7 (⟨(3 : ℚ), (-8 : ℚ)⟩ : Kneg7)) ^ 6 = ((-1510567) : ℂ) + (584240 : ℂ) * (((1 + s7) / 2)) := by
  have hK : (⟨(3 : ℚ), (-8 : ℚ)⟩ : Kneg7) ^ 6 = ⟨(-1510567 : ℚ), (584240 : ℚ)⟩ := by
    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num
  rw [← map_pow, hK, ιKneg7_mk]; push_cast; ring

private theorem cm_113_F : F113_fd.form tau113 = ιKneg7 (⟨(4727872 / 38307), (-4425148 / 191535)⟩ : Kneg7) * ModularForm.E₄ tau113 := by
  rw [F113_fd_form]; rw [cm_eval_113_F tau113_eq_smul scale113_smul_tau113 denom_gamma1_113 hπ4_113 hπ6_113 hω_sq_113 j_tau113, ιKneg7_mk]
  push_cast; ring

private theorem cm_113_G : G113_fd.form tau113 = ιKneg7 (⟨(13779984 / 63845), (34003276 / 191535)⟩ : Kneg7) * ModularForm.E₄ tau113 := by
  rw [G113_fd_form]; rw [cm_eval_113_G tau113_eq_smul scale113_smul_tau113 denom_gamma1_113 hπ4_113 hπ6_113 hω_sq_113 j_tau113, ιKneg7_mk]
  push_cast; ring

private theorem cm_113_phi : phi113MF tau113 * ModularForm.E₄ tau113 = ιKneg7 (⟨(-90 / 791), (-20 / 2373)⟩ : Kneg7) * ModularForm.E₆ tau113 := by
  rw [cm_eval_113_phi tau113_eq_smul scale113_smul_tau113 denom_gamma1_113 hπ4_113 hπ6_113 hω_sq_113 j_tau113, ιKneg7_mk]
  push_cast; ring

private theorem cm_113_H : h113MF tau113 = ιKneg7 (⟨(-238878122148832 / 154079756145), (-849677544702928 / 154079756145)⟩ : Kneg7) * (ModularForm.E₄ tau113 * ModularForm.E₆ tau113) := by
  rw [cm_eval_113_H tau113_eq_smul scale113_smul_tau113 denom_gamma1_113 hπ4_113 hπ6_113 hω_sq_113 j_tau113, ιKneg7_mk]
  push_cast; ring

private theorem hd_tau113_ne_zero : denom113.d tau113 ≠ 0 := by
  rw [denom113_d]
  have hE4 : ModularForm.E₄ tau113 ≠ 0 := E4_ne_zero_of_j_eq j_tau113 (by norm_num)
  have hfK : (⟨(4727872 / 38307), (-4425148 / 191535)⟩ : Kneg7) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this
  have hF_ne : F113_fd.form tau113 ≠ 0 := by
    rw [cm_113_F]; exact mul_ne_zero ((map_ne_zero ιKneg7).mpr hfK) hE4
  exact div_ne_zero (pow_ne_zero 6 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero 113 (by norm_num) tau113))

private theorem hconj_tau113 :
    conjPointC E113Q (denom113.base.param tau113) =
      (-1 : ℤ) • denom113.base.param tau113 + ratPointC E113Q fricke113_fd.T₀ :=
  hconj_of_fricke_gammaJ denom113 fricke113_fd hd_tau113_ne_zero gammaJ_113 gammaJ_113_mem fricke_gammaJ_113

/-- **Conductor-1 CM `HeckeBaseOne` for `113a1` over `Kneg7`**. -/
def heckeBaseOne113 : HeckeBaseOne denom113 fricke113_fd Kneg7 finrank_Kneg7 :=
  heckeBaseOne_of_wt4_cm_eval (by norm_num : 113 ≠ 2) denom113 fricke113_fd
    F113_fd.form G113_fd.form phi113MF h113MF denom113_d denom113_A
    (U_dom F113_fd.form phi113MF h113MF)
    (mem_closure_U_dom F113_fd.form phi113MF h113MF (by rw [F113_fd_form]; exact qExpansion_F113MF_ne_zero)
      qExpansion_phi113MF_ne_zero qExpansion_h113MF_ne_zero)
    (hU_lift_of_weight_eq (by norm_num : 113 ≠ 2) denom113 cusp113 denom113_base_f
      F113_fd.form G113_fd.form phi113MF h113MF denom113_d hφ_eq_113
      (by rw [F113_fd_form, G113_fd_form]; exact hh_eq_113)
      (by rw [F113_fd_form]; exact qExpansion_F113MF_ne_zero)
      qExpansion_phi113MF_ne_zero qExpansion_h113MF_ne_zero
      (by rw [F113_fd_form]; exact coeff_zero_F113MF)
      (by rw [G113_fd_form]; exact coeff_zero_G113MF_ne_zero)
      (fun τ ↦ by rw [F113_fd_form, G113_fd_form]; exact hweq_113 τ))
    finrank_Kneg7 hdiscr_Kneg7' hCl_Kneg7' H113 H113_mul H113_ne
    ιKneg7 tau0 tau113 gamma1_113 gammaN_113 tau113_eq_smul scale113_smul_tau113
    (⟨(3 : ℚ), (-8 : ℚ)⟩ : Kneg7) denom_gamma1_113
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (-3375 : ℚ) j_tau113 (by norm_num) (by norm_num)
    hlat_top_113 hlat_bot_113 hconj_tau113
    (⟨(4727872 / 38307), (-4425148 / 191535)⟩ : Kneg7) (⟨(13779984 / 63845), (34003276 / 191535)⟩ : Kneg7) (⟨(-90 / 791), (-20 / 2373)⟩ : Kneg7) (⟨(-238878122148832 / 154079756145), (-849677544702928 / 154079756145)⟩ : Kneg7)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    (by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this)
    cm_113_F cm_113_G cm_113_phi cm_113_H
    (⟨1, 2⟩ : Kneg7) (⟨(-2), 3⟩ : Kneg7) nonsingular_yK113
    (by ext <;> simp <;> norm_num)
    (by simp only [sq, WeierstrassCurve.baseChange, map_a₁, map_a₃]; ext <;> simp <;> norm_num)

@[simp] theorem heckeBaseOne113_yK : heckeBaseOne113.yK = yK113 := rfl

end TauTrack.Level113
