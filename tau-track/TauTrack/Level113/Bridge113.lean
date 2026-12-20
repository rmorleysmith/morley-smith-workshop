/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Modularity113
public import TauTrack.HeegnerDenom.PrimeLevelBridge

/-!
# Period bridge, `FrickeRelation`, and `L(f_113, 1)` evaluation for `113a1`
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.HeegnerBridge.Instances
open TauTrack.NeumannSetzer
open scoped MatrixGroups PeriodPair

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Level113

/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/

theorem qExpansion_F113MF_ne_zero : qExpansion 1 F113MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_F113, PowerSeries.coeff_map, coeff_F113_two, map_zero] at h
  norm_num at h

theorem qExpansion_phi113MF_ne_zero : qExpansion 1 phi113MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 1) h0
  rw [← map_phi113, PowerSeries.coeff_map, eq_intCast, map_zero] at h
  have ha1 : an113.getD 1 0 = 1 := by decide
  rw [coeff_phi113_eq, qExpansion_cusp113_coeff_eq 1 (by norm_num), ha1] at h
  norm_num at h

theorem qExpansion_h113MF_ne_zero : qExpansion 1 h113MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_h113, PowerSeries.coeff_map, coeff_h113_two, map_zero] at h
  norm_num at h

theorem coeff_zero_F113MF : (qExpansion 1 F113MF).coeff 0 = 0 := by
  rw [← map_F113, PowerSeries.coeff_map, coeff_F113_zero]; simp

theorem coeff_zero_G113MF_ne_zero : (qExpansion 1 G113MF).coeff 0 ≠ 0 := by
  rw [← map_G113, PowerSeries.coeff_map, coeff_G113_zero]; norm_num

theorem hweq_113 (τ : ℍ) :
    4 * h113MF τ ^ 2 = phi113MF τ ^ 2 * (F113MF τ * (4 * G113MF τ ^ 3 +
      (E113Q.b₂ : ℂ) * G113MF τ ^ 2 * F113MF τ + 2 * (E113Q.b₄ : ℂ) * G113MF τ * F113MF τ ^ 2 +
      (E113Q.b₆ : ℂ) * F113MF τ ^ 3)) := by
  have h := congrFun (congrArg DFunLike.coe sturm20_113) τ
  change 4 * (h113MF τ * h113MF τ) = (phi113MF τ * phi113MF τ) * (F113MF τ * (
    4 * (G113MF τ * (G113MF τ * G113MF τ)) + ((-7) : ℂ) * ((G113MF τ * G113MF τ) * F113MF τ) +
    (16 : ℂ) * (G113MF τ * (F113MF τ * F113MF τ)) +
    ((-28) : ℂ) * (F113MF τ * (F113MF τ * F113MF τ)))) at h
  have hb2 : (E113Q.b₂ : ℂ) = ((-7) : ℂ) := by norm_num [WeierstrassCurve.b₂]
  have hb4 : (E113Q.b₄ : ℂ) = (8 : ℂ) := by norm_num [WeierstrassCurve.b₄]
  have hb6 : (E113Q.b₆ : ℂ) = ((-28) : ℂ) := by norm_num [WeierstrassCurve.b₆]
  rw [hb2, hb4, hb6]; linear_combination h

theorem hφ_eq_113 : (⇑phi113MF : ℍ → ℂ) = fun τ ↦ 2 * cusp113 τ := funext coe_phi113MF

theorem hh_eq_113 : (⇑h113MF : ℍ → ℂ) = fun τ ↦ F113MF τ * 𝒟 (⇑G113MF) τ - G113MF τ * 𝒟 (⇑F113MF) τ :=
  coe_h113MF

/-- **Period bridge for `113a1`**. -/
def bridge113 : PeriodBridge 113 E113Q :=
  periodBridge_of_weight_eq E113Q cusp113 modularity_E113Q F113MF G113MF phi113MF h113MF
    hφ_eq_113 hh_eq_113 qExpansion_F113MF_ne_zero qExpansion_phi113MF_ne_zero
    qExpansion_h113MF_ne_zero hweq_113

@[simp] theorem bridge113_f : bridge113.f = cusp113 := rfl

theorem frickeEigen_cusp113 : FrickeEigen cusp113 (-1) :=
  frickeEigen_neg_one_of_slash cusp113 slash_fricke_cusp113

/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/

private def cR113 (m : ℕ) : ℝ := ((coeff m phi113 : ℤ) : ℝ) / 2

private theorem coeff_cusp113_eq_cR (m : ℕ) : (qExpansion 1 cusp113).coeff m = (cR113 m : ℂ) := by
  have h := coeff_phi113_eq m; rw [cR113]; push_cast; linear_combination -h / 2

private theorem cR113_eq_tab (m : ℕ) (hm : m < 55) : cR113 m = (an113.getD m 0 : ℝ) := by
  have h := coeff_cusp113_eq_cR m; rw [qExpansion_cusp113_coeff_eq m (by omega)] at h; exact_mod_cast h.symm

private theorem abs_cR113_le (m : ℕ) : |cR113 m| ≤ (5 : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by
  have h0 := EvenQuatGram.rep_le_four_m_add_one g113_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h0_0 : (0 : ℝ) ≤ g113_0.lattice.representationNumber (2 * m) := by positivity
  have h1 := EvenQuatGram.rep_le_four_m_add_one g113_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h1_0 : (0 : ℝ) ≤ g113_1.lattice.representationNumber (2 * m) := by positivity
  have h2 := EvenQuatGram.rep_le_four_m_add_one g113_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h2_0 : (0 : ℝ) ≤ g113_2.lattice.representationNumber (2 * m) := by positivity
  have h3 := EvenQuatGram.rep_le_four_m_add_one g113_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h3_0 : (0 : ℝ) ≤ g113_3.lattice.representationNumber (2 * m) := by positivity
  have h4 := EvenQuatGram.rep_le_four_m_add_one g113_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h4_0 : (0 : ℝ) ≤ g113_4.lattice.representationNumber (2 * m) := by positivity
  have h5 := EvenQuatGram.rep_le_four_m_add_one g113_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h5_0 : (0 : ℝ) ≤ g113_5.lattice.representationNumber (2 * m) := by positivity
  have h6 := EvenQuatGram.rep_le_four_m_add_one g113_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h6_0 : (0 : ℝ) ≤ g113_6.lattice.representationNumber (2 * m) := by positivity
  have h7 := EvenQuatGram.rep_le_four_m_add_one g113_7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h7_0 : (0 : ℝ) ≤ g113_7.lattice.representationNumber (2 * m) := by positivity
  have h8 := EvenQuatGram.rep_le_four_m_add_one g113_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h8_0 : (0 : ℝ) ≤ g113_8.lattice.representationNumber (2 * m) := by positivity
  have h9 := EvenQuatGram.rep_le_four_m_add_one g113_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h9_0 : (0 : ℝ) ≤ g113_9.lattice.representationNumber (2 * m) := by positivity
  have hdef : cR113 m = (((-1) : ℝ) * (g113_0.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g113_1.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g113_2.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g113_3.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g113_4.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g113_5.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g113_6.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g113_7.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g113_8.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g113_9.lattice.representationNumber (2 * m) : ℝ)) / 2 := by
    rw [cR113, phi113]; simp only [map_add, coeff_C_mul, coeff_thetaZ]; push_cast; ring
  rw [hdef, abs_le]; constructor <;> linarith

private theorem q113_bounds :
    ((27 / 50) : ℝ) ≤ Real.exp (-(2 * π * (1 / √(113 : ℝ)))) ∧
    Real.exp (-(2 * π * (1 / √(113 : ℝ)))) ≤ ((14 / 25) : ℝ) := by
  have hs0 : 0 < √(113 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : ((1063 / 100) : ℝ) < √(113 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(113 : ℝ) < ((10631 / 1000) : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(113 : ℝ)) = 2 * π / √(113 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(113 : ℝ) ≤ ((15708 / 26575) : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
    have hb := Real.exp_bound' (x := ((15708 / 26575) : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have hle : Real.exp (2 * π / √(113 : ℝ)) ≤ (((27 / 50) : ℝ))⁻¹ := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hle
  · have harg : ((6283 / 10631) : ℝ) ≤ 2 * π / √(113 : ℝ) := by rw [le_div_iff₀ hs0]; nlinarith
    have hs := Real.sum_le_exp_of_nonneg (x := ((6283 / 10631) : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    have hge : (((14 / 25) : ℝ))⁻¹ ≤ Real.exp (2 * π / √(113 : ℝ)) := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; exact hge

set_option maxRecDepth 200000 in
private theorem frickeSumLo_113_gt :
    (0 : ℚ) < 2 * (frickeSumLo an113 55 (27 / 50) (14 / 25) - (3 / 500)) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem frickeSumHi_113_lt :
    2 * (frickeSumHi an113 55 (27 / 50) (14 / 25) + (3 / 500)) < (107 / 100) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tail_le_113 :
    (5 : ℚ) * 1200000 * ((6 / 5 : ℚ) * (14 / 25)) ^ 55 /
      (1 - (6 / 5 : ℚ) * (14 / 25)) ≤ (3 / 500) := by
  decide +kernel

theorem L113_re_bounds :
    0 < (ModularForm.L two_pos cusp113 1).re ∧
    (ModularForm.L two_pos cusp113 1).re < ((107 / 100) : ℝ) := by
  have h := L_re_bounds_of_fricke_table cusp113 frickeEigen_cusp113 cR113 coeff_cusp113_eq_cR
    an113 55 (by norm_num) cR113_eq_tab (by norm_num) abs_cR113_le
    (qlo := (27 / 50)) (qhi := (14 / 25)) (by norm_num)
    (by push_cast; exact q113_bounds.1) (by push_cast; exact q113_bounds.2)
    (by push_cast; norm_num) (err_tail := (3 / 500)) (by
      have ht := Rat.cast_le (K := ℝ).mpr tail_le_113; push_cast at ht ⊢; exact ht)
  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_113_gt
  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_113_lt
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

theorem L113_re_pos : 0 < (ModularForm.L two_pos cusp113 1).re := L113_re_bounds.1

/-! ## 3. Real period lower bound `Ω(E) ≥ B` -/

theorem isGlobalMinimal_E113Q : E113Q.IsGlobalMinimal ℤ :=
  isGlobalMinimal_nsE1 hN_ns_113

theorem minimalRealPeriod_E113Q_ge : ((137 / 100) : ℝ) ≤ E113Q.minimalRealPeriod := by
  refine minimalRealPeriod_ge_of_two_bounds E113Q isGlobalMinimal_E113Q
    (by change (curve113.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve113]; norm_num)
    (g₂ := (-143 / 12)) (g₃ := (4375 / 216))
    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])
    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])
    (a₁ := (5 / 4)) (a₂ := (5 / 4)) (s := 0)
    (M₁ := 1) (M₂ := (27 / 4)) (B := (137 / 100))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro X hX
    set t : ℝ := X - (5 / 4)
    have ht : 0 < t := sub_pos.mpr hX
    have hid : 4 * X ^ 3 - (-143 / 12) * X - (4375 / 216) =
        4 * t ^ 3 + 15 * t ^ 2 + (92 / 3) * t + (265 / 108) := by simp only [t]; ring
    rw [hid]; nlinarith [sq_nonneg t]
  · intro X hX; exfalso; exact absurd (hX.1.trans hX.2) (lt_irrefl _)
  · intro X hX
    set u : ℝ := X - (5 / 4)
    have hu : 0 < u := sub_pos.mpr hX
    have hid : (27 / 4) * (X - 0) ^ 3 - (4 * X ^ 3 - (-143 / 12) * X - (4375 / 216)) =
        (11 / 4) * u ^ 3 + (165 / 16) * u ^ 2 + (187 / 192) * u + (74165 / 6912) := by simp only [u]; ring
    have hnn : 0 ≤ (11 / 4) * u ^ 3 + (165 / 16) * u ^ 2 + (187 / 192) * u + (74165 / 6912) := by positivity
    linarith
  · have h2 : ((137 / 100) : ℝ) ≤ 4 / √((27 / 4) * ((5 / 4) - 0)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((137 / 100) : ℝ) * √((27 / 4) * ((5 / 4) - 0))) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((27 / 4) * ((5 / 4) - 0))]
    have h1 : (0 : ℝ) ≤ 4 * √((5 / 4) - (5 / 4)) / √(1) := by positivity
    linarith

/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/

private theorem manin_113_mem : (2 : ℂ) * ModularForm.L two_pos bridge113.f 1 ∈ (E113Q.baseChange ℂ).periodLattice := by
  have h1 := manin_mul_L_mem_periodLattice bridge113 (p := 2) (by norm_num) (by norm_num) (-1) (by
    have hT := heckeT_cusp113_prime (ℓ := 2) (by norm_num)
    have ha : an113.getD 2 0 = -1 := by decide
    rw [qExpansion_cusp113_coeff_eq 2 (by norm_num), ha] at hT; exact_mod_cast hT)
  have h2 := manin_mul_L_mem_periodLattice bridge113 (p := 3) (by norm_num) (by norm_num) (2) (by
    have hT := heckeT_cusp113_prime (ℓ := 3) (by norm_num)
    have ha : an113.getD 3 0 = 2 := by decide
    rw [qExpansion_cusp113_coeff_eq 3 (by norm_num), ha] at hT; exact_mod_cast hT)
  have hcomb := Submodule.add_mem _ (Submodule.smul_mem _ (0 : ℤ) h1) (Submodule.smul_mem _ (1 : ℤ) h2)
  simp only [zsmul_eq_mul] at hcomb
  convert hcomb using 1; push_cast; ring

theorem L113_re_lt_minimalRealPeriod :
    (ModularForm.L two_pos cusp113 1).re < E113Q.minimalRealPeriod := by
  linarith [L113_re_bounds.2, minimalRealPeriod_E113Q_ge]

theorem L113_re_lt_three_halves :
    (2 : ℝ) * (ModularForm.L two_pos cusp113 1).re < (3 : ℝ) * E113Q.minimalRealPeriod := by
  linarith [L113_re_bounds.1, L113_re_lt_minimalRealPeriod]

theorem nonsingular_T0_113 : E113Q.toAffine.Nonsingular (7 / 4) (-7 / 8) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **Fricke relation for `113a1`** with 2-torsion point `T₀ = (7/4, -7/8)`. -/
def fricke113 : bridge113.FrickeRelation (-1) :=
  frickeRelation_of_two_torsion bridge113 frickeEigen_cusp113 isGlobalMinimal_E113Q
    (by change (curve113.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve113]; norm_num)
    manin_113_mem L113_re_pos L113_re_lt_minimalRealPeriod
    nonsingular_T0_113 (by simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)
    fun X hX ↦ by
      have hb2 : (E113Q.b₂ : ℝ) = (-7) := by norm_num [WeierstrassCurve.b₂]
      have hb4 : (E113Q.b₄ : ℝ) = 8 := by norm_num [WeierstrassCurve.b₄]
      have hb6 : (E113Q.b₆ : ℝ) = (-28) := by norm_num [WeierstrassCurve.b₆]
      rw [hb2, hb4, hb6] at hX
      have hfac : (4 * X + (-7 : ℝ)) * (X ^ 2 + 4) = 0 := by linear_combination hX
      have hpos : (0 : ℝ) < X ^ 2 + 4 := by nlinarith [sq_nonneg X]
      have hlin := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      linarith

theorem fricke113_T₀_ne_zero : fricke113.T₀ ≠ 0 := Affine.Point.some_ne_zero _

end TauTrack.Level113
