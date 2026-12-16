/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Modularity179
import TauTrack.HeegnerDenom.PrimeLevelBridge

/-!
# Period bridge, `FrickeRelation`, and `L(f_179, 1)` evaluation for `179a1`
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.HeegnerBridge.Instances
open scoped MatrixGroups PeriodPair

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Level179

/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/

theorem qExpansion_F179MF_ne_zero : qExpansion 1 F179MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_F179, PowerSeries.coeff_map, coeff_F179_two, map_zero] at h
  norm_num at h

theorem qExpansion_phi179MF_ne_zero : qExpansion 1 phi179MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 1) h0
  rw [← map_phi179, PowerSeries.coeff_map, eq_intCast, map_zero] at h
  have ha1 : an179.getD 1 0 = 1 := by decide
  rw [coeff_phi179_eq, qExpansion_cusp179_coeff_eq 1 (by norm_num), ha1] at h
  norm_num at h

theorem qExpansion_h179MF_ne_zero : qExpansion 1 h179MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_h179, PowerSeries.coeff_map, coeff_h179_two, map_zero] at h
  norm_num at h

theorem coeff_zero_F179MF : (qExpansion 1 F179MF).coeff 0 = 0 := by
  rw [← map_F179, PowerSeries.coeff_map, coeff_F179_zero]; simp

theorem coeff_zero_G179MF_ne_zero : (qExpansion 1 G179MF).coeff 0 ≠ 0 := by
  rw [← map_G179, PowerSeries.coeff_map, coeff_G179_zero]; norm_num

theorem hweq_179 (τ : ℍ) :
    4 * h179MF τ ^ 2 = phi179MF τ ^ 2 * (F179MF τ * (4 * G179MF τ ^ 3 +
      (E179Q.b₂ : ℂ) * G179MF τ ^ 2 * F179MF τ + 2 * (E179Q.b₄ : ℂ) * G179MF τ * F179MF τ ^ 2 +
      (E179Q.b₆ : ℂ) * F179MF τ ^ 3)) := by
  have h := congrFun (congrArg DFunLike.coe sturm12_179) τ
  change 4 * (h179MF τ * h179MF τ) = (phi179MF τ * phi179MF τ) * (F179MF τ * (
    4 * (G179MF τ * (G179MF τ * G179MF τ)) + (0 : ℂ) * ((G179MF τ * G179MF τ) * F179MF τ) +
    ((-4) : ℂ) * (G179MF τ * (F179MF τ * F179MF τ)) +
    ((-3) : ℂ) * (F179MF τ * (F179MF τ * F179MF τ)))) at h
  have hb2 : (E179Q.b₂ : ℂ) = (0 : ℂ) := by norm_num [WeierstrassCurve.b₂]
  have hb4 : (E179Q.b₄ : ℂ) = ((-2) : ℂ) := by norm_num [WeierstrassCurve.b₄]
  have hb6 : (E179Q.b₆ : ℂ) = ((-3) : ℂ) := by norm_num [WeierstrassCurve.b₆]
  rw [hb2, hb4, hb6]; linear_combination h

theorem hφ_eq_179 : (⇑phi179MF : ℍ → ℂ) = fun τ ↦ 2 * cusp179 τ := funext coe_phi179MF

theorem hh_eq_179 : (⇑h179MF : ℍ → ℂ) = fun τ ↦ F179MF τ * 𝒟 (⇑G179MF) τ - G179MF τ * 𝒟 (⇑F179MF) τ :=
  coe_h179MF

/-- **Period bridge for `179a1`**. -/
def bridge179 : PeriodBridge 179 E179Q :=
  periodBridge_of_weight_eq E179Q cusp179 modularity_E179Q F179MF G179MF phi179MF h179MF
    hφ_eq_179 hh_eq_179 qExpansion_F179MF_ne_zero qExpansion_phi179MF_ne_zero
    qExpansion_h179MF_ne_zero hweq_179

@[simp] theorem bridge179_f : bridge179.f = cusp179 := rfl

theorem frickeEigen_cusp179 : FrickeEigen cusp179 (-1) :=
  frickeEigen_neg_one_of_slash cusp179 slash_fricke_cusp179

/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/

private def cR179 (m : ℕ) : ℝ := ((coeff m phi179 : ℤ) : ℝ) / 2

private theorem coeff_cusp179_eq_cR (m : ℕ) : (qExpansion 1 cusp179).coeff m = (cR179 m : ℂ) := by
  have h := coeff_phi179_eq m; rw [cR179]; push_cast; linear_combination -h / 2

private theorem cR179_eq_tab (m : ℕ) (hm : m < 80) : cR179 m = (an179.getD m 0 : ℝ) := by
  have h := coeff_cusp179_eq_cR m; rw [qExpansion_cusp179_coeff_eq m (by omega)] at h; exact_mod_cast h.symm

private theorem abs_cR179_le (m : ℕ) : |cR179 m| ≤ (4 : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by
  have h0 := EvenQuatGram.rep_le_four_m_add_one g179_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h0_0 : (0 : ℝ) ≤ g179_0.lattice.representationNumber (2 * m) := by positivity
  have h1 := EvenQuatGram.rep_le_four_m_add_one g179_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h1_0 : (0 : ℝ) ≤ g179_1.lattice.representationNumber (2 * m) := by positivity
  have h2 := EvenQuatGram.rep_le_four_m_add_one g179_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h2_0 : (0 : ℝ) ≤ g179_2.lattice.representationNumber (2 * m) := by positivity
  have h3 := EvenQuatGram.rep_le_four_m_add_one g179_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h3_0 : (0 : ℝ) ≤ g179_3.lattice.representationNumber (2 * m) := by positivity
  have h4 := EvenQuatGram.rep_le_four_m_add_one g179_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h4_0 : (0 : ℝ) ≤ g179_4.lattice.representationNumber (2 * m) := by positivity
  have h5 := EvenQuatGram.rep_le_four_m_add_one g179_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h5_0 : (0 : ℝ) ≤ g179_5.lattice.representationNumber (2 * m) := by positivity
  have h6 := EvenQuatGram.rep_le_four_m_add_one g179_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h6_0 : (0 : ℝ) ≤ g179_6.lattice.representationNumber (2 * m) := by positivity
  have hdef : cR179 m = ((1 : ℝ) * (g179_0.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g179_1.lattice.representationNumber (2 * m) : ℝ) + ((-2) : ℝ) * (g179_2.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g179_3.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g179_4.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g179_5.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g179_6.lattice.representationNumber (2 * m) : ℝ)) / 2 := by
    rw [cR179, phi179]; simp only [map_add, coeff_C_mul, coeff_thetaZ]; push_cast; ring
  rw [hdef, abs_le]; constructor <;> linarith

private theorem q179_bounds :
    ((31 / 50) : ℝ) ≤ Real.exp (-(2 * π * (1 / √(179 : ℝ)))) ∧
    Real.exp (-(2 * π * (1 / √(179 : ℝ)))) ≤ ((16 / 25) : ℝ) := by
  have hs0 : 0 < √(179 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : ((13379 / 1000) : ℝ) < √(179 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(179 : ℝ) < ((669 / 50) : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(179 : ℝ)) = 2 * π / √(179 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(179 : ℝ) ≤ ((1848 / 3935) : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
    have hb := Real.exp_bound' (x := ((1848 / 3935) : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have hle : Real.exp (2 * π / √(179 : ℝ)) ≤ (((31 / 50) : ℝ))⁻¹ := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hle
  · have harg : ((6283 / 13380) : ℝ) ≤ 2 * π / √(179 : ℝ) := by rw [le_div_iff₀ hs0]; nlinarith
    have hs := Real.sum_le_exp_of_nonneg (x := ((6283 / 13380) : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    have hge : (((16 / 25) : ℝ))⁻¹ ≤ Real.exp (2 * π / √(179 : ℝ)) := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; exact hge

set_option maxRecDepth 200000 in
private theorem frickeSumLo_179_gt :
    (0 : ℚ) < 2 * (frickeSumLo an179 80 (31 / 50) (16 / 25) - (7 / 500)) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem frickeSumHi_179_lt :
    2 * (frickeSumHi an179 80 (31 / 50) (16 / 25) + (7 / 500)) < (12 / 5) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tail_le_179 :
    (4 : ℚ) * 1200000 * ((6 / 5 : ℚ) * (16 / 25)) ^ 80 /
      (1 - (6 / 5 : ℚ) * (16 / 25)) ≤ (7 / 500) := by
  decide +kernel

theorem L179_re_bounds :
    0 < (ModularForm.L two_pos cusp179 1).re ∧
    (ModularForm.L two_pos cusp179 1).re < ((12 / 5) : ℝ) := by
  have h := L_re_bounds_of_fricke_table cusp179 frickeEigen_cusp179 cR179 coeff_cusp179_eq_cR
    an179 80 (by norm_num) cR179_eq_tab (by norm_num) abs_cR179_le
    (qlo := (31 / 50)) (qhi := (16 / 25)) (by norm_num)
    (by push_cast; exact q179_bounds.1) (by push_cast; exact q179_bounds.2)
    (by push_cast; norm_num) (err_tail := (7 / 500)) (by
      have ht := Rat.cast_le (K := ℝ).mpr tail_le_179; push_cast at ht ⊢; exact ht)
  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_179_gt
  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_179_lt
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

theorem L179_re_pos : 0 < (ModularForm.L two_pos cusp179 1).re := L179_re_bounds.1

/-! ## 3. Real period lower bound `Ω(E) ≥ B` -/

theorem isGlobalMinimal_E179Q : E179Q.IsGlobalMinimal ℤ :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve179
    (by rw [Δ_curve179, Int.isCoprime_iff_gcd_eq_one]; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; decide)

theorem minimalRealPeriod_E179Q_ge : ((163 / 100) : ℝ) ≤ E179Q.minimalRealPeriod := by
  refine minimalRealPeriod_ge_of_two_bounds E179Q isGlobalMinimal_E179Q
    (by change (curve179.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve179]; norm_num)
    (g₂ := 4) (g₃ := 3)
    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])
    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])
    (a₁ := (3 / 2)) (a₂ := (3 / 2)) (s := 0)
    (M₁ := 1) (M₂ := 4) (B := (163 / 100))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro X hX
    set t : ℝ := X - (3 / 2)
    have ht : 0 < t := sub_pos.mpr hX
    have hid : 4 * X ^ 3 - 4 * X - 3 =
        4 * t ^ 3 + 18 * t ^ 2 + 23 * t + (9 / 2) := by simp only [t]; ring
    rw [hid]; nlinarith [sq_nonneg t]
  · intro X hX; exfalso; exact absurd (hX.1.trans hX.2) (lt_irrefl _)
  · intro X hX
    set u : ℝ := X - (3 / 2)
    have hu : 0 < u := sub_pos.mpr hX
    have hid : 4 * (X - 0) ^ 3 - (4 * X ^ 3 - 4 * X - 3) =
        0 * u ^ 3 + 0 * u ^ 2 + 4 * u + 9 := by simp only [u]; ring
    have hnn : 0 ≤ 0 * u ^ 3 + 0 * u ^ 2 + 4 * u + 9 := by positivity
    linarith
  · have h2 : ((163 / 100) : ℝ) ≤ 4 / √(4 * ((3 / 2) - 0)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((163 / 100) : ℝ) * √(4 * ((3 / 2) - 0))) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (4 * ((3 / 2) - 0))]
    have h1 : (0 : ℝ) ≤ 4 * √((3 / 2) - (3 / 2)) / √(1) := by positivity
    linarith

/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/

private theorem manin_179_mem : (1 : ℂ) * ModularForm.L two_pos bridge179.f 1 ∈ (E179Q.baseChange ℂ).periodLattice := by
  have h1 := manin_mul_L_mem_periodLattice bridge179 (p := 2) (by norm_num) (by norm_num) (2) (by
    have hT := heckeT_cusp179_prime (ℓ := 2) (by norm_num)
    have ha : an179.getD 2 0 = 2 := by decide
    rw [qExpansion_cusp179_coeff_eq 2 (by norm_num), ha] at hT; exact_mod_cast hT)
  simpa using h1

theorem L179_re_lt_two_minimalRealPeriod :
    (ModularForm.L two_pos cusp179 1).re < 2 * E179Q.minimalRealPeriod := by
  linarith [L179_re_bounds.2, minimalRealPeriod_E179Q_ge]

/-- **Fricke relation for `179a1`** with `T₀ = 0`. -/
def fricke179 : bridge179.FrickeRelation (-1) :=
  frickeRelation_of_trivial_torsion bridge179 frickeEigen_cusp179 (by simpa using manin_179_mem)

theorem fricke179_T₀ : fricke179.T₀ = 0 := rfl

end TauTrack.Level179
