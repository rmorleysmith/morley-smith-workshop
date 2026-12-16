/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Modularity233
import TauTrack.HeegnerDenom.PrimeLevelBridge

/-!
# Period bridge, `FrickeRelation`, and `L(f_233, 1)` evaluation for `233a1`
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.HeegnerBridge.Instances
open TauTrack.NeumannSetzer
open scoped MatrixGroups PeriodPair

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Level233

/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/

theorem qExpansion_F233MF_ne_zero : qExpansion 1 F233MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_F233, PowerSeries.coeff_map, coeff_F233_two, map_zero] at h
  norm_num at h

theorem qExpansion_phi233MF_ne_zero : qExpansion 1 phi233MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 1) h0
  rw [← map_phi233, PowerSeries.coeff_map, eq_intCast, map_zero] at h
  have ha1 : an233.getD 1 0 = 1 := by decide
  rw [coeff_phi233_eq, qExpansion_cusp233_coeff_eq 1 (by norm_num), ha1] at h
  norm_num at h

theorem qExpansion_h233MF_ne_zero : qExpansion 1 h233MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_h233, PowerSeries.coeff_map, coeff_h233_two, map_zero] at h
  norm_num at h

theorem coeff_zero_F233MF : (qExpansion 1 F233MF).coeff 0 = 0 := by
  rw [← map_F233, PowerSeries.coeff_map, coeff_F233_zero]; simp

theorem coeff_zero_G233MF_ne_zero : (qExpansion 1 G233MF).coeff 0 ≠ 0 := by
  rw [← map_G233, PowerSeries.coeff_map, coeff_G233_zero]; norm_num

theorem hweq_233 (τ : ℍ) :
    4 * h233MF τ ^ 2 = phi233MF τ ^ 2 * (F233MF τ * (4 * G233MF τ ^ 3 +
      (E233Q.b₂ : ℂ) * G233MF τ ^ 2 * F233MF τ + 2 * (E233Q.b₄ : ℂ) * G233MF τ * F233MF τ ^ 2 +
      (E233Q.b₆ : ℂ) * F233MF τ ^ 3)) := by
  have h := congrFun (congrArg DFunLike.coe sturm20_233) τ
  change 4 * (h233MF τ * h233MF τ) = (phi233MF τ * phi233MF τ) * (F233MF τ * (
    4 * (G233MF τ * (G233MF τ * G233MF τ)) + (13 : ℂ) * ((G233MF τ * G233MF τ) * F233MF τ) +
    (16 : ℂ) * (G233MF τ * (F233MF τ * F233MF τ)) +
    (52 : ℂ) * (F233MF τ * (F233MF τ * F233MF τ)))) at h
  have hb2 : (E233Q.b₂ : ℂ) = (13 : ℂ) := by norm_num [WeierstrassCurve.b₂]
  have hb4 : (E233Q.b₄ : ℂ) = (8 : ℂ) := by norm_num [WeierstrassCurve.b₄]
  have hb6 : (E233Q.b₆ : ℂ) = (52 : ℂ) := by norm_num [WeierstrassCurve.b₆]
  rw [hb2, hb4, hb6]; linear_combination h

theorem hφ_eq_233 : (⇑phi233MF : ℍ → ℂ) = fun τ ↦ 2 * cusp233 τ := funext coe_phi233MF

theorem hh_eq_233 : (⇑h233MF : ℍ → ℂ) = fun τ ↦ F233MF τ * 𝒟 (⇑G233MF) τ - G233MF τ * 𝒟 (⇑F233MF) τ :=
  coe_h233MF

/-- **Period bridge for `233a1`**. -/
def bridge233 : PeriodBridge 233 E233Q :=
  periodBridge_of_weight_eq E233Q cusp233 modularity_E233Q F233MF G233MF phi233MF h233MF
    hφ_eq_233 hh_eq_233 qExpansion_F233MF_ne_zero qExpansion_phi233MF_ne_zero
    qExpansion_h233MF_ne_zero hweq_233

@[simp] theorem bridge233_f : bridge233.f = cusp233 := rfl

theorem frickeEigen_cusp233 : FrickeEigen cusp233 (-1) :=
  frickeEigen_neg_one_of_slash cusp233 slash_fricke_cusp233

/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/

private def cR233 (m : ℕ) : ℝ := ((coeff m phi233 : ℤ) : ℝ) / 2

private theorem coeff_cusp233_eq_cR (m : ℕ) : (qExpansion 1 cusp233).coeff m = (cR233 m : ℂ) := by
  have h := coeff_phi233_eq m; rw [cR233]; push_cast; linear_combination -h / 2

private theorem cR233_eq_tab (m : ℕ) (hm : m < 110) : cR233 m = (an233.getD m 0 : ℝ) := by
  have h := coeff_cusp233_eq_cR m; rw [qExpansion_cusp233_coeff_eq m (by omega)] at h; exact_mod_cast h.symm

private theorem abs_cR233_le (m : ℕ) : |cR233 m| ≤ (14 : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by
  have h0 := EvenQuatGram.rep_le_four_m_add_one g233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h0_0 : (0 : ℝ) ≤ g233_0.lattice.representationNumber (2 * m) := by positivity
  have h1 := EvenQuatGram.rep_le_four_m_add_one g233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h1_0 : (0 : ℝ) ≤ g233_1.lattice.representationNumber (2 * m) := by positivity
  have h2 := EvenQuatGram.rep_le_four_m_add_one g233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h2_0 : (0 : ℝ) ≤ g233_2.lattice.representationNumber (2 * m) := by positivity
  have h3 := EvenQuatGram.rep_le_four_m_add_one g233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h3_0 : (0 : ℝ) ≤ g233_3.lattice.representationNumber (2 * m) := by positivity
  have h4 := EvenQuatGram.rep_le_four_m_add_one g233_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h4_0 : (0 : ℝ) ≤ g233_4.lattice.representationNumber (2 * m) := by positivity
  have h5 := EvenQuatGram.rep_le_four_m_add_one g233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h5_0 : (0 : ℝ) ≤ g233_5.lattice.representationNumber (2 * m) := by positivity
  have h6 := EvenQuatGram.rep_le_four_m_add_one g233_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h6_0 : (0 : ℝ) ≤ g233_6.lattice.representationNumber (2 * m) := by positivity
  have h7 := EvenQuatGram.rep_le_four_m_add_one g233_7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h7_0 : (0 : ℝ) ≤ g233_7.lattice.representationNumber (2 * m) := by positivity
  have h8 := EvenQuatGram.rep_le_four_m_add_one g233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h8_0 : (0 : ℝ) ≤ g233_8.lattice.representationNumber (2 * m) := by positivity
  have h9 := EvenQuatGram.rep_le_four_m_add_one g233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h9_0 : (0 : ℝ) ≤ g233_9.lattice.representationNumber (2 * m) := by positivity
  have h10 := EvenQuatGram.rep_le_four_m_add_one g233_10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h10_0 : (0 : ℝ) ≤ g233_10.lattice.representationNumber (2 * m) := by positivity
  have h11 := EvenQuatGram.rep_le_four_m_add_one g233_11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h11_0 : (0 : ℝ) ≤ g233_11.lattice.representationNumber (2 * m) := by positivity
  have h12 := EvenQuatGram.rep_le_four_m_add_one g233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h12_0 : (0 : ℝ) ≤ g233_12.lattice.representationNumber (2 * m) := by positivity
  have hdef : cR233 m = ((1 : ℝ) * (g233_0.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g233_1.lattice.representationNumber (2 * m) : ℝ) + ((-2) : ℝ) * (g233_2.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g233_3.lattice.representationNumber (2 * m) : ℝ) + ((-6) : ℝ) * (g233_4.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g233_5.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g233_6.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g233_7.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g233_8.lattice.representationNumber (2 * m) : ℝ) + ((-2) : ℝ) * (g233_9.lattice.representationNumber (2 * m) : ℝ) + (3 : ℝ) * (g233_10.lattice.representationNumber (2 * m) : ℝ) + ((-3) : ℝ) * (g233_11.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g233_12.lattice.representationNumber (2 * m) : ℝ)) / 2 := by
    rw [cR233, phi233]; simp only [map_add, coeff_C_mul, coeff_thetaZ]; push_cast; ring
  rw [hdef, abs_le]; constructor <;> linarith

private theorem q233_bounds :
    ((33 / 50) : ℝ) ≤ Real.exp (-(2 * π * (1 / √(233 : ℝ)))) ∧
    Real.exp (-(2 * π * (1 / √(233 : ℝ)))) ≤ ((17 / 25) : ℝ) := by
  have hs0 : 0 < √(233 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : ((1908 / 125) : ℝ) < √(233 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(233 : ℝ) < ((3053 / 200) : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(233 : ℝ)) = 2 * π / √(233 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(233 : ℝ) ≤ ((1309 / 3180) : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
    have hb := Real.exp_bound' (x := ((1309 / 3180) : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have hle : Real.exp (2 * π / √(233 : ℝ)) ≤ (((33 / 50) : ℝ))⁻¹ := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hle
  · have harg : ((6283 / 15265) : ℝ) ≤ 2 * π / √(233 : ℝ) := by rw [le_div_iff₀ hs0]; nlinarith
    have hs := Real.sum_le_exp_of_nonneg (x := ((6283 / 15265) : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    have hge : (((17 / 25) : ℝ))⁻¹ ≤ Real.exp (2 * π / √(233 : ℝ)) := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; exact hge

set_option maxRecDepth 200000 in
private theorem frickeSumLo_233_gt :
    (0 : ℚ) < 2 * (frickeSumLo an233 110 (33 / 50) (17 / 25) - (9 / 500)) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem frickeSumHi_233_lt :
    2 * (frickeSumHi an233 110 (33 / 50) (17 / 25) + (9 / 500)) < (77 / 50) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tail_le_233 :
    (14 : ℚ) * 1200000 * ((6 / 5 : ℚ) * (17 / 25)) ^ 110 /
      (1 - (6 / 5 : ℚ) * (17 / 25)) ≤ (9 / 500) := by
  decide +kernel

theorem L233_re_bounds :
    0 < (ModularForm.L two_pos cusp233 1).re ∧
    (ModularForm.L two_pos cusp233 1).re < ((77 / 50) : ℝ) := by
  have h := L_re_bounds_of_fricke_table cusp233 frickeEigen_cusp233 cR233 coeff_cusp233_eq_cR
    an233 110 (by norm_num) cR233_eq_tab (by norm_num) abs_cR233_le
    (qlo := (33 / 50)) (qhi := (17 / 25)) (by norm_num)
    (by push_cast; exact q233_bounds.1) (by push_cast; exact q233_bounds.2)
    (by push_cast; norm_num) (err_tail := (9 / 500)) (by
      have ht := Rat.cast_le (K := ℝ).mpr tail_le_233; push_cast at ht ⊢; exact ht)
  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_233_gt
  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_233_lt
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

theorem L233_re_pos : 0 < (ModularForm.L two_pos cusp233 1).re := L233_re_bounds.1

/-! ## 3. Real period lower bound `Ω(E) ≥ B` -/

theorem isGlobalMinimal_E233Q : E233Q.IsGlobalMinimal ℤ :=
  isGlobalMinimal_nsE1 hN_ns_233

theorem minimalRealPeriod_E233Q_ge : ((54 / 25) : ℝ) ≤ E233Q.minimalRealPeriod := by
  refine minimalRealPeriod_ge_of_two_bounds E233Q isGlobalMinimal_E233Q
    (by change (curve233.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve233]; norm_num)
    (g₂ := (-23 / 12)) (g₃ := (-9685 / 216))
    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])
    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])
    (a₁ := (-13 / 6)) (a₂ := (43 / 12)) (s := 0)
    (M₁ := 59) (M₂ := (21 / 4)) (B := (54 / 25))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro X hX
    set t : ℝ := X - (-13 / 6)
    have ht : 0 < t := sub_pos.mpr hX
    have hid : 4 * X ^ 3 - (-23 / 12) * X - (-9685 / 216) =
        t * (4 * (t + (-13 / 4)) ^ 2 + 16) + 0 := by simp only [t]; ring
    rw [hid]; nlinarith [sq_nonneg (t + (-13 / 4))]
  · intro X hX
    set t : ℝ := X - (-13 / 6)
    set u : ℝ := (43 / 12) - X
    have ht : 0 < t := sub_pos.mpr hX.1
    have hu : 0 < u := sub_pos.mpr hX.2
    have hid : 59 * t - (4 * X ^ 3 - (-23 / 12) * X - (-9685 / 216)) =
        t * ((3 / 23) * u + (72 / 23) * t + 4 * t * u) := by simp only [t, u]; ring
    have hnn : 0 ≤ t * ((3 / 23) * u + (72 / 23) * t + 4 * t * u) := by positivity
    linarith
  · intro X hX
    set u : ℝ := X - (43 / 12)
    have hu : 0 < u := sub_pos.mpr hX
    have hid : (21 / 4) * (X - 0) ^ 3 - (4 * X ^ 3 - (-23 / 12) * X - (-9685 / 216)) =
        (5 / 4) * u ^ 3 + (215 / 16) * u ^ 2 + (2959 / 64) * u + (13381 / 2304) := by simp only [u]; ring
    have hnn : 0 ≤ (5 / 4) * u ^ 3 + (215 / 16) * u ^ 2 + (2959 / 64) * u + (13381 / 2304) := by positivity
    linarith
  · have h2 : ((23 / 25) : ℝ) ≤ 4 / √((21 / 4) * ((43 / 12) - 0)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((23 / 25) : ℝ) * √((21 / 4) * ((43 / 12) - 0))) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((21 / 4) * ((43 / 12) - 0))]
    have h1 : ((31 / 25) : ℝ) ≤ 4 * √((43 / 12) - (-13 / 6)) / √(59) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((31 / 25) : ℝ) * √(59)) ^ 2 ≤ (4 * √((43 / 12) - (-13 / 6))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (59 : ℝ), Real.sqrt_nonneg (((43 / 12) : ℝ) - (-13 / 6))]
    linarith

/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/

private theorem manin_233_mem : (2 : ℂ) * ModularForm.L two_pos bridge233.f 1 ∈ (E233Q.baseChange ℂ).periodLattice := by
  have h1 := manin_mul_L_mem_periodLattice bridge233 (p := 2) (by norm_num) (by norm_num) (1) (by
    have hT := heckeT_cusp233_prime (ℓ := 2) (by norm_num)
    have ha : an233.getD 2 0 = 1 := by decide
    rw [qExpansion_cusp233_coeff_eq 2 (by norm_num), ha] at hT; exact_mod_cast hT)
  simpa using h1

theorem L233_re_lt_minimalRealPeriod :
    (ModularForm.L two_pos cusp233 1).re < E233Q.minimalRealPeriod := by
  linarith [L233_re_bounds.2, minimalRealPeriod_E233Q_ge]

theorem L233_re_lt_three_halves :
    (2 : ℝ) * (ModularForm.L two_pos cusp233 1).re < (3 : ℝ) * E233Q.minimalRealPeriod := by
  linarith [L233_re_bounds.1, L233_re_lt_minimalRealPeriod]

theorem nonsingular_T0_233 : E233Q.toAffine.Nonsingular (-13 / 4) (13 / 8) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **Fricke relation for `233a1`** with 2-torsion point `T₀ = (-13/4, 13/8)`. -/
def fricke233 : bridge233.FrickeRelation (-1) :=
  frickeRelation_of_two_torsion bridge233 frickeEigen_cusp233 isGlobalMinimal_E233Q
    (by change (curve233.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve233]; norm_num)
    manin_233_mem L233_re_pos L233_re_lt_minimalRealPeriod
    nonsingular_T0_233 (by simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)
    fun X hX ↦ by
      have hb2 : (E233Q.b₂ : ℝ) = 13 := by norm_num [WeierstrassCurve.b₂]
      have hb4 : (E233Q.b₄ : ℝ) = 8 := by norm_num [WeierstrassCurve.b₄]
      have hb6 : (E233Q.b₆ : ℝ) = 52 := by norm_num [WeierstrassCurve.b₆]
      rw [hb2, hb4, hb6] at hX
      have hfac : (4 * X + (13 : ℝ)) * (X ^ 2 + 4) = 0 := by linear_combination hX
      have hpos : (0 : ℝ) < X ^ 2 + 4 := by nlinarith [sq_nonneg X]
      have hlin := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      linarith

theorem fricke233_T₀_ne_zero : fricke233.T₀ ≠ 0 := Affine.Point.some_ne_zero _

end TauTrack.Level233
