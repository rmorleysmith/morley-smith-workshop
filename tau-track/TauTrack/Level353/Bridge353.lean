/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Modularity353
import TauTrack.HeegnerDenom.PrimeLevelBridge
import TauTrack.PrimeLevel.RealPeriodBounds

/-!
# Period bridge, `FrickeRelation`, and `L(f_353, 1)` evaluation for `353a1`
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.Siegel TauTrack.PrimeLevel TauTrack.HeegnerBridge.Instances
open TauTrack.NeumannSetzer
open scoped MatrixGroups PeriodPair

local notation "𝒟" => Derivative.normalizedDerivOfComplex

namespace TauTrack.Level353

noncomputable section

private theorem fact_prime_br_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_br_353

/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/

theorem qExpansion_F353MF_ne_zero : qExpansion 1 F353MF ≠ 0 := by
  intro h0; have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_D353Z, PowerSeries.coeff_map, coeff_F353_two, map_zero] at h; norm_num at h

theorem qExpansion_phi353MF_ne_zero : qExpansion 1 phi353MF ≠ 0 := by
  intro h0; have h := congrArg (PowerSeries.coeff 1) h0
  rw [← map_phiInt353, PowerSeries.coeff_map, eq_intCast, map_zero] at h
  have ha1 : an353.getD 1 0 = 1 := by decide
  rw [coeff_phiInt353_eq, qExpansion_cusp353_coeff_eq 1 (by norm_num), ha1] at h; norm_num at h

theorem qExpansion_h353MF_ne_zero : qExpansion 1 h353MF ≠ 0 := by
  intro h0; have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_h353Z, PowerSeries.coeff_map, coeff_h353_two, map_zero] at h; norm_num at h

theorem coeff_zero_F353MF : (qExpansion 1 F353MF).coeff 0 = 0 := by
  rw [← map_D353Z, PowerSeries.coeff_map, coeff_F353_zero]; simp

theorem coeff_zero_A353MF_ne_zero : (qExpansion 1 A353MF).coeff 0 ≠ 0 := by
  rw [← map_A353Z, PowerSeries.coeff_map, coeff_A353_zero]; norm_num

theorem hweq_353 (τ : ℍ) :
    4 * h353MF τ ^ 2 = phi353MF τ ^ 2 * (F353MF τ * (4 * A353MF τ ^ 3 +
      (E353Q.b₂ : ℂ) * A353MF τ ^ 2 * F353MF τ + 2 * (E353Q.b₄ : ℂ) * A353MF τ * F353MF τ ^ 2 +
      (E353Q.b₆ : ℂ) * F353MF τ ^ 3)) := by
  have h := congrFun (congrArg DFunLike.coe sturm20_353) τ
  have hb2 : (E353Q.b₂ : ℂ) = (17 : ℂ) := by norm_num [WeierstrassCurve.b₂]
  have hb4 : (E353Q.b₄ : ℂ) = (8 : ℂ) := by norm_num [WeierstrassCurve.b₄]
  have hb6 : (E353Q.b₆ : ℂ) = (68 : ℂ) := by norm_num [WeierstrassCurve.b₆]
  rw [hb2, hb4, hb6]
  change (36 : ℂ) * (h353MF τ * h353MF τ) =
    (((3 : ℂ) * phi353MF τ) * ((3 : ℂ) * phi353MF τ)) * (F353MF τ * (
      4 * (A353MF τ * (A353MF τ * A353MF τ)) + (17 : ℂ) * ((A353MF τ * A353MF τ) * F353MF τ) +
      (16 : ℂ) * (A353MF τ * (F353MF τ * F353MF τ)) +
      (68 : ℂ) * (F353MF τ * (F353MF τ * F353MF τ)))) at h
  have hd2 : (9 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hd2
  linear_combination h

theorem hφ_eq_353 : (⇑phi353MF : ℍ → ℂ) = fun τ ↦ 2 * cusp353 τ := funext coe_phi353MF

theorem hh_eq_353 : (⇑h353MF : ℍ → ℂ) = fun τ ↦ F353MF τ * 𝒟 (⇑A353MF) τ - A353MF τ * 𝒟 (⇑F353MF) τ :=
  coe_h353MF

def bridge353 : PeriodBridge 353 E353Q :=
  periodBridge_of_weight_eq E353Q cusp353 modularity_E353Q F353MF A353MF phi353MF h353MF
    hφ_eq_353 hh_eq_353 qExpansion_F353MF_ne_zero qExpansion_phi353MF_ne_zero
    qExpansion_h353MF_ne_zero hweq_353

@[simp] theorem bridge353_f : bridge353.f = cusp353 := rfl

/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/

private def cR353 (m : ℕ) : ℝ := ((PowerSeries.coeff m phiInt353 : ℤ) : ℝ) / 2

private theorem coeff_cusp353_eq_cR (m : ℕ) : (qExpansion 1 cusp353).coeff m = (cR353 m : ℂ) := by
  have h := coeff_phiInt353_eq m; rw [cR353]; push_cast; linear_combination -h / 2

private theorem cR353_eq_tab (m : ℕ) (hm : m < 160) : cR353 m = (an353.getD m 0 : ℝ) := by
  have h := coeff_cusp353_eq_cR m; rw [qExpansion_cusp353_coeff_eq m (by omega)] at h; exact_mod_cast h.symm

private theorem abs_cR353_le (m : ℕ) : |cR353 m| ≤ ((17 / 3) : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by
  have h0 := EvenQuatGram.rep_le_four_m_add_one g353_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h0_0 : (0 : ℝ) ≤ g353_0.lattice.representationNumber (2 * m) := by positivity
  have h1 := EvenQuatGram.rep_le_four_m_add_one g353_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h1_0 : (0 : ℝ) ≤ g353_1.lattice.representationNumber (2 * m) := by positivity
  have h2 := EvenQuatGram.rep_le_four_m_add_one g353_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h2_0 : (0 : ℝ) ≤ g353_2.lattice.representationNumber (2 * m) := by positivity
  have h3 := EvenQuatGram.rep_le_four_m_add_one g353_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h3_0 : (0 : ℝ) ≤ g353_3.lattice.representationNumber (2 * m) := by positivity
  have h4 := EvenQuatGram.rep_le_four_m_add_one g353_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h4_0 : (0 : ℝ) ≤ g353_4.lattice.representationNumber (2 * m) := by positivity
  have h5 := EvenQuatGram.rep_le_four_m_add_one g353_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h5_0 : (0 : ℝ) ≤ g353_5.lattice.representationNumber (2 * m) := by positivity
  have h6 := EvenQuatGram.rep_le_four_m_add_one g353_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h6_0 : (0 : ℝ) ≤ g353_6.lattice.representationNumber (2 * m) := by positivity
  have h7 := EvenQuatGram.rep_le_four_m_add_one g353_7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h7_0 : (0 : ℝ) ≤ g353_7.lattice.representationNumber (2 * m) := by positivity
  have h8 := EvenQuatGram.rep_le_four_m_add_one g353_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h8_0 : (0 : ℝ) ≤ g353_8.lattice.representationNumber (2 * m) := by positivity
  have h9 := EvenQuatGram.rep_le_four_m_add_one g353_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h9_0 : (0 : ℝ) ≤ g353_9.lattice.representationNumber (2 * m) := by positivity
  have h10 := EvenQuatGram.rep_le_four_m_add_one g353_10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h10_0 : (0 : ℝ) ≤ g353_10.lattice.representationNumber (2 * m) := by positivity
  have h11 := EvenQuatGram.rep_le_four_m_add_one g353_11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h11_0 : (0 : ℝ) ≤ g353_11.lattice.representationNumber (2 * m) := by positivity
  have h12 := EvenQuatGram.rep_le_four_m_add_one g353_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h12_0 : (0 : ℝ) ≤ g353_12.lattice.representationNumber (2 * m) := by positivity
  have h13 := EvenQuatGram.rep_le_four_m_add_one g353_13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h13_0 : (0 : ℝ) ≤ g353_13.lattice.representationNumber (2 * m) := by positivity
  have h14 := EvenQuatGram.rep_le_four_m_add_one g353_14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h14_0 : (0 : ℝ) ≤ g353_14.lattice.representationNumber (2 * m) := by positivity
  have h15 := EvenQuatGram.rep_le_four_m_add_one g353_15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h15_0 : (0 : ℝ) ≤ g353_15.lattice.representationNumber (2 * m) := by positivity
  have h16 := EvenQuatGram.rep_le_four_m_add_one g353_16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h16_0 : (0 : ℝ) ≤ g353_16.lattice.representationNumber (2 * m) := by positivity
  have h17 := EvenQuatGram.rep_le_four_m_add_one g353_17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h17_0 : (0 : ℝ) ≤ g353_17.lattice.representationNumber (2 * m) := by positivity
  have h18 := EvenQuatGram.rep_le_four_m_add_one g353_18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h18_0 : (0 : ℝ) ≤ g353_18.lattice.representationNumber (2 * m) := by positivity
  have hdef : cR353 m = ((1 : ℝ) * (g353_0.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g353_1.lattice.representationNumber (2 * m) : ℝ) + ((-2) : ℝ) * (g353_2.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g353_3.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g353_4.lattice.representationNumber (2 * m) : ℝ) + ((-2) : ℝ) * (g353_5.lattice.representationNumber (2 * m) : ℝ) + ((-2) : ℝ) * (g353_6.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g353_7.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g353_8.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g353_9.lattice.representationNumber (2 * m) : ℝ) + ((-3) : ℝ) * (g353_10.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g353_11.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g353_12.lattice.representationNumber (2 * m) : ℝ) + ((-2) : ℝ) * (g353_13.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g353_14.lattice.representationNumber (2 * m) : ℝ) + ((-3) : ℝ) * (g353_15.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g353_16.lattice.representationNumber (2 * m) : ℝ) + (2 : ℝ) * (g353_17.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g353_18.lattice.representationNumber (2 * m) : ℝ)) / 6 := by
    have h1 := congrArg (PowerSeries.coeff m) (brandt353.C_d_mul_phiInt two_mul_d_dvd_R353)
    rw [← phiS353Z_eq_mk_R, PowerSeries.coeff_C_mul] at h1
    have h1' : brandt353.d * PowerSeries.coeff m phiInt353 = PowerSeries.coeff m phiS353Z := h1
    have h2 : ((brandt353.d : ℤ) : ℝ) * ((PowerSeries.coeff m phiInt353 : ℤ) : ℝ) = ((PowerSeries.coeff m phiS353Z : ℤ) : ℝ) := by exact_mod_cast h1'
    have h3 : (PowerSeries.coeff m phiS353Z : ℤ) = (1) * (g353_0.lattice.representationNumber (2 * m) : ℤ) + ((-1)) * (g353_1.lattice.representationNumber (2 * m) : ℤ) + ((-2)) * (g353_2.lattice.representationNumber (2 * m) : ℤ) + (2) * (g353_3.lattice.representationNumber (2 * m) : ℤ) + (2) * (g353_4.lattice.representationNumber (2 * m) : ℤ) + ((-2)) * (g353_5.lattice.representationNumber (2 * m) : ℤ) + ((-2)) * (g353_6.lattice.representationNumber (2 * m) : ℤ) + (2) * (g353_7.lattice.representationNumber (2 * m) : ℤ) + (2) * (g353_8.lattice.representationNumber (2 * m) : ℤ) + (2) * (g353_9.lattice.representationNumber (2 * m) : ℤ) + ((-3)) * (g353_10.lattice.representationNumber (2 * m) : ℤ) + (2) * (g353_11.lattice.representationNumber (2 * m) : ℤ) + ((-1)) * (g353_12.lattice.representationNumber (2 * m) : ℤ) + ((-2)) * (g353_13.lattice.representationNumber (2 * m) : ℤ) + (1) * (g353_14.lattice.representationNumber (2 * m) : ℤ) + ((-3)) * (g353_15.lattice.representationNumber (2 * m) : ℤ) + ((-1)) * (g353_16.lattice.representationNumber (2 * m) : ℤ) + (2) * (g353_17.lattice.representationNumber (2 * m) : ℤ) + (1) * (g353_18.lattice.representationNumber (2 * m) : ℤ) := by
      rw [phiS353Z]; simp only [map_add, map_zero, coeff_C_mul, TauTrack.BSDLadder.Kronecker.coeff_thetaZ]; ring
    have hd : ((brandt353.d : ℤ) : ℝ) = (3 : ℝ) := by simp [brandt353]
    rw [cR353]; rw [h3] at h2; rw [hd] at h2; push_cast at h2; linarith
  rw [hdef, abs_le]; constructor <;> linarith

private theorem q353_bounds :
    ((71 / 100) : ℝ) ≤ Real.exp (-(2 * π * (1 / √(353 : ℝ)))) ∧
    Real.exp (-(2 * π * (1 / √(353 : ℝ)))) ≤ ((18 / 25) : ℝ) := by
  have hs0 : 0 < √(353 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : ((93941 / 5000) : ℝ) < √(353 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(353 : ℝ) < ((187883 / 10000) : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(353 : ℝ)) = 2 * π / √(353 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(353 : ℝ) ≤ ((31416 / 93941) : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
    have hb := Real.exp_bound' (x := ((31416 / 93941) : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have hle : Real.exp (2 * π / √(353 : ℝ)) ≤ (((71 / 100) : ℝ))⁻¹ := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hle
  · have harg : ((62830 / 187883) : ℝ) ≤ 2 * π / √(353 : ℝ) := by rw [le_div_iff₀ hs0]; nlinarith
    have hs := Real.sum_le_exp_of_nonneg (x := ((62830 / 187883) : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    have hge : (((18 / 25) : ℝ))⁻¹ ≤ Real.exp (2 * π / √(353 : ℝ)) := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; exact hge

set_option maxRecDepth 200000 in
private theorem frickeSumLo_353_gt :
    ((129 / 100) : ℚ) < 2 * (frickeSumLo an353 160 (71 / 100) (18 / 25) - (7 / 2000)) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem frickeSumHi_353_lt :
    2 * (frickeSumHi an353 160 (71 / 100) (18 / 25) + (7 / 2000)) < (141 / 100) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tail_le_353 :
    ((17 / 3) : ℚ) * 1200000 * ((6 / 5 : ℚ) * (18 / 25)) ^ 160 /
      (1 - (6 / 5 : ℚ) * (18 / 25)) ≤ (7 / 2000) := by
  decide +kernel

theorem L353_re_bounds :
    ((129 / 100) : ℝ) < (ModularForm.L two_pos cusp353 1).re ∧
    (ModularForm.L two_pos cusp353 1).re < ((141 / 100) : ℝ) := by
  have h := L_re_bounds_of_fricke_table cusp353 frickeEigen_cusp353 cR353 coeff_cusp353_eq_cR
    an353 160 (by norm_num) cR353_eq_tab (by norm_num) abs_cR353_le
    (qlo := (71 / 100)) (qhi := (18 / 25)) (by norm_num)
    (by push_cast; exact q353_bounds.1) (by push_cast; exact q353_bounds.2)
    (by push_cast; norm_num) (err_tail := (7 / 2000)) (by
      have ht := Rat.cast_le (K := ℝ).mpr tail_le_353; push_cast at ht ⊢; exact ht)
  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_353_gt
  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_353_lt
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

theorem L353_re_pos : 0 < (ModularForm.L two_pos cusp353 1).re := lt_trans (by norm_num) L353_re_bounds.1

/-! ## 3. Real period bounds -/

theorem isGlobalMinimal_E353Q : E353Q.IsGlobalMinimal ℤ :=
  isGlobalMinimal_nsE1 hN_ns_353

theorem minimalRealPeriod_E353Q_ge : ((49 / 25) : ℝ) ≤ E353Q.minimalRealPeriod := by
  refine minimalRealPeriod_ge_of_two_bounds E353Q isGlobalMinimal_E353Q (by change (curve353.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve353]; norm_num)
    (g₂ := (97 / 12)) (g₃ := (-14705 / 216))
    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])
    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])
    (a₁ := (-17 / 6)) (a₂ := (35 / 12)) (s := 0)
    (M₁ := 89) (M₂ := 6) (B := (49 / 25))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro X hX
    set t : ℝ := X - (-17 / 6)
    have ht : 0 < t := sub_pos.mpr hX
    have hid : 4 * X ^ 3 - (97 / 12) * X - (-14705 / 216) =
        t * (4 * (t + (-17 / 4)) ^ 2 + 16) + 0 := by simp only [t]; ring
    rw [hid]; nlinarith [sq_nonneg (t + (-17 / 4))]
  · intro X hX
    set t : ℝ := X - (-17 / 6)
    set u : ℝ := (35 / 12) - X
    have ht : 0 < t := sub_pos.mpr hX.1
    have hu : 0 < u := sub_pos.mpr hX.2
    have hid : 89 * t - (4 * X ^ 3 - (97 / 12) * X - (-14705 / 216)) =
        t * ((3 / 23) * u + (256 / 23) * t + 4 * t * u) := by simp only [t, u]; ring
    have hnn : 0 ≤ t * ((3 / 23) * u + (256 / 23) * t + 4 * t * u) := by positivity
    linarith
  · intro X hX
    set u : ℝ := X - (35 / 12)
    have hu : 0 < u := sub_pos.mpr hX
    have hid : 6 * (X - 0) ^ 3 - (4 * X ^ 3 - (97 / 12) * X - (-14705 / 216)) =
        2 * u ^ 3 + (35 / 2) * u ^ 2 + (473 / 8) * u + (1475 / 288) := by simp only [u]; ring
    have hnn : 0 ≤ 2 * u ^ 3 + (35 / 2) * u ^ 2 + (473 / 8) * u + (1475 / 288) := by positivity
    linarith
  · have h2 : ((19 / 20) : ℝ) ≤ 4 / √(6 * ((35 / 12) - 0)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((19 / 20) : ℝ) * √(6 * ((35 / 12) - 0))) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (6 * ((35 / 12) - 0))]
    have h1 : ((101 / 100) : ℝ) ≤ 4 * √((35 / 12) - (-17 / 6)) / √(89) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((101 / 100) : ℝ) * √(89)) ^ 2 ≤ (4 * √((35 / 12) - (-17 / 6))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (89 : ℝ), Real.sqrt_nonneg (((35 / 12) : ℝ) - (-17 / 6))]
    linarith

/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/

private theorem manin_353_mem : (2 : ℂ) * ModularForm.L two_pos bridge353.f 1 ∈ (E353Q.baseChange ℂ).periodLattice := by
  have h1 := manin_mul_L_mem_periodLattice bridge353 (p := 3) (by norm_num) (by norm_num) (2) (by
    have hT := heckeT_cusp353_prime (ℓ := 3) (by norm_num)
    have ha : an353.getD 3 0 = 2 := by decide
    rw [qExpansion_cusp353_coeff_eq 3 (by norm_num), ha] at hT; exact_mod_cast hT)
  simpa using h1

theorem L353_re_lt_minimalRealPeriod :
    (ModularForm.L two_pos cusp353 1).re < E353Q.minimalRealPeriod := by
  linarith [L353_re_bounds.2, minimalRealPeriod_E353Q_ge]

theorem L353_re_lt_three_halves :
    (2 : ℝ) * (ModularForm.L two_pos cusp353 1).re < (3 : ℝ) * E353Q.minimalRealPeriod := by
  linarith [L353_re_bounds.1, L353_re_lt_minimalRealPeriod]

theorem nonsingular_T0_353 : E353Q.toAffine.Nonsingular (-17 / 4) (17 / 8) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]; norm_num

def fricke353 : bridge353.FrickeRelation (-1) :=
  frickeRelation_of_two_torsion bridge353 frickeEigen_cusp353 isGlobalMinimal_E353Q
    (by change (curve353.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve353]; norm_num) manin_353_mem L353_re_pos L353_re_lt_minimalRealPeriod
    nonsingular_T0_353 (by simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)
    fun X hX ↦ by
      have hb2 : (E353Q.b₂ : ℝ) = 17 := by norm_num [WeierstrassCurve.b₂]
      have hb4 : (E353Q.b₄ : ℝ) = 8 := by norm_num [WeierstrassCurve.b₄]
      have hb6 : (E353Q.b₆ : ℝ) = 68 := by norm_num [WeierstrassCurve.b₆]
      rw [hb2, hb4, hb6] at hX
      have hfac : (4 * X + (17 : ℝ)) * (X ^ 2 + 4) = 0 := by linear_combination hX
      have hpos : (0 : ℝ) < X ^ 2 + 4 := by nlinarith [sq_nonneg X]
      have hlin := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      linarith

theorem fricke353_T₀_ne_zero : fricke353.T₀ ≠ 0 := Affine.Point.some_ne_zero _

end

end TauTrack.Level353
