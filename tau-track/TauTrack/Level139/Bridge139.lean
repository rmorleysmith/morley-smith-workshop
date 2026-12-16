/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Modularity139
import TauTrack.HeegnerDenom.PrimeLevelBridge

/-!
# Period bridge, `FrickeRelation`, and `L(f_139, 1)` evaluation for `139a1`
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.HeegnerBridge.Instances
open scoped MatrixGroups PeriodPair

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Level139

/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/

theorem qExpansion_F139MF_ne_zero : qExpansion 1 F139MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_F139, PowerSeries.coeff_map, coeff_F139_two, map_zero] at h
  norm_num at h

theorem qExpansion_phi139MF_ne_zero : qExpansion 1 phi139MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 1) h0
  rw [← map_phi139, PowerSeries.coeff_map, eq_intCast, map_zero] at h
  have ha1 : an139.getD 1 0 = 1 := by decide
  rw [coeff_phi139_eq, qExpansion_cusp139_coeff_eq 1 (by norm_num), ha1] at h
  norm_num at h

theorem qExpansion_h139MF_ne_zero : qExpansion 1 h139MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_h139, PowerSeries.coeff_map, coeff_h139_two, map_zero] at h
  norm_num at h

theorem coeff_zero_F139MF : (qExpansion 1 F139MF).coeff 0 = 0 := by
  rw [← map_F139, PowerSeries.coeff_map, coeff_F139_zero]; simp

theorem coeff_zero_G139MF_ne_zero : (qExpansion 1 G139MF).coeff 0 ≠ 0 := by
  rw [← map_G139, PowerSeries.coeff_map, coeff_G139_zero]; norm_num

theorem hweq_139 (τ : ℍ) :
    4 * h139MF τ ^ 2 = phi139MF τ ^ 2 * (F139MF τ * (4 * G139MF τ ^ 3 +
      (E139Q.b₂ : ℂ) * G139MF τ ^ 2 * F139MF τ + 2 * (E139Q.b₄ : ℂ) * G139MF τ * F139MF τ ^ 2 +
      (E139Q.b₆ : ℂ) * F139MF τ ^ 3)) := by
  have h := congrFun (congrArg DFunLike.coe sturm12_139) τ
  change 4 * (h139MF τ * h139MF τ) = (phi139MF τ * phi139MF τ) * (F139MF τ * (
    4 * (G139MF τ * (G139MF τ * G139MF τ)) + (5 : ℂ) * ((G139MF τ * G139MF τ) * F139MF τ) +
    ((-12) : ℂ) * (G139MF τ * (F139MF τ * F139MF τ)) +
    ((-16) : ℂ) * (F139MF τ * (F139MF τ * F139MF τ)))) at h
  have hb2 : (E139Q.b₂ : ℂ) = (5 : ℂ) := by norm_num [WeierstrassCurve.b₂]
  have hb4 : (E139Q.b₄ : ℂ) = ((-6) : ℂ) := by norm_num [WeierstrassCurve.b₄]
  have hb6 : (E139Q.b₆ : ℂ) = ((-16) : ℂ) := by norm_num [WeierstrassCurve.b₆]
  rw [hb2, hb4, hb6]; linear_combination h

theorem hφ_eq_139 : (⇑phi139MF : ℍ → ℂ) = fun τ ↦ 2 * cusp139 τ := funext coe_phi139MF

theorem hh_eq_139 : (⇑h139MF : ℍ → ℂ) = fun τ ↦ F139MF τ * 𝒟 (⇑G139MF) τ - G139MF τ * 𝒟 (⇑F139MF) τ :=
  coe_h139MF

/-- **Period bridge for `139a1`**. -/
def bridge139 : PeriodBridge 139 E139Q :=
  periodBridge_of_weight_eq E139Q cusp139 modularity_E139Q F139MF G139MF phi139MF h139MF
    hφ_eq_139 hh_eq_139 qExpansion_F139MF_ne_zero qExpansion_phi139MF_ne_zero
    qExpansion_h139MF_ne_zero hweq_139

@[simp] theorem bridge139_f : bridge139.f = cusp139 := rfl

theorem frickeEigen_cusp139 : FrickeEigen cusp139 (-1) :=
  frickeEigen_neg_one_of_slash cusp139 slash_fricke_cusp139

/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/

private def cR139 (m : ℕ) : ℝ := ((coeff m phi139 : ℤ) : ℝ) / 2

private theorem coeff_cusp139_eq_cR (m : ℕ) : (qExpansion 1 cusp139).coeff m = (cR139 m : ℂ) := by
  have h := coeff_phi139_eq m; rw [cR139]; push_cast; linear_combination -h / 2

private theorem cR139_eq_tab (m : ℕ) (hm : m < 65) : cR139 m = (an139.getD m 0 : ℝ) := by
  have h := coeff_cusp139_eq_cR m; rw [qExpansion_cusp139_coeff_eq m (by omega)] at h; exact_mod_cast h.symm

private theorem abs_cR139_le (m : ℕ) : |cR139 m| ≤ (3 : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by
  have h0 := EvenQuatGram.rep_le_four_m_add_one g139_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h0_0 : (0 : ℝ) ≤ g139_0.lattice.representationNumber (2 * m) := by positivity
  have h1 := EvenQuatGram.rep_le_four_m_add_one g139_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h1_0 : (0 : ℝ) ≤ g139_1.lattice.representationNumber (2 * m) := by positivity
  have h2 := EvenQuatGram.rep_le_four_m_add_one g139_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h2_0 : (0 : ℝ) ≤ g139_2.lattice.representationNumber (2 * m) := by positivity
  have h3 := EvenQuatGram.rep_le_four_m_add_one g139_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h3_0 : (0 : ℝ) ≤ g139_3.lattice.representationNumber (2 * m) := by positivity
  have h4 := EvenQuatGram.rep_le_four_m_add_one g139_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h4_0 : (0 : ℝ) ≤ g139_4.lattice.representationNumber (2 * m) := by positivity
  have h5 := EvenQuatGram.rep_le_four_m_add_one g139_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h5_0 : (0 : ℝ) ≤ g139_5.lattice.representationNumber (2 * m) := by positivity
  have hdef : cR139 m = ((1 : ℝ) * (g139_0.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g139_1.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g139_2.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g139_3.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g139_4.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g139_5.lattice.representationNumber (2 * m) : ℝ)) / 2 := by
    rw [cR139, phi139]; simp only [map_add, coeff_C_mul, coeff_thetaZ]; push_cast; ring
  rw [hdef, abs_le]; constructor <;> linarith

private theorem q139_bounds :
    ((29 / 50) : ℝ) ≤ Real.exp (-(2 * π * (1 / √(139 : ℝ)))) ∧
    Real.exp (-(2 * π * (1 / √(139 : ℝ)))) ≤ ((3 / 5) : ℝ) := by
  have hs0 : 0 < √(139 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : ((11789 / 1000) : ℝ) < √(139 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(139 : ℝ) < ((1179 / 100) : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(139 : ℝ)) = 2 * π / √(139 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(139 : ℝ) ≤ ((31416 / 58945) : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
    have hb := Real.exp_bound' (x := ((31416 / 58945) : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have hle : Real.exp (2 * π / √(139 : ℝ)) ≤ (((29 / 50) : ℝ))⁻¹ := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hle
  · have harg : ((6283 / 11790) : ℝ) ≤ 2 * π / √(139 : ℝ) := by rw [le_div_iff₀ hs0]; nlinarith
    have hs := Real.sum_le_exp_of_nonneg (x := ((6283 / 11790) : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    have hge : (((3 / 5) : ℝ))⁻¹ ≤ Real.exp (2 * π / √(139 : ℝ)) := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; exact hge

set_option maxRecDepth 200000 in
private theorem frickeSumLo_139_gt :
    (0 : ℚ) < 2 * (frickeSumLo an139 65 (29 / 50) (3 / 5) - (7 / 1000)) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem frickeSumHi_139_lt :
    2 * (frickeSumHi an139 65 (29 / 50) (3 / 5) + (7 / 1000)) < (183 / 100) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tail_le_139 :
    (3 : ℚ) * 1200000 * ((6 / 5 : ℚ) * (3 / 5)) ^ 65 /
      (1 - (6 / 5 : ℚ) * (3 / 5)) ≤ (7 / 1000) := by
  decide +kernel

theorem L139_re_bounds :
    0 < (ModularForm.L two_pos cusp139 1).re ∧
    (ModularForm.L two_pos cusp139 1).re < ((183 / 100) : ℝ) := by
  have h := L_re_bounds_of_fricke_table cusp139 frickeEigen_cusp139 cR139 coeff_cusp139_eq_cR
    an139 65 (by norm_num) cR139_eq_tab (by norm_num) abs_cR139_le
    (qlo := (29 / 50)) (qhi := (3 / 5)) (by norm_num)
    (by push_cast; exact q139_bounds.1) (by push_cast; exact q139_bounds.2)
    (by push_cast; norm_num) (err_tail := (7 / 1000)) (by
      have ht := Rat.cast_le (K := ℝ).mpr tail_le_139; push_cast at ht ⊢; exact ht)
  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_139_gt
  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_139_lt
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

theorem L139_re_pos : 0 < (ModularForm.L two_pos cusp139 1).re := L139_re_bounds.1

/-! ## 3. Real period lower bound `Ω(E) ≥ B` -/

theorem isGlobalMinimal_E139Q : E139Q.IsGlobalMinimal ℤ :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve139
    (by rw [Δ_curve139, Int.isCoprime_iff_gcd_eq_one]; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; decide)

theorem minimalRealPeriod_E139Q_ge : ((133 / 100) : ℝ) ≤ E139Q.minimalRealPeriod := by
  refine minimalRealPeriod_ge_of_two_bounds E139Q isGlobalMinimal_E139Q
    (by change (curve139.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve139]; norm_num)
    (g₂ := (169 / 12)) (g₃ := (2251 / 216))
    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])
    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])
    (a₁ := (9 / 4)) (a₂ := (9 / 4)) (s := 0)
    (M₁ := 1) (M₂ := 4) (B := (133 / 100))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro X hX
    set t : ℝ := X - (9 / 4)
    have ht : 0 < t := sub_pos.mpr hX
    have hid : 4 * X ^ 3 - (169 / 12) * X - (2251 / 216) =
        4 * t ^ 3 + 27 * t ^ 2 + (140 / 3) * t + (373 / 108) := by simp only [t]; ring
    rw [hid]; nlinarith [sq_nonneg t]
  · intro X hX; exfalso; exact absurd (hX.1.trans hX.2) (lt_irrefl _)
  · intro X hX
    set u : ℝ := X - (9 / 4)
    have hu : 0 < u := sub_pos.mpr hX
    have hid : 4 * (X - 0) ^ 3 - (4 * X ^ 3 - (169 / 12) * X - (2251 / 216)) =
        0 * u ^ 3 + 0 * u ^ 2 + (169 / 12) * u + (18191 / 432) := by simp only [u]; ring
    have hnn : 0 ≤ 0 * u ^ 3 + 0 * u ^ 2 + (169 / 12) * u + (18191 / 432) := by positivity
    linarith
  · have h2 : ((133 / 100) : ℝ) ≤ 4 / √(4 * ((9 / 4) - 0)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((133 / 100) : ℝ) * √(4 * ((9 / 4) - 0))) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (4 * ((9 / 4) - 0))]
    have h1 : (0 : ℝ) ≤ 4 * √((9 / 4) - (9 / 4)) / √(1) := by positivity
    linarith

/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/

private theorem manin_139_mem : (1 : ℂ) * ModularForm.L two_pos bridge139.f 1 ∈ (E139Q.baseChange ℂ).periodLattice := by
  have h1 := manin_mul_L_mem_periodLattice bridge139 (p := 2) (by norm_num) (by norm_num) (1) (by
    have hT := heckeT_cusp139_prime (ℓ := 2) (by norm_num)
    have ha : an139.getD 2 0 = 1 := by decide
    rw [qExpansion_cusp139_coeff_eq 2 (by norm_num), ha] at hT; exact_mod_cast hT)
  have h2 := manin_mul_L_mem_periodLattice bridge139 (p := 5) (by norm_num) (by norm_num) (-1) (by
    have hT := heckeT_cusp139_prime (ℓ := 5) (by norm_num)
    have ha : an139.getD 5 0 = -1 := by decide
    rw [qExpansion_cusp139_coeff_eq 5 (by norm_num), ha] at hT; exact_mod_cast hT)
  have hcomb := Submodule.add_mem _ (Submodule.smul_mem _ (-3 : ℤ) h1) (Submodule.smul_mem _ (1 : ℤ) h2)
  simp only [zsmul_eq_mul] at hcomb
  convert hcomb using 1; push_cast; ring

theorem L139_re_lt_two_minimalRealPeriod :
    (ModularForm.L two_pos cusp139 1).re < 2 * E139Q.minimalRealPeriod := by
  linarith [L139_re_bounds.2, minimalRealPeriod_E139Q_ge]

/-- **Fricke relation for `139a1`** with `T₀ = 0`. -/
def fricke139 : bridge139.FrickeRelation (-1) :=
  frickeRelation_of_trivial_torsion bridge139 frickeEigen_cusp139 (by simpa using manin_139_mem)

theorem fricke139_T₀ : fricke139.T₀ = 0 := rfl

end TauTrack.Level139
