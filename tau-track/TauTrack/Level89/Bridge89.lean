/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Modularity89
public import TauTrack.HeegnerDenom.PrimeLevelBridge

/-!
# Period bridge, `FrickeRelation`, and `L(f_89, 1)` evaluation for `89b1`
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

namespace TauTrack.Level89

/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/

theorem qExpansion_F89MF_ne_zero : qExpansion 1 F89MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_F89, PowerSeries.coeff_map, coeff_F89_two, map_zero] at h
  norm_num at h

theorem qExpansion_phi89MF_ne_zero : qExpansion 1 phi89MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 1) h0
  rw [← map_phi89, PowerSeries.coeff_map, eq_intCast, map_zero] at h
  have ha1 : an89.getD 1 0 = 1 := by decide
  rw [coeff_phi89_eq, qExpansion_cusp89_coeff_eq 1 (by norm_num), ha1] at h
  norm_num at h

theorem qExpansion_h89MF_ne_zero : qExpansion 1 h89MF ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 2) h0
  rw [← map_h89, PowerSeries.coeff_map, coeff_h89_two, map_zero] at h
  norm_num at h

theorem coeff_zero_F89MF : (qExpansion 1 F89MF).coeff 0 = 0 := by
  rw [← map_F89, PowerSeries.coeff_map, coeff_F89_zero]; simp

theorem coeff_zero_G89MF_ne_zero : (qExpansion 1 G89MF).coeff 0 ≠ 0 := by
  rw [← map_G89, PowerSeries.coeff_map, coeff_G89_zero]; norm_num

theorem hweq_89 (τ : ℍ) :
    4 * h89MF τ ^ 2 = phi89MF τ ^ 2 * (F89MF τ * (4 * G89MF τ ^ 3 +
      (E89Q.b₂ : ℂ) * G89MF τ ^ 2 * F89MF τ + 2 * (E89Q.b₄ : ℂ) * G89MF τ * F89MF τ ^ 2 +
      (E89Q.b₆ : ℂ) * F89MF τ ^ 3)) := by
  have h := congrFun (congrArg DFunLike.coe sturm20_89) τ
  change 4 * (h89MF τ * h89MF τ) = (phi89MF τ * phi89MF τ) * (F89MF τ * (
    4 * (G89MF τ * (G89MF τ * G89MF τ)) + (5 : ℂ) * ((G89MF τ * G89MF τ) * F89MF τ) +
    (16 : ℂ) * (G89MF τ * (F89MF τ * F89MF τ)) +
    (20 : ℂ) * (F89MF τ * (F89MF τ * F89MF τ)))) at h
  have hb2 : (E89Q.b₂ : ℂ) = (5 : ℂ) := by norm_num [WeierstrassCurve.b₂]
  have hb4 : (E89Q.b₄ : ℂ) = (8 : ℂ) := by norm_num [WeierstrassCurve.b₄]
  have hb6 : (E89Q.b₆ : ℂ) = (20 : ℂ) := by norm_num [WeierstrassCurve.b₆]
  rw [hb2, hb4, hb6]; linear_combination h

theorem hφ_eq_89 : (⇑phi89MF : ℍ → ℂ) = fun τ ↦ 2 * cusp89 τ := funext coe_phi89MF

theorem hh_eq_89 : (⇑h89MF : ℍ → ℂ) = fun τ ↦ F89MF τ * 𝒟 (⇑G89MF) τ - G89MF τ * 𝒟 (⇑F89MF) τ :=
  coe_h89MF

/-- **Period bridge for `89b1`**. -/
def bridge89 : PeriodBridge 89 E89Q :=
  periodBridge_of_weight_eq E89Q cusp89 modularity_E89Q F89MF G89MF phi89MF h89MF
    hφ_eq_89 hh_eq_89 qExpansion_F89MF_ne_zero qExpansion_phi89MF_ne_zero
    qExpansion_h89MF_ne_zero hweq_89

@[simp] theorem bridge89_f : bridge89.f = cusp89 := rfl

theorem frickeEigen_cusp89 : FrickeEigen cusp89 (-1) :=
  frickeEigen_neg_one_of_slash cusp89 slash_fricke_cusp89

/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/

private def cR89 (m : ℕ) : ℝ := ((coeff m phi89 : ℤ) : ℝ) / 2

private theorem coeff_cusp89_eq_cR (m : ℕ) : (qExpansion 1 cusp89).coeff m = (cR89 m : ℂ) := by
  have h := coeff_phi89_eq m; rw [cR89]; push_cast; linear_combination -h / 2

private theorem cR89_eq_tab (m : ℕ) (hm : m < 45) : cR89 m = (an89.getD m 0 : ℝ) := by
  have h := coeff_cusp89_eq_cR m; rw [qExpansion_cusp89_coeff_eq m (by omega)] at h; exact_mod_cast h.symm

private theorem abs_cR89_le (m : ℕ) : |cR89 m| ≤ (4 : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by
  have h0 := EvenQuatGram.rep_le_four_m_add_one g89_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h0_0 : (0 : ℝ) ≤ g89_0.lattice.representationNumber (2 * m) := by positivity
  have h1 := EvenQuatGram.rep_le_four_m_add_one g89_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h1_0 : (0 : ℝ) ≤ g89_1.lattice.representationNumber (2 * m) := by positivity
  have h2 := EvenQuatGram.rep_le_four_m_add_one g89_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h2_0 : (0 : ℝ) ≤ g89_2.lattice.representationNumber (2 * m) := by positivity
  have h3 := EvenQuatGram.rep_le_four_m_add_one g89_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h3_0 : (0 : ℝ) ≤ g89_3.lattice.representationNumber (2 * m) := by positivity
  have h4 := EvenQuatGram.rep_le_four_m_add_one g89_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h4_0 : (0 : ℝ) ≤ g89_4.lattice.representationNumber (2 * m) := by positivity
  have h5 := EvenQuatGram.rep_le_four_m_add_one g89_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h5_0 : (0 : ℝ) ≤ g89_5.lattice.representationNumber (2 * m) := by positivity
  have h6 := EvenQuatGram.rep_le_four_m_add_one g89_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h6_0 : (0 : ℝ) ≤ g89_6.lattice.representationNumber (2 * m) := by positivity
  have h7 := EvenQuatGram.rep_le_four_m_add_one g89_7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m
  have h7_0 : (0 : ℝ) ≤ g89_7.lattice.representationNumber (2 * m) := by positivity
  have hdef : cR89 m = ((1 : ℝ) * (g89_0.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g89_1.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g89_2.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g89_3.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g89_4.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g89_5.lattice.representationNumber (2 * m) : ℝ) + (1 : ℝ) * (g89_6.lattice.representationNumber (2 * m) : ℝ) + ((-1) : ℝ) * (g89_7.lattice.representationNumber (2 * m) : ℝ)) / 2 := by
    rw [cR89, phi89]; simp only [map_add, coeff_C_mul, coeff_thetaZ]; push_cast; ring
  rw [hdef, abs_le]; constructor <;> linarith

private theorem q89_bounds :
    ((1 / 2) : ℝ) ≤ Real.exp (-(2 * π * (1 / √(89 : ℝ)))) ∧
    Real.exp (-(2 * π * (1 / √(89 : ℝ)))) ≤ ((13 / 25) : ℝ) := by
  have hs0 : 0 < √(89 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : ((9433 / 1000) : ℝ) < √(89 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(89 : ℝ) < ((4717 / 500) : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(89 : ℝ)) = 2 * π / √(89 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(89 : ℝ) ≤ ((31416 / 47165) : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
    have hb := Real.exp_bound' (x := ((31416 / 47165) : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have hle : Real.exp (2 * π / √(89 : ℝ)) ≤ (((1 / 2) : ℝ))⁻¹ := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hle
  · have harg : ((6283 / 9434) : ℝ) ≤ 2 * π / √(89 : ℝ) := by rw [le_div_iff₀ hs0]; nlinarith
    have hs := Real.sum_le_exp_of_nonneg (x := ((6283 / 9434) : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    have hge : (((13 / 25) : ℝ))⁻¹ ≤ Real.exp (2 * π / √(89 : ℝ)) := by
      have h1 := Real.exp_le_exp.mpr harg; linarith
    rw [ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; exact hge

set_option maxRecDepth 200000 in
private theorem frickeSumLo_89_gt :
    (0 : ℚ) < 2 * (frickeSumLo an89 45 (1 / 2) (13 / 25) - (1 / 125)) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem frickeSumHi_89_lt :
    2 * (frickeSumHi an89 45 (1 / 2) (13 / 25) + (1 / 125)) < (37 / 25) := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tail_le_89 :
    (4 : ℚ) * 1200000 * ((6 / 5 : ℚ) * (13 / 25)) ^ 45 /
      (1 - (6 / 5 : ℚ) * (13 / 25)) ≤ (1 / 125) := by
  decide +kernel

theorem L89_re_bounds :
    0 < (ModularForm.L two_pos cusp89 1).re ∧
    (ModularForm.L two_pos cusp89 1).re < ((37 / 25) : ℝ) := by
  have h := L_re_bounds_of_fricke_table cusp89 frickeEigen_cusp89 cR89 coeff_cusp89_eq_cR
    an89 45 (by norm_num) cR89_eq_tab (by norm_num) abs_cR89_le
    (qlo := (1 / 2)) (qhi := (13 / 25)) (by norm_num)
    (by push_cast; exact q89_bounds.1) (by push_cast; exact q89_bounds.2)
    (by push_cast; norm_num) (err_tail := (1 / 125)) (by
      have ht := Rat.cast_le (K := ℝ).mpr tail_le_89; push_cast at ht ⊢; exact ht)
  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_89_gt
  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_89_lt
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

theorem L89_re_pos : 0 < (ModularForm.L two_pos cusp89 1).re := L89_re_bounds.1

/-! ## 3. Real period lower bound `Ω(E) ≥ B` -/

theorem isGlobalMinimal_E89Q : E89Q.IsGlobalMinimal ℤ :=
  isGlobalMinimal_nsE1 hN_ns_89

theorem minimalRealPeriod_E89Q_ge : ((42 / 25) : ℝ) ≤ E89Q.minimalRealPeriod := by
  refine minimalRealPeriod_ge_of_two_bounds E89Q isGlobalMinimal_E89Q
    (by change (curve89.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve89]; norm_num)
    (g₂ := (-167 / 12)) (g₃ := (-3005 / 216))
    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])
    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])
    (a₁ := (-3 / 4)) (a₂ := (-3 / 4)) (s := (-2))
    (M₁ := 1) (M₂ := (9 / 2)) (B := (42 / 25))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro X hX
    set t : ℝ := X - (-3 / 4)
    have ht : 0 < t := sub_pos.mpr hX
    have hid : 4 * X ^ 3 - (-167 / 12) * X - (-3005 / 216) =
        t * (4 * (t + (-9 / 8)) ^ 2 + (749 / 48)) + (193 / 108) := by simp only [t]; ring
    rw [hid]; nlinarith [sq_nonneg (t + (-9 / 8))]
  · intro X hX; exfalso; exact absurd (hX.1.trans hX.2) (lt_irrefl _)
  · intro X hX
    set u : ℝ := X - (-3 / 4)
    have hu : 0 < u := sub_pos.mpr hX
    have hid : (9 / 2) * (X - (-2)) ^ 3 - (4 * X ^ 3 - (-167 / 12) * X - (-3005 / 216)) =
        (1 / 2) * u ^ 3 + (207 / 8) * u ^ 2 + (41 / 96) * u + (24199 / 3456) := by simp only [u]; ring
    have hnn : 0 ≤ (1 / 2) * u ^ 3 + (207 / 8) * u ^ 2 + (41 / 96) * u + (24199 / 3456) := by positivity
    linarith
  · have h2 : ((42 / 25) : ℝ) ≤ 4 / √((9 / 2) * ((-3 / 4) - (-2))) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (((42 / 25) : ℝ) * √((9 / 2) * ((-3 / 4) - (-2)))) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((9 / 2) * ((-3 / 4) - (-2)))]
    have h1 : (0 : ℝ) ≤ 4 * √((-3 / 4) - (-3 / 4)) / √(1) := by positivity
    linarith

/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/

private theorem manin_89_mem : (2 : ℂ) * ModularForm.L two_pos bridge89.f 1 ∈ (E89Q.baseChange ℂ).periodLattice := by
  have h1 := manin_mul_L_mem_periodLattice bridge89 (p := 2) (by norm_num) (by norm_num) (1) (by
    have hT := heckeT_cusp89_prime (ℓ := 2) (by norm_num)
    have ha : an89.getD 2 0 = 1 := by decide
    rw [qExpansion_cusp89_coeff_eq 2 (by norm_num), ha] at hT; exact_mod_cast hT)
  simpa using h1

theorem L89_re_lt_minimalRealPeriod :
    (ModularForm.L two_pos cusp89 1).re < E89Q.minimalRealPeriod := by
  linarith [L89_re_bounds.2, minimalRealPeriod_E89Q_ge]

theorem L89_re_lt_three_halves :
    (2 : ℝ) * (ModularForm.L two_pos cusp89 1).re < (3 : ℝ) * E89Q.minimalRealPeriod := by
  linarith [L89_re_bounds.1, L89_re_lt_minimalRealPeriod]

theorem nonsingular_T0_89 : E89Q.toAffine.Nonsingular (-5 / 4) (5 / 8) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **Fricke relation for `89b1`** with 2-torsion point `T₀ = (-5/4, 5/8)`. -/
def fricke89 : bridge89.FrickeRelation (-1) :=
  frickeRelation_of_two_torsion bridge89 frickeEigen_cusp89 isGlobalMinimal_E89Q
    (by change (curve89.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve89]; norm_num)
    manin_89_mem L89_re_pos L89_re_lt_minimalRealPeriod
    nonsingular_T0_89 (by simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)
    fun X hX ↦ by
      have hb2 : (E89Q.b₂ : ℝ) = 5 := by norm_num [WeierstrassCurve.b₂]
      have hb4 : (E89Q.b₄ : ℝ) = 8 := by norm_num [WeierstrassCurve.b₄]
      have hb6 : (E89Q.b₆ : ℝ) = 20 := by norm_num [WeierstrassCurve.b₆]
      rw [hb2, hb4, hb6] at hX
      have hfac : (4 * X + (5 : ℝ)) * (X ^ 2 + 4) = 0 := by linear_combination hX
      have hpos : (0 : ℝ) < X ^ 2 + 4 := by nlinarith [sq_nonneg X]
      have hlin := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      linarith

theorem fricke89_T₀_ne_zero : fricke89.T₀ ≠ 0 := Affine.Point.some_ne_zero _

end TauTrack.Level89
