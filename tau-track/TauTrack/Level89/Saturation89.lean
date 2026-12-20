/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.BasePoint89
public import TauTrack.HeegnerBridge.BaseOne.QuadTwist
public import TauTrack.Index11.HeightBoundFields
public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.IntegralPoints
public import TauTrack.Index11.MinusPartFields
public import TauTrack.Index11.Saturation
public import TauTrack.HeegnerDenom.ScaledIntegralDescent
public import TauTrack.GenusOneBSD.PrimeLevelInvariants

/-!
# Kolyvagin non-divisibility `(h5)` for `89b1` over `Kneg2` at every odd prime

Establishes `yK89_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK89`
using minimal quadratic twist `Emin89 = [0, -1, 0, 223, -1855]` (`Δ = -2076442624`).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom
open TauTrack.GenusOneBSD

namespace TauTrack.Level89

attribute [local instance] TauTrack.Index11.fact_neg2

private theorem fact_p1_89 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
attribute [local instance] fact_p1_89

/-! ## 1. Minimal twist model `Emin89` -/

abbrev Emin89 : WeierstrassCurve ℤ := ⟨0, -1, 0, 223, -1855⟩

theorem Δ_Emin89 : Emin89.Δ = -2076442624 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin89 : (Emin89⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin89]
  exact IsUnit.mk0 _ (by norm_num)

theorem changeEmin89_smul :
    (⟨1, 3, 0, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve89 (-2))⁄ℚ) = (Emin89⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

noncomputable def equivEmin89 :
    (Emin89⁄ℚ).toAffine.Point ≃+ ((quadTwist curve89 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin89_smul

/-! ## 2. Generator `G89_min`, `2 • G89_min`, and torsion -/

theorem nonsingular_G89 : (Emin89⁄ℚ).toAffine.Nonsingular (2563 / 9 : ℚ) (-129700 / 27 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def G89_min : (Emin89⁄ℚ).toAffine.Point := .some (2563 / 9 : ℚ) (-129700 / 27 : ℚ) nonsingular_G89

theorem nonsingular_two_G89 :
    (Emin89⁄ℚ).toAffine.Nonsingular (2683878012181 / 37849702500 : ℚ) (-4451596079195782171 / 7363659621375000 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem two_nsmul_G89_min :
    2 • G89_min = .some (2683878012181 / 37849702500 : ℚ) (-4451596079195782171 / 7363659621375000 : ℚ) nonsingular_two_G89 := by
  refine two_nsmul_some nonsingular_G89 nonsingular_two_G89 (ℓ := (-1639903 / 64850)) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

theorem nonsingular_T2_89 : (Emin89⁄ℚ).toAffine.Nonsingular ((7 : ℤ) : ℚ) ((0 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def T2_89 : (Emin89⁄ℚ).toAffine.Point := .some ((7 : ℤ) : ℚ) ((0 : ℤ) : ℚ) nonsingular_T2_89

theorem two_nsmul_T2_89 : 2 • T2_89 = 0 := by
  rw [two_nsmul, T2_89, Point.add_self_of_Y_eq (by simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)]

theorem nonsingular_G89_add_T2 :
    (Emin89⁄ℚ).toAffine.Nonsingular (5176 / 625 : ℚ) (346299 / 15625 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem G89_add_T2 :
    G89_min + T2_89 = .some (5176 / 625 : ℚ) (346299 / 15625 : ℚ) nonsingular_G89_add_T2 := by
  refine some_add_some nonsingular_G89 nonsingular_T2_89 nonsingular_G89_add_T2 (ℓ := (-1297 / 75))
    (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃]
    norm_num

private theorem nonsingular_equivEmin89_Pmin :
    ((quadTwist curve89 (-2))⁄ℚ).toAffine.Nonsingular (7051 / 625 : ℚ) (346299 / 15625 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin89_Pmin :
    equivEmin89 (G89_min + T2_89) = .some (7051 / 625 : ℚ) (346299 / 15625 : ℚ) nonsingular_equivEmin89_Pmin := by
  rw [G89_add_T2]
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin89_smul nonsingular_G89_add_T2
  refine he.trans (some_eq_some ?_ ?_)
  · dsimp; norm_num
  · dsimp; norm_num

/-! ## 3. Identification of the minus part of `yK89` -/

private theorem galConjKneg2_omega_89 :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

private theorem galConjKneg2_ne_one_89 : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega_89] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him; norm_num at him

private theorem omega_sq_neg2_int_89 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast; exact omega_sq_neg2

theorem quadTwistEquiv_yK89_sub :
    quadTwistEquiv curve89 (D := -2) (by norm_num) omega_sq_neg2_int_89
        (yK89 - Affine.Point.map galConjKneg2.toAlgHom yK89) =
      bcRat Kneg2 ((quadTwist curve89 (-2))⁄ℚ) (equivEmin89 (G89_min + T2_89)) := by
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(1 / 18), (-25 / 18)⟩ : Kneg2) = (⟨(-4 / 9), (100 / 9)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(11 / 27), (25 / 108)⟩ : Kneg2) + (curve89.a₁ : Kneg2) * (⟨(1 / 18), (-25 / 18)⟩ : Kneg2) + (curve89.a₃ : Kneg2)) =
      (⟨(-400 / 27), (-188 / 27)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv curve89 (D := -2) (by norm_num) omega_sq_neg2_int_89 yK89 =
        Point.some (⟨(-4 / 9), (100 / 9)⟩ : Kneg2) (⟨(-400 / 27), (-188 / 27)⟩ : Kneg2) h1 :=
    ⟨_, (quadTwistEquiv_some curve89 (D := -2) (by norm_num) omega_sq_neg2_int_89
      nonsingular_yK89).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg2.toAlgHom (⟨(1 / 18), (-25 / 18)⟩ : Kneg2) = (⟨(1 / 18), (25 / 18)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  have hys : galConjKneg2.toAlgHom (⟨(11 / 27), (25 / 108)⟩ : Kneg2) = (⟨(11 / 27), (-25 / 108)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg2.toAlgHom yK89 =
        Point.some (W' := (E89Q⁄Kneg2).toAffine) (⟨(1 / 18), (25 / 18)⟩ : Kneg2) (⟨(11 / 27), (-25 / 108)⟩ : Kneg2) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK89).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(1 / 18), (25 / 18)⟩ : Kneg2) = (⟨(-4 / 9), (-100 / 9)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  have hy2 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(11 / 27), (-25 / 108)⟩ : Kneg2) + (curve89.a₁ : Kneg2) * (⟨(1 / 18), (25 / 18)⟩ : Kneg2) + (curve89.a₃ : Kneg2)) =
      (⟨(400 / 27), (-188 / 27)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv curve89 (D := -2) (by norm_num) omega_sq_neg2_int_89
          (Point.some (⟨(1 / 18), (25 / 18)⟩ : Kneg2) (⟨(11 / 27), (-25 / 108)⟩ : Kneg2) hs) =
        Point.some (⟨(-4 / 9), (-100 / 9)⟩ : Kneg2) (⟨(400 / 27), (-188 / 27)⟩ : Kneg2) h2 :=
    ⟨_, (quadTwistEquiv_some curve89 (D := -2) (by norm_num) omega_sq_neg2_int_89 hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg2 ((quadTwist curve89 (-2))⁄ℚ) (equivEmin89 (G89_min + T2_89)) =
        Point.some (⟨(7051 / 625), 0⟩ : Kneg2) (⟨(346299 / 15625), 0⟩ : Kneg2) h3 := by
    rw [equivEmin89_Pmin]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg2) nonsingular_equivEmin89_Pmin
    refine ⟨_, e3'.trans (some_eq_some ?_ ?_)⟩
    · ext
      · simp; norm_num [QuadraticAlgebra.norm_def]
      · simp
    · ext
      · simp; norm_num [QuadraticAlgebra.norm_def]
      · simp
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := (⟨(-47 / 75), 0⟩ : Kneg2)) ?_ ?_ ?_
  · intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him; norm_num at him
  · ext <;> simp [Affine.negY, WeierstrassCurve.baseChange] <;>
      norm_num [QuadraticAlgebra.norm_def]
  · ext <;> simp [Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.b₂] <;>
      norm_num [QuadraticAlgebra.norm_def]
  · ext <;> simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.b₂] <;>
      norm_num [QuadraticAlgebra.norm_def]

/-! ## 4. Infinite order of `G89_min` -/

private theorem equation_Emin89_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin89.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - x ^ 2 + 223 * x - 1855 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin89_zmod (p : ℕ) [Fact p.Prime]
    [(Emin89.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin89.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ^ 2 + 223 * xy.1 - 1855} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ^ 2 + 223 * xy.1 - 1855)
      fun xy ↦ equation_Emin89_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

private theorem isElliptic_Emin89_zmod_p1 : (Emin89.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin89_zmod_p1 :
    Nat.card (Emin89.map (Int.castRingHom (ZMod 3))).toAffine.Point = 2 := by
  have := isElliptic_Emin89_zmod_p1
  rw [card_point_Emin89_zmod]; decide +kernel

theorem card_torsion_Emin89_dvd_two :
    Nat.card (AddCommGroup.torsion (Emin89⁄ℚ).toAffine.Point) ∣ 2 := by
  rw [← card_Emin89_zmod_p1]
  exact card_torsion_dvd_card_zmod Emin89 (q := 3) (by norm_num) (by norm_num)
    (by rw [Δ_Emin89]; norm_num)

theorem not_isOfFinAddOrder_G89 : ¬ IsOfFinAddOrder G89_min := by
  intro hfin
  have hmem : G89_min ∈ AddCommGroup.torsion (Emin89⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have hcard := card_nsmul_eq_zero' (x := (⟨G89_min, hmem⟩ : AddCommGroup.torsion (Emin89⁄ℚ).toAffine.Point))
  obtain ⟨k, hk⟩ := card_torsion_Emin89_dvd_two
  have h2sub : 2 • (⟨G89_min, hmem⟩ : AddCommGroup.torsion (Emin89⁄ℚ).toAffine.Point) = 0 := by
    rw [hk, mul_nsmul, hcard, smul_zero]
  have h2 : 2 • G89_min = 0 := congrArg Subtype.val h2sub
  rw [two_nsmul_G89_min] at h2
  exact Point.some_ne_zero _ h2

/-! ## 5. Explicit duplication height bounds for `Emin89` -/

theorem dupNum_Emin89 (a b : ℤ) : dupNum Emin89 a b = a ^ 4 - 446 * a ^ 2 * b ^ 2 + 14840 * a * b ^ 3 + 42309 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin89 (a b : ℤ) : dupDen Emin89 a b = 4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 + 892 * a * b ^ 3 - 7420 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private theorem le_max_Emin89_nonneg (a b : ℝ) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤ 13 * max |a ^ 4 - 446 * a ^ 2 * b ^ 2 + 14840 * a * b ^ 3 + 42309 * b ^ 4| |4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 + 892 * a * b ^ 3 - 7420 * b ^ 4| := by
  rcases le_total a ((-32) * b) with h0 | h0
  · set s : ℝ := (-32) * b - a
    have hs : 0 ≤ s := sub_nonneg.mpr h0
    have key : 0 ≤ 12 * s ^ 4 + 1536 * s ^ 3 * b + 67930 * s ^ 2 * b ^ 2 + 1008872 * s * b ^ 3 + 1022336 * b ^ 4 := by positivity
    have hid : (1 : ℝ) * (13 * (a ^ 4 - 446 * a ^ 2 * b ^ 2 + 14840 * a * b ^ 3 + 42309 * b ^ 4) - (a ^ 4 + b ^ 4)) = 12 * s ^ 4 + 1536 * s ^ 3 * b + 67930 * s ^ 2 * b ^ 2 + 1008872 * s * b ^ 3 + 1022336 * b ^ 4 := by
      dsimp only [s]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  ·
    rcases le_total a ((-23 / 2) * b) with h1 | h1
    · set s : ℝ := (-23 / 2) * b - a
      set t : ℝ := a - (-32) * b
      have hs : 0 ≤ s := sub_nonneg.mpr h1
      have ht : 0 ≤ t := sub_nonneg.mpr h0
      have key : 0 ≤ 18818224 * s ^ 4 + 60973408 * s ^ 3 * t + 62614480 * s ^ 2 * t ^ 2 + 28057624 * s * t ^ 3 + 4772567 * t ^ 4 := by positivity
      have hid : (2825761 : ℝ) * (13 * (-(4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 + 892 * a * b ^ 3 - 7420 * b ^ 4)) - (a ^ 4 + b ^ 4)) = 18818224 * s ^ 4 + 60973408 * s ^ 3 * t + 62614480 * s ^ 2 * t ^ 2 + 28057624 * s * t ^ 3 + 4772567 * t ^ 4 := by
        dsimp only [s, t]; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (neg_le_abs _)) (by norm_num))
      linarith
    ·
      rcases le_total a ((-5 / 4) * b) with h2 | h2
      · set s : ℝ := (-5 / 4) * b - a
        set t : ℝ := a - (-23 / 2) * b
        have hs : 0 ≤ s := sub_nonneg.mpr h2
        have ht : 0 ≤ t := sub_nonneg.mpr h1
        have key : 0 ≤ 76361072 * s ^ 4 + 233705440 * s ^ 3 * t + 271257928 * s ^ 2 * t ^ 2 + 145189720 * s * t ^ 3 + 28450399 * t ^ 4 := by positivity
        have hid : (2825761 : ℝ) * (13 * (-(4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 + 892 * a * b ^ 3 - 7420 * b ^ 4)) - (a ^ 4 + b ^ 4)) = 76361072 * s ^ 4 + 233705440 * s ^ 3 * t + 271257928 * s ^ 2 * t ^ 2 + 145189720 * s * t ^ 3 + 28450399 * t ^ 4 := by
          dsimp only [s, t]; ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (neg_le_abs _)) (by norm_num))
        linarith
      ·
        rcases le_total a (9 * b) with h3 | h3
        · set s : ℝ := 9 * b - a
          set t : ℝ := a - (-5 / 4) * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have ht : 0 ≤ t := sub_nonneg.mpr h2
          have key : 0 ≤ 76757996 * s ^ 4 + 851042944 * s ^ 3 * t + 1939663648 * s ^ 2 * t ^ 2 + 1616689408 * s * t ^ 3 + 485219840 * t ^ 4 := by positivity
          have hid : (2825761 : ℝ) * (13 * (a ^ 4 - 446 * a ^ 2 * b ^ 2 + 14840 * a * b ^ 3 + 42309 * b ^ 4) - (a ^ 4 + b ^ 4)) = 76757996 * s ^ 4 + 851042944 * s ^ 3 * t + 1939663648 * s ^ 2 * t ^ 2 + 1616689408 * s * t ^ 3 + 485219840 * t ^ 4 := by
            dsimp only [s, t]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith
        ·
          set s : ℝ := a - 9 * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have key : 0 ≤ 12 * s ^ 4 + 432 * s ^ 3 * b + 34 * s ^ 2 * b ^ 2 + 123548 * s * b ^ 3 + 1895390 * b ^ 4 := by positivity
          have hid : (1 : ℝ) * (13 * (a ^ 4 - 446 * a ^ 2 * b ^ 2 + 14840 * a * b ^ 3 + 42309 * b ^ 4) - (a ^ 4 + b ^ 4)) = 12 * s ^ 4 + 432 * s ^ 3 * b + 34 * s ^ 2 * b ^ 2 + 123548 * s * b ^ 3 + 1895390 * b ^ 4 := by
            dsimp only [s]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith

theorem dupBounds_Emin89 : DupBounds Emin89 519110656 13 57596 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨519110656 * a ^ 3 + 18227924 * a ^ 2 * b + 92460552952 * a * b ^ 2 - 822798761820 * b ^ 3,
       -4556981 * a ^ 3 + 34761142925 * a ^ 2 * b - 1682391080091 * a * b ^ 2 - 4691616282189 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b - 8 * a * b ^ 2 + 3564 * b ^ 3,
       -3 * a ^ 3 - a ^ 2 * b + 1115 * a * b ^ 2 - 49639 * b ^ 3, ?_⟩
    · rw [dupNum_Emin89, dupDen_Emin89]; push_cast; ring
    · rw [dupNum_Emin89, dupDen_Emin89]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_Emin89, dupDen_Emin89]
    exact_mod_cast le_max_Emin89_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)
  max_le a b := by
    rw [dupNum_Emin89, dupDen_Emin89]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## 6. Quadratic-residue sieve on `|X| ≤ 4631` -/

private theorem sieve_Emin89_0 : sieve (-1) (223) (-1855) [7] (1) 850 = true := by decide +kernel
private theorem sieve_Emin89_1 : sieve (-1) (223) (-1855) [7] (851) 850 = true := by decide +kernel
private theorem sieve_Emin89_2 : sieve (-1) (223) (-1855) [7] (1701) 850 = true := by decide +kernel
private theorem sieve_Emin89_3 : sieve (-1) (223) (-1855) [7] (2551) 850 = true := by decide +kernel
private theorem sieve_Emin89_4 : sieve (-1) (223) (-1855) [7] (3401) 850 = true := by decide +kernel
private theorem sieve_Emin89_5 : sieve (-1) (223) (-1855) [7] (4251) 381 = true := by decide +kernel

private theorem cubic_Emin89_neg {x : ℤ} (hx : x < 1) : cubic (-1) (223) (-1855) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 0 - u := ⟨0 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic (-1) (223) (-1855) (0 - u) = -(1 * u ^ 3 + 1 * u ^ 2 + 223 * u + 1855) := by
    rw [cubic]; ring
  rw [this]; linarith

theorem intCast_mem_of_isSquare_Emin89 {X : ℤ} (hsq : IsSquare (cubic (-1) (223) (-1855) X))
    (hB : |X| ≤ 4631) : X ∈ ([7] : List ℤ) := by
  have hhi : X ≤ 4631 := (le_abs_self X).trans hB
  have hlo : 1 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin89_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve (-1) (223) (-1855) [7] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([7] : List ℤ) :=
    fun hb h1 h2 ↦ sieve_sound hb X h1 h2 hsq
  rcases lt_or_ge X (851) with hb0 | hb0
  · exact H sieve_Emin89_0 (by omega) (by omega)
  rcases lt_or_ge X (1701) with hb1 | hb1
  · exact H sieve_Emin89_1 (by omega) (by omega)
  rcases lt_or_ge X (2551) with hb2 | hb2
  · exact H sieve_Emin89_2 (by omega) (by omega)
  rcases lt_or_ge X (3401) with hb3 | hb3
  · exact H sieve_Emin89_3 (by omega) (by omega)
  rcases lt_or_ge X (4251) with hb4 | hb4
  · exact H sieve_Emin89_4 (by omega) (by omega)
  exact H sieve_Emin89_5 (by omega) (by omega)

private theorem sieve_Emin89_sc_0 : sieve (-9) (18063) (-1352295) [63, 2563] (4) 850 = true := by decide +kernel
private theorem sieve_Emin89_sc_1 : sieve (-9) (18063) (-1352295) [63, 2563] (854) 850 = true := by decide +kernel
private theorem sieve_Emin89_sc_2 : sieve (-9) (18063) (-1352295) [63, 2563] (1704) 850 = true := by decide +kernel
private theorem sieve_Emin89_sc_3 : sieve (-9) (18063) (-1352295) [63, 2563] (2554) 850 = true := by decide +kernel
private theorem sieve_Emin89_sc_4 : sieve (-9) (18063) (-1352295) [63, 2563] (3404) 850 = true := by decide +kernel
private theorem sieve_Emin89_sc_5 : sieve (-9) (18063) (-1352295) [63, 2563] (4254) 378 = true := by decide +kernel

private theorem cubic_Emin89_sc_neg {x : ℤ} (hx : x < 4) : cubic (-9) (18063) (-1352295) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 3 - u := ⟨3 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic (-9) (18063) (-1352295) (3 - u) = -(1 * u ^ 3 + 0 * u ^ 2 + 18036 * u + 1298160) := by
    rw [cubic]; ring
  rw [this]; linarith

theorem scaled_mem_of_isSquare_Emin89 {X' : ℤ}
    (hsq : IsSquare (cubic (-9) (18063) (-1352295) X'))
    (hB : |X'| ≤ 4631) : X' ∈ ([63, 2563] : List ℤ) := by
  have hhi : X' ≤ 4631 := (le_abs_self X').trans hB
  have hlo : 4 ≤ X' := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin89_sc_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve (-9) (18063) (-1352295) [63, 2563] lo n = true →
      lo ≤ X' → X' < lo + n → X' ∈ ([63, 2563] : List ℤ) :=
    fun hb h1 h2 ↦ sieve_sound hb X' h1 h2 hsq
  rcases lt_or_ge X' (854) with hb0 | hb0
  · exact H sieve_Emin89_sc_0 (by omega) (by omega)
  rcases lt_or_ge X' (1704) with hb1 | hb1
  · exact H sieve_Emin89_sc_1 (by omega) (by omega)
  rcases lt_or_ge X' (2554) with hb2 | hb2
  · exact H sieve_Emin89_sc_2 (by omega) (by omega)
  rcases lt_or_ge X' (3404) with hb3 | hb3
  · exact H sieve_Emin89_sc_3 (by omega) (by omega)
  rcases lt_or_ge X' (4254) with hb4 | hb4
  · exact H sieve_Emin89_sc_4 (by omega) (by omega)
  exact H sieve_Emin89_sc_5 (by omega) (by omega)

/-! ## 7. Non-divisibility of `G89_min` and `yK89` -/

private theorem ptHeight_two_G89 : ptHeight (2 • G89_min) = 2683878012181 := by
  rw [two_nsmul_G89_min, ptHeight]
  have hdiv := ratHeight_intCast_div (2683878012181) (37849702500) (by norm_num)
  norm_num at hdiv
  exact hdiv

theorem nsmul_ne_G89 {n : ℕ} (hn : 3 ≤ n) (S : (Emin89⁄ℚ).toAffine.Point) : n • S ≠ G89_min := by
  intro hS
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G89_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G89 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hptS_le : ptHeight S ≤ 4631 := by
    by_contra hlt
    have h1 : 4632 ≤ ptHeight S := by omega
    have hpow := dupBounds_Emin89.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    rw [ptHeight_two_G89] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left h1 (12 * 3 ^ 2)) hpow
    norm_num at h3
  have h2T : (2 : ℤ) • T2_89 = 0 := by rw [two_zsmul, ← two_nsmul, two_nsmul_T2_89]
  have hG_eq : G89_min = .some (((2563 : ℤ) : ℚ) / ((3 : ℚ) ^ 2)) (-129700 / 27 : ℚ) (by
      convert nonsingular_G89 using 1; norm_num) := by
    rw [G89_min]; exact some_eq_some (by norm_num) rfl
  rw [hG_eq] at hS
  rcases exists_int_or_div_sq_of_nsmul_eq (-1) (223) (-1855) (q := 3) (by norm_num) _ S hS with
    ⟨X, y, h, rfl, hXle, hsq⟩ | ⟨X', y, h, rfl, hndvd, hXle, hsq⟩
  · rw [← hG_eq] at hS
    have hB : |X| ≤ 4631 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast le_trans hXle hptS_le
    have hmem := intCast_mem_of_isSquare_Emin89 hsq hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G89_min := by rw [natCast_zsmul, hS]
    subst hmem
    have hx_eq : (Point.some ((7 : ℤ) : ℚ) y h).xRep = T2_89.xRep := by rw [T2_89]; rfl
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
    · have h2G : (2 : ℤ) • G89_min = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, h2T, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
    · have h2G : (2 : ℤ) • G89_min = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, zsmul_neg, h2T, neg_zero, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
  · rw [← hG_eq] at hS
    have hB : |X'| ≤ 4631 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast le_trans hXle hptS_le
    have hsq' : IsSquare (cubic (-9) (18063) (-1352295) X') := by
      convert hsq using 2 <;> norm_num
    have hmem := scaled_mem_of_isSquare_Emin89 hsq' hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hS' : (n : ℤ) • Point.some ((X' : ℚ) / (((3 : ℕ) : ℚ) ^ 2)) y h = G89_min := by
      rw [natCast_zsmul, hS]
    rcases hmem with rfl | rfl
    · exact hndvd (by norm_num)
    · have hx_eq : (Point.some (((2563 : ℤ) : ℚ) / (((3 : ℕ) : ℚ) ^ 2)) y h).xRep = G89_min.xRep := by rw [G89_min]; dsimp only [Point.xRep]; congr 1
      rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
      · rw [e] at hS'
        exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
      · rw [e, zsmul_neg] at hS'
        exact hfin ((n : ℤ) + 1) (by omega)
          (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `89b1` over `Kneg2` at every odd prime `p`**. -/
theorem yK89_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E89Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK89 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  obtain ⟨k, hk⟩ : Odd p := hp.odd_of_ne_two hp2
  have hpT : p • T2_89 = T2_89 := by
    rw [hk, add_nsmul, mul_nsmul, two_nsmul_T2_89, nsmul_zero, zero_add, one_nsmul]
  have hPm : ∀ S : (Emin89⁄ℚ).toAffine.Point, p • S ≠ G89_min + T2_89 := by
    intro S hS
    apply nsmul_ne_G89 hp3 (S + T2_89)
    rw [nsmul_add, hS, hpT, add_assoc, ← two_nsmul, two_nsmul_T2_89, add_zero]
  exact ne_nsmul_of_twistEquiv_sub curve89 (D := -2) (by norm_num) omega_sq_neg2_int_89
    galConjKneg2_ne_one_89 galConjKneg2_omega_89 quadTwistEquiv_yK89_sub
    (ne_nsmul_of_addEquiv equivEmin89 hPm) Q

end TauTrack.Level89
