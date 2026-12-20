/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.BasePoint113
public import TauTrack.HeegnerBridge.BaseOne.QuadTwist
public import TauTrack.Index11.HeightBoundFields
public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.IntegralPoints
public import TauTrack.Index11.MinusPartFields
public import TauTrack.Index11.Saturation
public import TauTrack.GenusOneBSD.PrimeLevelInvariants
import all Mathlib.Algebra.Group.Even
import all TauTrack.Index11.HeightBound
import Aesop.Search.Queue

/-!
# Kolyvagin non-divisibility `(h5)` for `113a1` over `Kneg7` at every odd prime

Establishes `yK113_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK113`
using minimal quadratic twist `Emin113 = [1, 0, 0, 146, 1749]` (`Δ = -1502260081`).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom
open TauTrack.GenusOneBSD

namespace TauTrack.Level113

attribute [local instance] TauTrack.Index11.fact_neg7

private theorem fact_p1_113 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private theorem fact_p2_113 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
attribute [local instance] fact_p1_113 fact_p2_113

/-! ## 1. Minimal twist model `Emin113` -/

abbrev Emin113 : WeierstrassCurve ℤ := ⟨1, 0, 0, 146, 1749⟩

theorem Δ_Emin113 : Emin113.Δ = -1502260081 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin113 : (Emin113⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin113]
  exact IsUnit.mk0 _ (by norm_num)

theorem changeEmin113_smul :
    (⟨Units.mk0 2 (by norm_num), (-16), 1, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve113 (-7))⁄ℚ) = (Emin113⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

noncomputable def equivEmin113 :
    (Emin113⁄ℚ).toAffine.Point ≃+ ((quadTwist curve113 (-7))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin113_smul

/-! ## 2. Generator `G113_min`, `2 • G113_min`, and torsion -/

theorem nonsingular_G113 : (Emin113⁄ℚ).toAffine.Nonsingular ((20 : ℤ) : ℚ) ((-123 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def G113_min : (Emin113⁄ℚ).toAffine.Point := .some ((20 : ℤ) : ℚ) ((-123 : ℤ) : ℚ) nonsingular_G113

theorem nonsingular_two_G113 :
    (Emin113⁄ℚ).toAffine.Nonsingular (-17 / 4 : ℚ) (-243 / 8 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem two_nsmul_G113_min :
    2 • G113_min = .some (-17 / 4 : ℚ) (-243 / 8 : ℚ) nonsingular_two_G113 := by
  refine two_nsmul_some nonsingular_G113 nonsingular_two_G113 (ℓ := (-13 / 2)) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

theorem nonsingular_T2_113 : (Emin113⁄ℚ).toAffine.Nonsingular (-33 / 4 : ℚ) (33 / 8 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def T2_113 : (Emin113⁄ℚ).toAffine.Point := .some (-33 / 4 : ℚ) (33 / 8 : ℚ) nonsingular_T2_113

theorem two_nsmul_T2_113 : 2 • T2_113 = 0 := by
  rw [two_nsmul, T2_113, Point.add_self_of_Y_eq (by simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)]

theorem nonsingular_G113_add_T2 :
    (Emin113⁄ℚ).toAffine.Nonsingular ((4 : ℤ) : ℚ) ((47 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem G113_add_T2 :
    G113_min + T2_113 = .some ((4 : ℤ) : ℚ) ((47 : ℤ) : ℚ) nonsingular_G113_add_T2 := by
  refine some_add_some nonsingular_G113 nonsingular_T2_113 nonsingular_G113_add_T2 (ℓ := (-9 / 2))
    (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃]
    norm_num

theorem nonsingular_equivEmin113_Pmin :
    ((quadTwist curve113 (-7))⁄ℚ).toAffine.Nonsingular ((64 : ℤ) : ℚ) ((-904 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin113_Pmin :
    equivEmin113 G113_min = .some ((64 : ℤ) : ℚ) ((-904 : ℤ) : ℚ) nonsingular_equivEmin113_Pmin := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin113_smul nonsingular_G113
  refine he.trans (some_eq_some ?_ ?_)
  · dsimp; norm_num
  · dsimp; norm_num

/-! ## 3. Identification of the minus part of `yK113` -/

def sqrtNeg7K113 : Kneg7 := ⟨-1, 2⟩

theorem sqrtNeg7K113_sq : sqrtNeg7K113 ^ 2 = ((-7 : ℤ) : Kneg7) := by
  ext <;> simp [sqrtNeg7K113, pow_two] <;> norm_num

private theorem galConjKneg7_sqrtNeg7K113 : galConjKneg7 sqrtNeg7K113 = -sqrtNeg7K113 := by
  simp [QuadraticAlgebra.ext_iff, galConjKneg7, sqrtNeg7K113]; norm_num

private theorem galConjKneg7_ne_one_113 : galConjKneg7 ≠ 1 := by
  intro h
  have h1 : galConjKneg7 sqrtNeg7K113 = sqrtNeg7K113 := by rw [h]; rfl
  rw [galConjKneg7_sqrtNeg7K113] at h1
  have him := congrArg QuadraticAlgebra.im h1; simp [sqrtNeg7K113] at him; norm_num at him

theorem quadTwistEquiv_yK113_sub :
    quadTwistEquiv curve113 (D := -7) (by norm_num) sqrtNeg7K113_sq
        (yK113 - Affine.Point.map galConjKneg7.toAlgHom yK113) =
      bcRat Kneg7 ((quadTwist curve113 (-7))⁄ℚ) (equivEmin113 G113_min) := by
  have hx1 : 4 * ((-7 : ℤ) : Kneg7) * (⟨1, 2⟩ : Kneg7) = (⟨(-28), (-56)⟩ : Kneg7) := by
    ext <;> simp <;> norm_num
  have hy1 : 4 * ((-7 : ℤ) : Kneg7) * sqrtNeg7K113 *
      (2 * (⟨(-2), 3⟩ : Kneg7) + (curve113.a₁ : Kneg7) * (⟨1, 2⟩ : Kneg7) + (curve113.a₃ : Kneg7)) =
      (⟨812, (-56)⟩ : Kneg7) := by
    ext <;> simp [sqrtNeg7K113] <;> norm_num
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv curve113 (D := -7) (by norm_num) sqrtNeg7K113_sq yK113 =
        Point.some (⟨(-28), (-56)⟩ : Kneg7) (⟨812, (-56)⟩ : Kneg7) h1 :=
    ⟨_, (quadTwistEquiv_some curve113 (D := -7) (by norm_num) sqrtNeg7K113_sq
      nonsingular_yK113).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg7.toAlgHom (⟨1, 2⟩ : Kneg7) = (⟨3, (-2)⟩ : Kneg7) := by
    ext
    · simp [galConjKneg7]; norm_num
    · simp [galConjKneg7]
  have hys : galConjKneg7.toAlgHom (⟨(-2), 3⟩ : Kneg7) = (⟨1, (-3)⟩ : Kneg7) := by
    ext
    · simp [galConjKneg7]; norm_num
    · simp [galConjKneg7]
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg7.toAlgHom yK113 =
        Point.some (W' := (E113Q⁄Kneg7).toAffine) (⟨3, (-2)⟩ : Kneg7) (⟨1, (-3)⟩ : Kneg7) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK113).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-7 : ℤ) : Kneg7) * (⟨3, (-2)⟩ : Kneg7) = (⟨(-84), 56⟩ : Kneg7) := by
    ext <;> simp <;> norm_num
  have hy2 : 4 * ((-7 : ℤ) : Kneg7) * sqrtNeg7K113 *
      (2 * (⟨1, (-3)⟩ : Kneg7) + (curve113.a₁ : Kneg7) * (⟨3, (-2)⟩ : Kneg7) + (curve113.a₃ : Kneg7)) =
      (⟨(-756), (-56)⟩ : Kneg7) := by
    ext <;> simp [sqrtNeg7K113] <;> norm_num
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv curve113 (D := -7) (by norm_num) sqrtNeg7K113_sq
          (Point.some (⟨3, (-2)⟩ : Kneg7) (⟨1, (-3)⟩ : Kneg7) hs) =
        Point.some (⟨(-84), 56⟩ : Kneg7) (⟨(-756), (-56)⟩ : Kneg7) h2 :=
    ⟨_, (quadTwistEquiv_some curve113 (D := -7) (by norm_num) sqrtNeg7K113_sq hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg7 ((quadTwist curve113 (-7))⁄ℚ) (equivEmin113 G113_min) =
        Point.some (⟨64, 0⟩ : Kneg7) (⟨(-904), 0⟩ : Kneg7) h3 := by
    rw [equivEmin113_Pmin]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg7) nonsingular_equivEmin113_Pmin
    refine ⟨_, e3'.trans (some_eq_some ?_ ?_)⟩
    · ext
      · simp
      · simp
    · ext
      · simp
      · simp
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := (⟨1, 0⟩ : Kneg7)) ?_ ?_ ?_
  · intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him; norm_num at him
  · simp [QuadraticAlgebra.ext_iff, Affine.negY, WeierstrassCurve.baseChange];
      norm_num [QuadraticAlgebra.norm_def]
  · simp [QuadraticAlgebra.ext_iff, Affine.addX, WeierstrassCurve.baseChange,
      WeierstrassCurve.b₂]; norm_num
  · simp [QuadraticAlgebra.ext_iff, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; norm_num

/-! ## 4. Infinite order of `G113_min` -/

private theorem equation_Emin113_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin113.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 + 146 * x + 1749 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin113_zmod (p : ℕ) [Fact p.Prime]
    [(Emin113.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin113.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + 146 * xy.1 + 1749} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + 146 * xy.1 + 1749)
      fun xy ↦ equation_Emin113_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

private theorem isElliptic_Emin113_zmod_p1 : (Emin113.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin113_zmod_p1 :
    Nat.card (Emin113.map (Int.castRingHom (ZMod 3))).toAffine.Point = 6 := by
  have := isElliptic_Emin113_zmod_p1
  rw [card_point_Emin113_zmod]; decide +kernel

private theorem isElliptic_Emin113_zmod_p2 : (Emin113.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin113_zmod_p2 :
    Nat.card (Emin113.map (Int.castRingHom (ZMod 5))).toAffine.Point = 8 := by
  have := isElliptic_Emin113_zmod_p2
  rw [card_point_Emin113_zmod]; decide +kernel

theorem card_torsion_Emin113_dvd_two :
    Nat.card (AddCommGroup.torsion (Emin113⁄ℚ).toAffine.Point) ∣ 2 := by
  have h1 : Nat.card (AddCommGroup.torsion (Emin113⁄ℚ).toAffine.Point) ∣ 6 := by
    rw [← card_Emin113_zmod_p1]
    exact card_torsion_dvd_card_zmod Emin113 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_Emin113]; norm_num)
  have h2 : Nat.card (AddCommGroup.torsion (Emin113⁄ℚ).toAffine.Point) ∣ 8 := by
    rw [← card_Emin113_zmod_p2]
    exact card_torsion_dvd_card_zmod Emin113 (q := 5) (by norm_num) (by norm_num)
      (by rw [Δ_Emin113]; norm_num)
  simpa using Nat.dvd_gcd h1 h2

theorem not_isOfFinAddOrder_G113 : ¬ IsOfFinAddOrder G113_min := by
  intro hfin
  have hmem : G113_min ∈ AddCommGroup.torsion (Emin113⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have hcard := card_nsmul_eq_zero' (x := (⟨G113_min, hmem⟩ : AddCommGroup.torsion (Emin113⁄ℚ).toAffine.Point))
  obtain ⟨k, hk⟩ := card_torsion_Emin113_dvd_two
  have h2sub : 2 • (⟨G113_min, hmem⟩ : AddCommGroup.torsion (Emin113⁄ℚ).toAffine.Point) = 0 := by
    rw [hk, mul_nsmul, hcard, smul_zero]
  have h2 : 2 • G113_min = 0 := congrArg Subtype.val h2sub
  rw [two_nsmul_G113_min] at h2
  exact Point.some_ne_zero _ h2

/-! ## 5. Explicit duplication height bounds for `Emin113` -/

theorem dupNum_Emin113 (a b : ℤ) : dupNum Emin113 a b = a ^ 4 - 292 * a ^ 2 * b ^ 2 - 13992 * a * b ^ 3 + 19567 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin113 (a b : ℤ) : dupDen Emin113 a b = 4 * a ^ 3 * b + a ^ 2 * b ^ 2 + 584 * a * b ^ 3 + 6996 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private theorem le_max_Emin113_nonneg (a b : ℝ) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤ 7 * max |a ^ 4 - 292 * a ^ 2 * b ^ 2 - 13992 * a * b ^ 3 + 19567 * b ^ 4| |4 * a ^ 3 * b + a ^ 2 * b ^ 2 + 584 * a * b ^ 3 + 6996 * b ^ 4| := by
  rcases le_total a ((-11) * b) with h0 | h0
  · set s : ℝ := (-11) * b - a
    have hs : 0 ≤ s := sub_nonneg.mpr h0
    have key : 0 ≤ 6 * s ^ 4 + 264 * s ^ 3 * b + 2312 * s ^ 2 * b ^ 2 + 84920 * s * b ^ 3 + 1054874 * b ^ 4 := by positivity
    have hid : (1 : ℝ) * (7 * (a ^ 4 - 292 * a ^ 2 * b ^ 2 - 13992 * a * b ^ 3 + 19567 * b ^ 4) - (a ^ 4 + b ^ 4)) = 6 * s ^ 4 + 264 * s ^ 3 * b + 2312 * s ^ 2 * b ^ 2 + 84920 * s * b ^ 3 + 1054874 * b ^ 4 := by
      dsimp only [s]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  ·
    rcases le_total a ((-3 / 4) * b) with h1 | h1
    · set s : ℝ := (-3 / 4) * b - a
      set t : ℝ := a - (-11) * b
      have hs : 0 ≤ s := sub_nonneg.mpr h1
      have ht : 0 ≤ t := sub_nonneg.mpr h0
      have key : 0 ≤ 270047744 * s ^ 4 + 857360896 * s ^ 3 * t + 1013979776 * s ^ 2 * t ^ 2 + 463287264 * s * t ^ 3 + 53575206 * t ^ 4 := by positivity
      have hid : (2825761 : ℝ) * (7 * (a ^ 4 - 292 * a ^ 2 * b ^ 2 - 13992 * a * b ^ 3 + 19567 * b ^ 4) - (a ^ 4 + b ^ 4)) = 270047744 * s ^ 4 + 857360896 * s ^ 3 * t + 1013979776 * s ^ 2 * t ^ 2 + 463287264 * s * t ^ 3 + 53575206 * t ^ 4 := by
        dsimp only [s, t]; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
      linarith
    ·
      rcases le_total a ((19 / 2) * b) with h2 | h2
      · set s : ℝ := (19 / 2) * b - a
        set t : ℝ := a - (-3 / 4) * b
        have hs : 0 ≤ s := sub_nonneg.mpr h2
        have ht : 0 ≤ t := sub_nonneg.mpr h1
        have key : 0 ≤ 11749583 * s ^ 4 + 57826104 * s ^ 3 * t + 101383864 * s ^ 2 * t ^ 2 + 84833952 * s * t ^ 3 + 26700848 * t ^ 4 := by positivity
        have hid : (2825761 : ℝ) * (7 * (4 * a ^ 3 * b + a ^ 2 * b ^ 2 + 584 * a * b ^ 3 + 6996 * b ^ 4) - (a ^ 4 + b ^ 4)) = 11749583 * s ^ 4 + 57826104 * s ^ 3 * t + 101383864 * s ^ 2 * t ^ 2 + 84833952 * s * t ^ 3 + 26700848 * t ^ 4 := by
          dsimp only [s, t]; ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
        linarith
      ·
        rcases le_total a (30 * b) with h3 | h3
        · set s : ℝ := 30 * b - a
          set t : ℝ := a - (19 / 2) * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have ht : 0 ≤ t := sub_nonneg.mpr h2
          have key : 0 ≤ 1668803 * s ^ 4 + 9421392 * s ^ 3 * t + 20023132 * s ^ 2 * t ^ 2 + 17078880 * s * t ^ 3 + 1982576 * t ^ 4 := by positivity
          have hid : (2825761 : ℝ) * (7 * (4 * a ^ 3 * b + a ^ 2 * b ^ 2 + 584 * a * b ^ 3 + 6996 * b ^ 4) - (a ^ 4 + b ^ 4)) = 1668803 * s ^ 4 + 9421392 * s ^ 3 * t + 20023132 * s ^ 2 * t ^ 2 + 17078880 * s * t ^ 3 + 1982576 * t ^ 4 := by
            dsimp only [s, t]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
          linarith
        ·
          set s : ℝ := a - 30 * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have key : 0 ≤ 6 * s ^ 4 + 720 * s ^ 3 * b + 30356 * s ^ 2 * b ^ 2 + 427416 * s * b ^ 3 + 219048 * b ^ 4 := by positivity
          have hid : (1 : ℝ) * (7 * (a ^ 4 - 292 * a ^ 2 * b ^ 2 - 13992 * a * b ^ 3 + 19567 * b ^ 4) - (a ^ 4 + b ^ 4)) = 6 * s ^ 4 + 720 * s ^ 3 * b + 30356 * s ^ 2 * b ^ 2 + 427416 * s * b ^ 3 + 219048 * b ^ 4 := by
            dsimp only [s]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith

theorem dupBounds_Emin113 : DupBounds Emin113 1502260081 7 33852 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨1502260081 * a ^ 3 - 328932608 * a ^ 2 * b + 177091616916 * a * b ^ 2 + 2294306578080 * b ^ 3,
       82233152 * a ^ 3 + 65371523396 * a ^ 2 * b + 4628968117393 * a * b ^ 2 - 6416909207160 * b ^ 3, ?_⟩
      ⟨48 * a ^ 2 * b + 8 * a * b ^ 2 + 9343 * b ^ 3,
       -12 * a ^ 3 + a ^ 2 * b + 2920 * a * b ^ 2 + 188600 * b ^ 3, ?_⟩
    · rw [dupNum_Emin113, dupDen_Emin113]; push_cast; ring
    · rw [dupNum_Emin113, dupDen_Emin113]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_Emin113, dupDen_Emin113]
    exact_mod_cast le_max_Emin113_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)
  max_le a b := by
    rw [dupNum_Emin113, dupDen_Emin113]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## 6. Quadratic-residue sieve on `|X| ≤ 2610` -/

def cubic113 (x : ℤ) : ℤ := 4 * x ^ 3 + (1) * x ^ 2 + (584) * x + (6996)

private def sieve113 (exc : List ℤ) : ℤ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => (nonSq (cubic113 lo) || exc.contains lo) && sieve113 exc (lo + 1) n

private theorem sieve113_sound {exc : List ℤ} : ∀ {lo : ℤ} {n : ℕ},
    sieve113 exc lo n = true → ∀ x : ℤ, lo ≤ x → x < lo + n → IsSquare (cubic113 x) → x ∈ exc
  | lo, 0, _, x, h1, h2, _ => by simp at h2; omega
  | lo, n + 1, h, x, h1, h2, hsq => by
    rw [sieve113, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h0 | h0
      · exact absurd hsq (not_isSquare_of_nonSq h0)
      · simpa using h0
    · exact sieve113_sound h.2 x (by omega) (by push_cast at h2; omega) hsq

private theorem sieve_Emin113_0 : sieve113 [4, 20] (-9) 850 = true := by decide +kernel
private theorem sieve_Emin113_1 : sieve113 [4, 20] (841) 850 = true := by decide +kernel
private theorem sieve_Emin113_2 : sieve113 [4, 20] (1691) 850 = true := by decide +kernel
private theorem sieve_Emin113_3 : sieve113 [4, 20] (2541) 70 = true := by decide +kernel

private theorem cubic_Emin113_neg {x : ℤ} (hx : x < -9) : cubic113 x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -10 - u := ⟨-10 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic113 (-10 - u) = -(4 * u ^ 3 + 119 * u ^ 2 + 1764 * u + 2744) := by
    rw [cubic113]; ring
  rw [this]; linarith

theorem intCast_mem_of_isSquare_Emin113 {X : ℤ} (hsq : IsSquare (cubic113 X))
    (hB : |X| ≤ 2610) : X ∈ ([4, 20] : List ℤ) := by
  have hhi : X ≤ 2610 := (le_abs_self X).trans hB
  have hlo : -9 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin113_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve113 [4, 20] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([4, 20] : List ℤ) :=
    fun hb h1 h2 ↦ sieve113_sound hb X h1 h2 hsq
  rcases lt_or_ge X (841) with hb0 | hb0
  · exact H sieve_Emin113_0 (by omega) (by omega)
  rcases lt_or_ge X (1691) with hb1 | hb1
  · exact H sieve_Emin113_1 (by omega) (by omega)
  rcases lt_or_ge X (2541) with hb2 | hb2
  · exact H sieve_Emin113_2 (by omega) (by omega)
  exact H sieve_Emin113_3 (by omega) (by omega)

/-! ## 7. Non-divisibility of `G113_min` and `yK113` -/

private theorem ptHeight_two_G113 : ptHeight (2 • G113_min) = 17 := by
  rw [two_nsmul_G113_min, ptHeight]
  have hdiv := ratHeight_intCast_div (-17) (4) (by norm_num)
  norm_num at hdiv
  simpa only [neg_div] using hdiv

theorem nsmul_ne_G113 {n : ℕ} (hn : 3 ≤ n) (S : (Emin113⁄ℚ).toAffine.Point) : n • S ≠ G113_min := by
  intro hS
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G113_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G113 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hptS_le : ptHeight S ≤ 2610 := by
    by_contra hlt
    have h1 : 2611 ≤ ptHeight S := by omega
    have hpow := dupBounds_Emin113.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    rw [ptHeight_two_G113] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left h1 (12 * 3 ^ 2)) hpow
    norm_num at h3
  have h2T : (2 : ℤ) • T2_113 = 0 := by rw [two_zsmul, ← two_nsmul, two_nsmul_T2_113]
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin113 S nonsingular_G113 hS
  have hB : |X| ≤ 2610 := by
    rw [ptHeight, ratHeight_intCast] at hptS_le
    have : X.natAbs ≤ 2610 := le_trans (le_max_left _ 1) hptS_le
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  have hsq : IsSquare (cubic113 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨2 * y + (1 : ℚ) * (X : ℚ) + (0 : ℚ), ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic113]; push_cast at heq ⊢; linear_combination -4 * heq
  have hmem := intCast_mem_of_isSquare_Emin113 hsq hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G113_min := by rw [natCast_zsmul, hS]
  rcases hmem with rfl | rfl
  · have hx_eq : (Point.some ((4 : ℤ) : ℚ) y h).xRep = (G113_min + T2_113).xRep := by rw [G113_add_T2]; rfl
    have h2add : (2 : ℤ) • (G113_min + T2_113) = (2 : ℤ) • G113_min := by rw [zsmul_add, h2T, add_zero]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
    · rw [e] at hS'
      have h2eq : (2 * (n : ℤ)) • G113_min = (2 : ℤ) • G113_min := by
        calc (2 * (n : ℤ)) • G113_min = (n : ℤ) • ((2 : ℤ) • G113_min) := by rw [mul_comm, mul_zsmul]
          _ = (n : ℤ) • ((2 : ℤ) • (G113_min + T2_113)) := by rw [h2add]
          _ = (2 : ℤ) • ((n : ℤ) • (G113_min + T2_113)) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
          _ = (2 : ℤ) • G113_min := by rw [hS']
      exact hfin (2 * (n : ℤ) - 2) (by omega) (by rw [sub_zsmul, h2eq, add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      have h2eq : (2 * (n : ℤ)) • G113_min = -((2 : ℤ) • G113_min) := by
        calc (2 * (n : ℤ)) • G113_min = (n : ℤ) • ((2 : ℤ) • G113_min) := by rw [mul_comm, mul_zsmul]
          _ = (n : ℤ) • ((2 : ℤ) • (G113_min + T2_113)) := by rw [h2add]
          _ = (2 : ℤ) • ((n : ℤ) • (G113_min + T2_113)) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
          _ = (2 : ℤ) • (-G113_min) := by rw [neg_eq_iff_eq_neg.mp hS']
          _ = -((2 : ℤ) • G113_min) := zsmul_neg _ _
      exact hfin (2 * (n : ℤ) + 2) (by omega) (by rw [add_zsmul, h2eq, neg_add_cancel])
  · have hx_eq : (Point.some ((20 : ℤ) : ℚ) y h).xRep = G113_min.xRep := by rw [G113_min]; rfl
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
    · rw [e] at hS'
      exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      exact hfin ((n : ℤ) + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `113a1` over `Kneg7` at every odd prime `p`**. -/
theorem yK113_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E113Q⁄Kneg7).toAffine.Point) : p • Q ≠ yK113 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hPm : ∀ S : (Emin113⁄ℚ).toAffine.Point, p • S ≠ G113_min := nsmul_ne_G113 hp3
  exact ne_nsmul_of_twistEquiv_sub curve113 (D := -7) (by norm_num) sqrtNeg7K113_sq
    galConjKneg7_ne_one_113 galConjKneg7_sqrtNeg7K113 quadTwistEquiv_yK113_sub
    (ne_nsmul_of_addEquiv equivEmin113 hPm) Q

end TauTrack.Level113
