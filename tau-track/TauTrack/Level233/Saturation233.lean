/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.BasePoint233
import TauTrack.HeegnerBridge.BaseOne.QuadTwist
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import TauTrack.Index11.MinusPartFields
import TauTrack.Index11.Saturation
import TauTrack.GenusOneBSD.PrimeLevelInvariants

/-!
# Kolyvagin non-divisibility `(h5)` for `233a1` over `Kneg2` at every odd prime

Establishes `yK233_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK233`
using minimal quadratic twist `Emin233 = [0, 1, 0, 31, -5729]` (`Δ = -14231535616`).
-/

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom
open TauTrack.GenusOneBSD

namespace TauTrack.Level233

attribute [local instance] TauTrack.Index11.fact_neg2

private theorem fact_p1_233 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private theorem fact_p2_233 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
attribute [local instance] fact_p1_233 fact_p2_233

/-! ## 1. Minimal twist model `Emin233` -/

abbrev Emin233 : WeierstrassCurve ℤ := ⟨0, 1, 0, 31, -5729⟩

theorem Δ_Emin233 : Emin233.Δ = -14231535616 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin233 : (Emin233⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin233]
  exact IsUnit.mk0 _ (by norm_num)

theorem changeEmin233_smul :
    (⟨1, 9, 0, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve233 (-2))⁄ℚ) = (Emin233⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

noncomputable def equivEmin233 :
    (Emin233⁄ℚ).toAffine.Point ≃+ ((quadTwist curve233 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin233_smul

/-! ## 2. Generator `G233_min`, `2 • G233_min`, and torsion -/

theorem nonsingular_G233 : (Emin233⁄ℚ).toAffine.Nonsingular ((250 : ℤ) : ℚ) ((3961 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def G233_min : (Emin233⁄ℚ).toAffine.Point := .some ((250 : ℤ) : ℚ) ((3961 : ℤ) : ℚ) nonsingular_G233

theorem nonsingular_two_G233 :
    (Emin233⁄ℚ).toAffine.Nonsingular (72093 / 1156 : ℚ) (19360805 / 39304 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem two_nsmul_G233_min :
    2 • G233_min = .some (72093 / 1156 : ℚ) (19360805 / 39304 : ℚ) nonsingular_two_G233 := by
  refine two_nsmul_some nonsingular_G233 nonsingular_two_G233 (ℓ := (807 / 34)) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

theorem nonsingular_T2_233 : (Emin233⁄ℚ).toAffine.Nonsingular ((17 : ℤ) : ℚ) ((0 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def T2_233 : (Emin233⁄ℚ).toAffine.Point := .some ((17 : ℤ) : ℚ) ((0 : ℤ) : ℚ) nonsingular_T2_233

theorem two_nsmul_T2_233 : 2 • T2_233 = 0 := by
  rw [two_nsmul, T2_233, Point.add_self_of_Y_eq (by simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)]

theorem nonsingular_G233_add_T2 :
    (Emin233⁄ℚ).toAffine.Nonsingular ((21 : ℤ) : ℚ) ((-68 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem G233_add_T2 :
    G233_min + T2_233 = .some ((21 : ℤ) : ℚ) ((-68 : ℤ) : ℚ) nonsingular_G233_add_T2 := by
  refine some_add_some nonsingular_G233 nonsingular_T2_233 nonsingular_G233_add_T2 (ℓ := 17)
    (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃]
    norm_num

private theorem nonsingular_equivEmin233_Pmin :
    ((quadTwist curve233 (-2))⁄ℚ).toAffine.Nonsingular ((259 : ℤ) : ℚ) ((3961 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin233_Pmin :
    equivEmin233 G233_min = .some ((259 : ℤ) : ℚ) ((3961 : ℤ) : ℚ) nonsingular_equivEmin233_Pmin := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin233_smul nonsingular_G233
  refine he.trans (some_eq_some ?_ ?_)
  · dsimp; norm_num
  · dsimp; norm_num

/-! ## 3. Identification of the minus part of `yK233` -/

private theorem galConjKneg2_omega_233 :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

private theorem galConjKneg2_ne_one_233 : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega_233] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him; norm_num at him

private theorem omega_sq_neg2_int_233 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast; exact omega_sq_neg2

theorem quadTwistEquiv_yK233_sub :
    quadTwistEquiv curve233 (D := -2) (by norm_num) omega_sq_neg2_int_233
        (yK233 - Affine.Point.map galConjKneg2.toAlgHom yK233) =
      bcRat Kneg2 ((quadTwist curve233 (-2))⁄ℚ) (equivEmin233 G233_min) := by
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(1 / 2), (-1 / 2)⟩ : Kneg2) = (⟨(-4), 4⟩ : Kneg2) := by
    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(7 / 2), (-1 / 4)⟩ : Kneg2) + (curve233.a₁ : Kneg2) * (⟨(1 / 2), (-1 / 2)⟩ : Kneg2) + (curve233.a₃ : Kneg2)) =
      (⟨(-16), (-60)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv curve233 (D := -2) (by norm_num) omega_sq_neg2_int_233 yK233 =
        Point.some (⟨(-4), 4⟩ : Kneg2) (⟨(-16), (-60)⟩ : Kneg2) h1 :=
    ⟨_, (quadTwistEquiv_some curve233 (D := -2) (by norm_num) omega_sq_neg2_int_233
      nonsingular_yK233).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg2.toAlgHom (⟨(1 / 2), (-1 / 2)⟩ : Kneg2) = (⟨(1 / 2), (1 / 2)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  have hys : galConjKneg2.toAlgHom (⟨(7 / 2), (-1 / 4)⟩ : Kneg2) = (⟨(7 / 2), (1 / 4)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg2.toAlgHom yK233 =
        Point.some (W' := (E233Q⁄Kneg2).toAffine) (⟨(1 / 2), (1 / 2)⟩ : Kneg2) (⟨(7 / 2), (1 / 4)⟩ : Kneg2) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK233).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(1 / 2), (1 / 2)⟩ : Kneg2) = (⟨(-4), (-4)⟩ : Kneg2) := by
    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)
  have hy2 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(7 / 2), (1 / 4)⟩ : Kneg2) + (curve233.a₁ : Kneg2) * (⟨(1 / 2), (1 / 2)⟩ : Kneg2) + (curve233.a₃ : Kneg2)) =
      (⟨16, (-60)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv curve233 (D := -2) (by norm_num) omega_sq_neg2_int_233
          (Point.some (⟨(1 / 2), (1 / 2)⟩ : Kneg2) (⟨(7 / 2), (1 / 4)⟩ : Kneg2) hs) =
        Point.some (⟨(-4), (-4)⟩ : Kneg2) (⟨16, (-60)⟩ : Kneg2) h2 :=
    ⟨_, (quadTwistEquiv_some curve233 (D := -2) (by norm_num) omega_sq_neg2_int_233 hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg2 ((quadTwist curve233 (-2))⁄ℚ) (equivEmin233 G233_min) =
        Point.some (⟨259, 0⟩ : Kneg2) (⟨3961, 0⟩ : Kneg2) h3 := by
    rw [equivEmin233_Pmin]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg2) nonsingular_equivEmin233_Pmin
    refine ⟨_, e3'.trans (some_eq_some ?_ ?_)⟩
    · ext
      · simp
      · simp
    · ext
      · simp
      · simp
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := (⟨(-15), 0⟩ : Kneg2)) ?_ ?_ ?_
  · intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him; norm_num at him
  · simp [QuadraticAlgebra.ext_iff, Affine.negY, WeierstrassCurve.baseChange];
      norm_num [QuadraticAlgebra.norm_def]
  · simp [QuadraticAlgebra.ext_iff, Affine.addX, WeierstrassCurve.baseChange,
      WeierstrassCurve.b₂]; norm_num
  · simp [QuadraticAlgebra.ext_iff, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; norm_num

/-! ## 4. Infinite order of `G233_min` -/

private theorem equation_Emin233_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin233.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + x ^ 2 + 31 * x - 5729 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin233_zmod (p : ℕ) [Fact p.Prime]
    [(Emin233.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin233.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + xy.1 ^ 2 + 31 * xy.1 - 5729} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 = xy.1 ^ 3 + xy.1 ^ 2 + 31 * xy.1 - 5729)
      fun xy ↦ equation_Emin233_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

private theorem isElliptic_Emin233_zmod_p1 : (Emin233.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin233_zmod_p1 :
    Nat.card (Emin233.map (Int.castRingHom (ZMod 3))).toAffine.Point = 6 := by
  have := isElliptic_Emin233_zmod_p1
  rw [card_point_Emin233_zmod]; decide +kernel

private theorem isElliptic_Emin233_zmod_p2 : (Emin233.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin233_zmod_p2 :
    Nat.card (Emin233.map (Int.castRingHom (ZMod 5))).toAffine.Point = 8 := by
  have := isElliptic_Emin233_zmod_p2
  rw [card_point_Emin233_zmod]; decide +kernel

theorem card_torsion_Emin233_dvd_two :
    Nat.card (AddCommGroup.torsion (Emin233⁄ℚ).toAffine.Point) ∣ 2 := by
  have h1 : Nat.card (AddCommGroup.torsion (Emin233⁄ℚ).toAffine.Point) ∣ 6 := by
    rw [← card_Emin233_zmod_p1]
    exact card_torsion_dvd_card_zmod Emin233 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_Emin233]; norm_num)
  have h2 : Nat.card (AddCommGroup.torsion (Emin233⁄ℚ).toAffine.Point) ∣ 8 := by
    rw [← card_Emin233_zmod_p2]
    exact card_torsion_dvd_card_zmod Emin233 (q := 5) (by norm_num) (by norm_num)
      (by rw [Δ_Emin233]; norm_num)
  simpa using Nat.dvd_gcd h1 h2

theorem not_isOfFinAddOrder_G233 : ¬ IsOfFinAddOrder G233_min := by
  intro hfin
  have hmem : G233_min ∈ AddCommGroup.torsion (Emin233⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have hcard := card_nsmul_eq_zero' (x := (⟨G233_min, hmem⟩ : AddCommGroup.torsion (Emin233⁄ℚ).toAffine.Point))
  obtain ⟨k, hk⟩ := card_torsion_Emin233_dvd_two
  have h2sub : 2 • (⟨G233_min, hmem⟩ : AddCommGroup.torsion (Emin233⁄ℚ).toAffine.Point) = 0 := by
    rw [hk, mul_nsmul, hcard, smul_zero]
  have h2 : 2 • G233_min = 0 := congrArg Subtype.val h2sub
  rw [two_nsmul_G233_min] at h2
  exact Point.some_ne_zero _ h2

/-! ## 5. Explicit duplication height bounds for `Emin233` -/

theorem dupNum_Emin233 (a b : ℤ) : dupNum Emin233 a b = a ^ 4 - 62 * a ^ 2 * b ^ 2 + 45832 * a * b ^ 3 + 23877 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin233 (a b : ℤ) : dupDen Emin233 a b = 4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 + 124 * a * b ^ 3 - 22916 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private theorem le_max_Emin233_nonneg (a b : ℝ) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤ 9 * max |a ^ 4 - 62 * a ^ 2 * b ^ 2 + 45832 * a * b ^ 3 + 23877 * b ^ 4| |4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 + 124 * a * b ^ 3 - 22916 * b ^ 4| := by
  rcases le_total a ((-39) * b) with h0 | h0
  · set s : ℝ := (-39) * b - a
    have hs : 0 ≤ s := sub_nonneg.mpr h0
    have key : 0 ≤ 8 * s ^ 4 + 1248 * s ^ 3 * b + 72450 * s ^ 2 * b ^ 2 + 1442196 * s * b ^ 3 + 1786670 * b ^ 4 := by positivity
    have hid : (1 : ℝ) * (9 * (a ^ 4 - 62 * a ^ 2 * b ^ 2 + 45832 * a * b ^ 3 + 23877 * b ^ 4) - (a ^ 4 + b ^ 4)) = 8 * s ^ 4 + 1248 * s ^ 3 * b + 72450 * s ^ 2 * b ^ 2 + 1442196 * s * b ^ 3 + 1786670 * b ^ 4 := by
      dsimp only [s]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  ·
    rcases le_total a ((-10) * b) with h1 | h1
    · set s : ℝ := (-10) * b - a
      set t : ℝ := a - (-39) * b
      have hs : 0 ≤ s := sub_nonneg.mpr h1
      have ht : 0 ≤ t := sub_nonneg.mpr h0
      have key : 0 ≤ 17054 * s ^ 4 + 2234516 * s ^ 3 * t + 2438274 * s ^ 2 * t ^ 2 + 1167896 * s * t ^ 3 + 239803 * t ^ 4 := by positivity
      have hid : (707281 : ℝ) * (9 * (-(4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 + 124 * a * b ^ 3 - 22916 * b ^ 4)) - (a ^ 4 + b ^ 4)) = 17054 * s ^ 4 + 2234516 * s ^ 3 * t + 2438274 * s ^ 2 * t ^ 2 + 1167896 * s * t ^ 3 + 239803 * t ^ 4 := by
        dsimp only [s, t]; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (neg_le_abs _)) (by norm_num))
      linarith
    ·
      rcases le_total a ((9 / 2) * b) with h2 | h2
      · set s : ℝ := (9 / 2) * b - a
        set t : ℝ := a - (-10) * b
        have hs : 0 ≤ s := sub_nonneg.mpr h2
        have ht : 0 ≤ t := sub_nonneg.mpr h1
        have key : 0 ≤ 3836848 * s ^ 4 + 13677920 * s ^ 3 * t + 19506288 * s ^ 2 * t ^ 2 + 13521320 * s * t ^ 3 + 3148823 * t ^ 4 := by positivity
        have hid : (707281 : ℝ) * (9 * (-(4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 + 124 * a * b ^ 3 - 22916 * b ^ 4)) - (a ^ 4 + b ^ 4)) = 3836848 * s ^ 4 + 13677920 * s ^ 3 * t + 19506288 * s ^ 2 * t ^ 2 + 13521320 * s * t ^ 3 + 3148823 * t ^ 4 := by
          dsimp only [s, t]; ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (neg_le_abs _)) (by norm_num))
        linarith
      ·
        rcases le_total a (19 * b) with h3 | h3
        · set s : ℝ := 19 * b - a
          set t : ℝ := a - (9 / 2) * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have ht : 0 ≤ t := sub_nonneg.mpr h2
          have key : 0 ≤ 33009104 * s ^ 4 + 227245040 * s ^ 3 * t + 485073192 * s ^ 2 * t ^ 2 + 427471712 * s * t ^ 3 + 142292704 * t ^ 4 := by positivity
          have hid : (707281 : ℝ) * (9 * (a ^ 4 - 62 * a ^ 2 * b ^ 2 + 45832 * a * b ^ 3 + 23877 * b ^ 4) - (a ^ 4 + b ^ 4)) = 33009104 * s ^ 4 + 227245040 * s ^ 3 * t + 485073192 * s ^ 2 * t ^ 2 + 427471712 * s * t ^ 3 + 142292704 * t ^ 4 := by
            dsimp only [s, t]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith
        ·
          set s : ℝ := a - 19 * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have key : 0 ≤ 8 * s ^ 4 + 608 * s ^ 3 * b + 16770 * s ^ 2 * b ^ 2 + 610772 * s * b ^ 3 + 8893294 * b ^ 4 := by positivity
          have hid : (1 : ℝ) * (9 * (a ^ 4 - 62 * a ^ 2 * b ^ 2 + 45832 * a * b ^ 3 + 23877 * b ^ 4) - (a ^ 4 + b ^ 4)) = 8 * s ^ 4 + 608 * s ^ 3 * b + 16770 * s ^ 2 * b ^ 2 + 610772 * s * b ^ 3 + 8893294 * b ^ 4 := by
            dsimp only [s]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith

theorem dupBounds_Emin233 : DupBounds Emin233 3557883904 9 69772 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨3557883904 * a ^ 3 + 2653659052 * a ^ 2 * b + 90359405944 * a * b ^ 2 - 18102153782820 * b ^ 3,
       -663414763 * a ^ 3 + 33220763789 * a ^ 2 * b - 36212218517157 * a * b ^ 2 - 18861281457165 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b + 8 * a * b ^ 2 + 492 * b ^ 3,
       -3 * a ^ 3 + a ^ 2 * b + 155 * a * b ^ 2 - 154745 * b ^ 3, ?_⟩
    · rw [dupNum_Emin233, dupDen_Emin233]; push_cast; ring
    · rw [dupNum_Emin233, dupDen_Emin233]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_Emin233, dupDen_Emin233]
    exact_mod_cast le_max_Emin233_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)
  max_le a b := by
    rw [dupNum_Emin233, dupDen_Emin233]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## 6. Quadratic-residue sieve on `|X| ≤ 4803` -/

private theorem sieve_Emin233_0 : sieve (1) (31) (-5729) [17, 21, 250] (0) 850 = true := by decide +kernel
private theorem sieve_Emin233_1 : sieve (1) (31) (-5729) [17, 21, 250] (850) 850 = true := by decide +kernel
private theorem sieve_Emin233_2 : sieve (1) (31) (-5729) [17, 21, 250] (1700) 850 = true := by decide +kernel
private theorem sieve_Emin233_3 : sieve (1) (31) (-5729) [17, 21, 250] (2550) 850 = true := by decide +kernel
private theorem sieve_Emin233_4 : sieve (1) (31) (-5729) [17, 21, 250] (3400) 850 = true := by decide +kernel
private theorem sieve_Emin233_5 : sieve (1) (31) (-5729) [17, 21, 250] (4250) 554 = true := by decide +kernel

private theorem cubic_Emin233_neg {x : ℤ} (hx : x < 0) : cubic (1) (31) (-5729) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -1 - u := ⟨-1 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic (1) (31) (-5729) (-1 - u) = -(1 * u ^ 3 + 2 * u ^ 2 + 32 * u + 5760) := by
    rw [cubic]; ring
  rw [this]; linarith

theorem intCast_mem_of_isSquare_Emin233 {X : ℤ} (hsq : IsSquare (cubic (1) (31) (-5729) X))
    (hB : |X| ≤ 4803) : X ∈ ([17, 21, 250] : List ℤ) := by
  have hhi : X ≤ 4803 := (le_abs_self X).trans hB
  have hlo : 0 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin233_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve (1) (31) (-5729) [17, 21, 250] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([17, 21, 250] : List ℤ) :=
    fun hb h1 h2 ↦ sieve_sound hb X h1 h2 hsq
  rcases lt_or_ge X (850) with hb0 | hb0
  · exact H sieve_Emin233_0 (by omega) (by omega)
  rcases lt_or_ge X (1700) with hb1 | hb1
  · exact H sieve_Emin233_1 (by omega) (by omega)
  rcases lt_or_ge X (2550) with hb2 | hb2
  · exact H sieve_Emin233_2 (by omega) (by omega)
  rcases lt_or_ge X (3400) with hb3 | hb3
  · exact H sieve_Emin233_3 (by omega) (by omega)
  rcases lt_or_ge X (4250) with hb4 | hb4
  · exact H sieve_Emin233_4 (by omega) (by omega)
  exact H sieve_Emin233_5 (by omega) (by omega)

/-! ## 7. Non-divisibility of `G233_min` and `yK233` -/

private theorem ptHeight_two_G233 : ptHeight (2 • G233_min) = 72093 := by
  rw [two_nsmul_G233_min, ptHeight]
  have hdiv := ratHeight_intCast_div (72093) (1156) (by norm_num)
  norm_num at hdiv
  exact hdiv

theorem nsmul_ne_G233 {n : ℕ} (hn : 3 ≤ n) (S : (Emin233⁄ℚ).toAffine.Point) : n • S ≠ G233_min := by
  intro hS
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G233_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G233 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hptS_le : ptHeight S ≤ 4803 := by
    by_contra hlt
    have h1 : 4804 ≤ ptHeight S := by omega
    have hpow := dupBounds_Emin233.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    rw [ptHeight_two_G233] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left h1 (12 * 3 ^ 2)) hpow
    norm_num at h3
  have h2T : (2 : ℤ) • T2_233 = 0 := by rw [two_zsmul, ← two_nsmul, two_nsmul_T2_233]
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin233 S nonsingular_G233 hS
  have hB : |X| ≤ 4803 := by
    rw [ptHeight, ratHeight_intCast] at hptS_le
    have : X.natAbs ≤ 4803 := le_trans (le_max_left _ 1) hptS_le
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  have hsq : IsSquare (cubic (1) (31) (-5729) X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]; push_cast at heq ⊢; linear_combination -heq
  have hmem := intCast_mem_of_isSquare_Emin233 hsq hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G233_min := by rw [natCast_zsmul, hS]
  rcases hmem with rfl | rfl | rfl
  · have hx_eq : (Point.some ((17 : ℤ) : ℚ) y h).xRep = T2_233.xRep := by rw [T2_233]; rfl
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
    · have h2G : (2 : ℤ) • G233_min = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, h2T, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
    · have h2G : (2 : ℤ) • G233_min = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, zsmul_neg, h2T, neg_zero, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
  · have hx_eq : (Point.some ((21 : ℤ) : ℚ) y h).xRep = (G233_min + T2_233).xRep := by rw [G233_add_T2]; rfl
    have h2add : (2 : ℤ) • (G233_min + T2_233) = (2 : ℤ) • G233_min := by rw [zsmul_add, h2T, add_zero]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
    · rw [e] at hS'
      have h2eq : (2 * (n : ℤ)) • G233_min = (2 : ℤ) • G233_min := by
        calc (2 * (n : ℤ)) • G233_min = (n : ℤ) • ((2 : ℤ) • G233_min) := by rw [mul_comm, mul_zsmul]
          _ = (n : ℤ) • ((2 : ℤ) • (G233_min + T2_233)) := by rw [h2add]
          _ = (2 : ℤ) • ((n : ℤ) • (G233_min + T2_233)) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
          _ = (2 : ℤ) • G233_min := by rw [hS']
      exact hfin (2 * (n : ℤ) - 2) (by omega) (by rw [sub_zsmul, h2eq, add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      have h2eq : (2 * (n : ℤ)) • G233_min = -((2 : ℤ) • G233_min) := by
        calc (2 * (n : ℤ)) • G233_min = (n : ℤ) • ((2 : ℤ) • G233_min) := by rw [mul_comm, mul_zsmul]
          _ = (n : ℤ) • ((2 : ℤ) • (G233_min + T2_233)) := by rw [h2add]
          _ = (2 : ℤ) • ((n : ℤ) • (G233_min + T2_233)) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
          _ = (2 : ℤ) • (-G233_min) := by rw [neg_eq_iff_eq_neg.mp hS']
          _ = -((2 : ℤ) • G233_min) := zsmul_neg _ _
      exact hfin (2 * (n : ℤ) + 2) (by omega) (by rw [add_zsmul, h2eq, neg_add_cancel])
  · have hx_eq : (Point.some ((250 : ℤ) : ℚ) y h).xRep = G233_min.xRep := by rw [G233_min]; rfl
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
    · rw [e] at hS'
      exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      exact hfin ((n : ℤ) + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `233a1` over `Kneg2` at every odd prime `p`**. -/
theorem yK233_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E233Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK233 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hPm : ∀ S : (Emin233⁄ℚ).toAffine.Point, p • S ≠ G233_min := nsmul_ne_G233 hp3
  exact ne_nsmul_of_twistEquiv_sub curve233 (D := -2) (by norm_num) omega_sq_neg2_int_233
    galConjKneg2_ne_one_233 galConjKneg2_omega_233 quadTwistEquiv_yK233_sub
    (ne_nsmul_of_addEquiv equivEmin233 hPm) Q

end TauTrack.Level233
