/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.BasePoint353
import TauTrack.PrimeLevel.TightSaturation
import TauTrack.HeegnerBridge.BaseOne.QuadTwist
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import TauTrack.Index11.MinusPartFields
import TauTrack.Index11.Saturation
import TauTrack.GenusOneBSD.PrimeLevelInvariants

/-!
# Kolyvagin non-divisibility `(h5)` for `353a1` over `Kneg2` at every odd prime

Establishes `yK353_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK353`
using `TightSaturation.ScaledDupBounds` (`S = 16`, `ε = 510398464`, `B = 4894`)
on minimal quadratic twist `Emin353 = [0, -1, 0, -129, -8671]` (`Δ = -32665501696`).
-/

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom TauTrack.PrimeLevel
open TauTrack.GenusOneBSD

namespace TauTrack.Level353

attribute [local instance] TauTrack.Index11.fact_neg2

private theorem fact_p1_353 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
attribute [local instance] fact_p1_353

/-! ## 1. Minimal twist model `Emin353` -/

abbrev Emin353 : WeierstrassCurve ℤ := ⟨0, -1, 0, -129, -8671⟩

theorem Δ_Emin353 : Emin353.Δ = -32665501696 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin353 : (Emin353⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin353]
  exact IsUnit.mk0 _ (by norm_num)

theorem changeEmin353_smul :
    (⟨1, 11, 0, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve353 (-2))⁄ℚ) = (Emin353⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

noncomputable def equivEmin353 :
    (Emin353⁄ℚ).toAffine.Point ≃+ ((quadTwist curve353 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin353_smul

/-! ## 2. Generator `G353_min`, multiples, and torsion -/

theorem nonsingular_G353 : (Emin353⁄ℚ).toAffine.Nonsingular (2359831 / 1089 : ℚ) (3624223472 / 35937 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def G353_min : (Emin353⁄ℚ).toAffine.Point := .some (2359831 / 1089 : ℚ) (3624223472 / 35937 : ℚ) nonsingular_G353

theorem nonsingular_m2_G353 :
    (Emin353⁄ℚ).toAffine.Nonsingular (1938342178391901710589313 / 3576002599742588794944 : ℚ) (2695487368022849183299968604278634975 / 213843837205681839233223955471872 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem m2_nsmul_G353_min :
    2 • G353_min = .some (1938342178391901710589313 / 3576002599742588794944 : ℚ) (2695487368022849183299968604278634975 / 213843837205681839233223955471872 : ℚ) nonsingular_m2_G353 := by
  refine two_nsmul_some nonsingular_G353 nonsingular_m2_G353 (ℓ := (1391759529163 / 19933229096)) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

theorem nonsingular_T2_353 : (Emin353⁄ℚ).toAffine.Nonsingular ((23 : ℤ) : ℚ) ((0 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def T2_353 : (Emin353⁄ℚ).toAffine.Point := .some ((23 : ℤ) : ℚ) ((0 : ℤ) : ℚ) nonsingular_T2_353

theorem two_nsmul_T2_353 : 2 • T2_353 = 0 := by
  rw [two_nsmul, T2_353, Point.add_self_of_Y_eq (by simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)]

theorem nonsingular_m1_G353_add_T2 :
    (Emin353⁄ℚ).toAffine.Nonsingular (13809425 / 583696 : ℚ) (-13814980113 / 445943744 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem m1_G353_add_T2 :
    G353_min + T2_353 = .some (13809425 / 583696 : ℚ) (-13814980113 / 445943744 : ℚ) nonsingular_m1_G353_add_T2 := by
  rw [G353_min]
  rw [T2_353]
  refine some_add_some nonsingular_G353 nonsingular_T2_353 nonsingular_m1_G353_add_T2 (ℓ := (1185937 / 25212))
    (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃]
    norm_num

private theorem nonsingular_equivEmin353_Pmin :
    ((quadTwist curve353 (-2))⁄ℚ).toAffine.Nonsingular (20230081 / 583696 : ℚ) (-13814980113 / 445943744 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin353_Pmin :
    equivEmin353 (G353_min + T2_353) = .some (20230081 / 583696 : ℚ) (-13814980113 / 445943744 : ℚ) nonsingular_equivEmin353_Pmin := by
  rw [m1_G353_add_T2]
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin353_smul nonsingular_m1_G353_add_T2
  refine he.trans (some_eq_some ?_ ?_)
  · dsimp; norm_num
  · dsimp; norm_num

/-! ## 3. Identification of the minus part of `yK353` -/

private theorem galConjKneg2_omega_353 :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

private theorem galConjKneg2_ne_one_353 : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega_353] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him; norm_num at him

private theorem omega_sq_neg2_int_353 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast; exact omega_sq_neg2

theorem quadTwistEquiv_yK353_sub :
    quadTwistEquiv curve353 (D := -2) (by norm_num) omega_sq_neg2_int_353
        (yK353 - Affine.Point.map galConjKneg2.toAlgHom yK353) =
      bcRat Kneg2 ((quadTwist curve353 (-2))⁄ℚ) (equivEmin353 (G353_min + T2_353)) := by
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(8 / 1089), (-1528 / 1089)⟩ : Kneg2) = (⟨(-64 / 1089), (12224 / 1089)⟩ : Kneg2) := by
    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(-18677 / 35937), (31324 / 35937)⟩ : Kneg2) + (curve353.a₁ : Kneg2) * (⟨(8 / 1089), (-1528 / 1089)⟩ : Kneg2) + (curve353.a₃ : Kneg2)) =
      (⟨(195584 / 35937), (296720 / 35937)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv curve353 (D := -2) (by norm_num) omega_sq_neg2_int_353 yK353 =
        Point.some (⟨(-64 / 1089), (12224 / 1089)⟩ : Kneg2) (⟨(195584 / 35937), (296720 / 35937)⟩ : Kneg2) h1 :=
    ⟨_, (quadTwistEquiv_some curve353 (D := -2) (by norm_num) omega_sq_neg2_int_353
      nonsingular_yK353).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg2.toAlgHom (⟨(8 / 1089), (-1528 / 1089)⟩ : Kneg2) = (⟨(8 / 1089), (1528 / 1089)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  have hys : galConjKneg2.toAlgHom (⟨(-18677 / 35937), (31324 / 35937)⟩ : Kneg2) = (⟨(-18677 / 35937), (-31324 / 35937)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg2.toAlgHom yK353 =
        Point.some (W' := (E353Q⁄Kneg2).toAffine) (⟨(8 / 1089), (1528 / 1089)⟩ : Kneg2) (⟨(-18677 / 35937), (-31324 / 35937)⟩ : Kneg2) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK353).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(8 / 1089), (1528 / 1089)⟩ : Kneg2) = (⟨(-64 / 1089), (-12224 / 1089)⟩ : Kneg2) := by
    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)
  have hy2 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(-18677 / 35937), (-31324 / 35937)⟩ : Kneg2) + (curve353.a₁ : Kneg2) * (⟨(8 / 1089), (1528 / 1089)⟩ : Kneg2) + (curve353.a₃ : Kneg2)) =
      (⟨(-195584 / 35937), (296720 / 35937)⟩ : Kneg2) := by
    ext <;> simp <;> norm_num
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv curve353 (D := -2) (by norm_num) omega_sq_neg2_int_353
          (Point.some (⟨(8 / 1089), (1528 / 1089)⟩ : Kneg2) (⟨(-18677 / 35937), (-31324 / 35937)⟩ : Kneg2) hs) =
        Point.some (⟨(-64 / 1089), (-12224 / 1089)⟩ : Kneg2) (⟨(-195584 / 35937), (296720 / 35937)⟩ : Kneg2) h2 :=
    ⟨_, (quadTwistEquiv_some curve353 (D := -2) (by norm_num) omega_sq_neg2_int_353 hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg2 ((quadTwist curve353 (-2))⁄ℚ) (equivEmin353 (G353_min + T2_353)) =
        Point.some (⟨(20230081 / 583696), 0⟩ : Kneg2) (⟨(-13814980113 / 445943744), 0⟩ : Kneg2) h3 := by
    rw [equivEmin353_Pmin]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg2) nonsingular_equivEmin353_Pmin
    refine ⟨_, e3'.trans (some_eq_some ?_ ?_)⟩
    · ext
      · simp; norm_num [QuadraticAlgebra.norm_def]
      · simp
    · ext
      · simp; norm_num [QuadraticAlgebra.norm_def]
      · simp
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := (⟨(18545 / 25212), 0⟩ : Kneg2)) ?_ ?_ ?_
  · intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him; norm_num at him
  · simp [QuadraticAlgebra.ext_iff, Affine.negY, WeierstrassCurve.baseChange];
      norm_num [QuadraticAlgebra.norm_def]
  · simp [QuadraticAlgebra.ext_iff, Affine.addX, WeierstrassCurve.baseChange,
      WeierstrassCurve.b₂]; norm_num [QuadraticAlgebra.norm_def]
  · simp [QuadraticAlgebra.ext_iff, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; norm_num [QuadraticAlgebra.norm_def]

/-! ## 4. Infinite order of `G353_min` -/

private theorem equation_Emin353_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin353.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - x ^ 2 - 129 * x - 8671 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin353_zmod (p : ℕ) [Fact p.Prime]
    [(Emin353.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin353.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ^ 2 - 129 * xy.1 - 8671} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ^ 2 - 129 * xy.1 - 8671)
      fun xy ↦ equation_Emin353_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

private theorem isElliptic_Emin353_zmod_p1 : (Emin353.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin353_zmod_p1 :
    Nat.card (Emin353.map (Int.castRingHom (ZMod 3))).toAffine.Point = 2 := by
  have := isElliptic_Emin353_zmod_p1
  rw [card_point_Emin353_zmod]; decide +kernel

theorem card_torsion_Emin353_dvd_two :
    Nat.card (AddCommGroup.torsion (Emin353⁄ℚ).toAffine.Point) ∣ 2 := by
  rw [← card_Emin353_zmod_p1]
  exact card_torsion_dvd_card_zmod Emin353 (q := 3) (by norm_num) (by norm_num)
    (by rw [Δ_Emin353]; norm_num)

theorem not_isOfFinAddOrder_G353 : ¬ IsOfFinAddOrder G353_min := by
  intro hfin
  have hmem : G353_min ∈ AddCommGroup.torsion (Emin353⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have hcard := card_nsmul_eq_zero' (x := (⟨G353_min, hmem⟩ : AddCommGroup.torsion (Emin353⁄ℚ).toAffine.Point))
  obtain ⟨k, hk⟩ := card_torsion_Emin353_dvd_two
  have h2sub : 2 • (⟨G353_min, hmem⟩ : AddCommGroup.torsion (Emin353⁄ℚ).toAffine.Point) = 0 := by
    rw [hk, mul_nsmul, hcard, smul_zero]
  have h2 : 2 • G353_min = 0 := congrArg Subtype.val h2sub
  rw [m2_nsmul_G353_min] at h2
  exact Point.some_ne_zero _ h2

/-! ## 5. Explicit `S`-scaled duplication height bounds (`S = 16`, `ε = 510398464`) -/

theorem dupNum_Emin353 (a b : ℤ) : dupNum Emin353 a b = a ^ 4 + 258 * a ^ 2 * b ^ 2 + 69368 * a * b ^ 3 - 18043 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin353 (a b : ℤ) : dupDen Emin353 a b = 4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 - 516 * a * b ^ 3 - 34684 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

set_option maxRecDepth 200000 in
private theorem liftRoots_Emin353_2 :
    liftRoots Emin353.b₂ Emin353.b₄ Emin353.b₆ Emin353.b₈ 2 13 = [] := by
  decide +kernel

private theorem le_max_Emin353_nonneg (a u : ℝ) (hu : 0 ≤ u) :
    (65536 : ℝ) * (a ^ 4 + u ^ 4) ≤ 2 * max |65536 * a ^ 4 + 66048 * a ^ 2 * u ^ 2 + 1109888 * a * u ^ 3 - 18043 * u ^ 4| |262144 * a ^ 3 * u - 16384 * a ^ 2 * u ^ 2 - 132096 * a * u ^ 3 - 554944 * u ^ 4| := by
  rcases le_total a ((-4) * u) with h0 | h0
  · set s : ℝ := (-4) * u - a
    have hs : 0 ≤ s := sub_nonneg.mpr h0
    have key : 0 ≤ 65536 * s ^ 4 + 1048576 * s ^ 3 * u + 6423552 * s ^ 2 * u ^ 2 + 15614208 * s * u ^ 3 + 9910026 * u ^ 4 := by positivity
    have hid : (1 : ℝ) * (2 * (65536 * a ^ 4 + 66048 * a ^ 2 * u ^ 2 + 1109888 * a * u ^ 3 - 18043 * u ^ 4) - 65536 * (a ^ 4 + u ^ 4)) = 65536 * s ^ 4 + 1048576 * s ^ 3 * u + 6423552 * s ^ 2 * u ^ 2 + 15614208 * s * u ^ 3 + 9910026 * u ^ 4 := by
      dsimp only [s]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  ·
    rcases le_total a ((-1 / 2) * u) with h1 | h1
    · set s : ℝ := (-1 / 2) * u - a
      set t : ℝ := a - (-4) * u
      have hs : 0 ≤ s := sub_nonneg.mpr h1
      have ht : 0 ≤ t := sub_nonneg.mpr h0
      have key : 0 ≤ 276625408 * s ^ 4 + 636854272 * s ^ 3 * t + 257232896 * s ^ 2 * t ^ 2 + 70066176 * s * t ^ 3 + 15710208 * t ^ 4 := by positivity
      have hid : (2401 : ℝ) * (2 * (-(262144 * a ^ 3 * u - 16384 * a ^ 2 * u ^ 2 - 132096 * a * u ^ 3 - 554944 * u ^ 4)) - 65536 * (a ^ 4 + u ^ 4)) = 276625408 * s ^ 4 + 636854272 * s ^ 3 * t + 257232896 * s ^ 2 * t ^ 2 + 70066176 * s * t ^ 3 + 15710208 * t ^ 4 := by
        dsimp only [s, t]; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (neg_le_abs _)) (by norm_num))
      linarith
    ·
      rcases le_total a ((5 / 4) * u) with h2 | h2
      · set s : ℝ := (5 / 4) * u - a
        set t : ℝ := a - (-1 / 2) * u
        have hs : 0 ≤ s := sub_nonneg.mpr h2
        have ht : 0 ≤ t := sub_nonneg.mpr h1
        have key : 0 ≤ 251363328 * s ^ 4 + 947650560 * s ^ 3 * t + 1899954176 * s ^ 2 * t ^ 2 + 1422917632 * s * t ^ 3 + 61898752 * t ^ 4 := by positivity
        have hid : (2401 : ℝ) * (2 * (-(262144 * a ^ 3 * u - 16384 * a ^ 2 * u ^ 2 - 132096 * a * u ^ 3 - 554944 * u ^ 4)) - 65536 * (a ^ 4 + u ^ 4)) = 251363328 * s ^ 4 + 947650560 * s ^ 3 * t + 1899954176 * s ^ 2 * t ^ 2 + 1422917632 * s * t ^ 3 + 61898752 * t ^ 4 := by
          dsimp only [s, t]; ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (neg_le_abs _)) (by norm_num))
        linarith
      ·
        rcases le_total a (3 * u) with h3 | h3
        · set s : ℝ := 3 * u - a
          set t : ℝ := a - (5 / 4) * u
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have ht : 0 ≤ t := sub_nonneg.mpr h2
          have key : 0 ≤ 778111488 * s ^ 4 + 4484229120 * s ^ 3 * t + 9369271296 * s ^ 2 * t ^ 2 + 8847878144 * s * t ^ 3 + 3342076416 * t ^ 4 := by positivity
          have hid : (2401 : ℝ) * (2 * (65536 * a ^ 4 + 66048 * a ^ 2 * u ^ 2 + 1109888 * a * u ^ 3 - 18043 * u ^ 4) - 65536 * (a ^ 4 + u ^ 4)) = 778111488 * s ^ 4 + 4484229120 * s ^ 3 * t + 9369271296 * s ^ 2 * t ^ 2 + 8847878144 * s * t ^ 3 + 3342076416 * t ^ 4 := by
            dsimp only [s, t]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith
        ·
          set s : ℝ := a - 3 * u
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have key : 0 ≤ 65536 * s ^ 4 + 786432 * s ^ 3 * u + 3671040 * s ^ 2 * u ^ 2 + 10090240 * s * u ^ 3 + 13054986 * u ^ 4 := by positivity
          have hid : (1 : ℝ) * (2 * (65536 * a ^ 4 + 66048 * a ^ 2 * u ^ 2 + 1109888 * a * u ^ 3 - 18043 * u ^ 4) - 65536 * (a ^ 4 + u ^ 4)) = 65536 * s ^ 4 + 786432 * s ^ 3 * u + 3671040 * s ^ 2 * u ^ 2 + 10090240 * s * u ^ 3 + 13054986 * u ^ 4 := by
            dsimp only [s]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith

theorem scaledDupBounds_Emin353 : ScaledDupBounds Emin353 16 510398464 2 20 where
  S_pos := by norm_num
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    have hg0 : Int.gcd (dupNum Emin353 a b) (dupDen Emin353 a b) ∣ 8166375424 := by
      refine gcd_dvd_of_identities hab
        ⟨8166375424 * a ^ 3 - 5456343212 * a ^ 2 * b - 856491447176 * a * b ^ 2 - 62828415908700 * b ^ 3,
         1364085803 * a ^ 3 - 311244267251 * a ^ 2 * b - 125697521687323 * a * b ^ 2 + 32684036104275 * b ^ 3, ?_⟩
        ⟨12 * a ^ 2 * b - 8 * a * b ^ 2 - 2068 * b ^ 3,
         -3 * a ^ 3 - a ^ 2 * b - 645 * a * b ^ 2 - 234375 * b ^ 3, ?_⟩
      · rw [dupNum_Emin353, dupDen_Emin353]; push_cast; ring
      · rw [dupNum_Emin353, dupDen_Emin353]; push_cast; ring
    have hnot_2 := not_pow_dvd_gcd_of_liftRoots_nil Emin353 (p := 2) (k := 13)
      (by norm_num) (by norm_num) liftRoots_Emin353_2 hab
    have hg1 : Int.gcd (dupNum Emin353 a b) (dupDen Emin353 a b) ∣ 510398464 :=
      dvd_of_dvd_mul_pow_of_not_dvd (p := 2) (e := 4) (k := 12)
        (by norm_num) (by norm_num) (by norm_num)
        (by rwa [show (510398464 : ℕ) * 2 ^ 4 = 8166375424 by norm_num]) hnot_2
    exact hg1
  le_max a b hb := by
    have hR := le_max_Emin353_nonneg (a : ℝ) ((16 : ℝ) * (b : ℝ)) (by positivity)
    have hF : (65536 * (a : ℝ) ^ 4 + 66048 * (a : ℝ) ^ 2 * (16 * (b : ℝ)) ^ 2 + 1109888 * (a : ℝ) * (16 * (b : ℝ)) ^ 3 - 18043 * (16 * (b : ℝ)) ^ 4) =
        (65536 : ℝ) * ((dupNum Emin353 a b : ℤ) : ℝ) := by
      rw [dupNum_Emin353]; push_cast; ring
    have hG : (262144 * (a : ℝ) ^ 3 * (16 * (b : ℝ)) - 16384 * (a : ℝ) ^ 2 * (16 * (b : ℝ)) ^ 2 - 132096 * (a : ℝ) * (16 * (b : ℝ)) ^ 3 - 554944 * (16 * (b : ℝ)) ^ 4) =
        (65536 : ℝ) * ((16 : ℝ) * ((dupDen Emin353 a b : ℤ) : ℝ)) := by
      rw [dupDen_Emin353]; push_cast; ring
    rw [hF, hG, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65536),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
      ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 65536)] at hR
    have hZ : ((a ^ 4 + ((16 : ℤ) * b) ^ 4 : ℤ) : ℝ) ≤
        (((2 : ℤ) * max |dupNum Emin353 a b| ((16 : ℤ) * |dupDen Emin353 a b|) : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hZ
  max_le a b := by
    push_cast
    set u : ℤ := (16 : ℤ) * b
    have hu : |u| = (16 : ℤ) * |b| := by
      rw [show u = (16 : ℤ) * b from rfl, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 16)]
    have h40 := abs_le.mp (abs_pow_mul_pow_le a u 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a u 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a u 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a u 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a u 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd, hu] at h40 h31 h22 h13 h04
    have hF : (65536 : ℤ) * dupNum Emin353 a b = 65536 * a ^ 4 + 66048 * a ^ 2 * u ^ 2 + 1109888 * a * u ^ 3 - 18043 * u ^ 4 := by
      rw [dupNum_Emin353]; dsimp only [u]; ring
    have hG : (1048576 : ℤ) * dupDen Emin353 a b = 262144 * a ^ 3 * u - 16384 * a ^ 2 * u ^ 2 - 132096 * a * u ^ 3 - 554944 * u ^ 4 := by
      rw [dupDen_Emin353]; dsimp only [u]; ring
    have hF_bd : -(1310720 * max |a| ((16 : ℤ) * |b|) ^ 4) ≤ (65536 : ℤ) * dupNum Emin353 a b ∧
        (65536 : ℤ) * dupNum Emin353 a b ≤ 1310720 * max |a| ((16 : ℤ) * |b|) ^ 4 := ⟨by linarith, by linarith⟩
    have hG_bd : -(1310720 * max |a| ((16 : ℤ) * |b|) ^ 4) ≤ (1048576 : ℤ) * dupDen Emin353 a b ∧
        (1048576 : ℤ) * dupDen Emin353 a b ≤ 1310720 * max |a| ((16 : ℤ) * |b|) ^ 4 := ⟨by linarith, by linarith⟩
    refine max_le (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
    have hS_abs : |(16 : ℤ) * dupDen Emin353 a b| = (16 : ℤ) * |dupDen Emin353 a b| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 16)]
    rw [← hS_abs, abs_le]
    constructor <;> linarith

/-! ## 6. Completed-square `sieveB` on `|X| ≤ 4894` for active divisors `d ∈ [1, 3, 11]` -/

private theorem sieveB_Emin353_d1_0 : sieveB (-4) (-258) (-34684) [23] (-6) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d1_1 : sieveB (-4) (-258) (-34684) [23] (844) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d1_2 : sieveB (-4) (-258) (-34684) [23] (1694) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d1_3 : sieveB (-4) (-258) (-34684) [23] (2544) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d1_4 : sieveB (-4) (-258) (-34684) [23] (3394) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d1_5 : sieveB (-4) (-258) (-34684) [23] (4244) 651 = true := by decide +kernel

private theorem cubicB_Emin353_d1_neg {x : ℤ} (hx : x < -6) : cubicB (-4) (-258) (-34684) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -7 - u := ⟨-7 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubicB (-4) (-258) (-34684) (-7 - u) = -(4 * u ^ 3 + 88 * u ^ 2 + 128 * u + 32640) := by
    rw [cubicB]; ring
  rw [this]; linarith

theorem mem_of_isSquare_Emin353_d1 {X : ℤ} (hsq : IsSquare (cubicB (-4) (-258) (-34684) X))
    (hB : X.natAbs ≤ 4894) : X ∈ ([23] : List ℤ) := by
  have hhi : X ≤ 4894 := by omega
  have hlo : -6 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubicB_Emin353_d1_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieveB (-4) (-258) (-34684) [23] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([23] : List ℤ) :=
    fun hb h1 h2 ↦ sieveB_sound hb X h1 h2 hsq
  rcases lt_or_ge X (844) with hb0 | hb0
  · exact H sieveB_Emin353_d1_0 (by omega) (by omega)
  rcases lt_or_ge X (1694) with hb1 | hb1
  · exact H sieveB_Emin353_d1_1 (by omega) (by omega)
  rcases lt_or_ge X (2544) with hb2 | hb2
  · exact H sieveB_Emin353_d1_2 (by omega) (by omega)
  rcases lt_or_ge X (3394) with hb3 | hb3
  · exact H sieveB_Emin353_d1_3 (by omega) (by omega)
  rcases lt_or_ge X (4244) with hb4 | hb4
  · exact H sieveB_Emin353_d1_4 (by omega) (by omega)
  exact H sieveB_Emin353_d1_5 (by omega) (by omega)

private theorem sieveB_Emin353_d3_0 : sieveB (-36) (-20898) (-25284636) [207] (-56) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d3_1 : sieveB (-36) (-20898) (-25284636) [207] (794) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d3_2 : sieveB (-36) (-20898) (-25284636) [207] (1644) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d3_3 : sieveB (-36) (-20898) (-25284636) [207] (2494) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d3_4 : sieveB (-36) (-20898) (-25284636) [207] (3344) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d3_5 : sieveB (-36) (-20898) (-25284636) [207] (4194) 701 = true := by decide +kernel

private theorem cubicB_Emin353_d3_neg {x : ℤ} (hx : x < -56) : cubicB (-36) (-20898) (-25284636) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -57 - u := ⟨-57 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubicB (-36) (-20898) (-25284636) (-57 - u) = -(4 * u ^ 3 + 720 * u ^ 2 + 1296 * u + 23760000) := by
    rw [cubicB]; ring
  rw [this]; linarith

theorem mem_of_isSquare_Emin353_d3 {X : ℤ} (hsq : IsSquare (cubicB (-36) (-20898) (-25284636) X))
    (hB : X.natAbs ≤ 4894) : X ∈ ([207] : List ℤ) := by
  have hhi : X ≤ 4894 := by omega
  have hlo : -56 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubicB_Emin353_d3_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieveB (-36) (-20898) (-25284636) [207] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([207] : List ℤ) :=
    fun hb h1 h2 ↦ sieveB_sound hb X h1 h2 hsq
  rcases lt_or_ge X (794) with hb0 | hb0
  · exact H sieveB_Emin353_d3_0 (by omega) (by omega)
  rcases lt_or_ge X (1644) with hb1 | hb1
  · exact H sieveB_Emin353_d3_1 (by omega) (by omega)
  rcases lt_or_ge X (2494) with hb2 | hb2
  · exact H sieveB_Emin353_d3_2 (by omega) (by omega)
  rcases lt_or_ge X (3344) with hb3 | hb3
  · exact H sieveB_Emin353_d3_3 (by omega) (by omega)
  rcases lt_or_ge X (4194) with hb4 | hb4
  · exact H sieveB_Emin353_d3_4 (by omega) (by omega)
  exact H sieveB_Emin353_d3_5 (by omega) (by omega)

private theorem sieveB_Emin353_d11_0 : sieveB (-484) (-3777378) (-61444821724) [2783] (-754) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d11_1 : sieveB (-484) (-3777378) (-61444821724) [2783] (96) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d11_2 : sieveB (-484) (-3777378) (-61444821724) [2783] (946) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d11_3 : sieveB (-484) (-3777378) (-61444821724) [2783] (1796) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d11_4 : sieveB (-484) (-3777378) (-61444821724) [2783] (2646) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d11_5 : sieveB (-484) (-3777378) (-61444821724) [2783] (3496) 850 = true := by decide +kernel
private theorem sieveB_Emin353_d11_6 : sieveB (-484) (-3777378) (-61444821724) [2783] (4346) 549 = true := by decide +kernel

private theorem cubicB_Emin353_d11_neg {x : ℤ} (hx : x < -754) : cubicB (-484) (-3777378) (-61444821724) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -755 - u := ⟨-755 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubicB (-484) (-3777378) (-61444821724) (-755 - u) = -(4 * u ^ 3 + 9544 * u ^ 2 + 16384 * u + 57738348544) := by
    rw [cubicB]; ring
  rw [this]; linarith

theorem mem_of_isSquare_Emin353_d11 {X : ℤ} (hsq : IsSquare (cubicB (-484) (-3777378) (-61444821724) X))
    (hB : X.natAbs ≤ 4894) : X ∈ ([2783] : List ℤ) := by
  have hhi : X ≤ 4894 := by omega
  have hlo : -754 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubicB_Emin353_d11_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieveB (-484) (-3777378) (-61444821724) [2783] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([2783] : List ℤ) :=
    fun hb h1 h2 ↦ sieveB_sound hb X h1 h2 hsq
  rcases lt_or_ge X (96) with hb0 | hb0
  · exact H sieveB_Emin353_d11_0 (by omega) (by omega)
  rcases lt_or_ge X (946) with hb1 | hb1
  · exact H sieveB_Emin353_d11_1 (by omega) (by omega)
  rcases lt_or_ge X (1796) with hb2 | hb2
  · exact H sieveB_Emin353_d11_2 (by omega) (by omega)
  rcases lt_or_ge X (2646) with hb3 | hb3
  · exact H sieveB_Emin353_d11_3 (by omega) (by omega)
  rcases lt_or_ge X (3496) with hb4 | hb4
  · exact H sieveB_Emin353_d11_4 (by omega) (by omega)
  rcases lt_or_ge X (4346) with hb5 | hb5
  · exact H sieveB_Emin353_d11_5 (by omega) (by omega)
  exact H sieveB_Emin353_d11_6 (by omega) (by omega)

/-! ## 7. Non-divisibility of `G353_min` and `yK353` -/

private theorem scaledPtHeight_two_G353 : scaledPtHeight 16 (2 • G353_min) = 1938342178391901710589313 := by
  rw [m2_nsmul_G353_min, scaledPtHeight]
  have hdiv := scaledRatHeight_intCast_div 16 (1938342178391901710589313) (3576002599742588794944) (by norm_num)
  norm_num at hdiv
  exact Eq.trans (congrArg (scaledRatHeight 16) (by norm_num)) hdiv

private theorem active_divs_Emin353 : ∀ d ∈ List.range 18, 0 < d → d ∣ 33 → 16 * d ^ 2 ≤ 4894 → d ∈ ([1, 3, 11] : List ℕ) := by
  decide

theorem nsmul_ne_G353 {n : ℕ} (hn : 3 ≤ n) (R : (Emin353⁄ℚ).toAffine.Point) : n • R ≠ G353_min := by
  intro hR
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G353_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G353 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hptR_le : scaledPtHeight 16 R ≤ 4894 :=
    scaledDupBounds_Emin353.le_of_nsmul_eq hn hR (by rw [scaledPtHeight_two_G353]; norm_num)
  have h2T : (2 : ℤ) • T2_353 = 0 := by rw [two_zsmul, ← two_nsmul, two_nsmul_T2_353]
  have hG_eq : G353_min = .some (((2359831 : ℤ) : ℚ) / ((33 : ℚ) ^ 2)) (3624223472 / 35937 : ℚ) (by
      convert nonsingular_G353 using 1; norm_num) := by
    rw [G353_min]; exact some_eq_some (by norm_num) rfl
  have hR_eq : n • R = _ := hR.trans hG_eq
  obtain ⟨d, hd_dvd, hd_pos, hSd2, X, y, h, rfl, hcop, hXle, hsq⟩ :=
    exists_divisor_sq_of_nsmul_eq Emin353 (q := 33) (by norm_num) _ R hR_eq hptR_le
  have hd_mem := active_divs_Emin353 d (List.mem_range.mpr (by nlinarith)) hd_pos hd_dvd hSd2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
  rcases hd_mem with rfl | rfl | rfl
  · have hsq' : IsSquare (cubicB (-4) (-258) (-34684) X) := by
      convert hsq using 2 <;> simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    have hmem := mem_of_isSquare_Emin353_d1 hsq' hXle
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hS' : (n : ℤ) • Point.some ((X : ℚ) / (((1 : ℕ) : ℚ) ^ 2)) y h = G353_min := by rw [natCast_zsmul, hR]
    subst hmem
    have hx_eq : (Point.some (((23 : ℤ) : ℚ) / (((1 : ℕ) : ℚ) ^ 2)) y h).xRep = T2_353.xRep := by rw [T2_353]; dsimp only [Point.xRep]; congr 1; norm_num
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
    · have h2G : (2 : ℤ) • G353_min = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, h2T, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
    · have h2G : (2 : ℤ) • G353_min = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, zsmul_neg, h2T, neg_zero, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
  · have hsq' : IsSquare (cubicB (-36) (-20898) (-25284636) X) := by
      convert hsq using 2 <;> simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    have hmem := mem_of_isSquare_Emin353_d3 hsq' hXle
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hS' : (n : ℤ) • Point.some ((X : ℚ) / (((3 : ℕ) : ℚ) ^ 2)) y h = G353_min := by rw [natCast_zsmul, hR]
    subst hmem
    have hg1 := Int.isCoprime_iff_nat_coprime.mp hcop
    norm_num at hg1
  · have hsq' : IsSquare (cubicB (-484) (-3777378) (-61444821724) X) := by
      convert hsq using 2 <;> simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    have hmem := mem_of_isSquare_Emin353_d11 hsq' hXle
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hS' : (n : ℤ) • Point.some ((X : ℚ) / (((11 : ℕ) : ℚ) ^ 2)) y h = G353_min := by rw [natCast_zsmul, hR]
    subst hmem
    have hg1 := Int.isCoprime_iff_nat_coprime.mp hcop
    norm_num at hg1

/-- **Kolyvagin `(h5)` for `353a1` over `Kneg2` at every odd prime `p`**. -/
theorem yK353_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E353Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK353 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have h0 : ∀ S : (Emin353⁄ℚ).toAffine.Point, p • S ≠ G353_min := nsmul_ne_G353 hp3
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  have hpT : p • T2_353 = T2_353 := by
    rw [hk, add_nsmul, mul_nsmul, two_nsmul_T2_353, nsmul_zero, zero_add, one_nsmul]
  have hPm : ∀ S : (Emin353⁄ℚ).toAffine.Point, p • S ≠ (G353_min + T2_353) := by
    intro S hS
    apply h0 (S + T2_353)
    rw [nsmul_add, hS, hpT, add_assoc, ← two_nsmul, two_nsmul_T2_353, add_zero]
  exact ne_nsmul_of_twistEquiv_sub curve353 (D := -2) (by norm_num) omega_sq_neg2_int_353
    galConjKneg2_ne_one_353 galConjKneg2_omega_353 quadTwistEquiv_yK353_sub
    (ne_nsmul_of_addEquiv equivEmin353 hPm) Q

end TauTrack.Level353
