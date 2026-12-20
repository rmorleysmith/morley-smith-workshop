/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDLadder.Curve17a1
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import all Mathlib.Basic.Finite.Defs
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.ZMod.Defs
import all Mathlib.SetTheory.ZFC.PSet
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ENat.ENNReal
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.LocalRing
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.Order.Interval.Finite
import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Exact 2-part of the point count on 17a1

The order-four point from HeegnerBridge/Instances/Bridge17 reduces
at every prime under consideration. The tangent duplication formula
shows that dividing it again would make 17 a square. The only nonzero
rational point killed by two is its double because −1 is nonsquare.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauTrack.BSDLadder.Level17

namespace TauTrack.Corners.InertTwists

/-- If T has order four, contains all the two-torsion in its span,
and is not itself a double, the complementary quotient has odd order. -/
theorem card_mod_eight_of_four_point {G : Type} [AddCommGroup G] [Finite G] (T : G)
    (h2 : T + T ≠ 0) (h4 : (T + T) + (T + T) = 0)
    (ht : ∀ P : G, P + P = 0 → P = 0 ∨ P = T + T)
    (hn : ∀ P : G, P + P ≠ T) : Nat.card G % 8 = 4 := by
  have ho : addOrderOf T = 4 :=
    addOrderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, two_nsmul]; exact h2)
      (by rw [pow_succ, pow_one, mul_smul, two_nsmul, two_nsmul]; exact h4)
  let S := AddSubgroup.zmultiples T
  have odd : Odd (Nat.card (G ⧸ S)) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' 2 (even_iff_two_dvd.mp he)
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective S x
    have hmem : P + P ∈ S := by
      apply (QuotientAddGroup.eq_zero_iff (N := S) _).mp
      change QuotientAddGroup.mk' S (P + P) = 0
      rw [map_add, ← two_nsmul, ← hx, addOrderOf_nsmul_eq_zero]
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    rcases Int.even_or_odd k with ⟨l,rfl⟩ | ⟨l,rfl⟩
    · rw [add_smul] at hk
      have hd : (P - l • T) + (P - l • T) = 0 := by
        rw [sub_add_sub_comm, hk, sub_self]
      have hd' : P - l • T ∈ S := by
        rcases ht _ hd with h | h
        · rw [h]; exact S.zero_mem
        · rw [h]; exact S.add_mem (AddSubgroup.mem_zmultiples T) (AddSubgroup.mem_zmultiples T)
      have hz : QuotientAddGroup.mk' S P = 0 := by
        apply (QuotientAddGroup.eq_zero_iff (N := S) _).mpr
        simpa only [sub_add_cancel] using S.add_mem hd' (S.zsmul_mem (AddSubgroup.mem_zmultiples T) l)
      rw [hz, addOrderOf_zero] at hx
      contradiction
    · rw [two_mul, add_smul, add_smul, one_smul] at hk
      apply hn (P - l • T)
      rw [sub_add_sub_comm, ← hk]
      abel
  rw [S.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_zmultiples, ho]
  rw [Nat.odd_iff] at odd
  omega

variable {q : ℕ} [hq : Fact q.Prime]

local notation "V" => (curve17a1.map (Int.castRingHom (ZMod q)))
local notation "W" => WeierstrassCurve.toAffine V

private theorem eq17 {x y : ZMod q} (h : (W).Nonsingular x y) :
    y^2 + x*y + y = x^3 - x^2 - x - 14 := by
  have h' := (Affine.equation_iff x y).mp h.1
  simpa [curve17a1, WeierstrassCurve.map, WeierstrassCurve.toAffine, sub_eq_add_neg] using h'

private theorem no_half17 (hi : ¬ IsSquare (17 : ZMod q))
    (hT : (W).Nonsingular 7 (-21)) (P : (W).Point) :
    P + P ≠ Point.some 7 (-21) hT := by
  intro hP
  cases P with
  | zero =>
    rw [← Point.zero_def, add_zero] at hP
    exact Point.some_ne_zero hT hP.symm
  | some x y h =>
    have hs : y ≠ (W).negY x y := by
      intro he
      rw [Point.add_of_Y_eq rfl he] at hP
      exact Point.some_ne_zero hT hP.symm
    rw [Point.add_self_of_Y_ne hs, Point.some.injEq, Affine.slope_of_Y_ne rfl hs] at hP
    have hx := hP.1
    simp [Affine.addX, Affine.negY, WeierstrassCurve.map,
      WeierstrassCurve.toAffine] at hs hx
    have hd : y - (-y - x - 1) ≠ 0 := sub_ne_zero.mpr hs
    apply hi
    refine ⟨(2*x^2 - 11*x - 21) / (y - (-y - x - 1)), ?_⟩
    field_simp at hx ⊢
    linear_combination -4 * hx - 32 * (x + 1) * eq17 h

private theorem only_two17 (h2 : (2 : ZMod q) ≠ 0) (h4 : q % 4 = 3)
    {x y : ZMod q} (h : (W).Nonsingular x y) (hy : (W).negY x y = y) :
    x = 11/4 ∧ y = -15/8 := by
  simp [Affine.negY, WeierstrassCurve.map, WeierstrassCurve.toAffine] at hy
  have he : (4*x - 11)*(x^2 + 2*x + 5) = 0 := by
    linear_combination -4 * eq17 h + (-2*y - x - 1) * hy
  have hx : 4*x - 11 = 0 := by
    refine (mul_eq_zero.mp he).resolve_right ?_
    intro hz
    apply (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp _ h4
    refine ⟨(x + 1)/2, ?_⟩
    field_simp
    linear_combination -hz
  have h4n : (4 : ZMod q) ≠ 0 := by rw [show (4 : ZMod q) = 2*2 by ring]; exact mul_ne_zero h2 h2
  have h8n : (8 : ZMod q) ≠ 0 := by rw [show (8 : ZMod q) = 4*2 by ring]; exact mul_ne_zero h4n h2
  constructor
  · field_simp
    linear_combination hx
  · field_simp
    linear_combination -4 * hy - hx

theorem frob_eight17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q)) :
    ((q : ℤ) + 1 - (V).frobeniusTrace) % 8 = 4 := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp h
    omega
  have h17 : (17 : ZMod q) ≠ 0 := fun h ↦ hi ⟨0,by rw [h, mul_zero]⟩
  have h4n : (4 : ZMod q) ≠ 0 := by rw [show (4 : ZMod q) = 2*2 by ring]; exact mul_ne_zero h2 h2
  have h8n : (8 : ZMod q) ≠ 0 := by rw [show (8 : ZMod q) = 4*2 by ring]; exact mul_ne_zero h4n h2
  have hE : (V).IsElliptic := by
    rw [isElliptic_iff, WeierstrassCurve.map_Δ, Δ_curve17a1,
      show (-83521 : ℤ) = -(17^4) by norm_num, map_neg, map_pow, map_ofNat, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (pow_ne_zero _ h17)
  have hT : (W).Nonsingular 7 (-21) := by
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp [WeierstrassCurve.map, WeierstrassCurve.toAffine]
    ring
  have hD : (W).Nonsingular (11/4) (-15/8) := by
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp [WeierstrassCurve.map, WeierstrassCurve.toAffine]
    field_simp
    ring
  let T := Point.some 7 (-21) hT
  let D := Point.some (11/4) (-15/8) hD
  have ht : (-21 : ZMod q) ≠ (W).negY 7 (-21) := by
    rw [← sub_ne_zero]
    convert neg_ne_zero.mpr (mul_ne_zero h2 h17) using 1
    simp [Affine.negY, WeierstrassCurve.map, WeierstrassCurve.toAffine]
    ring
  have hsl : (W).slope 7 7 (-21) (-21) = -9/2 := by
    rw [Affine.slope_of_Y_ne rfl ht, div_eq_iff (sub_ne_zero.mpr ht)]
    simp [Affine.negY, WeierstrassCurve.map, WeierstrassCurve.toAffine]
    field_simp
    ring
  have hd : T + T = D := by
    unfold T D
    rw [Point.add_self_of_Y_ne ht, Point.some.injEq, hsl]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
      WeierstrassCurve.map, WeierstrassCurve.toAffine]
    constructor <;> field_simp <;> ring
  have hD2 : D + D = 0 := by
    apply Point.add_of_Y_eq rfl
    simp [Affine.negY, WeierstrassCurve.map, WeierstrassCurve.toAffine]
    field_simp
    ring
  rw [frobeniusTrace_eq_card_point, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card,
    sub_sub_cancel]
  have hc : Nat.card (W).Point % 8 = 4 := by
    apply card_mod_eight_of_four_point T (by rw [hd]; exact Point.some_ne_zero hD)
      (by rw [hd]; exact hD2) _ (no_half17 hi hT)
    intro P hP
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      right
      have hy := neg_eq_of_add_eq_zero_left hP
      rw [Point.neg_some, Point.some.injEq] at hy
      rw [hd]
      unfold D
      rw [Point.some.injEq]
      exact only_two17 h2 h4 h hy.2
  omega

end TauTrack.Corners.InertTwists
