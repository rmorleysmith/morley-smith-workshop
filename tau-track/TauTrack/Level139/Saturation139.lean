/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.BasePoint139
import TauTrack.HeegnerBridge.BaseOne.QuadTwist
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import TauTrack.Index11.MinusPartFields
import TauTrack.Index11.Saturation
import TauTrack.S51.RankLower

/-!
# Kolyvagin non-divisibility `(h5)` for `139a1` over `Kneg2` at every odd prime

Establishes `yK139_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK139`
using minimal quadratic twist `Emin139 = [0, -1, 0, -225, 1409]` (`Δ = -36438016`).
-/

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom

namespace TauTrack.Level139

attribute [local instance] TauTrack.Index11.fact_neg2

private theorem fact_p1_139 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private theorem fact_p2_139 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
attribute [local instance] fact_p1_139 fact_p2_139

/-! ## 1. Minimal twist model `Emin139` -/

abbrev Emin139 : WeierstrassCurve ℤ := ⟨0, -1, 0, -225, 1409⟩

theorem Δ_Emin139 : Emin139.Δ = -36438016 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin139 : (Emin139⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin139]
  exact IsUnit.mk0 _ (by norm_num)

theorem changeEmin139_smul :
    (⟨1, 3, 0, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve139 (-2))⁄ℚ) = (Emin139⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

noncomputable def equivEmin139 :
    (Emin139⁄ℚ).toAffine.Point ≃+ ((quadTwist curve139 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin139_smul

/-! ## 2. Generator `G139_min`, `2 • G139_min`, and torsion -/

theorem nonsingular_G139 : (Emin139⁄ℚ).toAffine.Nonsingular ((11 : ℤ) : ℚ) ((12 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def G139_min : (Emin139⁄ℚ).toAffine.Point := .some ((11 : ℤ) : ℚ) ((12 : ℤ) : ℚ) nonsingular_G139

theorem nonsingular_two_G139 :
    (Emin139⁄ℚ).toAffine.Nonsingular (85 / 36 : ℚ) (6427 / 216 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem two_nsmul_G139_min :
    2 • G139_min = .some (85 / 36 : ℚ) (6427 / 216 : ℚ) nonsingular_two_G139 := by
  refine two_nsmul_some nonsingular_G139 nonsingular_two_G139 (ℓ := (29 / 6)) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

private theorem nonsingular_equivEmin139_G :
    ((quadTwist curve139 (-2))⁄ℚ).toAffine.Nonsingular ((14 : ℤ) : ℚ) ((12 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin139_G :
    equivEmin139 G139_min = .some ((14 : ℤ) : ℚ) ((12 : ℤ) : ℚ) nonsingular_equivEmin139_G := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin139_smul nonsingular_G139
  refine he.trans (some_eq_some ?_ ?_)
  · dsimp; norm_num
  · dsimp; norm_num

/-! ## 3. Identification of the minus part of `yK139` -/

private theorem galConjKneg2_omega_139 :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

private theorem galConjKneg2_ne_one_139 : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega_139] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him; norm_num at him

private theorem omega_sq_neg2_int_139 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast; exact omega_sq_neg2

theorem quadTwistEquiv_yK139_sub :
    quadTwistEquiv curve139 (D := -2) (by norm_num) omega_sq_neg2_int_139
        (yK139 - Affine.Point.map galConjKneg2.toAlgHom yK139) =
      bcRat Kneg2 ((quadTwist curve139 (-2))⁄ℚ) (equivEmin139 (2 • G139_min)) := by
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(-7 / 4), 0⟩ : Kneg2) = (14 : Kneg2) := by
    simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(7 / 8), (3 / 8)⟩ : Kneg2) + (curve139.a₁ : Kneg2) * (⟨(-7 / 4), 0⟩ : Kneg2) + (curve139.a₃ : Kneg2)) =
      (12 : Kneg2) := by
    simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]
  have he1 : quadTwistEquiv curve139 (D := -2) (by norm_num) omega_sq_neg2_int_139 yK139 =
      bcRat Kneg2 ((quadTwist curve139 (-2))⁄ℚ) (equivEmin139 G139_min) := by
    rw [equivEmin139_G]
    obtain ⟨hbc, ebc⟩ := bcK_some (K := Kneg2) nonsingular_equivEmin139_G
    rw [ebc, yK139]
    refine (quadTwistEquiv_some curve139 (D := -2) (by norm_num) omega_sq_neg2_int_139
      nonsingular_yK139).trans (some_eq_some ?_ ?_)
    · simpa [map_ofNat] using hx1
    · simpa [map_ofNat] using hy1
  have hxs : galConjKneg2.toAlgHom (⟨(-7 / 4), 0⟩ : Kneg2) = (⟨(-7 / 4), 0⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]; norm_num [QuadraticAlgebra.norm_def]
    · simp [galConjKneg2]
  have hys : galConjKneg2.toAlgHom (⟨(7 / 8), (3 / 8)⟩ : Kneg2) = (⟨(7 / 8), (-3 / 8)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  have hgal_neg : Affine.Point.map galConjKneg2.toAlgHom yK139 = -yK139 := by
    rw [yK139, Affine.Point.map_some, Affine.Point.neg_some]
    refine some_eq_some ?_ ?_
    · exact hxs
    · simp only [Affine.negY, E139Q, curve139, WeierstrassCurve.baseChange,
        map_a₁, map_a₃, hys]
      simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]
  rw [hgal_neg, sub_neg_eq_add, ← two_nsmul, map_nsmul, he1, ← map_nsmul, ← map_nsmul]

/-! ## 4. Infinite order of `G139_min` -/

private theorem equation_Emin139_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin139.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - x ^ 2 - 225 * x + 1409 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin139_zmod (p : ℕ) [Fact p.Prime]
    [(Emin139.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin139.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ^ 2 - 225 * xy.1 + 1409} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ^ 2 - 225 * xy.1 + 1409)
      fun xy ↦ equation_Emin139_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

private theorem isElliptic_Emin139_zmod_p1 : (Emin139.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin139_zmod_p1 :
    Nat.card (Emin139.map (Int.castRingHom (ZMod 3))).toAffine.Point = 2 := by
  have := isElliptic_Emin139_zmod_p1
  rw [card_point_Emin139_zmod]; decide +kernel

private theorem isElliptic_Emin139_zmod_p2 : (Emin139.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin139_zmod_p2 :
    Nat.card (Emin139.map (Int.castRingHom (ZMod 5))).toAffine.Point = 5 := by
  have := isElliptic_Emin139_zmod_p2
  rw [card_point_Emin139_zmod]; decide +kernel

theorem torsion_Emin139_eq_bot : AddCommGroup.torsion (Emin139⁄ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime Emin139 (p := 3) (q := 5)
    (by rw [Δ_Emin139]; norm_num) (by rw [Δ_Emin139]; norm_num)
    card_Emin139_zmod_p1 card_Emin139_zmod_p2 (by norm_num)

theorem not_isOfFinAddOrder_G139 : ¬ IsOfFinAddOrder G139_min := by
  intro hfin
  have hmem : G139_min ∈ AddCommGroup.torsion (Emin139⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_Emin139_eq_bot, AddSubgroup.mem_bot] at hmem
  exact Point.some_ne_zero _ hmem

/-! ## 5. Explicit duplication height bounds for `Emin139` -/

theorem dupNum_Emin139 (a b : ℤ) : dupNum Emin139 a b = a ^ 4 + 450 * a ^ 2 * b ^ 2 - 11272 * a * b ^ 3 + 56261 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin139 (a b : ℤ) : dupDen Emin139 a b = 4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 - 900 * a * b ^ 3 + 5636 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private theorem le_max_Emin139_nonneg (a b : ℝ) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤ 89 * max |a ^ 4 + 450 * a ^ 2 * b ^ 2 - 11272 * a * b ^ 3 + 56261 * b ^ 4| |4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 - 900 * a * b ^ 3 + 5636 * b ^ 4| := by
  rcases le_total a ((-20) * b) with h0 | h0
  · set s : ℝ := (-20) * b - a
    have hs : 0 ≤ s := sub_nonneg.mpr h0
    have key : 0 ≤ 88 * s ^ 4 + 7040 * s ^ 3 * b + 251250 * s ^ 2 * b ^ 2 + 5421208 * s * b ^ 3 + 55171388 * b ^ 4 := by positivity
    have hid : (1 : ℝ) * (89 * (a ^ 4 + 450 * a ^ 2 * b ^ 2 - 11272 * a * b ^ 3 + 56261 * b ^ 4) - (a ^ 4 + b ^ 4)) = 88 * s ^ 4 + 7040 * s ^ 3 * b + 251250 * s ^ 2 * b ^ 2 + 5421208 * s * b ^ 3 + 55171388 * b ^ 4 := by
      dsimp only [s]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  ·
    rcases le_total a ((-7 / 2) * b) with h1 | h1
    · set s : ℝ := (-7 / 2) * b - a
      set t : ℝ := a - (-20) * b
      have hs : 0 ≤ s := sub_nonneg.mpr h1
      have ht : 0 ≤ t := sub_nonneg.mpr h0
      have key : 0 ≤ 882742208 * s ^ 4 + 2099769920 * s ^ 3 * t + 2097301512 * s ^ 2 * t ^ 2 + 920269136 * s * t ^ 3 + 144356384 * t ^ 4 := by positivity
      have hid : (1185921 : ℝ) * (89 * (a ^ 4 + 450 * a ^ 2 * b ^ 2 - 11272 * a * b ^ 3 + 56261 * b ^ 4) - (a ^ 4 + b ^ 4)) = 882742208 * s ^ 4 + 2099769920 * s ^ 3 * t + 2097301512 * s ^ 2 * t ^ 2 + 920269136 * s * t ^ 3 + 144356384 * t ^ 4 := by
        dsimp only [s, t]; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
      linarith
    ·
      rcases le_total a ((19 / 4) * b) with h2 | h2
      · set s : ℝ := (19 / 4) * b - a
        set t : ℝ := a - (-7 / 2) * b
        have hs : 0 ≤ s := sub_nonneg.mpr h2
        have ht : 0 ≤ t := sub_nonneg.mpr h1
        have key : 0 ≤ 2309702144 * s ^ 4 + 6496059776 * s ^ 3 * t + 6440496096 * s ^ 2 * t ^ 2 + 2454523904 * s * t ^ 3 + 304746488 * t ^ 4 := by positivity
        have hid : (1185921 : ℝ) * (89 * (a ^ 4 + 450 * a ^ 2 * b ^ 2 - 11272 * a * b ^ 3 + 56261 * b ^ 4) - (a ^ 4 + b ^ 4)) = 2309702144 * s ^ 4 + 6496059776 * s ^ 3 * t + 6440496096 * s ^ 2 * t ^ 2 + 2454523904 * s * t ^ 3 + 304746488 * t ^ 4 := by
          dsimp only [s, t]; ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
        linarith
      ·
        rcases le_total a ((71 / 8) * b) with h3 | h3
        · set s : ℝ := (71 / 8) * b - a
          set t : ℝ := a - (19 / 4) * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have ht : 0 ≤ t := sub_nonneg.mpr h2
          have key : 0 ≤ 617430512 * s ^ 4 + 1459105760 * s ^ 3 * t + 992055144 * s ^ 2 * t ^ 2 + 173401208 * s * t ^ 3 + 21835391 * t ^ 4 := by positivity
          have hid : (1185921 : ℝ) * (89 * (4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 - 900 * a * b ^ 3 + 5636 * b ^ 4) - (a ^ 4 + b ^ 4)) = 617430512 * s ^ 4 + 1459105760 * s ^ 3 * t + 992055144 * s ^ 2 * t ^ 2 + 173401208 * s * t ^ 3 + 21835391 * t ^ 4 := by
            dsimp only [s, t]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
          linarith
        ·
          rcases le_total a (13 * b) with h4 | h4
          · set s : ℝ := 13 * b - a
            set t : ℝ := a - (71 / 8) * b
            have hs : 0 ≤ s := sub_nonneg.mpr h4
            have ht : 0 ≤ t := sub_nonneg.mpr h3
            have key : 0 ≤ 21835391 * s ^ 4 + 1281920 * s ^ 3 * t + 475697280 * s ^ 2 * t ^ 2 + 1127032832 * s * t ^ 3 + 629596160 * t ^ 4 := by positivity
            have hid : (1185921 : ℝ) * (89 * (4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 - 900 * a * b ^ 3 + 5636 * b ^ 4) - (a ^ 4 + b ^ 4)) = 21835391 * s ^ 4 + 1281920 * s ^ 3 * t + 475697280 * s ^ 2 * t ^ 2 + 1127032832 * s * t ^ 3 + 629596160 * t ^ 4 := by
              dsimp only [s, t]; ring
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
            linarith
          ·
            set s : ℝ := a - 13 * b
            have hs : 0 ≤ s := sub_nonneg.mpr h4
            have key : 0 ≤ 88 * s ^ 4 + 4576 * s ^ 3 * b + 129282 * s ^ 2 * b ^ 2 + 811436 * s * b ^ 3 + 1247342 * b ^ 4 := by positivity
            have hid : (1 : ℝ) * (89 * (a ^ 4 + 450 * a ^ 2 * b ^ 2 - 11272 * a * b ^ 3 + 56261 * b ^ 4) - (a ^ 4 + b ^ 4)) = 88 * s ^ 4 + 4576 * s ^ 3 * b + 129282 * s ^ 2 * b ^ 2 + 811436 * s * b ^ 3 + 1247342 * b ^ 4 := by
              dsimp only [s]; ring
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
            linarith

theorem dupBounds_Emin139 : DupBounds Emin139 9109504 89 67984 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨9109504 * a ^ 3 - 342875180 * a ^ 2 * b - 4812919304 * a * b ^ 2 + 54503326884 * b ^ 3,
       85718795 * a ^ 3 + 264129421 * a ^ 2 * b + 70169066597 * a * b ^ 2 - 544075882509 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b - 8 * a * b ^ 2 - 3604 * b ^ 3,
       -3 * a ^ 3 - a ^ 2 * b - 1125 * a * b ^ 2 + 37593 * b ^ 3, ?_⟩
    · rw [dupNum_Emin139, dupDen_Emin139]; push_cast; ring
    · rw [dupNum_Emin139, dupDen_Emin139]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_Emin139, dupDen_Emin139]
    exact_mod_cast le_max_Emin139_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)
  max_le a b := by
    rw [dupNum_Emin139, dupDen_Emin139]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## 6. Quadratic-residue sieve on `|X| ≤ 1169` -/

private theorem sieve_Emin139_0 : sieve (-1) (-225) (1409) [11] (-18) 850 = true := by decide +kernel
private theorem sieve_Emin139_1 : sieve (-1) (-225) (1409) [11] (832) 338 = true := by decide +kernel

private theorem cubic_Emin139_neg {x : ℤ} (hx : x < -18) : cubic (-1) (-225) (1409) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -19 - u := ⟨-19 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic (-1) (-225) (1409) (-19 - u) = -(1 * u ^ 3 + 58 * u ^ 2 + 896 * u + 1536) := by
    rw [cubic]; ring
  rw [this]; linarith

theorem intCast_mem_of_isSquare_Emin139 {X : ℤ} (hsq : IsSquare (cubic (-1) (-225) (1409) X))
    (hB : |X| ≤ 1169) : X ∈ ([11] : List ℤ) := by
  have hhi : X ≤ 1169 := (le_abs_self X).trans hB
  have hlo : -18 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin139_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve (-1) (-225) (1409) [11] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([11] : List ℤ) :=
    fun hb h1 h2 ↦ sieve_sound hb X h1 h2 hsq
  rcases lt_or_ge X (832) with hb0 | hb0
  · exact H sieve_Emin139_0 (by omega) (by omega)
  exact H sieve_Emin139_1 (by omega) (by omega)

/-! ## 7. Non-divisibility of `G139_min` and `yK139` -/

private theorem ptHeight_two_G139 : ptHeight (2 • G139_min) = 85 := by
  rw [two_nsmul_G139_min, ptHeight]
  have hdiv := ratHeight_intCast_div (85) (36) (by norm_num)
  norm_num at hdiv
  exact hdiv

theorem nsmul_ne_G139 {n : ℕ} (hn : 3 ≤ n) (S : (Emin139⁄ℚ).toAffine.Point) : n • S ≠ G139_min := by
  intro hS
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G139_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G139 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hptS_le : ptHeight S ≤ 1169 := by
    by_contra hlt
    have h1 : 1170 ≤ ptHeight S := by omega
    have hpow := dupBounds_Emin139.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    rw [ptHeight_two_G139] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left h1 (12 * 3 ^ 2)) hpow
    norm_num at h3
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin139 S nonsingular_G139 hS
  have hB : |X| ≤ 1169 := by
    rw [ptHeight, ratHeight_intCast] at hptS_le
    have : X.natAbs ≤ 1169 := le_trans (le_max_left _ 1) hptS_le
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  have hsq : IsSquare (cubic (-1) (-225) (1409) X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]; push_cast at heq ⊢; linear_combination -heq
  have hmem := intCast_mem_of_isSquare_Emin139 hsq hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G139_min := by rw [natCast_zsmul, hS]
  subst hmem
  have hx_eq : (Point.some ((11 : ℤ) : ℚ) y h).xRep = G139_min.xRep := by rw [G139_min]; rfl
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
  · rw [e] at hS'
    exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
  · rw [e, zsmul_neg] at hS'
    exact hfin ((n : ℤ) + 1) (by omega)
      (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `139a1` over `Kneg2` at every odd prime `p`**. -/
theorem yK139_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E139Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK139 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hPm : ∀ S : (Emin139⁄ℚ).toAffine.Point, p • S ≠ 2 • G139_min :=
    ne_nsmul_two_nsmul_of_odd hodd (nsmul_ne_G139 hp3)
  exact ne_nsmul_of_twistEquiv_sub curve139 (D := -2) (by norm_num) omega_sq_neg2_int_139
    galConjKneg2_ne_one_139 galConjKneg2_omega_139 quadTwistEquiv_yK139_sub
    (ne_nsmul_of_addEquiv equivEmin139 hPm) Q

end TauTrack.Level139
