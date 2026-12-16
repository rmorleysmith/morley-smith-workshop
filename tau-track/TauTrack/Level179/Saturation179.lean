/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.BasePoint179
import TauTrack.HeegnerBridge.BaseOne.QuadTwist
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import TauTrack.Index11.MinusPartFields
import TauTrack.Index11.Saturation
import TauTrack.S51.RankLower

/-!
# Kolyvagin non-divisibility `(h5)` for `179a1` over `Kneg2` at every odd prime

Establishes `yK179_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK179`
using minimal quadratic twist `Emin179 = [0, 0, 0, -4, 6]` (`Δ = -11456`).
-/

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom

namespace TauTrack.Level179

attribute [local instance] TauTrack.Index11.fact_neg2

private theorem fact_p1_179 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private theorem fact_p2_179 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
attribute [local instance] fact_p1_179 fact_p2_179

/-! ## 1. Minimal twist model `Emin179` -/

abbrev Emin179 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 6⟩

theorem Δ_Emin179 : Emin179.Δ = -11456 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin179 : (Emin179⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin179]
  exact IsUnit.mk0 _ (by norm_num)

theorem changeEmin179_smul :
    (⟨Units.mk0 2 (by norm_num), 0, 0, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve179 (-2))⁄ℚ) = (Emin179⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

noncomputable def equivEmin179 :
    (Emin179⁄ℚ).toAffine.Point ≃+ ((quadTwist curve179 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin179_smul

/-! ## 2. Generator `G179_min`, `2 • G179_min`, and torsion -/

theorem nonsingular_G179 : (Emin179⁄ℚ).toAffine.Nonsingular ((-1 : ℤ) : ℚ) ((3 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

def G179_min : (Emin179⁄ℚ).toAffine.Point := .some ((-1 : ℤ) : ℚ) ((3 : ℤ) : ℚ) nonsingular_G179

theorem nonsingular_two_G179 :
    (Emin179⁄ℚ).toAffine.Nonsingular (73 / 36 : ℚ) (-539 / 216 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem two_nsmul_G179_min :
    2 • G179_min = .some (73 / 36 : ℚ) (-539 / 216 : ℚ) nonsingular_two_G179 := by
  refine two_nsmul_some nonsingular_G179 nonsingular_two_G179 (ℓ := (-1 / 6)) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

private theorem nonsingular_equivEmin179_G :
    ((quadTwist curve179 (-2))⁄ℚ).toAffine.Nonsingular ((-4 : ℤ) : ℚ) ((24 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin179_G :
    equivEmin179 G179_min = .some ((-4 : ℤ) : ℚ) ((24 : ℤ) : ℚ) nonsingular_equivEmin179_G := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin179_smul nonsingular_G179
  refine he.trans (some_eq_some ?_ ?_)
  · dsimp; norm_num
  · dsimp; norm_num

/-! ## 3. Identification of the minus part of `yK179` -/

private theorem galConjKneg2_omega_179 :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

private theorem galConjKneg2_ne_one_179 : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega_179] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him; norm_num at him

private theorem omega_sq_neg2_int_179 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast; exact omega_sq_neg2

theorem quadTwistEquiv_yK179_sub :
    quadTwistEquiv curve179 (D := -2) (by norm_num) omega_sq_neg2_int_179
        (yK179 - Affine.Point.map galConjKneg2.toAlgHom yK179) =
      bcRat Kneg2 ((quadTwist curve179 (-2))⁄ℚ) (equivEmin179 (2 • G179_min)) := by
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (⟨(1 / 2), 0⟩ : Kneg2) = ((-4) : Kneg2) := by
    rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨(-1 / 2), (3 / 4)⟩ : Kneg2) + (curve179.a₁ : Kneg2) * (⟨(1 / 2), 0⟩ : Kneg2) + (curve179.a₃ : Kneg2)) =
      (24 : Kneg2) := by
    simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]
  have he1 : quadTwistEquiv curve179 (D := -2) (by norm_num) omega_sq_neg2_int_179 yK179 =
      bcRat Kneg2 ((quadTwist curve179 (-2))⁄ℚ) (equivEmin179 G179_min) := by
    rw [equivEmin179_G]
    obtain ⟨hbc, ebc⟩ := bcK_some (K := Kneg2) nonsingular_equivEmin179_G
    rw [ebc, yK179]
    refine (quadTwistEquiv_some curve179 (D := -2) (by norm_num) omega_sq_neg2_int_179
      nonsingular_yK179).trans (some_eq_some ?_ ?_)
    · exact hx1.trans (by rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])
    · exact hy1.trans (by rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])
  have hxs : galConjKneg2.toAlgHom (⟨(1 / 2), 0⟩ : Kneg2) = (⟨(1 / 2), 0⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]; norm_num [QuadraticAlgebra.norm_def]
    · simp [galConjKneg2]
  have hys : galConjKneg2.toAlgHom (⟨(-1 / 2), (3 / 4)⟩ : Kneg2) = (⟨(-1 / 2), (-3 / 4)⟩ : Kneg2) := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  have hgal_neg : Affine.Point.map galConjKneg2.toAlgHom yK179 = -yK179 := by
    rw [yK179, Affine.Point.map_some, Affine.Point.neg_some]
    refine some_eq_some ?_ ?_
    · exact hxs
    · simp only [Affine.negY, E179Q, curve179, WeierstrassCurve.baseChange,
        map_a₁, map_a₃, hys]
      simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]
  rw [hgal_neg, sub_neg_eq_add, ← two_nsmul, map_nsmul, he1, ← map_nsmul, ← map_nsmul]

/-! ## 4. Infinite order of `G179_min` -/

private theorem equation_Emin179_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin179.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 4 * x + 6 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin179_zmod (p : ℕ) [Fact p.Prime]
    [(Emin179.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin179.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - 4 * xy.1 + 6} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 = xy.1 ^ 3 - 4 * xy.1 + 6)
      fun xy ↦ equation_Emin179_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

private theorem isElliptic_Emin179_zmod_p1 : (Emin179.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin179_zmod_p1 :
    Nat.card (Emin179.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have := isElliptic_Emin179_zmod_p1
  rw [card_point_Emin179_zmod]; decide +kernel

private theorem isElliptic_Emin179_zmod_p2 : (Emin179.map (Int.castRingHom (ZMod 13))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

private theorem card_Emin179_zmod_p2 :
    Nat.card (Emin179.map (Int.castRingHom (ZMod 13))).toAffine.Point = 13 := by
  have := isElliptic_Emin179_zmod_p2
  rw [card_point_Emin179_zmod]; decide +kernel

theorem torsion_Emin179_eq_bot : AddCommGroup.torsion (Emin179⁄ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime Emin179 (p := 3) (q := 13)
    (by rw [Δ_Emin179]; norm_num) (by rw [Δ_Emin179]; norm_num)
    card_Emin179_zmod_p1 card_Emin179_zmod_p2 (by norm_num)

theorem not_isOfFinAddOrder_G179 : ¬ IsOfFinAddOrder G179_min := by
  intro hfin
  have hmem : G179_min ∈ AddCommGroup.torsion (Emin179⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_Emin179_eq_bot, AddSubgroup.mem_bot] at hmem
  exact Point.some_ne_zero _ hmem

/-! ## 5. Explicit duplication height bounds for `Emin179` -/

theorem dupNum_Emin179 (a b : ℤ) : dupNum Emin179 a b = a ^ 4 + 8 * a ^ 2 * b ^ 2 - 48 * a * b ^ 3 + 16 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin179 (a b : ℤ) : dupDen Emin179 a b = 4 * a ^ 3 * b - 16 * a * b ^ 3 + 24 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private theorem le_max_Emin179_nonneg (a b : ℝ) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤ 2 * max |a ^ 4 + 8 * a ^ 2 * b ^ 2 - 48 * a * b ^ 3 + 16 * b ^ 4| |4 * a ^ 3 * b - 16 * a * b ^ 3 + 24 * b ^ 4| := by
  rcases le_total a ((-5) * b) with h0 | h0
  · set s : ℝ := (-5) * b - a
    have hs : 0 ≤ s := sub_nonneg.mpr h0
    have key : 0 ≤ s ^ 4 + 20 * s ^ 3 * b + 166 * s ^ 2 * b ^ 2 + 756 * s * b ^ 3 + 1536 * b ^ 4 := by positivity
    have hid : (1 : ℝ) * (2 * (a ^ 4 + 8 * a ^ 2 * b ^ 2 - 48 * a * b ^ 3 + 16 * b ^ 4) - (a ^ 4 + b ^ 4)) = s ^ 4 + 20 * s ^ 3 * b + 166 * s ^ 2 * b ^ 2 + 756 * s * b ^ 3 + 1536 * b ^ 4 := by
      dsimp only [s]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  ·
    rcases le_total a (0 * b) with h1 | h1
    · set s : ℝ := 0 * b - a
      set t : ℝ := a - (-5) * b
      have hs : 0 ≤ s := sub_nonneg.mpr h1
      have ht : 0 ≤ t := sub_nonneg.mpr h0
      have key : 0 ≤ 1536 * s ^ 4 + 2364 * s ^ 3 * t + 2026 * s ^ 2 * t ^ 2 + 604 * s * t ^ 3 + 31 * t ^ 4 := by positivity
      have hid : (625 : ℝ) * (2 * (a ^ 4 + 8 * a ^ 2 * b ^ 2 - 48 * a * b ^ 3 + 16 * b ^ 4) - (a ^ 4 + b ^ 4)) = 1536 * s ^ 4 + 2364 * s ^ 3 * t + 2026 * s ^ 2 * t ^ 2 + 604 * s * t ^ 3 + 31 * t ^ 4 := by
        dsimp only [s, t]; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
      linarith
    ·
      rcases le_total a ((5 / 2) * b) with h2 | h2
      · set s : ℝ := (5 / 2) * b - a
        set t : ℝ := a - 0 * b
        have hs : 0 ≤ s := sub_nonneg.mpr h2
        have ht : 0 ≤ t := sub_nonneg.mpr h1
        have key : 0 ≤ 752 * s ^ 4 + 1728 * s ^ 3 * t + 672 * s ^ 2 * t ^ 2 + 1168 * s * t ^ 3 + 847 * t ^ 4 := by positivity
        have hid : (625 : ℝ) * (2 * (4 * a ^ 3 * b - 16 * a * b ^ 3 + 24 * b ^ 4) - (a ^ 4 + b ^ 4)) = 752 * s ^ 4 + 1728 * s ^ 3 * t + 672 * s ^ 2 * t ^ 2 + 1168 * s * t ^ 3 + 847 * t ^ 4 := by
          dsimp only [s, t]; ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
        linarith
      ·
        rcases le_total a (5 * b) with h3 | h3
        · set s : ℝ := 5 * b - a
          set t : ℝ := a - (5 / 2) * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have ht : 0 ≤ t := sub_nonneg.mpr h2
          have key : 0 ≤ 847 * s ^ 4 + 5608 * s ^ 3 * t + 13992 * s ^ 2 * t ^ 2 + 14048 * s * t ^ 3 + 4192 * t ^ 4 := by positivity
          have hid : (625 : ℝ) * (2 * (4 * a ^ 3 * b - 16 * a * b ^ 3 + 24 * b ^ 4) - (a ^ 4 + b ^ 4)) = 847 * s ^ 4 + 5608 * s ^ 3 * t + 13992 * s ^ 2 * t ^ 2 + 14048 * s * t ^ 3 + 4192 * t ^ 4 := by
            dsimp only [s, t]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
          linarith
        ·
          set s : ℝ := a - 5 * b
          have hs : 0 ≤ s := sub_nonneg.mpr h3
          have key : 0 ≤ s ^ 4 + 20 * s ^ 3 * b + 166 * s ^ 2 * b ^ 2 + 564 * s * b ^ 3 + 576 * b ^ 4 := by positivity
          have hid : (1 : ℝ) * (2 * (a ^ 4 + 8 * a ^ 2 * b ^ 2 - 48 * a * b ^ 3 + 16 * b ^ 4) - (a ^ 4 + b ^ 4)) = s ^ 4 + 20 * s ^ 3 * b + 166 * s ^ 2 * b ^ 2 + 564 * s * b ^ 3 + 576 * b ^ 4 := by
            dsimp only [s]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
          linarith

theorem dupBounds_Emin179 : DupBounds Emin179 2864 2 73 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨2864 * a ^ 3 - 384 * a ^ 2 * b - 9600 * a * b ^ 2 + 16128 * b ^ 3,
       96 * a ^ 3 - 3328 * a ^ 2 * b + 31488 * a * b ^ 2 - 10752 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b - 64 * b ^ 3,
       -3 * a ^ 3 - 20 * a * b ^ 2 + 162 * b ^ 3, ?_⟩
    · rw [dupNum_Emin179, dupDen_Emin179]; push_cast; ring
    · rw [dupNum_Emin179, dupDen_Emin179]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_Emin179, dupDen_Emin179]
    exact_mod_cast le_max_Emin179_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)
  max_le a b := by
    rw [dupNum_Emin179, dupDen_Emin179]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## 6. Quadratic-residue sieve on `|X| ≤ 20` -/

private theorem sieve_Emin179_0 : sieve (0) (-4) (6) [-1] (-3) 24 = true := by decide +kernel

private theorem cubic_Emin179_neg {x : ℤ} (hx : x < -3) : cubic (0) (-4) (6) x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -4 - u := ⟨-4 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic (0) (-4) (6) (-4 - u) = -(1 * u ^ 3 + 12 * u ^ 2 + 44 * u + 42) := by
    rw [cubic]; ring
  rw [this]; linarith

theorem intCast_mem_of_isSquare_Emin179 {X : ℤ} (hsq : IsSquare (cubic (0) (-4) (6) X))
    (hB : |X| ≤ 20) : X ∈ ([-1] : List ℤ) := by
  have hhi : X ≤ 20 := (le_abs_self X).trans hB
  have hlo : -3 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin179_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve (0) (-4) (6) [-1] lo n = true →
      lo ≤ X → X < lo + n → X ∈ ([-1] : List ℤ) :=
    fun hb h1 h2 ↦ sieve_sound hb X h1 h2 hsq
  exact H sieve_Emin179_0 (by omega) (by omega)

/-! ## 7. Non-divisibility of `G179_min` and `yK179` -/

private theorem ptHeight_two_G179 : ptHeight (2 • G179_min) = 73 := by
  rw [two_nsmul_G179_min, ptHeight]
  have hdiv := ratHeight_intCast_div (73) (36) (by norm_num)
  norm_num at hdiv
  exact hdiv

theorem nsmul_ne_G179 {n : ℕ} (hn : 3 ≤ n) (S : (Emin179⁄ℚ).toAffine.Point) : n • S ≠ G179_min := by
  intro hS
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G179_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G179 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hptS_le : ptHeight S ≤ 20 := by
    by_contra hlt
    have h1 : 21 ≤ ptHeight S := by omega
    have hpow := dupBounds_Emin179.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    rw [ptHeight_two_G179] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left h1 (12 * 3 ^ 2)) hpow
    norm_num at h3
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin179 S nonsingular_G179 hS
  have hB : |X| ≤ 20 := by
    rw [ptHeight, ratHeight_intCast] at hptS_le
    have : X.natAbs ≤ 20 := le_trans (le_max_left _ 1) hptS_le
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  have hsq : IsSquare (cubic (0) (-4) (6) X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]; push_cast at heq ⊢; linear_combination -heq
  have hmem := intCast_mem_of_isSquare_Emin179 hsq hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G179_min := by rw [natCast_zsmul, hS]
  subst hmem
  have hx_eq : (Point.some ((-1 : ℤ) : ℚ) y h).xRep = G179_min.xRep := by rw [G179_min]; rfl
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e
  · rw [e] at hS'
    exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
  · rw [e, zsmul_neg] at hS'
    exact hfin ((n : ℤ) + 1) (by omega)
      (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `179a1` over `Kneg2` at every odd prime `p`**. -/
theorem yK179_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E179Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK179 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hPm : ∀ S : (Emin179⁄ℚ).toAffine.Point, p • S ≠ 2 • G179_min :=
    ne_nsmul_two_nsmul_of_odd hodd (nsmul_ne_G179 hp3)
  exact ne_nsmul_of_twistEquiv_sub curve179 (D := -2) (by norm_num) omega_sq_neg2_int_179
    galConjKneg2_ne_one_179 galConjKneg2_omega_179 quadTwistEquiv_yK179_sub
    (ne_nsmul_of_addEquiv equivEmin179 hPm) Q

end TauTrack.Level179
