/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level67.BasePoint67
import TauTrack.HeegnerBridge.BaseOne.QuadTwist
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import TauTrack.Index11.MinusPartFields
import TauTrack.Index11.Saturation
import TauTrack.S51.RankLower

/-!
# Kolyvagin non-divisibility `(h5)` for `67a1` over `Kneg2 = ℚ(√−2)` at every odd prime

Establishes Kolyvagin's hypothesis `(h5)` for the class-number-one CM Heegner base point
`yK67 = (−5/2, −1/2 + ω/4) ∈ (E67Q⁄Kneg2)(Kneg2)` at **every odd prime `p`**:

  `yK67_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK67`.

## Proof summary

1. **Minimal twist model** `Emin67 : y² = x³ + x² − 49 x + 117`
   (`Δ = −2⁶ · 67 = −4288`), isomorphic over `ℚ` to `quadTwist curve67a1 (−2)` via
   `(X, Y) ↦ (4 X + 4, 8 Y)`.
2. **Minus part**: `quadTwistEquiv yK67 = bcRat (equivEmin67 G67_min)` for `G67_min = (4, 1)`,
   and `galConjKneg2 • yK67 = −yK67`, whence
   `quadTwistEquiv (yK67 − galConjKneg2 • yK67) = bcRat (equivEmin67 (2 • G67_min))`, with
   `2 • G67_min = (13/4, 13/8)` (`ptHeight (2 • G67_min) = 13`).
3. **Trivial torsion**: `#Emin67(𝔽₃) = 6` and `#Emin67(𝔽₁₉) = 13` with
   `gcd(3 · 6, 19 · 13) = gcd(18, 247) = 1` give `AddCommGroup.torsion (Emin67⁄ℚ).toAffine.Point = ⊥`,
   hence `¬ IsOfFinAddOrder G67_min`.
4. **Height bound + sieve**: `DupBounds Emin67 4288 2000 2968` + `IntegralDescent` show
   that any `S ∈ Emin67(ℚ)` with `n • S = G67_min` (`n ≥ 3`) is integral with `|x(S)| ≤ 236`.
   The quadratic-residue sieve on `4 x³ + 4 x² − 196 x + 468 = (2 y)²` over `[-8, 236]`
   leaves only `x = 4`, so `S = ±G67_min`, contradicting `¬ IsOfFinAddOrder G67_min`.
5. **Descent to `yK67`**: `ne_nsmul_two_nsmul_of_odd` and `ne_nsmul_of_twistEquiv_sub` yield
   `p • Q ≠ yK67` for every odd prime `p`.
-/

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom

namespace TauTrack.Level67

attribute [local instance] TauTrack.Index11.fact_neg2

private theorem fact_prime_three_67 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private theorem fact_prime_nineteen_67 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
attribute [local instance] fact_prime_three_67 fact_prime_nineteen_67

/-! ## Minimal model `Emin67` of the `(−2)`-twist of `67a1` -/

/-- Minimal integral model of the quadratic twist of `67a1` by `−2`:
`y² = x³ + x² − 49 x + 117` (`Δ = −2⁶ · 67 = −4288`). -/
abbrev Emin67 : WeierstrassCurve ℤ := ⟨0, 1, 0, -49, 117⟩

theorem Δ_Emin67 : Emin67.Δ = -4288 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin67 : (Emin67⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin67]
  exact IsUnit.mk0 _ (by norm_num)

/-- The change of variables `(X, Y) ↦ (4 X + 4, 8 Y)` carries `Emin67` to
`quadTwist curve67a1 (−2)`. -/
theorem changeEmin67_smul :
    (⟨Units.mk0 2 two_ne_zero, 4, 0, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve67a1 (-2))⁄ℚ) = (Emin67⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

/-- Group isomorphism `Emin67(ℚ) ≃+ (quadTwist curve67a1 (−2))(ℚ)`,
`(X, Y) ↦ (4 X + 4, 8 Y)`. -/
noncomputable def equivEmin67 :
    (Emin67⁄ℚ).toAffine.Point ≃+ ((quadTwist curve67a1 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin67_smul

/-! ## Generator `G67_min = (4, 1)` and `2 • G67_min = (13/4, 13/8)` -/

theorem nonsingular_G67 : (Emin67⁄ℚ).toAffine.Nonsingular ((4 : ℤ) : ℚ) ((1 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Generator `G67_min = (4, 1) ∈ Emin67(ℚ)`. -/
def G67_min : (Emin67⁄ℚ).toAffine.Point := .some ((4 : ℤ) : ℚ) ((1 : ℤ) : ℚ) nonsingular_G67

theorem nonsingular_P2_67 :
    (Emin67⁄ℚ).toAffine.Nonsingular (13 / 4 : ℚ) (13 / 8 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- `2 • G67_min = (13/4, 13/8) ∈ Emin67(ℚ)`. -/
def P2_67_min : (Emin67⁄ℚ).toAffine.Point :=
  .some (13 / 4 : ℚ) (13 / 8 : ℚ) nonsingular_P2_67

/-- **`2 • G67_min = P2_67_min`** on `Emin67`. -/
theorem two_nsmul_G67_min : 2 • G67_min = P2_67_min := by
  refine two_nsmul_some nonsingular_G67 nonsingular_P2_67 (ℓ := 7 / 2) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

private theorem nonsingular_equivEmin67_G67 :
    ((quadTwist curve67a1 (-2))⁄ℚ).toAffine.Nonsingular (20 : ℚ) (8 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin67_G67 :
    equivEmin67 G67_min = .some (20 : ℚ) (8 : ℚ) nonsingular_equivEmin67_G67 := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin67_smul nonsingular_G67
  refine he.trans (some_eq_some ?_ ?_) <;> simp <;> norm_num

/-! ## Identification of the minus part of `yK67` -/

/-- The square root `√(−2) = ω ∈ Kneg2`. -/
def sqrtNeg2K67 : Kneg2 := ⟨0, 1⟩

theorem sqrtNeg2K67_sq : sqrtNeg2K67 ^ 2 = ((-2 : ℤ) : Kneg2) := by
  ext <;> simp [sqrtNeg2K67, pow_two]

theorem galConjKneg2_sqrtNeg2K67 : galConjKneg2 sqrtNeg2K67 = -sqrtNeg2K67 := by
  ext <;> simp [galConjKneg2, sqrtNeg2K67]

theorem galConjKneg2_ne_one : galConjKneg2 ≠ 1 := by
  intro h
  have h1 : galConjKneg2 sqrtNeg2K67 = sqrtNeg2K67 := by rw [h]; rfl
  rw [galConjKneg2_sqrtNeg2K67] at h1
  have him := congrArg QuadraticAlgebra.im h1
  simp [sqrtNeg2K67] at him
  norm_num at him

/-- **`quadTwistEquiv (yK67 − galConjKneg2 • yK67)` equals `bcRat (equivEmin67 (2 • G67_min))`**. -/
theorem quadTwistEquiv_yK67_sub :
    quadTwistEquiv curve67a1 (D := -2) (by norm_num) sqrtNeg2K67_sq
        (yK67 - Affine.Point.map galConjKneg2.toAlgHom yK67) =
      bcRat Kneg2 ((quadTwist curve67a1 (-2))⁄ℚ) (equivEmin67 (2 • G67_min)) := by
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (⟨-5 / 2, 0⟩ : Kneg2) = (20 : Kneg2) := by
    ext
    · simp [QuadraticAlgebra.norm_def]; norm_num
    · simp
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * sqrtNeg2K67 *
      (2 * (⟨-1 / 2, 1 / 4⟩ : Kneg2) + (curve67a1.a₁ : Kneg2) * (⟨-5 / 2, 0⟩ : Kneg2) +
        (curve67a1.a₃ : Kneg2)) = (8 : Kneg2) := by
    ext <;> simp [sqrtNeg2K67] <;> norm_num
  have he1 : quadTwistEquiv curve67a1 (D := -2) (by norm_num) sqrtNeg2K67_sq yK67 =
      bcRat Kneg2 ((quadTwist curve67a1 (-2))⁄ℚ) (equivEmin67 G67_min) := by
    rw [equivEmin67_G67]
    obtain ⟨hbc, ebc⟩ := bcK_some (K := Kneg2) nonsingular_equivEmin67_G67
    rw [ebc, yK67]
    refine (quadTwistEquiv_some curve67a1 (D := -2) (by norm_num) sqrtNeg2K67_sq
      nonsingular_yK67).trans (some_eq_some ?_ ?_)
    · simpa [map_ofNat] using hx1
    · simpa [map_ofNat] using hy1
  have hxs : galConjKneg2.toAlgHom (⟨-5 / 2, 0⟩ : Kneg2) = ⟨-5 / 2, 0⟩ := by
    ext
    · simp [galConjKneg2, QuadraticAlgebra.norm_def]; norm_num
    · simp [galConjKneg2]
  have hys : galConjKneg2.toAlgHom (⟨-1 / 2, 1 / 4⟩ : Kneg2) = ⟨-1 / 2, -1 / 4⟩ := by
    ext <;> simp [galConjKneg2]; ring
  have hgal_neg : Affine.Point.map galConjKneg2.toAlgHom yK67 = -yK67 := by
    rw [yK67, Affine.Point.map_some, Affine.Point.neg_some]
    refine some_eq_some ?_ ?_
    · exact hxs
    · simp only [Affine.negY, E67Q, curve67a1, WeierstrassCurve.baseChange,
        map_a₁, map_a₃, hys]
      ext <;> simp <;> norm_num
  rw [hgal_neg, sub_neg_eq_add, ← two_nsmul, map_nsmul, he1, ← map_nsmul, ← map_nsmul]

/-! ## Trivial rational torsion on `Emin67` -/

private theorem equation_Emin67_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin67.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + x ^ 2 - 49 * x + 117 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin67_zmod (p : ℕ) [Fact p.Prime]
    [(Emin67.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin67.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p //
        xy.2 ^ 2 = xy.1 ^ 3 + xy.1 ^ 2 - 49 * xy.1 + 117} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦
        xy.2 ^ 2 = xy.1 ^ 3 + xy.1 ^ 2 - 49 * xy.1 + 117)
      fun xy ↦ equation_Emin67_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

theorem isElliptic_Emin67_zmod_three : (Emin67.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_Emin67_zmod_nineteen : (Emin67.map (Int.castRingHom (ZMod 19))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#Emin67(𝔽₃) = 6`. -/
theorem card_Emin67_zmod_three :
    Nat.card (Emin67.map (Int.castRingHom (ZMod 3))).toAffine.Point = 6 := by
  have := isElliptic_Emin67_zmod_three
  rw [card_point_Emin67_zmod]; decide +kernel

/-- `#Emin67(𝔽₁₉) = 13`. -/
theorem card_Emin67_zmod_nineteen :
    Nat.card (Emin67.map (Int.castRingHom (ZMod 19))).toAffine.Point = 13 := by
  have := isElliptic_Emin67_zmod_nineteen
  rw [card_point_Emin67_zmod]; decide +kernel

/-- **`Emin67(ℚ)` is torsion-free**: `3 · #Emin67(𝔽₃) = 18` and `19 · #Emin67(𝔽₁₉) = 247`
are coprime. -/
theorem torsion_Emin67_eq_bot : AddCommGroup.torsion (Emin67⁄ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime Emin67 (p := 3) (q := 19)
    (by rw [Δ_Emin67]; norm_num) (by rw [Δ_Emin67]; norm_num)
    card_Emin67_zmod_three card_Emin67_zmod_nineteen (by norm_num)

/-- `G67_min` has infinite order in `Emin67(ℚ)`. -/
theorem not_isOfFinAddOrder_G67_min : ¬ IsOfFinAddOrder G67_min := by
  intro hfin
  have hmem : G67_min ∈ AddCommGroup.torsion (Emin67⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_Emin67_eq_bot, AddSubgroup.mem_bot] at hmem
  exact Point.some_ne_zero _ hmem

/-! ## Explicit duplication height bounds for `Emin67` -/

theorem dupNum_Emin67 (a b : ℤ) :
    dupNum Emin67 a b =
      a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin67 (a b : ℤ) :
    dupDen Emin67 a b =
      4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 - 196 * a * b ^ 3 + 468 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private theorem le_max_Emin67_nonneg (a b : ℝ) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤
      2000 * max |a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4|
        |4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 - 196 * a * b ^ 3 + 468 * b ^ 4| := by
  by_cases h1 : a ≤ 3 * b
  · set u : ℝ := 3 * b - a
    have hu : 0 ≤ u := by linarith
    have ha : a = 3 * b - u := by linarith
    have hkey : 0 ≤ 175918 * b ^ 4 + 480108 * b ^ 3 * u + 231982 * b ^ 2 * u ^ 2 +
        1999 * (u ^ 2 - 6 * b * u) ^ 2 := by positivity
    have hid : 2000 * (a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4) -
        (a ^ 4 + b ^ 4) =
        175918 * b ^ 4 + 480108 * b ^ 3 * u + 231982 * b ^ 2 * u ^ 2 +
        1999 * (u ^ 2 - 6 * b * u) ^ 2 := by rw [ha]; ring
    have h2000 : a ^ 4 + b ^ 4 ≤
        2000 * (a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4) := by linarith
    have hf0 : 0 ≤ a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4 := by
      have : 0 ≤ a ^ 4 + b ^ 4 := by positivity
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  · by_cases h2 : 4 * b ≤ a
    · set u : ℝ := a - 4 * b
      have hu : 0 ≤ u := by linarith
      have ha : a = 4 * b + u := by linarith
      have hkey : 0 ≤ 25743 * b ^ 4 + 207744 * b ^ 3 * u + 387904 * b ^ 2 * u ^ 2 +
          31984 * b * u ^ 3 + 1999 * u ^ 4 := by positivity
      have hid : 2000 * (a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4) -
          (a ^ 4 + b ^ 4) =
          25743 * b ^ 4 + 207744 * b ^ 3 * u + 387904 * b ^ 2 * u ^ 2 +
          31984 * b * u ^ 3 + 1999 * u ^ 4 := by rw [ha]; ring
      have h2000 : a ^ 4 + b ^ 4 ≤
          2000 * (a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4) := by linarith
      have hf0 : 0 ≤ a ^ 4 + 98 * a ^ 2 * b ^ 2 - 936 * a * b ^ 3 + 1933 * b ^ 4 := by
        have : 0 ≤ a ^ 4 + b ^ 4 := by positivity
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
      linarith
    · push Not at h1 h2
      set z : ℝ := 10 * a - 37 * b
      have hzb : 0 ≤ z + 7 * b := by linarith
      have ha0 : 0 ≤ a := by linarith
      have ha4 : a ^ 4 ≤ (4 * b) ^ 4 := pow_le_pow_left₀ ha0 h2.le 4
      have hsum : a ^ 4 + b ^ 4 ≤ 257 * b ^ 4 := by linarith [show (4 * b) ^ 4 = 256 * b ^ 4 by ring]
      have hg_id : 114000 * (4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 - 196 * a * b ^ 3 + 468 * b ^ 4) =
          456 * (z + 7 * b) * z ^ 2 * b + (228 * z - 53 * b) ^ 2 * b ^ 2 + 16799 * b ^ 4 := by
        simp only [z]; ring
      have hpos1 : 0 ≤ 456 * (z + 7 * b) * z ^ 2 * b + (228 * z - 53 * b) ^ 2 * b ^ 2 := by positivity
      have hg_ge : 16799 * b ^ 4 ≤
          114000 * (4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 - 196 * a * b ^ 3 + 468 * b ^ 4) := by linarith
      have hb4 : 0 ≤ b ^ 4 := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
      linarith

/-- **Duplication bounds for `Emin67`**: `ε = 2⁶ · 67 = 4288`, `n₀ = 2000`, `K = 2968`. -/
theorem dupBounds_Emin67 : DupBounds Emin67 4288 2000 2968 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨4288 * a ^ 3 - 3145136 * a ^ 2 * b - 16952064 * a * b ^ 2 + 83088720 * b ^ 3,
        786284 * a ^ 3 + 3346676 * a ^ 2 * b + 92468284 * a * b ^ 2 - 343184820 * b ^ 3, ?_⟩
      ⟨48 * a ^ 2 * b + 32 * a * b ^ 2 - 3152 * b ^ 3,
        -12 * a ^ 3 + 4 * a ^ 2 * b - 980 * a * b ^ 2 + 13028 * b ^ 3, ?_⟩
    · rw [dupNum_Emin67, dupDen_Emin67]; push_cast; ring
    · rw [dupNum_Emin67, dupDen_Emin67]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_Emin67, dupDen_Emin67]
    exact_mod_cast le_max_Emin67_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)
  max_le a b := by
    rw [dupNum_Emin67, dupDen_Emin67]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## Integral points of `Emin67` with `|X| ≤ 236` -/

/-- The completed-square cubic `4 x³ + 4 x² − 196 x + 468 = (2 y)²` for `Emin67`. -/
def cubic67 (x : ℤ) : ℤ := 4 * x ^ 3 + 4 * x ^ 2 - 196 * x + 468

/-- Sieve for `cubic67 x` on `lo ≤ x < lo + n`. -/
def sieve67 (exc : List ℤ) : ℤ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => (nonSq (cubic67 lo) || exc.contains lo) && sieve67 exc (lo + 1) n

theorem sieve67_sound {exc : List ℤ} : ∀ {lo : ℤ} {n : ℕ},
    sieve67 exc lo n = true → ∀ x : ℤ, lo ≤ x → x < lo + n → IsSquare (cubic67 x) → x ∈ exc
  | lo, 0, _, x, h1, h2, _ => by simp at h2; omega
  | lo, n + 1, h, x, h1, h2, hsq => by
    rw [sieve67, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h0 | h0
      · exact absurd hsq (not_isSquare_of_nonSq h0)
      · simpa using h0
    · exact sieve67_sound h.2 x (by omega) (by push_cast at h2; omega) hsq

private theorem sieve_Emin67_0 : sieve67 [4] (-8) 250 = true := by decide +kernel

private theorem cubic67_neg {x : ℤ} (hx : x < -8) : cubic67 x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -9 - u := ⟨-9 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic67 (-9 - u) = -(4 * u ^ 3 + 104 * u ^ 2 + 704 * u + 360) := by
    rw [cubic67]; ring
  rw [this]
  linarith

/-- Every integral point `(X, y)` on `Emin67` with `|X| ≤ 236` has `X = 4`. -/
theorem intCast_eq_four_of_nonsingular_Emin67 {X : ℤ} {y : ℚ}
    (h : (Emin67⁄ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 236) :
    X = 4 := by
  have hsq : IsSquare (cubic67 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨2 * y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic67]
    push_cast at heq ⊢
    linear_combination -4 * heq
  have hhi : X ≤ 236 := (le_abs_self X).trans hB
  have hlo : -8 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic67_neg (not_le.mp hlt)))
  have hmem := sieve67_sound sieve_Emin67_0 X (by omega) (by omega) hsq
  simpa using hmem

/-! ## Non-divisibility of `G67_min`, `2 • G67_min`, and `yK67` -/

/-- **`G67_min = (4, 1)` is not divisible by any `n ≥ 3` in `Emin67(ℚ)`.** -/
theorem nsmul_ne_G67_min {n : ℕ} (hn : 3 ≤ n) (S : (Emin67⁄ℚ).toAffine.Point) :
    n • S ≠ G67_min := by
  intro hS
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin67 S nonsingular_G67 hS
  have hB : |X| ≤ 236 := by
    by_contra hlt
    have h0 : (236 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 237 ≤ X.natAbs := by omega
    have hpow := dupBounds_Emin67.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    have hptS : ptHeight (Point.some (X : ℚ) y h) = max X.natAbs 1 := by
      simp [ptHeight, ratHeight_intCast]
    have hpt2G : ptHeight (2 • G67_min) = 13 := by
      rw [two_nsmul_G67_min, P2_67_min, ptHeight, ratHeight]
      norm_num
    rw [hptS, hpt2G] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) (12 * 3 ^ 2)) hpow
    norm_num at h3
  have hX := intCast_eq_four_of_nonsingular_Emin67 h hB
  subst hX
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G67_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G67_min (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hS' : (n : ℤ) • Point.some ((4 : ℤ) : ℚ) y h = G67_min := by rw [natCast_zsmul, hS]
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((4 : ℤ) : ℚ) y h) (Q := G67_min) rfl with e | e
  · rw [e] at hS'
    exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
  · rw [e, zsmul_neg] at hS'
    exact hfin ((n : ℤ) + 1) (by omega)
      (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `67a1` over `Kneg2 = ℚ(√−2)` at every odd prime `p`**:
`yK67 ∉ p · (E67Q⁄Kneg2)(Kneg2)`. -/
theorem yK67_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E67Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK67 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hPm : ∀ S : (Emin67⁄ℚ).toAffine.Point, p • S ≠ 2 • G67_min :=
    ne_nsmul_two_nsmul_of_odd hodd (nsmul_ne_G67_min hp3)
  exact ne_nsmul_of_twistEquiv_sub curve67a1 (D := -2) (by norm_num) sqrtNeg2K67_sq
    galConjKneg2_ne_one galConjKneg2_sqrtNeg2K67 quadTwistEquiv_yK67_sub
    (ne_nsmul_of_addEquiv equivEmin67 hPm) Q

end TauTrack.Level67
