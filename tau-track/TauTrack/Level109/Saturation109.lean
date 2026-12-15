/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level109.BasePoint109
import TauTrack.HeegnerBridge.BaseOne.QuadTwist
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import TauTrack.Index11.MinusPartFields
import TauTrack.Index11.Saturation
import TauTrack.S51.RankLower

/-!
# Kolyvagin non-divisibility `(h5)` for `109a1` over `Kneg7 = ℚ(√−7)` at every odd prime

Establishes Kolyvagin's hypothesis `(h5)` for the class-number-one CM Heegner base point
`yK109 = (0, 2ω − 1) = (0, √−7) ∈ (E109Q⁄Kneg7)(Kneg7)` at **every odd prime `p`**:

  `yK109_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK109`.

## Proof summary

1. **Minimal twist model** `Emin109 : y² + xy = x³ − x² − 401 x + 3198`
   (`Δ = −7⁶ · 109 = −12823741`), isomorphic over `ℚ` to `quadTwist curve109a1 (−7)` via
   `(X, Y) ↦ (4 X − 8, 8 Y + 4 X)`.
2. **Minus part**: `quadTwistEquiv yK109 = bcRat (equivEmin109 G109)` for `G109 = (2, 48)`, and
   `quadTwistEquiv (galConjKneg7 • yK109) = −bcRat (equivEmin109 G109)`, whence
   `quadTwistEquiv (yK109 − galConjKneg7 • yK109) = bcRat (equivEmin109 (2 • G109))`, with
   `2 • G109 = (51/4, −99/8)` (`ptHeight (2 • G109) = 51`).
3. **Trivial torsion**: `#Emin109(𝔽₃) = 4` and `#Emin109(𝔽₁₁) = 11` with
   `gcd(3 · 4, 11 · 11) = gcd(12, 121) = 1` give `AddCommGroup.torsion (Emin109⁄ℚ).toAffine.Point = ⊥`,
   hence `¬ IsOfFinAddOrder G109`.
4. **Height bound + sieve**: `DupBounds Emin109 12823741 1500 196782` + `IntegralDescent` show
   that any `S ∈ Emin109(ℚ)` with `n • S = G109` (`n ≥ 3`) is integral with `|x(S)| ≤ 3345`.
   The quadratic-residue sieve on `4 x³ − 3 x² − 1604 x + 12792 = (2 y + x)²` over `[-22, 3345]`
   (split into four light blocks) leaves only `x = 2`, so `S = ±G109`, contradicting
   `¬ IsOfFinAddOrder G109`.
5. **Descent to `yK109`**: `ne_nsmul_two_nsmul_of_odd` and `ne_nsmul_of_twistEquiv_sub` yield
   `p • Q ≠ yK109` for every odd prime `p`.
-/

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerDenom

namespace TauTrack.Level109

attribute [local instance] TauTrack.Index11.fact_neg7

private theorem fact_prime_three_109 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private theorem fact_prime_eleven_109 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
attribute [local instance] fact_prime_three_109 fact_prime_eleven_109

/-! ## Minimal model `Emin109` of the `(−7)`-twist of `109a1` -/

/-- Minimal integral model of the quadratic twist of `109a1` by `−7`:
`y² + xy = x³ − x² − 401 x + 3198` (`Δ = −7⁶ · 109 = −12823741`). -/
abbrev Emin109 : WeierstrassCurve ℤ := ⟨1, -1, 0, -401, 3198⟩

theorem Δ_Emin109 : Emin109.Δ = -12823741 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin109 : (Emin109⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin109]
  exact IsUnit.mk0 _ (by norm_num)

/-- The change of variables `(X, Y) ↦ (4 X − 8, 8 Y + 4 X)` carries `Emin109` to
`quadTwist curve109a1 (−7)`. -/
theorem changeEmin109_smul :
    (⟨Units.mk0 2 two_ne_zero, -8, 1, 0⟩ : VariableChange ℚ) •
        ((quadTwist curve109a1 (-7))⁄ℚ) = (Emin109⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

/-- Group isomorphism `Emin109(ℚ) ≃+ (quadTwist curve109a1 (−7))(ℚ)`,
`(X, Y) ↦ (4 X − 8, 8 Y + 4 X)`. -/
noncomputable def equivEmin109 :
    (Emin109⁄ℚ).toAffine.Point ≃+ ((quadTwist curve109a1 (-7))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin109_smul

/-! ## Generator `G109 = (2, 48)` and `2 • G109 = (51/4, −99/8)` -/

theorem nonsingular_G109 : (Emin109⁄ℚ).toAffine.Nonsingular ((2 : ℤ) : ℚ) ((48 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Generator `G109 = (2, 48) ∈ Emin109(ℚ)`. -/
def G109_min : (Emin109⁄ℚ).toAffine.Point := .some ((2 : ℤ) : ℚ) ((48 : ℤ) : ℚ) nonsingular_G109

theorem nonsingular_P2_109 :
    (Emin109⁄ℚ).toAffine.Nonsingular (51 / 4 : ℚ) (-99 / 8 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- `2 • G109 = (51/4, −99/8) ∈ Emin109(ℚ)`. -/
def P2_109_min : (Emin109⁄ℚ).toAffine.Point :=
  .some (51 / 4 : ℚ) (-99 / 8 : ℚ) nonsingular_P2_109

/-- **`2 • G109_min = P2_109_min`** on `Emin109`. -/
theorem two_nsmul_G109_min : 2 • G109_min = P2_109_min := by
  refine two_nsmul_some nonsingular_G109 nonsingular_P2_109 (ℓ := -9 / 2) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

private theorem nonsingular_equivEmin109_G109 :
    ((quadTwist curve109a1 (-7))⁄ℚ).toAffine.Nonsingular (0 : ℚ) (392 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin109_G109 :
    equivEmin109 G109_min = .some (0 : ℚ) (392 : ℚ) nonsingular_equivEmin109_G109 := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin109_smul nonsingular_G109
  refine he.trans (some_eq_some ?_ ?_) <;> simp <;> norm_num

/-! ## Identification of the minus part of `yK109` -/

/-- The square root `√(−7) = 2ω − 1 ∈ Kneg7`. -/
def sqrtNeg7K109 : Kneg7 := ⟨-1, 2⟩

theorem sqrtNeg7K109_sq : sqrtNeg7K109 ^ 2 = ((-7 : ℤ) : Kneg7) := by
  ext <;> simp [sqrtNeg7K109, pow_two] <;> norm_num

theorem galConjKneg7_sqrtNeg7K109 : galConjKneg7 sqrtNeg7K109 = -sqrtNeg7K109 := by
  ext <;> simp [galConjKneg7, sqrtNeg7K109]; norm_num

theorem galConjKneg7_ne_one : galConjKneg7 ≠ 1 := by
  intro h
  have h1 : galConjKneg7 sqrtNeg7K109 = sqrtNeg7K109 := by rw [h]; rfl
  rw [galConjKneg7_sqrtNeg7K109] at h1
  have him := congrArg QuadraticAlgebra.im h1
  simp [sqrtNeg7K109] at him
  norm_num at him

/-- **`quadTwistEquiv (yK109 − galConjKneg7 • yK109)` equals `bcRat (equivEmin109 (2 • G109_min))`**. -/
theorem quadTwistEquiv_yK109_sub :
    quadTwistEquiv curve109a1 (D := -7) (by norm_num) sqrtNeg7K109_sq
        (yK109 - Affine.Point.map galConjKneg7.toAlgHom yK109) =
      bcRat Kneg7 ((quadTwist curve109a1 (-7))⁄ℚ) (equivEmin109 (2 • G109_min)) := by
  have hy1 : 4 * ((-7 : ℤ) : Kneg7) * sqrtNeg7K109 *
      (2 * (⟨-1, 2⟩ : Kneg7) + (curve109a1.a₁ : Kneg7) * (0 : Kneg7) + (curve109a1.a₃ : Kneg7)) =
      (392 : Kneg7) := by
    ext <;> simp [sqrtNeg7K109] <;> norm_num
  have he1 : quadTwistEquiv curve109a1 (D := -7) (by norm_num) sqrtNeg7K109_sq yK109 =
      bcRat Kneg7 ((quadTwist curve109a1 (-7))⁄ℚ) (equivEmin109 G109_min) := by
    rw [equivEmin109_G109]
    obtain ⟨hbc, ebc⟩ := bcK_some (K := Kneg7) nonsingular_equivEmin109_G109
    rw [ebc, yK109]
    refine (quadTwistEquiv_some curve109a1 (D := -7) (by norm_num) sqrtNeg7K109_sq
      nonsingular_yK109).trans (some_eq_some ?_ ?_)
    · simp
    · simpa [map_ofNat] using hy1
  have hxs : galConjKneg7.toAlgHom (0 : Kneg7) = (0 : Kneg7) := map_zero _
  have hys : galConjKneg7.toAlgHom (⟨-1, 2⟩ : Kneg7) = ⟨1, -2⟩ := by
    ext
    · simp [galConjKneg7]; norm_num
    · simp [galConjKneg7]
  have hgal_neg : Affine.Point.map galConjKneg7.toAlgHom yK109 = -yK109 := by
    rw [yK109, Affine.Point.map_some, Affine.Point.neg_some]
    refine some_eq_some ?_ ?_
    · simp [hxs]
    · simp only [Affine.negY, E109Q, curve109a1, WeierstrassCurve.baseChange,
        map_a₁, map_a₃, hys]
      ext <;> simp
  rw [hgal_neg, sub_neg_eq_add, ← two_nsmul, map_nsmul, he1, ← map_nsmul, ← map_nsmul]

/-! ## Trivial rational torsion on `Emin109` -/

private theorem equation_Emin109_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin109.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 - x ^ 2 - 401 * x + 3198 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin109_zmod (p : ℕ) [Fact p.Prime]
    [(Emin109.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin109.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p //
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 401 * xy.1 + 3198} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 401 * xy.1 + 3198)
      fun xy ↦ equation_Emin109_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

theorem isElliptic_Emin109_zmod_three : (Emin109.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_Emin109_zmod_eleven : (Emin109.map (Int.castRingHom (ZMod 11))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#Emin109(𝔽₃) = 4`. -/
theorem card_Emin109_zmod_three :
    Nat.card (Emin109.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have := isElliptic_Emin109_zmod_three
  rw [card_point_Emin109_zmod]; decide +kernel

/-- `#Emin109(𝔽₁₁) = 11`. -/
theorem card_Emin109_zmod_eleven :
    Nat.card (Emin109.map (Int.castRingHom (ZMod 11))).toAffine.Point = 11 := by
  have := isElliptic_Emin109_zmod_eleven
  rw [card_point_Emin109_zmod]; decide +kernel

/-- **`Emin109(ℚ)` is torsion-free**: `3 · #Emin109(𝔽₃) = 12` and `11 · #Emin109(𝔽₁₁) = 121`
are coprime. -/
theorem torsion_Emin109_eq_bot : AddCommGroup.torsion (Emin109⁄ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime Emin109 (p := 3) (q := 11)
    (by rw [Δ_Emin109]; norm_num) (by rw [Δ_Emin109]; norm_num)
    card_Emin109_zmod_three card_Emin109_zmod_eleven (by norm_num)

/-- `G109_min` has infinite order in `Emin109(ℚ)`. -/
theorem not_isOfFinAddOrder_G109_min : ¬ IsOfFinAddOrder G109_min := by
  intro hfin
  have hmem : G109_min ∈ AddCommGroup.torsion (Emin109⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_Emin109_eq_bot, AddSubgroup.mem_bot] at hmem
  exact Point.some_ne_zero _ hmem

/-! ## Explicit duplication height bounds for `Emin109` -/

theorem dupNum_Emin109 (a b : ℤ) :
    dupNum Emin109 a b =
      a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin109 (a b : ℤ) :
    dupDen Emin109 a b =
      4 * a ^ 3 * b - 3 * a ^ 2 * b ^ 2 - 1604 * a * b ^ 3 + 12792 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private theorem le_max_Emin109_nonneg (a b : ℝ) (hb : 0 ≤ b) :
    a ^ 4 + b ^ 4 ≤
      1500 * max |a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4|
        |4 * a ^ 3 * b - 3 * a ^ 2 * b ^ 2 - 1604 * a * b ^ 3 + 12792 * b ^ 4| := by
  by_cases h1 : a ≤ 11 * b
  · set u : ℝ := 11 * b - a
    have hu : 0 ≤ u := by linarith
    have ha : a = 11 * b - u := by linarith
    have hkey : 0 ≤ 835558 * b ^ 4 + 3406124 * b ^ 3 * u + 1356958 * b ^ 2 * u ^ 2 +
        1299 * (u ^ 2 - 22 * b * u) ^ 2 := by positivity
    have hid : 1300 * (a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4) -
        (a ^ 4 + b ^ 4) =
        835558 * b ^ 4 + 3406124 * b ^ 3 * u + 1356958 * b ^ 2 * u ^ 2 +
        1299 * (u ^ 2 - 22 * b * u) ^ 2 := by rw [ha]; ring
    have h1300 : a ^ 4 + b ^ 4 ≤
        1300 * (a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4) := by linarith
    have hf0 : 0 ≤ a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4 := by
      have : 0 ≤ a ^ 4 + b ^ 4 := by positivity
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
    linarith
  · by_cases h2 : 13 * b ≤ a
    · set u : ℝ := a - 13 * b
      have hu : 0 ≤ u := by linarith
      have ha : a = 13 * b + u := by linarith
      have hkey : 0 ≤ 2444038 * b ^ 4 + 5264012 * b ^ 3 * u + 2359786 * b ^ 2 * u ^ 2 +
          67548 * b * u ^ 3 + 1299 * u ^ 4 := by positivity
      have hid : 1300 * (a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4) -
          (a ^ 4 + b ^ 4) =
          2444038 * b ^ 4 + 5264012 * b ^ 3 * u + 2359786 * b ^ 2 * u ^ 2 +
          67548 * b * u ^ 3 + 1299 * u ^ 4 := by rw [ha]; ring
      have h1300 : a ^ 4 + b ^ 4 ≤
          1300 * (a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4) := by linarith
      have hf0 : 0 ≤ a ^ 4 + 802 * a ^ 2 * b ^ 2 - 25584 * a * b ^ 3 + 170395 * b ^ 4 := by
        have : 0 ≤ a ^ 4 + b ^ 4 := by positivity
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _)) (by norm_num))
      linarith
    · push Not at h1 h2
      set w : ℝ := a - 12 * b
      have ha : a = 12 * b + w := by linarith
      have hwb : 0 ≤ w + b := by linarith
      have ha0 : 0 ≤ a := by linarith
      have ha4 : a ^ 4 ≤ (13 * b) ^ 4 := pow_le_pow_left₀ ha0 h2.le 4
      have hsum : a ^ 4 + b ^ 4 ≤ 28562 * b ^ 4 := by linarith [show (13 * b) ^ 4 = 28561 * b ^ 4 by ring]
      have hg_id : 137 * (4 * a ^ 3 * b - 3 * a ^ 2 * b ^ 2 - 1604 * a * b ^ 3 + 12792 * b ^ 4) =
          548 * (w + b) * w ^ 2 * b + (137 * w + 26 * b) ^ 2 * b ^ 2 + 2612 * b ^ 4 := by
        rw [ha]; ring
      have hpos1 : 0 ≤ 548 * (w + b) * w ^ 2 * b + (137 * w + 26 * b) ^ 2 * b ^ 2 := by positivity
      have hg_ge : 2612 * b ^ 4 ≤
          137 * (4 * a ^ 3 * b - 3 * a ^ 2 * b ^ 2 - 1604 * a * b ^ 3 + 12792 * b ^ 4) := by linarith
      have hb4 : 0 ≤ b ^ 4 := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _)) (by norm_num))
      linarith

/-- **Duplication bounds for `Emin109`**: `ε = 7⁶ · 109 = 12823741`, `n₀ = 1500`, `K = 196782`. -/
theorem dupBounds_Emin109 : DupBounds Emin109 12823741 1500 196782 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨12823741 * a ^ 3 - 9042513048 * a ^ 2 * b - 121866273528 * a * b ^ 2 +
          2070651836448 * b ^ 3,
        2260628262 * a ^ 3 + 29590879508 * a ^ 2 * b + 2306086647141 * a * b ^ 2 -
          27581982463380 * b ^ 3, ?_⟩
      ⟨48 * a ^ 2 * b - 24 * a * b ^ 2 - 25673 * b ^ 3,
        -12 * a ^ 3 - 3 * a ^ 2 * b - 8020 * a * b ^ 2 + 342978 * b ^ 3, ?_⟩
    · rw [dupNum_Emin109, dupDen_Emin109]; push_cast; ring
    · rw [dupNum_Emin109, dupDen_Emin109]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_Emin109, dupDen_Emin109]
    exact_mod_cast le_max_Emin109_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)
  max_le a b := by
    rw [dupNum_Emin109, dupDen_Emin109]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## Integral points of `Emin109` with `|X| ≤ 3345` -/

/-- The completed-square cubic `4 x³ − 3 x² − 1604 x + 12792 = (2 y + x)²` for `Emin109`. -/
def cubic109 (x : ℤ) : ℤ := 4 * x ^ 3 - 3 * x ^ 2 - 1604 * x + 12792

/-- Sieve for `cubic109 x` on `lo ≤ x < lo + n`. -/
def sieve109 (exc : List ℤ) : ℤ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => (nonSq (cubic109 lo) || exc.contains lo) && sieve109 exc (lo + 1) n

theorem sieve109_sound {exc : List ℤ} : ∀ {lo : ℤ} {n : ℕ},
    sieve109 exc lo n = true → ∀ x : ℤ, lo ≤ x → x < lo + n → IsSquare (cubic109 x) → x ∈ exc
  | lo, 0, _, x, h1, h2, _ => by simp at h2; omega
  | lo, n + 1, h, x, h1, h2, hsq => by
    rw [sieve109, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h0 | h0
      · exact absurd hsq (not_isSquare_of_nonSq h0)
      · simpa using h0
    · exact sieve109_sound h.2 x (by omega) (by push_cast at h2; omega) hsq

private theorem sieve_Emin109_0 : sieve109 [2] (-22) 850 = true := by decide +kernel
private theorem sieve_Emin109_1 : sieve109 [2] 828 850 = true := by decide +kernel
private theorem sieve_Emin109_2 : sieve109 [2] 1678 850 = true := by decide +kernel
private theorem sieve_Emin109_3 : sieve109 [2] 2528 825 = true := by decide +kernel

private theorem cubic109_neg {x : ℤ} (hx : x < -22) : cubic109 x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -23 - u := ⟨-23 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic109 (-23 - u) = -(4 * u ^ 3 + 279 * u ^ 2 + 4882 * u + 571) := by
    rw [cubic109]; ring
  rw [this]
  linarith

/-- Every integral point `(X, y)` on `Emin109` with `|X| ≤ 3345` has `X = 2`. -/
theorem intCast_eq_two_of_nonsingular_Emin109 {X : ℤ} {y : ℚ}
    (h : (Emin109⁄ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 3345) :
    X = 2 := by
  have hsq : IsSquare (cubic109 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨2 * y + (X : ℚ), ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic109]
    push_cast at heq ⊢
    linear_combination -4 * heq
  have hhi : X ≤ 3345 := (le_abs_self X).trans hB
  have hlo : -22 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic109_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ},
      sieve109 [2] lo n = true → lo ≤ X → X < lo + n → X ∈ ([2] : List ℤ) :=
    fun hb h1 h2 ↦ sieve109_sound hb X h1 h2 hsq
  have hmem : X ∈ ([2] : List ℤ) := by
    rcases lt_or_ge X 828 with h0 | h0
    · exact H sieve_Emin109_0 (by omega) (by omega)
    rcases lt_or_ge X 1678 with h1 | h1
    · exact H sieve_Emin109_1 (by omega) (by omega)
    rcases lt_or_ge X 2528 with h2 | h2
    · exact H sieve_Emin109_2 (by omega) (by omega)
    exact H sieve_Emin109_3 (by omega) (by omega)
  simpa using hmem

/-! ## Non-divisibility of `G109_min`, `2 • G109_min`, and `yK109` -/

/-- **`G109_min = (2, 48)` is not divisible by any `n ≥ 3` in `Emin109(ℚ)`.** -/
theorem nsmul_ne_G109_min {n : ℕ} (hn : 3 ≤ n) (S : (Emin109⁄ℚ).toAffine.Point) :
    n • S ≠ G109_min := by
  intro hS
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin109 S nonsingular_G109 hS
  have hB : |X| ≤ 3345 := by
    by_contra hlt
    have h0 : (3345 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 3346 ≤ X.natAbs := by omega
    have hpow := dupBounds_Emin109.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    have hptS : ptHeight (Point.some (X : ℚ) y h) = max X.natAbs 1 := by
      simp [ptHeight, ratHeight_intCast]
    have hpt2G : ptHeight (2 • G109_min) = 51 := by
      rw [two_nsmul_G109_min, P2_109_min, ptHeight, ratHeight]
      norm_num
    rw [hptS, hpt2G] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) (12 * 3 ^ 2)) hpow
    norm_num at h3
  have hX := intCast_eq_two_of_nonsingular_Emin109 h hB
  subst hX
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G109_min = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G109_min (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hS' : (n : ℤ) • Point.some ((2 : ℤ) : ℚ) y h = G109_min := by rw [natCast_zsmul, hS]
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((2 : ℤ) : ℚ) y h) (Q := G109_min) rfl with e | e
  · rw [e] at hS'
    exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
  · rw [e, zsmul_neg] at hS'
    exact hfin ((n : ℤ) + 1) (by omega)
      (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `109a1` over `Kneg7 = ℚ(√−7)` at every odd prime `p`**:
`yK109 ∉ p · (E109Q⁄Kneg7)(Kneg7)`. -/
theorem yK109_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E109Q⁄Kneg7).toAffine.Point) : p • Q ≠ yK109 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hPm : ∀ S : (Emin109⁄ℚ).toAffine.Point, p • S ≠ 2 • G109_min :=
    ne_nsmul_two_nsmul_of_odd hodd (nsmul_ne_G109_min hp3)
  exact ne_nsmul_of_twistEquiv_sub curve109a1 (D := -7) (by norm_num) sqrtNeg7K109_sq
    galConjKneg7_ne_one galConjKneg7_sqrtNeg7K109 quadTwistEquiv_yK109_sub
    (ne_nsmul_of_addEquiv equivEmin109 hPm) Q

end TauTrack.Level109
