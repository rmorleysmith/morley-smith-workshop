/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.BasePoint37b
import TauTrack.HeegnerBridge.BaseOne.QuadTwist
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import TauTrack.Index11.MinusPartFields
import TauTrack.Index11.Saturation
import TauTrack.S51.RankLower

/-!
# Kolyvagin non-divisibility `(h5)` for `37b1` over `Kneg7 = ℚ(√−7)` at every odd prime

Establishes Kolyvagin's hypothesis `(h5)` for the class-number-one CM Heegner base point
`yK37b = ((−13 − ω)/4, (−17 + 3ω)/8) ∈ (E37bQ⁄Kneg7)(Kneg7)` at **every odd prime `p`**:

  `yK37b_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK37b`.

## Proof summary

1. **Minimal twist model** `Emin37b : y² + y = x³ − x² − 1143 x + 14790`
   (`Δ = 7⁶ · 37³ = 5959274797`), isomorphic over `ℚ` to `quadTwist curve37b1 (−7)` via
   `(X, Y) ↦ (4 X + 8, 8 Y + 4)`.
2. **Minus part**: `quadTwistEquiv (yK37b − galConjKneg7_37 • yK37b)` equals the base change of
   `equivEmin37b Pmin37b`, where `Pmin37b = (90, −796) = 2 • G37b` for `G37b = (16, −19)`.
3. **Trivial torsion**: `#Emin37b(𝔽₃) = 5` and `#Emin37b(𝔽₁₉) = 22` with
   `gcd(3 · 5, 19 · 22) = gcd(15, 418) = 1` give `AddCommGroup.torsion (Emin37b⁄ℚ).toAffine.Point = ⊥`,
   hence `¬ IsOfFinAddOrder G37b`.
4. **Height bound + sieve**: `DupBounds Emin37b 5959274797 3 1486219` + `IntegralDescent` show
   that any `S ∈ Emin37b(ℚ)` with `n • S = G37b` (`n ≥ 3`) is integral with `|x(S)| ≤ 3380`.
   The quadratic-residue sieve on `4 x³ − 4 x² − 4572 x + 59161 = (2 y + 1)²` over `[-38, 3380]`
   (split into four light blocks) leaves only `x ∈ {16, 90}`, so `S ∈ {±G37b, ±(2 • G37b)}`,
   contradicting `¬ IsOfFinAddOrder G37b`.
5. **Descent to `yK37b`**: `ne_nsmul_two_nsmul_of_odd` transfers non-divisibility from `G37b` to
   `Pmin37b = 2 • G37b`, and `ne_nsmul_of_twistEquiv_sub` yields `p • Q ≠ yK37b` for every odd
   prime `p`.
-/

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.BSDLadder.EichlerShimura37b TauTrack.Kolyvagin TauTrack.Index11
open TauTrack.HeegnerBridge.BaseOne

namespace TauTrack.HeegnerDenom

attribute [local instance] TauTrack.Index11.fact_neg7

private theorem fact_prime_three_37b : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private theorem fact_prime_nineteen_37b : Fact (Nat.Prime 19) := ⟨by norm_num⟩
attribute [local instance] fact_prime_three_37b fact_prime_nineteen_37b

/-! ## Minimal model `Emin37b` of the `(−7)`-twist of `37b1` -/

/-- Minimal integral model of the quadratic twist of `37b1` by `−7`:
`y² + y = x³ − x² − 1143 x + 14790` (`Δ = 7⁶ · 37³ = 5959274797`). -/
abbrev Emin37b : WeierstrassCurve ℤ := ⟨0, -1, 1, -1143, 14790⟩

theorem Δ_Emin37b : Emin37b.Δ = 5959274797 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_Emin37b : (Emin37b⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin37b]
  exact IsUnit.mk0 _ (by norm_num)

/-- The change of variables `(X, Y) ↦ (4 X + 8, 8 Y + 4)` carries `Emin37b` to
`quadTwist curve37b1 (−7)`. -/
theorem changeEmin37b_smul :
    (⟨Units.mk0 2 two_ne_zero, 8, 0, 4⟩ : VariableChange ℚ) •
        ((quadTwist curve37b1 (-7))⁄ℚ) = (Emin37b⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

/-- Group isomorphism `Emin37b(ℚ) ≃+ (quadTwist curve37b1 (−7))(ℚ)`,
`(X, Y) ↦ (4 X + 8, 8 Y + 4)`. -/
noncomputable def equivEmin37b :
    (Emin37b⁄ℚ).toAffine.Point ≃+ ((quadTwist curve37b1 (-7))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeEmin37b_smul

/-! ## Generator `G37b = (16, −19)` and minus point `Pmin37b = (90, −796) = 2 • G37b` -/

theorem nonsingular_G37b : (Emin37b⁄ℚ).toAffine.Nonsingular ((16 : ℤ) : ℚ) ((-19 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Generator `G37b = (16, −19) ∈ Emin37b(ℚ)`. -/
def G37b : (Emin37b⁄ℚ).toAffine.Point := .some ((16 : ℤ) : ℚ) ((-19 : ℤ) : ℚ) nonsingular_G37b

theorem nonsingular_Pmin37b :
    (Emin37b⁄ℚ).toAffine.Nonsingular ((90 : ℤ) : ℚ) ((-796 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Minus point `Pmin37b = (90, −796) ∈ Emin37b(ℚ)`. -/
def Pmin37b : (Emin37b⁄ℚ).toAffine.Point :=
  .some ((90 : ℤ) : ℚ) ((-796 : ℤ) : ℚ) nonsingular_Pmin37b

/-- **`2 • G37b = Pmin37b`** on `Emin37b`. -/
theorem two_nsmul_G37b : 2 • G37b = Pmin37b := by
  refine two_nsmul_some nonsingular_G37b nonsingular_Pmin37b (ℓ := 11) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

private theorem nonsingular_equivEmin37b_Pmin37b :
    ((quadTwist curve37b1 (-7))⁄ℚ).toAffine.Nonsingular (368 : ℚ) (-6364 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivEmin37b_Pmin37b :
    equivEmin37b Pmin37b = .some (368 : ℚ) (-6364 : ℚ) nonsingular_equivEmin37b_Pmin37b := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin37b_smul nonsingular_Pmin37b
  refine he.trans (some_eq_some ?_ ?_) <;> simp <;> norm_num

/-! ## Identification of the minus part of `yK37b` -/

/-- The square root `√(−7) = 2ω − 1 ∈ Kneg7`. -/
def sqrtNeg7K : Kneg7 := ⟨-1, 2⟩

theorem sqrtNeg7K_sq : sqrtNeg7K ^ 2 = ((-7 : ℤ) : Kneg7) := by
  ext <;> simp [sqrtNeg7K, pow_two] <;> norm_num

theorem galConjKneg7_37_sqrtNeg7K : galConjKneg7_37 sqrtNeg7K = -sqrtNeg7K := by
  ext <;> simp [galConjKneg7_37, sqrtNeg7K]; norm_num

theorem galConjKneg7_37_ne_one : galConjKneg7_37 ≠ 1 := by
  intro h
  have h1 : galConjKneg7_37 sqrtNeg7K = sqrtNeg7K := by rw [h]; rfl
  rw [galConjKneg7_37_sqrtNeg7K] at h1
  have him := congrArg QuadraticAlgebra.im h1
  simp [sqrtNeg7K] at him
  norm_num at him

/-- **`quadTwistEquiv (yK37b − galConjKneg7_37 • yK37b)` equals the base change of
`equivEmin37b Pmin37b`**. -/
theorem quadTwistEquiv_yK37b_sub :
    quadTwistEquiv curve37b1 (D := -7) (by norm_num) sqrtNeg7K_sq
        (yK37b - Affine.Point.map galConjKneg7_37.toAlgHom yK37b) =
      bcRat Kneg7 ((quadTwist curve37b1 (-7))⁄ℚ) (equivEmin37b Pmin37b) := by
  have hx1 : 4 * ((-7 : ℤ) : Kneg7) * (⟨-13 / 4, -1 / 4⟩ : Kneg7) = ⟨91, 7⟩ := by
    ext <;> simp <;> norm_num
  have hy1 : 4 * ((-7 : ℤ) : Kneg7) * sqrtNeg7K *
      (2 * (⟨-17 / 8, 3 / 8⟩ : Kneg7) + (curve37b1.a₁ : Kneg7) * (⟨-13 / 4, -1 / 4⟩ : Kneg7) +
        (curve37b1.a₃ : Kneg7)) = ⟨-7, 161⟩ := by
    ext <;> simp [sqrtNeg7K] <;> norm_num
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv curve37b1 (D := -7) (by norm_num) sqrtNeg7K_sq yK37b =
        Point.some (⟨91, 7⟩ : Kneg7) (⟨-7, 161⟩ : Kneg7) h1 :=
    ⟨_, (quadTwistEquiv_some curve37b1 (D := -7) (by norm_num) sqrtNeg7K_sq
      nonsingular_yK37b).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg7_37.toAlgHom (⟨-13 / 4, -1 / 4⟩ : Kneg7) = ⟨-7 / 2, 1 / 4⟩ := by
    ext <;> simp [galConjKneg7_37] <;> norm_num
  have hys : galConjKneg7_37.toAlgHom (⟨-17 / 8, 3 / 8⟩ : Kneg7) = ⟨-7 / 4, -3 / 8⟩ := by
    ext <;> simp [galConjKneg7_37] <;> norm_num
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg7_37.toAlgHom yK37b =
        Point.some (W' := (E37bQ⁄Kneg7).toAffine) (⟨-7 / 2, 1 / 4⟩ : Kneg7)
          (⟨-7 / 4, -3 / 8⟩ : Kneg7) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK37b).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-7 : ℤ) : Kneg7) * (⟨-7 / 2, 1 / 4⟩ : Kneg7) = ⟨98, -7⟩ := by
    ext <;> simp <;> norm_num
  have hy2 : 4 * ((-7 : ℤ) : Kneg7) * sqrtNeg7K *
      (2 * (⟨-7 / 4, -3 / 8⟩ : Kneg7) + (curve37b1.a₁ : Kneg7) * (⟨-7 / 2, 1 / 4⟩ : Kneg7) +
        (curve37b1.a₃ : Kneg7)) = ⟨-154, 161⟩ := by
    ext <;> simp [sqrtNeg7K] <;> norm_num
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv curve37b1 (D := -7) (by norm_num) sqrtNeg7K_sq
          (Point.some (⟨-7 / 2, 1 / 4⟩ : Kneg7) (⟨-7 / 4, -3 / 8⟩ : Kneg7) hs) =
        Point.some (⟨98, -7⟩ : Kneg7) (⟨-154, 161⟩ : Kneg7) h2 :=
    ⟨_, (quadTwistEquiv_some curve37b1 (D := -7) (by norm_num) sqrtNeg7K_sq hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg7 ((quadTwist curve37b1 (-7))⁄ℚ) (equivEmin37b Pmin37b) =
        Point.some (368 : Kneg7) (-6364 : Kneg7) h3 := by
    rw [equivEmin37b_Pmin37b]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg7) nonsingular_equivEmin37b_Pmin37b
    exact ⟨_, e3'.trans (some_eq_some (by simp [map_ofNat]) (by simp [map_neg, map_ofNat]))⟩
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := 23) ?_ ?_ ?_
  · intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him
    norm_num at him
  · ext <;> simp [Affine.negY, WeierstrassCurve.baseChange] <;> norm_num
  · ext <;> simp [Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.b₂] <;> norm_num
  · ext <;> simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.b₂] <;> norm_num

/-! ## Trivial rational torsion on `Emin37b` -/

private theorem equation_Emin37b_zmod_iff (p : ℕ) (x y : ZMod p) :
    (Emin37b.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 - x ^ 2 - 1143 * x + 14790 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_Emin37b_zmod (p : ℕ) [Fact p.Prime]
    [(Emin37b.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (Emin37b.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p //
        xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 1143 * xy.1 + 14790} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 1143 * xy.1 + 14790)
      fun xy ↦ equation_Emin37b_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

theorem isElliptic_Emin37b_zmod_three : (Emin37b.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_Emin37b_zmod_nineteen :
    (Emin37b.map (Int.castRingHom (ZMod 19))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#Emin37b(𝔽₃) = 5`. -/
theorem card_Emin37b_zmod_three :
    Nat.card (Emin37b.map (Int.castRingHom (ZMod 3))).toAffine.Point = 5 := by
  have := isElliptic_Emin37b_zmod_three
  rw [card_point_Emin37b_zmod]; decide +kernel

/-- `#Emin37b(𝔽₁₉) = 22`. -/
theorem card_Emin37b_zmod_nineteen :
    Nat.card (Emin37b.map (Int.castRingHom (ZMod 19))).toAffine.Point = 22 := by
  have := isElliptic_Emin37b_zmod_nineteen
  rw [card_point_Emin37b_zmod]; decide +kernel

/-- **`Emin37b(ℚ)` is torsion-free**: `3 · #Emin37b(𝔽₃) = 15` and `19 · #Emin37b(𝔽₁₉) = 418`
are coprime. -/
theorem torsion_Emin37b_eq_bot : AddCommGroup.torsion (Emin37b⁄ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime Emin37b (p := 3) (q := 19)
    (by rw [Δ_Emin37b]; norm_num) (by rw [Δ_Emin37b]; norm_num)
    card_Emin37b_zmod_three card_Emin37b_zmod_nineteen (by norm_num)

/-- `G37b` has infinite order in `Emin37b(ℚ)`. -/
theorem not_isOfFinAddOrder_G37b : ¬ IsOfFinAddOrder G37b := by
  intro hfin
  have hmem : G37b ∈ AddCommGroup.torsion (Emin37b⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_Emin37b_eq_bot, AddSubgroup.mem_bot] at hmem
  exact Point.some_ne_zero _ hmem

/-! ## Explicit duplication height bounds for `Emin37b` -/

theorem dupNum_Emin37b (a b : ℤ) :
    dupNum Emin37b a b =
      a ^ 4 + 2286 * a ^ 2 * b ^ 2 - 118322 * a * b ^ 3 + 1365610 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_Emin37b (a b : ℤ) :
    dupDen Emin37b a b =
      4 * a ^ 3 * b - 4 * a ^ 2 * b ^ 2 - 4572 * a * b ^ 3 + 59161 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **Duplication bounds for `Emin37b`**: `ε = 7⁶ · 37³ = 5959274797`, `n₀ = 3`, `K = 1486219`. -/
theorem dupBounds_Emin37b : DupBounds Emin37b 5959274797 3 1486219 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨5959274797 * a ^ 3 + 329215244216 * a ^ 2 * b + 2051646797906 * a * b ^ 2 -
          134262148513326 * b ^ 3,
        -82303811054 * a ^ 3 - 4000941057016 * a ^ 2 * b - 76376843900192 * a * b ^ 2 +
          3099165542017260 * b ^ 3, ?_⟩
      ⟨-48 * a ^ 2 * b + 32 * a * b ^ 2 + 73168 * b ^ 3,
        12 * a ^ 3 + 4 * a ^ 2 * b + 22860 * a * b ^ 2 - 1588203 * b ^ 3, ?_⟩
    · rw [dupNum_Emin37b, dupDen_Emin37b]; push_cast; ring
    · rw [dupNum_Emin37b, dupDen_Emin37b]; push_cast; ring
  le_max a b _ := by
    rw [dupNum_Emin37b, dupDen_Emin37b]
    push_cast
    have hkey :
        0 ≤ 16916 * (a ^ 2 - 400 * b ^ 2) ^ 2 +
          (8458 * a - 177483 * b) ^ 2 * b ^ 2 + 444204393 * b ^ 4 := by
      positivity
    have hid :
        8458 * (3 * (a ^ 4 + 2286 * a ^ 2 * b ^ 2 - 118322 * a * b ^ 3 + 1365610 * b ^ 4) -
            a ^ 4 - b ^ 4) =
          16916 * (a ^ 2 - 400 * b ^ 2) ^ 2 +
            (8458 * a - 177483 * b) ^ 2 * b ^ 2 + 444204393 * b ^ 4 := by
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
      (by norm_num))
    linarith
  max_le a b := by
    rw [dupNum_Emin37b, dupDen_Emin37b]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## Integral points of `Emin37b` with `|X| ≤ 3380` -/

/-- The completed-square cubic `4(x³ + a₂x² + a₄x + a₆) + 1 = (2y + 1)²` for `y² + y = cubic x`. -/
def cubic4 (a₂ a₄ a₆ x : ℤ) : ℤ := 4 * cubic a₂ a₄ a₆ x + 1

/-- Sieve for `cubic4 a₂ a₄ a₆ x` on `lo ≤ x < lo + n`. -/
def sieve4 (a₂ a₄ a₆ : ℤ) (exc : List ℤ) : ℤ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 =>
    (nonSq (cubic4 a₂ a₄ a₆ lo) || exc.contains lo) && sieve4 a₂ a₄ a₆ exc (lo + 1) n

theorem sieve4_sound {a₂ a₄ a₆ : ℤ} {exc : List ℤ} : ∀ {lo : ℤ} {n : ℕ},
    sieve4 a₂ a₄ a₆ exc lo n = true → ∀ x : ℤ, lo ≤ x → x < lo + n →
      IsSquare (cubic4 a₂ a₄ a₆ x) → x ∈ exc
  | lo, 0, _, x, h1, h2, _ => by simp at h2; omega
  | lo, n + 1, h, x, h1, h2, hsq => by
    rw [sieve4, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h0 | h0
      · exact absurd hsq (not_isSquare_of_nonSq h0)
      · simpa using h0
    · exact sieve4_sound h.2 x (by omega) (by push_cast at h2; omega) hsq

private theorem sieve_Emin37b_0 :
    sieve4 (-1) (-1143) 14790 [16, 90] (-38) 900 = true := by decide +kernel

private theorem sieve_Emin37b_1 :
    sieve4 (-1) (-1143) 14790 [16, 90] 862 900 = true := by decide +kernel

private theorem sieve_Emin37b_2 :
    sieve4 (-1) (-1143) 14790 [16, 90] 1762 900 = true := by decide +kernel

private theorem sieve_Emin37b_3 :
    sieve4 (-1) (-1143) 14790 [16, 90] 2662 725 = true := by decide +kernel

private theorem cubic4_Emin37b_neg {x : ℤ} (hx : x < -38) :
    cubic4 (-1) (-1143) 14790 x < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -39 - u := ⟨-39 - x, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  have : cubic4 (-1) (-1143) 14790 (-39 - u) =
      -(4 * u ^ 3 + 472 * u ^ 2 + 13992 * u + 5891) := by
    rw [cubic4, cubic]; ring
  rw [this]
  linarith

/-- Every integral point `(X, y)` on `Emin37b` with `|X| ≤ 3380` has `X = 16` or `X = 90`. -/
theorem intCast_mem_of_nonsingular_Emin37b {X : ℤ} {y : ℚ}
    (h : (Emin37b⁄ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 3380) :
    X ∈ ([16, 90] : List ℤ) := by
  have hsq : IsSquare (cubic4 (-1) (-1143) 14790 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨2 * y + 1, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic4, cubic]
    push_cast at heq ⊢
    linear_combination -4 * heq
  have hhi : X ≤ 3380 := (le_abs_self X).trans hB
  have hlo : -38 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic4_Emin37b_neg (not_le.mp hlt)))
  have H : ∀ {lo : ℤ} {n : ℕ},
      sieve4 (-1) (-1143) 14790 [16, 90] lo n = true → lo ≤ X → X < lo + n →
        X ∈ ([16, 90] : List ℤ) := fun hb h1 h2 ↦ sieve4_sound hb X h1 h2 hsq
  rcases lt_or_ge X 862 with h0 | h0
  · exact H sieve_Emin37b_0 (by omega) (by omega)
  rcases lt_or_ge X 1762 with h1 | h1
  · exact H sieve_Emin37b_1 (by omega) (by omega)
  rcases lt_or_ge X 2662 with h2 | h2
  · exact H sieve_Emin37b_2 (by omega) (by omega)
  exact H sieve_Emin37b_3 (by omega) (by omega)

/-! ## Non-divisibility of `G37b`, `Pmin37b`, and `yK37b` -/

/-- **`G37b = (16, −19)` is not divisible by any `n ≥ 3` in `Emin37b(ℚ)`.** -/
theorem nsmul_ne_G37b {n : ℕ} (hn : 3 ≤ n) (S : (Emin37b⁄ℚ).toAffine.Point) : n • S ≠ G37b := by
  intro hS
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin37b S nonsingular_G37b hS
  have hB : |X| ≤ 3380 := by
    by_contra hlt
    have h0 : (3380 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 3381 ≤ X.natAbs := by omega
    have hpow := dupBounds_Emin37b.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    have hptS : ptHeight (Point.some (X : ℚ) y h) = max X.natAbs 1 := by
      simp [ptHeight, ratHeight_intCast]
    have hpt2G : ptHeight (2 • G37b) = 90 := by
      rw [two_nsmul_G37b, Pmin37b, ptHeight, ratHeight_intCast]
      norm_num
    rw [hptS, hpt2G] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) (12 * 3 ^ 2)) hpow
    norm_num at h3
  have hmem := intCast_mem_of_nonsingular_Emin37b h hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G37b = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G37b (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G37b := by rw [natCast_zsmul, hS]
  rcases hmem with rfl | rfl
  · rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((16 : ℤ) : ℚ) y h) (Q := G37b) rfl with e | e
    · rw [e] at hS'
      exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      exact hfin ((n : ℤ) + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])
  · rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((90 : ℤ) : ℚ) y h) (Q := Pmin37b) rfl with e | e
    · rw [← two_nsmul_G37b] at e
      rw [e, show (2 : ℕ) • G37b = (2 : ℤ) • G37b from rfl, ← mul_smul] at hS'
      exact hfin ((n : ℤ) * 2 - 1) (by omega) (by rw [sub_smul, one_smul, hS', sub_self])
    · rw [← two_nsmul_G37b] at e
      rw [e, zsmul_neg, show (2 : ℕ) • G37b = (2 : ℤ) • G37b from rfl, ← mul_smul] at hS'
      exact hfin ((n : ℤ) * 2 + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `37b1` over `Kneg7 = ℚ(√−7)` at every odd prime `p`**:
`yK37b ∉ p · (E37bQ⁄Kneg7)(Kneg7)`. -/
theorem yK37b_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E37bQ⁄Kneg7).toAffine.Point) : p • Q ≠ yK37b := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hPm : ∀ S : (Emin37b⁄ℚ).toAffine.Point, p • S ≠ Pmin37b := by
    rw [← two_nsmul_G37b]
    exact ne_nsmul_two_nsmul_of_odd hodd (nsmul_ne_G37b hp3)
  exact ne_nsmul_of_twistEquiv_sub curve37b1 (D := -7) (by norm_num) sqrtNeg7K_sq
    galConjKneg7_37_ne_one galConjKneg7_37_sqrtNeg7K quadTwistEquiv_yK37b_sub
    (ne_nsmul_of_addEquiv equivEmin37b hPm) Q

end TauTrack.HeegnerDenom
