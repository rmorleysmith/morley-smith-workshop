/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.BaseOne.QuadTwist
public import TauTrack.HeegnerBridge.Instances.HeegnerBase19
public import TauTrack.Index11.HeightBoundFields
public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.IntegralPoints
public import TauTrack.Index11.MinusPartFields
public import TauTrack.Index11.Saturation
public import TauTrack.S51.RankLower

/-!
# Kolyvagin non-divisibility (h5) for `19a1` over `Kneg2 = ℚ(√−2)` at every odd prime

Establishes Kolyvagin's hypothesis `(h5)` for the class-number-one Heegner base point
`yK19 = (−1 − ω, −3 − 2ω) ∈ (E19Q⁄Kneg2)(Kneg2)` at **every odd prime `p`**:

  `yK19_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK19`.

## Proof summary

1. **Minimal twist model** `M19 : y² = x³ − 2 x² − 36 x + 118` (`Δ = −2⁶ · 19³ = −438976`),
   isomorphic over `ℚ` to `quadTwist curve19a1 (−2)` via `(X, Y) ↦ (4 X, 8 Y)`.
2. **Minus part**: `quadTwistEquiv (yK19 − galConjKneg2 • yK19)` equals the base change of
   `equivM19 Pm19`, where `Pm19 = (17/4, 19/8) = 2 • G19` for `G19 = (9, 19) ∈ M19(ℚ)`.
3. **Trivial torsion**: `#M19(𝔽₅) = 9` and `#M19(𝔽₇) = 7` with `gcd(5 · 9, 7 · 7) = 1` give
   `AddCommGroup.torsion (M19⁄ℚ).toAffine.Point = ⊥`, hence `¬ IsOfFinAddOrder G19`.
4. **Height bound + sieve**: `DupBounds M19 109744 15 3257` + `IntegralDescent` show that any
   `S ∈ M19(ℚ)` with `n • S = G19` (`n ≥ 3`) is integral with `|x(S)| ≤ 137`. The quadratic-residue
   sieve on `[-6, 137]` leaves only `x ∈ {1, 9}`. Since `3 • G19 = (1, 9)`, we have
   `S ∈ {±G19, ±(3 • G19)}`, contradicting `¬ IsOfFinAddOrder G19`.
5. **Descent to `yK19`**: `ne_nsmul_two_nsmul_of_odd` transfers non-divisibility from `G19` to
   `Pm19 = 2 • G19`, and `ne_nsmul_of_twistEquiv_sub` yields `p • Q ≠ yK19` for all odd primes `p`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open TauTrack.BSDLadder TauTrack.Kolyvagin TauTrack.Index11
open TauTrack.HeegnerBridge.BaseOne

namespace TauTrack.HeegnerBridge.Instances

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Index11.fact_prime_five

private theorem fact_prime_seven_19 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
attribute [local instance] fact_prime_seven_19

/-! ## Minimal model `M19` of the `(−2)`-twist of `19a1` -/

/-- Minimal integral model of the quadratic twist of `19a1` by `−2`:
`y² = x³ − 2 x² − 36 x + 118` (`Δ = −2⁶ · 19³ = −438976`). -/
abbrev M19 : WeierstrassCurve ℤ := ⟨0, -2, 0, -36, 118⟩

theorem Δ_M19 : M19.Δ = -438976 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_M19 : (M19⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_M19]
  exact IsUnit.mk0 _ (by norm_num)

/-- The change of variables `(X, Y) ↦ (4 X, 8 Y)` carries `M19` to `quadTwist curve19a1 (−2)`. -/
theorem changeM19_smul :
    (⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩ : VariableChange ℚ) •
        ((quadTwist Level19.curve19a1 (-2))⁄ℚ) = (M19⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

/-- Group isomorphism `M19(ℚ) ≃+ (quadTwist curve19a1 (−2))(ℚ)`, `(X, Y) ↦ (4 X, 8 Y)`. -/
noncomputable def equivM19 :
    (M19⁄ℚ).toAffine.Point ≃+ ((quadTwist Level19.curve19a1 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeM19_smul

/-! ## Generator `G19 = (9, 19)`, minus point `Pm19 = (17/4, 19/8)`, and `3 • G19 = (1, 9)` -/

theorem nonsingular_G19 : (M19⁄ℚ).toAffine.Nonsingular ((9 : ℤ) : ℚ) ((19 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Generator `G19 = (9, 19) ∈ M19(ℚ)`. -/
def G19 : (M19⁄ℚ).toAffine.Point := .some ((9 : ℤ) : ℚ) ((19 : ℤ) : ℚ) nonsingular_G19

theorem nonsingular_Pm19 : (M19⁄ℚ).toAffine.Nonsingular (17 / 4 : ℚ) (19 / 8 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Minus point `Pm19 = (17/4, 19/8) ∈ M19(ℚ)`. -/
def Pm19 : (M19⁄ℚ).toAffine.Point := .some (17 / 4 : ℚ) (19 / 8 : ℚ) nonsingular_Pm19

theorem nonsingular_G19_3 : (M19⁄ℚ).toAffine.Nonsingular ((1 : ℤ) : ℚ) ((9 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **`2 • G19 = Pm19`** on `M19`. -/
theorem two_nsmul_G19 : 2 • G19 = Pm19 := by
  refine two_nsmul_some nonsingular_G19 nonsingular_Pm19 (ℓ := 9 / 2) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

/-- **`3 • G19 = (1, 9)`** on `M19`. -/
theorem three_nsmul_G19 : 3 • G19 = .some ((1 : ℤ) : ℚ) ((9 : ℤ) : ℚ) nonsingular_G19_3 := by
  have h3 : (3 : ℕ) • G19 = 2 • G19 + G19 := by rw [succ_nsmul]
  rw [h3, two_nsmul_G19]
  refine some_add_some nonsingular_Pm19 nonsingular_G19 nonsingular_G19_3 (ℓ := 7 / 2)
    (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃]
    norm_num

private theorem nonsingular_equivM19_Pm19 :
    ((quadTwist Level19.curve19a1 (-2))⁄ℚ).toAffine.Nonsingular (17 : ℚ) (19 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivM19_Pm19 : equivM19 Pm19 = .some (17 : ℚ) (19 : ℚ) nonsingular_equivM19_Pm19 := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeM19_smul nonsingular_Pm19
  refine he.trans (some_eq_some ?_ ?_) <;> simp <;> norm_num

/-! ## Identification of the minus part of `yK19` -/

theorem galConjKneg2_omega :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

theorem galConjKneg2_ne_one : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him
  norm_num at him

theorem omega_sq_neg2_int : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast
  exact omega_sq_neg2

/-- **`quadTwistEquiv (yK19 − galConjKneg2 • yK19)` equals the base change of `equivM19 Pm19`**. -/
theorem quadTwistEquiv_yK19_sub :
    quadTwistEquiv Level19.curve19a1 (D := -2) (by norm_num) omega_sq_neg2_int
        (yK19 - Affine.Point.map galConjKneg2.toAlgHom yK19) =
      bcRat Kneg2 ((quadTwist Level19.curve19a1 (-2))⁄ℚ) (equivM19 Pm19) := by
  let w : Kneg2 := QuadraticAlgebra.omega
  have hw : w ^ 2 = ((-2 : ℤ) : Kneg2) := omega_sq_neg2_int
  have hσw : galConjKneg2 w = -w := galConjKneg2_omega
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (-1 - w) = 8 + 8 * w := by push_cast; ring
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * w *
      (2 * (-3 - 2 * w) + (Level19.curve19a1.a₁ : Kneg2) * (-1 - w) +
        (Level19.curve19a1.a₃ : Kneg2)) = -64 + 40 * w := by
    push_cast
    linear_combination 32 * hw
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv Level19.curve19a1 (D := -2) (by norm_num) hw yK19 =
        Point.some (8 + 8 * w) (-64 + 40 * w) h1 :=
    ⟨_, (quadTwistEquiv_some Level19.curve19a1 (D := -2) (by norm_num) hw
      nonsingular_yK19).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg2.toAlgHom (-1 - w) = -1 + w := by
    simp [AlgEquiv.coe_toAlgHom, hσw]
  have hys : galConjKneg2.toAlgHom (-3 - 2 * w) = -3 + 2 * w := by
    simp [AlgEquiv.coe_toAlgHom, hσw, map_ofNat]
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg2.toAlgHom yK19 =
        Point.some (W' := (Level19.E19Q⁄Kneg2).toAffine) (-1 + w) (-3 + 2 * w) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK19).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-2 : ℤ) : Kneg2) * (-1 + w) = 8 - 8 * w := by push_cast; ring
  have hy2 : 4 * ((-2 : ℤ) : Kneg2) * w *
      (2 * (-3 + 2 * w) + (Level19.curve19a1.a₁ : Kneg2) * (-1 + w) +
        (Level19.curve19a1.a₃ : Kneg2)) = 64 + 40 * w := by
    push_cast
    linear_combination (-32) * hw
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv Level19.curve19a1 (D := -2) (by norm_num) hw
          (Point.some (-1 + w) (-3 + 2 * w) hs) =
        Point.some (8 - 8 * w) (64 + 40 * w) h2 :=
    ⟨_, (quadTwistEquiv_some Level19.curve19a1 (D := -2) (by norm_num) hw hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg2 ((quadTwist Level19.curve19a1 (-2))⁄ℚ) (equivM19 Pm19) =
        Point.some (17 : Kneg2) (19 : Kneg2) h3 := by
    rw [equivM19_Pm19]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg2) nonsingular_equivM19_Pm19
    exact ⟨_, e3'.trans (some_eq_some (by simp [map_ofNat]) (by simp [map_ofNat]))⟩
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := 5) ?_ ?_ ?_
  · intro h
    exact hw0 (by linear_combination (1 / 16 : Kneg2) * h)
  · simp [Affine.negY, WeierstrassCurve.baseChange]; ring
  · simp [Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; ring
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, WeierstrassCurve.baseChange,
      WeierstrassCurve.b₂]; ring

/-! ## Trivial rational torsion on `M19` -/

theorem isElliptic_M19_zmod_five : (M19.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_M19_zmod_seven : (M19.map (Int.castRingHom (ZMod 7))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#M19(𝔽₅) = 9`. -/
theorem card_M19_zmod_five :
    Nat.card (M19.map (Int.castRingHom (ZMod 5))).toAffine.Point = 9 := by
  have := isElliptic_M19_zmod_five
  rw [card_point_zmod]; decide +kernel

/-- `#M19(𝔽₇) = 7`. -/
theorem card_M19_zmod_seven :
    Nat.card (M19.map (Int.castRingHom (ZMod 7))).toAffine.Point = 7 := by
  have := isElliptic_M19_zmod_seven
  rw [card_point_zmod]; decide +kernel

/-- **`M19(ℚ)` is torsion-free**: `5 · #M19(𝔽₅) = 45` and `7 · #M19(𝔽₇) = 49` are coprime. -/
theorem torsion_M19_eq_bot : AddCommGroup.torsion (M19⁄ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime M19 (p := 5) (q := 7)
    (by rw [Δ_M19]; norm_num) (by rw [Δ_M19]; norm_num)
    card_M19_zmod_five card_M19_zmod_seven (by norm_num)

/-- `G19` has infinite order in `M19(ℚ)`. -/
theorem not_isOfFinAddOrder_G19 : ¬ IsOfFinAddOrder G19 := by
  intro hfin
  have hmem : G19 ∈ AddCommGroup.torsion (M19⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_M19_eq_bot, AddSubgroup.mem_bot] at hmem
  exact Point.some_ne_zero _ hmem

/-! ## Explicit duplication height bounds for `M19` -/

theorem dupNum_M19 (a b : ℤ) :
    dupNum M19 a b = a ^ 4 + 72 * a ^ 2 * b ^ 2 - 944 * a * b ^ 3 + 2240 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_M19 (a b : ℤ) :
    dupDen M19 a b = 4 * a ^ 3 * b - 8 * a ^ 2 * b ^ 2 - 144 * a * b ^ 3 + 472 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **Duplication bounds for `M19`**: `ε = 2⁴ · 19³ = 109744`, `n₀ = 15`, `K = 3257`. -/
theorem dupBounds_M19 : DupBounds M19 109744 15 3257 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨109744 * a ^ 3 - 1549312 * a ^ 2 * b - 7160192 * a * b ^ 2 + 43544832 * b ^ 3,
        387328 * a ^ 3 + 589312 * a ^ 2 * b + 58023424 * a * b ^ 2 - 206653440 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b - 16 * a * b ^ 2 - 592 * b ^ 3,
        -3 * a ^ 3 - 2 * a ^ 2 * b - 180 * a * b ^ 2 + 3042 * b ^ 3, ?_⟩
    · rw [dupNum_M19, dupDen_M19]; push_cast; ring
    · rw [dupNum_M19, dupDen_M19]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_M19, dupDen_M19]
    push_cast
    rcases le_total a 0 with ha | ha
    · -- `a ≤ 0`: `15 F - a⁴ - b⁴ ≥ 0` in `s = -a ≥ 0, b > 0`
      obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      have key : 0 ≤ 33599 * b ^ 4 + 14160 * b ^ 3 * s + 1080 * b ^ 2 * s ^ 2 + 14 * s ^ 4 := by
        positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
        (by norm_num))
      linarith
    · rcases le_total a (3 * b) with h3 | h3
      · -- `0 ≤ a ≤ 3b`: `3⁴ (15 F - a⁴ - b⁴) ≥ 0` in `s = a, t = 3b - a`
        obtain ⟨t, ht⟩ : ∃ t, 3 * b = a + t := ⟨3 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 1973 * a ^ 4 + 26396 * a ^ 3 * t + 83874 * a ^ 2 * t ^ 2 +
            91916 * a * t ^ 3 + 33599 * t ^ 4 := by positivity
        have hid : 81 * (15 * (a ^ 4 + 72 * a ^ 2 * b ^ 2 - 944 * a * b ^ 3 + 2240 * b ^ 4) -
            a ^ 4 - b ^ 4) = 1973 * a ^ 4 + 26396 * a ^ 3 * t + 83874 * a ^ 2 * t ^ 2 +
            91916 * a * t ^ 3 + 33599 * t ^ 4 := by
          obtain rfl : t = 3 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
      · rcases le_total a (4 * b) with h4 | h4
        · -- `3b ≤ a ≤ 4b`: `15 G - a⁴ - b⁴ ≥ 0` in `s = a - 3b, t = 4b - a`
          set s := a - 3 * b
          set t := 4 * b - a
          have hs : 0 ≤ s := by linarith
          have ht0 : 0 ≤ t := by linarith
          have key : 0 ≤ 103 * s ^ 4 + 908 * s ^ 3 * t + 2610 * s ^ 2 * t ^ 2 +
              2864 * s * t ^ 3 + 1058 * t ^ 4 := by positivity
          have hid : 15 * (4 * a ^ 3 * b - 8 * a ^ 2 * b ^ 2 - 144 * a * b ^ 3 + 472 * b ^ 4) -
              a ^ 4 - b ^ 4 = 103 * s ^ 4 + 908 * s ^ 3 * t + 2610 * s ^ 2 * t ^ 2 +
              2864 * s * t ^ 3 + 1058 * t ^ 4 := by
            simp only [s, t]; ring
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
            (by norm_num))
          linarith
        · rcases le_total a (5 * b) with h5 | h5
          · -- `4b ≤ a ≤ 5b`: `15 (-F) - a⁴ - b⁴ ≥ 0` in `s = a - 4b, t = 5b - a`
            set s := a - 4 * b
            set t := 5 * b - a
            have hs : 0 ≤ s := by linarith
            have ht0 : 0 ≤ t := by linarith
            have key : 0 ≤ 199 * s ^ 4 + 5436 * s ^ 3 * t + 11634 * s ^ 2 * t ^ 2 +
                8076 * s * t ^ 3 + 1663 * t ^ 4 := by positivity
            have hid : 15 * -(a ^ 4 + 72 * a ^ 2 * b ^ 2 - 944 * a * b ^ 3 + 2240 * b ^ 4) -
                a ^ 4 - b ^ 4 = 199 * s ^ 4 + 5436 * s ^ 3 * t + 11634 * s ^ 2 * t ^ 2 +
                8076 * s * t ^ 3 + 1663 * t ^ 4 := by
              simp only [s, t]; ring
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (neg_le_abs _))
              (by norm_num))
            linarith
          · rcases le_total a (6 * b) with h6 | h6
            · -- `5b ≤ a ≤ 6b`: `15 G - a⁴ - b⁴ ≥ 0` in `s = a - 5b, t = 6b - a`
              set s := a - 5 * b
              set t := 6 * b - a
              have hs : 0 ≤ s := by linarith
              have ht0 : 0 ≤ t := by linarith
              have key : 0 ≤ 1463 * s ^ 4 + 3836 * s ^ 3 * t + 3474 * s ^ 2 * t ^ 2 +
                  1256 * s * t ^ 3 + 154 * t ^ 4 := by positivity
              have hid : 15 * (4 * a ^ 3 * b - 8 * a ^ 2 * b ^ 2 - 144 * a * b ^ 3 +
                  472 * b ^ 4) - a ^ 4 - b ^ 4 = 1463 * s ^ 4 + 3836 * s ^ 3 * t +
                  3474 * s ^ 2 * t ^ 2 + 1256 * s * t ^ 3 + 154 * t ^ 4 := by
                simp only [s, t]; ring
              refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
                (by norm_num))
              linarith
            · -- `a ≥ 6b`: `15 F - a⁴ - b⁴ ≥ 0` in `s = a - 6b ≥ 0, b > 0`
              obtain ⟨s, rfl⟩ : ∃ s, a = s + 6 * b := ⟨a - 6 * b, by ring⟩
              have hs : 0 ≤ s := by linarith
              have key : 0 ≤ 5663 * b ^ 4 + 10896 * b ^ 3 * s + 4104 * b ^ 2 * s ^ 2 +
                  336 * b * s ^ 3 + 14 * s ^ 4 := by positivity
              refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
                (by norm_num))
              linarith
  max_le a b := by
    rw [dupNum_M19, dupDen_M19]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## Integral points of `M19` with `|X| ≤ 140` -/

private theorem sieve_M19 : sieve (-2) (-36) 118 [1, 9] (-6) 147 = true := by decide +kernel

private theorem cubic_M19_neg {x : ℤ} (hx : x < -6) : cubic (-2) (-36) 118 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -7 - t := ⟨-7 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic (-2) (-36) 118 (-7 - t) = -(t ^ 3 + 23 * t ^ 2 + 139 * t + 71) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- Every integral point `(X, y)` on `M19` with `|X| ≤ 140` has `X = 1` or `X = 9`. -/
theorem intCast_mem_of_nonsingular_M19 {X : ℤ} {y : ℚ}
    (h : (M19⁄ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 140) :
    X ∈ ([1, 9] : List ℤ) := by
  have hsq : IsSquare (cubic (-2) (-36) 118 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]
    push_cast at heq ⊢
    linear_combination -heq
  have hhi : X ≤ 140 := (le_abs_self X).trans hB
  have hlo : -6 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_M19_neg (not_le.mp hlt)))
  exact sieve_sound sieve_M19 X hlo (by omega) hsq

/-! ## Non-divisibility of `G19`, `Pm19`, and `yK19` -/

/-- **`G19 = (9, 19)` is not divisible by any `n ≥ 3` in `M19(ℚ)`.** -/
theorem nsmul_ne_G19 {n : ℕ} (hn : 3 ≤ n) (S : (M19⁄ℚ).toAffine.Point) : n • S ≠ G19 := by
  intro hS
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some M19 S nonsingular_G19 hS
  have hB : |X| ≤ 140 := by
    by_contra hlt
    have h0 : (140 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 141 ≤ X.natAbs := by omega
    have hpow := dupBounds_M19.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    have hptS : ptHeight (Point.some (X : ℚ) y h) = max X.natAbs 1 := by
      simp [ptHeight, ratHeight_intCast]
    have hpt2G : ptHeight (2 • G19) = 17 := by
      rw [two_nsmul_G19, Pm19, ptHeight]
      have hdiv := ratHeight_intCast_div 17 4 (by norm_num)
      norm_num at hdiv
      exact hdiv
    rw [hptS, hpt2G] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) (12 * 3 ^ 2)) hpow
    norm_num at h3
  have hmem := intCast_mem_of_nonsingular_M19 h hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G19 = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G19 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G19 := by rw [natCast_zsmul, hS]
  rcases hmem with rfl | rfl
  · rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((1 : ℤ) : ℚ) y h)
        (Q := Point.some ((1 : ℤ) : ℚ) ((9 : ℤ) : ℚ) nonsingular_G19_3) rfl with e | e
    · rw [← three_nsmul_G19] at e
      rw [e, show (3 : ℕ) • G19 = (3 : ℤ) • G19 from rfl, ← mul_smul] at hS'
      exact hfin ((n : ℤ) * 3 - 1) (by omega) (by rw [sub_smul, one_smul, hS', sub_self])
    · rw [← three_nsmul_G19] at e
      rw [e, zsmul_neg, show (3 : ℕ) • G19 = (3 : ℤ) • G19 from rfl, ← mul_smul] at hS'
      exact hfin ((n : ℤ) * 3 + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])
  · rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((9 : ℤ) : ℚ) y h) (Q := G19) rfl with e | e
    · rw [e] at hS'
      exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      exact hfin ((n : ℤ) + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `19a1` over `Kneg2 = ℚ(√−2)` at every odd prime `p`**:
`yK19 ∉ p · (E19Q⁄Kneg2)(Kneg2)`. -/
theorem yK19_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (Level19.E19Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK19 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hPm : ∀ S : (M19⁄ℚ).toAffine.Point, p • S ≠ Pm19 := by
    rw [← two_nsmul_G19]
    exact ne_nsmul_two_nsmul_of_odd hodd (nsmul_ne_G19 hp3)
  exact ne_nsmul_of_twistEquiv_sub Level19.curve19a1 (D := -2) (by norm_num) omega_sq_neg2_int
    galConjKneg2_ne_one galConjKneg2_omega quadTwistEquiv_yK19_sub
    (ne_nsmul_of_addEquiv equivM19 hPm) Q

end TauTrack.HeegnerBridge.Instances
