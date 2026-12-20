/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.BaseOne.QuadTwist
public import TauTrack.HeegnerBridge.Instances.HeegnerBase17
public import TauTrack.Index11.HeightBoundFields
public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.IntegralPoints
public import TauTrack.Index11.MinusPartFields
public import TauTrack.Index11.Saturation
public import TauTrack.S48.Torsion11

/-!
# Kolyvagin non-divisibility (h5) for `17a1` over `Kneg2 = ℚ(√−2)` at every prime

Establishes Kolyvagin's hypothesis `(h5)` for the class-number-one Heegner base point
`yK17 = (−ω, −1 − 2ω) ∈ (E17Q⁄Kneg2)(Kneg2)` at **every prime `p`** (both `p = 2` and every
odd prime `p ≥ 3`):

* `yK17_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK17`
* `yK17_not_mem_two_nsmul : ∀ Q, 2 • Q ≠ yK17`
* `yK17_not_mem_prime_nsmul : ∀ {p : ℕ}, p.Prime → ∀ Q, p • Q ≠ yK17`

## Proof summary

1. **Minimal twist model** `M17 : y² = x³ − 44 x + 7120` (`Δ = −2¹⁸ · 17⁴ = −21894529024`),
   isomorphic over `ℚ` to `quadTwist curve17a1 (−2)` via `(X, Y) ↦ (X − 2, Y)`.
2. **Minus part**: `quadTwistEquiv (yK17 − galConjKneg2 • yK17)` equals the base change of
   `equivM17 Pm17`, where `Pm17 = (−3, 85) ∈ M17(ℚ)` and `T2_M17 = (−20, 0)` has order `2`.
3. **Infinite order**: `#M17(𝔽₃) = 4` gives `#M17(ℚ)_tors ∣ 4` via reduction modulo `3`, so every
   torsion point satisfies `4 • T = 0`. Since `2 • Pm17 = (601/100, −84099/1000)` has nonzero
   `y`-coordinate, `4 • Pm17 ≠ 0`, hence `¬ IsOfFinAddOrder Pm17`.
4. **Height bound + sieve (`n ≥ 3`)**: `DupBounds M17 5473632256 10 58985` + `IntegralDescent`
   show that any `S ∈ M17(ℚ)` with `n • S = Pm17` (`n ≥ 3`) is integral with `|x(S)| ≤ 5020`.
   The quadratic-residue sieve on `[-20, 5020]` leaves only `x ∈ {−20, −3, 48}`. Since
   `Pm17 + T2_M17 = (48, −340)`, we have `S ∈ {T2_M17, ±Pm17, ±(Pm17 + T2_M17)}`, all of which
   force a nonzero multiple of `Pm17` to vanish, contradicting `¬ IsOfFinAddOrder Pm17`.
5. **Prime `p = 2`**: `#M17(𝔽₃) = 4 = 2 · 2` and `2 • (Pm17 mod 3) ≠ 0`, so `2 • S ≠ Pm17`
   by `Index11.nsmul_ne_some_of_card`.
6. **Descent to `yK17`**: `ne_nsmul_of_twistEquiv_sub` transfers non-divisibility to `yK17`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra IsDedekindDomain
open TauTrack.BSDLadder TauTrack.Kolyvagin TauTrack.Index11
open TauTrack.HeegnerBridge.BaseOne

namespace TauTrack.HeegnerBridge.Instances

attribute [local instance] TauTrack.Index11.fact_neg2

/-! ## Minimal model `M17` of the `(−2)`-twist of `17a1` -/

/-- Minimal integral model of the quadratic twist of `17a1` by `−2`:
`y² = x³ − 44 x + 7120` (`Δ = −2¹⁸ · 17⁴ = −21894529024`). -/
abbrev M17 : WeierstrassCurve ℤ := ⟨0, 0, 0, -44, 7120⟩

theorem Δ_M17 : M17.Δ = -21894529024 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_M17 : (M17⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_M17]
  exact IsUnit.mk0 _ (by norm_num)

/-- The change of variables `(X, Y) ↦ (X − 2, Y)` carries `M17` to `quadTwist curve17a1 (−2)`. -/
theorem changeM17_smul :
    (⟨1, -2, 0, 0⟩ : VariableChange ℚ) • ((quadTwist Level17.curve17a1 (-2))⁄ℚ) = (M17⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

/-- Group isomorphism `M17(ℚ) ≃+ (quadTwist curve17a1 (−2))(ℚ)`, `(X, Y) ↦ (X − 2, Y)`. -/
noncomputable def equivM17 :
    (M17⁄ℚ).toAffine.Point ≃+ ((quadTwist Level17.curve17a1 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeM17_smul

/-! ## Points `Pm17 = (−3, 85)`, `T2_M17 = (−20, 0)`, `2 • Pm17`, and `Pm17 + T2_M17` -/

theorem nonsingular_Pm17 : (M17⁄ℚ).toAffine.Nonsingular ((-3 : ℤ) : ℚ) ((85 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Minus point `Pm17 = (−3, 85) ∈ M17(ℚ)`. -/
def Pm17 : (M17⁄ℚ).toAffine.Point := .some ((-3 : ℤ) : ℚ) ((85 : ℤ) : ℚ) nonsingular_Pm17

theorem nonsingular_T2_M17 : (M17⁄ℚ).toAffine.Nonsingular ((-20 : ℤ) : ℚ) ((0 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Rational 2-torsion point `T2_M17 = (−20, 0) ∈ M17(ℚ)`. -/
def T2_M17 : (M17⁄ℚ).toAffine.Point := .some ((-20 : ℤ) : ℚ) ((0 : ℤ) : ℚ) nonsingular_T2_M17

theorem nonsingular_two_Pm17 :
    (M17⁄ℚ).toAffine.Nonsingular (601 / 100 : ℚ) (-84099 / 1000 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem nonsingular_Pm17_add_T2 :
    (M17⁄ℚ).toAffine.Nonsingular ((48 : ℤ) : ℚ) ((-340 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **`2 • T2_M17 = 0`** on `M17`. -/
theorem two_nsmul_T2_M17 : 2 • T2_M17 = 0 := by
  rw [two_nsmul, T2_M17, Point.add_self_of_Y_eq (by simp [Affine.negY, WeierstrassCurve.baseChange])]

/-- **`2 • Pm17 = (601/100, −84099/1000)`** on `M17`. -/
theorem two_nsmul_Pm17 :
    2 • Pm17 = .some (601 / 100 : ℚ) (-84099 / 1000 : ℚ) nonsingular_two_Pm17 := by
  refine two_nsmul_some nonsingular_Pm17 nonsingular_two_Pm17 (ℓ := -1 / 10) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

/-- **`Pm17 + T2_M17 = (48, −340)`** on `M17`. -/
theorem Pm17_add_T2 :
    Pm17 + T2_M17 = .some ((48 : ℤ) : ℚ) ((-340 : ℤ) : ℚ) nonsingular_Pm17_add_T2 := by
  refine some_add_some nonsingular_Pm17 nonsingular_T2_M17 nonsingular_Pm17_add_T2 (ℓ := 5)
    (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃]
    norm_num

private theorem nonsingular_equivM17_Pm17 :
    ((quadTwist Level17.curve17a1 (-2))⁄ℚ).toAffine.Nonsingular (-5 : ℚ) (85 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivM17_Pm17 : equivM17 Pm17 = .some (-5 : ℚ) (85 : ℚ) nonsingular_equivM17_Pm17 := by
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeM17_smul nonsingular_Pm17
  refine he.trans (some_eq_some ?_ ?_)
  · simp; norm_num
  · simp

/-! ## Identification of the minus part of `yK17` -/

private theorem galConjKneg2_omega_17 :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

private theorem galConjKneg2_ne_one_17 : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega_17] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him
  norm_num at him

private theorem omega_sq_neg2_int_17 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast
  exact omega_sq_neg2

/-- **`quadTwistEquiv (yK17 − galConjKneg2 • yK17)` equals the base change of `equivM17 Pm17`**. -/
theorem quadTwistEquiv_yK17_sub :
    quadTwistEquiv Level17.curve17a1 (D := -2) (by norm_num) omega_sq_neg2_int_17
        (yK17 - Affine.Point.map galConjKneg2.toAlgHom yK17) =
      bcRat Kneg2 ((quadTwist Level17.curve17a1 (-2))⁄ℚ) (equivM17 Pm17) := by
  let w : Kneg2 := QuadraticAlgebra.omega
  have hw : w ^ 2 = ((-2 : ℤ) : Kneg2) := omega_sq_neg2_int_17
  have hσw : galConjKneg2 w = -w := galConjKneg2_omega_17
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (-w) = 8 * w := by push_cast; ring
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * w *
      (2 * (-1 - 2 * w) + (Level17.curve17a1.a₁ : Kneg2) * (-w) +
        (Level17.curve17a1.a₃ : Kneg2)) = -80 + 8 * w := by
    push_cast
    linear_combination 40 * hw
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv Level17.curve17a1 (D := -2) (by norm_num) hw yK17 =
        Point.some (8 * w) (-80 + 8 * w) h1 :=
    ⟨_, (quadTwistEquiv_some Level17.curve17a1 (D := -2) (by norm_num) hw
      nonsingular_yK17).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg2.toAlgHom (-w) = w := by
    simp [AlgEquiv.coe_toAlgHom, hσw]
  have hys : galConjKneg2.toAlgHom (-1 - 2 * w) = -1 + 2 * w := by
    simp [AlgEquiv.coe_toAlgHom, hσw, map_ofNat]
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg2.toAlgHom yK17 =
        Point.some (W' := (Level17.E17Q⁄Kneg2).toAffine) w (-1 + 2 * w) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK17).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-2 : ℤ) : Kneg2) * w = -8 * w := by push_cast; ring
  have hy2 : 4 * ((-2 : ℤ) : Kneg2) * w *
      (2 * (-1 + 2 * w) + (Level17.curve17a1.a₁ : Kneg2) * w +
        (Level17.curve17a1.a₃ : Kneg2)) = 80 + 8 * w := by
    push_cast
    linear_combination (-40) * hw
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv Level17.curve17a1 (D := -2) (by norm_num) hw
          (Point.some w (-1 + 2 * w) hs) =
        Point.some (-8 * w) (80 + 8 * w) h2 :=
    ⟨_, (quadTwistEquiv_some Level17.curve17a1 (D := -2) (by norm_num) hw hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg2 ((quadTwist Level17.curve17a1 (-2))⁄ℚ) (equivM17 Pm17) =
        Point.some (-5 : Kneg2) (85 : Kneg2) h3 := by
    rw [equivM17_Pm17]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg2) nonsingular_equivM17_Pm17
    exact ⟨_, e3'.trans (some_eq_some (by simp) (by simp [map_ofNat]))⟩
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := 1) ?_ ?_ ?_
  · intro h
    exact hw0 (by linear_combination (1 / 16 : Kneg2) * h)
  · simp [Affine.negY, WeierstrassCurve.baseChange]; ring
  · simp [Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; ring
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, WeierstrassCurve.baseChange,
      WeierstrassCurve.b₂]; ring

/-! ## Torsion bound modulo `3` and infinite order of `Pm17` -/

theorem isElliptic_M17_zmod_three : (M17.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#M17(𝔽₃) = 4`. -/
theorem card_M17_zmod_three :
    Nat.card (M17.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have := isElliptic_M17_zmod_three
  rw [card_point_zmod]; decide +kernel

/-- The order of the rational torsion subgroup of `M17` divides `4`: reduction modulo `3` is
injective on `M17(ℚ)_tors`. -/
theorem card_torsion_M17_dvd_four :
    Nat.card (AddCommGroup.torsion (M17⁄ℚ).toAffine.Point) ∣ 4 := by
  classical
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))
  have hv : v.asIdeal = Ideal.span {(3 : ℤ)} := rfl
  have := M17.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [Δ_M17, hv, Ideal.mem_span_singleton]; norm_num)
  have hdvd := Point.card_torsion_dvd_card_reduction (W := (M17⁄ℚ).toAffine) v
    (fun p hp ↦ by rw [hv]; exact S48.natCast_notMem_span_three_pow p hp)
  rwa [M17.card_point_reduction_baseChange v 3 hv, card_M17_zmod_three] at hdvd

/-- **`Pm17 = (−3, 85)` has infinite order in `M17(ℚ)`**: every torsion point satisfies `4 • T = 0`,
whereas `2 • Pm17 = (601/100, −84099/1000)` has nonzero `y`-coordinate so `4 • Pm17 ≠ 0`. -/
theorem not_isOfFinAddOrder_Pm17 : ¬ IsOfFinAddOrder Pm17 := by
  intro hfin
  have hmem : Pm17 ∈ AddCommGroup.torsion (M17⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have hcard := card_nsmul_eq_zero' (x := (⟨Pm17, hmem⟩ : AddCommGroup.torsion (M17⁄ℚ).toAffine.Point))
  obtain ⟨k, hk⟩ := card_torsion_M17_dvd_four
  have h4sub : 4 • (⟨Pm17, hmem⟩ : AddCommGroup.torsion (M17⁄ℚ).toAffine.Point) = 0 := by
    rw [hk, mul_nsmul, hcard, smul_zero]
  have h4 : 4 • Pm17 = 0 := congrArg Subtype.val h4sub
  have h4' : 4 • Pm17 = 2 • (2 • Pm17) := by rw [smul_smul]; rfl
  rw [h4', two_nsmul_Pm17, two_nsmul] at h4
  have hy : (-84099 / 1000 : ℚ) ≠ (M17⁄ℚ).toAffine.negY (601 / 100 : ℚ) (-84099 / 1000 : ℚ) := by
    simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]
    norm_num
  rw [Point.add_self_of_Y_ne hy] at h4
  exact Point.some_ne_zero _ h4

/-! ## Explicit duplication height bounds for `M17` -/

theorem dupNum_M17 (a b : ℤ) :
    dupNum M17 a b = a ^ 4 + 88 * a ^ 2 * b ^ 2 - 56960 * a * b ^ 3 + 1936 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_M17 (a b : ℤ) :
    dupDen M17 a b = 4 * a ^ 3 * b - 176 * a * b ^ 3 + 28480 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **Duplication bounds for `M17`**: `ε = 2¹⁶ · 17⁴ = 5473632256`, `n₀ = 10`, `K = 58985`. -/
theorem dupBounds_M17 : DupBounds M17 5473632256 10 58985 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨5473632256 * a ^ 3 - 55137280 * a ^ 2 * b - 196243739648 * a * b ^ 2 +
          34643358167040 * b ^ 3,
        13784320 * a ^ 3 - 71358974720 * a ^ 2 * b + 69285503313920 * a * b ^ 2 -
          2354969852928 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b - 704 * b ^ 3,
        -3 * a ^ 3 - 220 * a * b ^ 2 + 192240 * b ^ 3, ?_⟩
    · rw [dupNum_M17, dupDen_M17]; push_cast; ring
    · rw [dupNum_M17, dupDen_M17]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_M17, dupDen_M17]
    push_cast
    rcases le_total a 0 with ha | ha
    · -- `a ≤ 0`: `10 F - a⁴ - b⁴ ≥ 0` in `s = -a ≥ 0, b > 0`
      obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      have key : 0 ≤ 19359 * b ^ 4 + 569600 * b ^ 3 * s + 880 * b ^ 2 * s ^ 2 + 9 * s ^ 4 := by
        positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
        (by norm_num))
      linarith
    · rcases le_total a (40 * b) with hab | hab
      · -- `0 ≤ a ≤ 40b`: `40⁴ (10 G - a⁴ - b⁴) ≥ 0` in `s = a, t = 40b - a`
        obtain ⟨t, ht⟩ : ∃ t, 40 * b = a + t := ⟨40 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 214399 * a ^ 4 + 3487996 * a ^ 3 * t + 1497594 * a ^ 2 * t ^ 2 +
            1068796 * a * t ^ 3 + 284799 * t ^ 4 := by positivity
        have hid : 40 ^ 4 * (10 * (4 * a ^ 3 * b - 176 * a * b ^ 3 + 28480 * b ^ 4) -
            a ^ 4 - b ^ 4) = 214399 * a ^ 4 + 3487996 * a ^ 3 * t + 1497594 * a ^ 2 * t ^ 2 +
            1068796 * a * t ^ 3 + 284799 * t ^ 4 := by
          obtain rfl : t = 40 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
          (by norm_num))
        linarith
      · -- `a ≥ 40b`: `10 F - a⁴ - b⁴ ≥ 0` in `s = a - 40b ≥ 0, b > 0`
        obtain ⟨s, rfl⟩ : ∃ s, a = s + 40 * b := ⟨a - 40 * b, by ring⟩
        have hs : 0 ≤ s := by linarith
        have key : 0 ≤ 1683359 * b ^ 4 + 1804800 * b ^ 3 * s + 87280 * b ^ 2 * s ^ 2 +
            1440 * b * s ^ 3 + 9 * s ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
  max_le a b := by
    rw [dupNum_M17, dupDen_M17]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## Integral points of `M17` with `|X| ≤ 5020` -/

private theorem sieve_M17 : sieve 0 (-44) 7120 [-20, -3, 48] (-20) 5041 = true := by decide +kernel

private theorem cubic_M17_neg {x : ℤ} (hx : x < -20) : cubic 0 (-44) 7120 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -21 - t := ⟨-21 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 0 (-44) 7120 (-21 - t) = -(t ^ 3 + 63 * t ^ 2 + 1279 * t + 1217) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- Every integral point `(X, y)` on `M17` with `|X| ≤ 5020` has `X ∈ {−20, −3, 48}`. -/
theorem intCast_mem_of_nonsingular_M17 {X : ℤ} {y : ℚ}
    (h : (M17⁄ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 5020) :
    X ∈ ([-20, -3, 48] : List ℤ) := by
  have hsq : IsSquare (cubic 0 (-44) 7120 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]
    push_cast at heq ⊢
    linear_combination -heq
  have hhi : X ≤ 5020 := (le_abs_self X).trans hB
  have hlo : -20 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_M17_neg (not_le.mp hlt)))
  exact sieve_sound sieve_M17 X hlo (by omega) hsq

/-! ## Non-divisibility of `Pm17` and `yK17` -/

/-- **`Pm17 = (−3, 85)` is not divisible by any `n ≥ 3` in `M17(ℚ)`.** -/
theorem nsmul_ne_Pm17 {n : ℕ} (hn : 3 ≤ n) (S : (M17⁄ℚ).toAffine.Point) : n • S ≠ Pm17 := by
  intro hS
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some M17 S nonsingular_Pm17 hS
  have hB : |X| ≤ 5020 := by
    by_contra hlt
    have h0 : (5020 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 5021 ≤ X.natAbs := by omega
    have hpow := dupBounds_M17.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    have hptS : ptHeight (Point.some (X : ℚ) y h) = max X.natAbs 1 := by
      simp [ptHeight, ratHeight_intCast]
    have hpt2P : ptHeight (2 • Pm17) = 601 := by
      rw [two_nsmul_Pm17, ptHeight]
      have hdiv := ratHeight_intCast_div 601 100 (by norm_num)
      norm_num at hdiv
      exact hdiv
    rw [hptS, hpt2P] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) (12 * 3 ^ 2)) hpow
    norm_num at h3
  have hmem := intCast_mem_of_nonsingular_M17 h hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hfin : ∀ k : ℤ, k ≠ 0 → k • Pm17 = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_Pm17 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = Pm17 := by rw [natCast_zsmul, hS]
  have h2T : (2 : ℤ) • T2_M17 = 0 := by
    rw [two_zsmul, ← two_nsmul, two_nsmul_T2_M17]
  rcases hmem with rfl | rfl | rfl
  · -- `X = -20`: `S = ±T2_M17`, so `2 • S = 0`, hence `2 • Pm17 = 0`
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((-20 : ℤ) : ℚ) y h) (Q := T2_M17) rfl with e | e
    · have h2P : (2 : ℤ) • Pm17 = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, h2T, zsmul_zero]
      exact hfin 2 (by norm_num) h2P
    · have h2P : (2 : ℤ) • Pm17 = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, zsmul_neg, h2T, neg_zero, zsmul_zero]
      exact hfin 2 (by norm_num) h2P
  · -- `X = -3`: `S = ±Pm17`
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((-3 : ℤ) : ℚ) y h) (Q := Pm17) rfl with e | e
    · rw [e] at hS'
      exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      exact hfin ((n : ℤ) + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])
  · -- `X = 48`: `S = ±(Pm17 + T2_M17)`, so `2 • S = ±(2 • Pm17)`
    have h2add : (2 : ℤ) • (Pm17 + T2_M17) = (2 : ℤ) • Pm17 := by
      rw [zsmul_add, h2T, add_zero]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((48 : ℤ) : ℚ) y h)
        (Q := Point.some ((48 : ℤ) : ℚ) ((-340 : ℤ) : ℚ) nonsingular_Pm17_add_T2) rfl with e | e
    · rw [← Pm17_add_T2] at e
      have h2eq : (2 * (n : ℤ)) • Pm17 = (2 : ℤ) • Pm17 := by
        calc (2 * (n : ℤ)) • Pm17 = (n : ℤ) • ((2 : ℤ) • Pm17) := by rw [mul_comm, mul_zsmul]
          _ = (n : ℤ) • ((2 : ℤ) • (Pm17 + T2_M17)) := by rw [h2add]
          _ = (2 : ℤ) • ((n : ℤ) • (Pm17 + T2_M17)) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
          _ = (2 : ℤ) • Pm17 := by rw [← e, hS']
      exact hfin (2 * (n : ℤ) - 2) (by omega) (by rw [sub_zsmul, h2eq, add_neg_cancel])
    · rw [← Pm17_add_T2] at e
      have h2eq : -((2 * (n : ℤ)) • Pm17) = (2 : ℤ) • Pm17 := by
        calc -((2 * (n : ℤ)) • Pm17) = -((n : ℤ) • ((2 : ℤ) • Pm17)) := by rw [mul_comm, mul_zsmul]
          _ = -((n : ℤ) • ((2 : ℤ) • (Pm17 + T2_M17))) := by rw [h2add]
          _ = -((2 : ℤ) • ((n : ℤ) • (Pm17 + T2_M17))) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
          _ = (2 : ℤ) • ((n : ℤ) • (-(Pm17 + T2_M17))) := by rw [zsmul_neg, zsmul_neg]
          _ = (2 : ℤ) • Pm17 := by rw [← e, hS']
      exact hfin (2 * (n : ℤ) + 2) (by omega)
        (by rw [add_zsmul, neg_eq_iff_eq_neg.mp h2eq, neg_add_cancel])

private theorem nonsingular_Pm17_zmod_three :
    (M17.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular
      ((-3 : ℤ) : ZMod 3) ((85 : ℤ) : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- **`Pm17 = (−3, 85)` is not divisible by `2` in `M17(ℚ)`**: `#M17(𝔽₃) = 4 = 2 · 2` and
`2 • (Pm17 mod 3) ≠ 0`. -/
theorem two_nsmul_ne_Pm17 (S : (M17⁄ℚ).toAffine.Point) : 2 • S ≠ Pm17 :=
  nsmul_ne_some_of_card M17 3 (by rw [Δ_M17]; norm_num)
    nonsingular_Pm17 nonsingular_Pm17_zmod_three (p := 2) (m := 2)
    (by rw [card_M17_zmod_three]) (by
      have hy : (((85 : ℤ) : ZMod 3) ≠
          (M17.map (Int.castRingHom (ZMod 3))).toAffine.negY ((-3 : ℤ) : ZMod 3)
            ((85 : ℤ) : ZMod 3)) := by
        simp only [Affine.negY, map_a₁, map_a₃]
        decide
      rw [two_nsmul, Point.add_self_of_Y_ne hy]
      exact Point.some_ne_zero _) S

/-- **Non-divisibility of `yK17` at `p = 2`**: `yK17 ∉ 2 · (E17Q⁄Kneg2)(Kneg2)`. -/
theorem yK17_not_mem_two_nsmul (Q : (Level17.E17Q⁄Kneg2).toAffine.Point) : 2 • Q ≠ yK17 :=
  ne_nsmul_of_twistEquiv_sub Level17.curve17a1 (D := -2) (by norm_num) omega_sq_neg2_int_17
    galConjKneg2_ne_one_17 galConjKneg2_omega_17 quadTwistEquiv_yK17_sub
    (ne_nsmul_of_addEquiv equivM17 two_nsmul_ne_Pm17) Q

/-- **Kolyvagin `(h5)` for `17a1` over `Kneg2 = ℚ(√−2)` at every odd prime `p`**:
`yK17 ∉ p · (E17Q⁄Kneg2)(Kneg2)`. -/
theorem yK17_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (Level17.E17Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK17 :=
  ne_nsmul_of_twistEquiv_sub Level17.curve17a1 (D := -2) (by norm_num) omega_sq_neg2_int_17
    galConjKneg2_ne_one_17 galConjKneg2_omega_17 quadTwistEquiv_yK17_sub
    (ne_nsmul_of_addEquiv equivM17 (nsmul_ne_Pm17 (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))) Q

/-- **Non-divisibility of `yK17` at EVERY prime `p` (including `p = 2`)**. -/
theorem yK17_not_mem_prime_nsmul {p : ℕ} (hp : p.Prime)
    (Q : (Level17.E17Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK17 := by
  by_cases hp2 : p = 2
  · subst hp2; exact yK17_not_mem_two_nsmul Q
  · exact yK17_not_mem_nsmul hp hp2 Q

end TauTrack.HeegnerBridge.Instances
