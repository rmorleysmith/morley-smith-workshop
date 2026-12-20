/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.BasePoint73
public import TauTrack.HeegnerBridge.BaseOne.QuadTwist
public import TauTrack.Index11.HeightBoundFields
public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.IntegralPoints
public import TauTrack.Index11.MinusPartFields
public import TauTrack.Index11.Saturation
public import TauTrack.S48.Torsion11

/-!
# Kolyvagin non-divisibility `(h5)` for `73a1` over `Kneg2 = ℚ(√−2)` at every odd prime

Establishes Kolyvagin's hypothesis `(h5)` for the class-number-one CM Heegner base point
`yK73 = ((1 + 3ω)/2, (−2 + 3ω)/4) ∈ (E73Q⁄Kneg2)(Kneg2)` at **every odd prime `p`**:

  `yK73_not_mem_nsmul : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK73`.

## Proof summary

1. **Minimal twist model** `M73 : y² = x³ + 244 x + 1040` (`Δ = −2¹⁸ · 73² = −1396965376`),
   isomorphic over `ℚ` to `quadTwist curve73a1 (−2)` via `(X, Y) ↦ (X − 2, Y)`.
2. **Minus part**: `quadTwistEquiv (yK73 − galConjKneg2 • yK73)` equals the base change of
   `equivM73 (G73 + T2_M73)`, where `G73 = (32, 204)` and `T2_M73 = (−4, 0)` has order `2`.
3. **Infinite order**: `#M73(𝔽₃) = 4` gives `#M73(ℚ)_tors ∣ 4`, so every torsion point satisfies
   `4 • T = 0`. Since `2 • G73 = (21385/10404, 41782715/1061208)` has nonzero `y`-coordinate,
   `4 • G73 ≠ 0`, hence `¬ IsOfFinAddOrder G73`.
4. **Height bound + sieve (`n ≥ 3`)**: `DupBounds M73 349241344 7 68345` + `IntegralDescent` show
   that any `S ∈ M73(ℚ)` with `n • S = G73` (`n ≥ 3`) is integral with `|x(S)| ≤ 1969`. The
   quadratic-residue sieve on `[-4, 1969]` (split into two 1000-element blocks) leaves only
   `x ∈ {−4, 32}`, so `S ∈ {T2_M73, ±G73}`, contradicting `¬ IsOfFinAddOrder G73`.
5. **Transfer to `G73 + T2_M73` and `yK73`**: for odd `p`, `p • T2_M73 = T2_M73`, so
   `p • S = G73 + T2_M73` implies `p • (S + T2_M73) = G73`, contradiction; `ne_nsmul_of_twistEquiv_sub`
   yields `p • Q ≠ yK73` for every odd prime `p`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra IsDedekindDomain
open TauTrack.Kolyvagin TauTrack.Index11
open TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances

namespace TauTrack.Level73

attribute [local instance] TauTrack.Index11.fact_neg2

private theorem fact_prime_three_73 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
attribute [local instance] fact_prime_three_73

/-! ## Minimal model `M73` of the `(−2)`-twist of `73a1` -/

/-- Minimal integral model of the quadratic twist of `73a1` by `−2`:
`y² = x³ + 244 x + 1040` (`Δ = −2¹⁸ · 73² = −1396965376`). -/
abbrev M73 : WeierstrassCurve ℤ := ⟨0, 0, 0, 244, 1040⟩

theorem Δ_M73 : M73.Δ = -1396965376 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_M73 : (M73⁄ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_M73]
  exact IsUnit.mk0 _ (by norm_num)

/-- The change of variables `(X, Y) ↦ (X − 2, Y)` carries `M73` to `quadTwist curve73a1 (−2)`. -/
theorem changeM73_smul :
    (⟨1, -2, 0, 0⟩ : VariableChange ℚ) • ((quadTwist curve73a1 (-2))⁄ℚ) = (M73⁄ℚ) := by
  ext <;>
    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

/-- Group isomorphism `M73(ℚ) ≃+ (quadTwist curve73a1 (−2))(ℚ)`, `(X, Y) ↦ (X − 2, Y)`. -/
noncomputable def equivM73 :
    (M73⁄ℚ).toAffine.Point ≃+ ((quadTwist curve73a1 (-2))⁄ℚ).toAffine.Point :=
  modelEquiv _ changeM73_smul

/-! ## Points `G73 = (32, 204)`, `T2_M73 = (−4, 0)`, `2 • G73`, and `G73 + T2_M73` -/

theorem nonsingular_G73 : (M73⁄ℚ).toAffine.Nonsingular ((32 : ℤ) : ℚ) ((204 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Generator `G73 = (32, 204) ∈ M73(ℚ)`. -/
def G73_pt : (M73⁄ℚ).toAffine.Point := .some ((32 : ℤ) : ℚ) ((204 : ℤ) : ℚ) nonsingular_G73

theorem nonsingular_T2_M73 : (M73⁄ℚ).toAffine.Nonsingular ((-4 : ℤ) : ℚ) ((0 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- Rational 2-torsion point `T2_M73 = (−4, 0) ∈ M73(ℚ)`. -/
def T2_M73 : (M73⁄ℚ).toAffine.Point := .some ((-4 : ℤ) : ℚ) ((0 : ℤ) : ℚ) nonsingular_T2_M73

theorem nonsingular_two_G73 :
    (M73⁄ℚ).toAffine.Nonsingular (21385 / 10404 : ℚ) (41782715 / 1061208 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

theorem nonsingular_G73_add_T2 :
    (M73⁄ℚ).toAffine.Nonsingular (37 / 9 : ℚ) (-1241 / 27 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **`2 • T2_M73 = 0`** on `M73`. -/
theorem two_nsmul_T2_M73 : 2 • T2_M73 = 0 := by
  rw [two_nsmul, T2_M73, Point.add_self_of_Y_eq (by simp [Affine.negY, WeierstrassCurve.baseChange])]

/-- **`2 • G73_pt = (21385/10404, 41782715/1061208)`** on `M73`. -/
theorem two_nsmul_G73 :
    2 • G73_pt = .some (21385 / 10404 : ℚ) (41782715 / 1061208 : ℚ) nonsingular_two_G73 := by
  refine two_nsmul_some nonsingular_G73 nonsingular_two_G73 (ℓ := 829 / 102) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

/-- **`G73_pt + T2_M73 = (37/9, −1241/27)`** on `M73`. -/
theorem G73_add_T2 :
    G73_pt + T2_M73 = .some (37 / 9 : ℚ) (-1241 / 27 : ℚ) nonsingular_G73_add_T2 := by
  refine some_add_some nonsingular_G73 nonsingular_T2_M73 nonsingular_G73_add_T2 (ℓ := 17 / 3)
    (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃]
    norm_num

private theorem nonsingular_equivM73_Pmin :
    ((quadTwist curve73a1 (-2))⁄ℚ).toAffine.Nonsingular (19 / 9 : ℚ) (-1241 / 27 : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem equivM73_G73_add_T2 :
    equivM73 (G73_pt + T2_M73) = .some (19 / 9 : ℚ) (-1241 / 27 : ℚ) nonsingular_equivM73_Pmin := by
  rw [G73_add_T2]
  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeM73_smul nonsingular_G73_add_T2
  refine he.trans (some_eq_some ?_ ?_)
  · simp; norm_num
  · simp

/-! ## Identification of the minus part of `yK73` -/

private theorem galConjKneg2_omega_73 :
    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by
  ext <;> simp [galConjKneg2]

private theorem galConjKneg2_ne_one_73 : galConjKneg2 ≠ 1 := by
  intro h
  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by
    rw [h]; rfl
  rw [galConjKneg2_omega_73] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp at him
  norm_num at him

private theorem omega_sq_neg2_int_73 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast
  exact omega_sq_neg2

/-- **`quadTwistEquiv (yK73 − galConjKneg2 • yK73)` equals the base change of
`equivM73 (G73_pt + T2_M73)`**. -/
theorem quadTwistEquiv_yK73_sub :
    quadTwistEquiv curve73a1 (D := -2) (by norm_num) omega_sq_neg2_int_73
        (yK73 - Affine.Point.map galConjKneg2.toAlgHom yK73) =
      bcRat Kneg2 ((quadTwist curve73a1 (-2))⁄ℚ) (equivM73 (G73_pt + T2_M73)) := by
  have hx1 : 4 * ((-2 : ℤ) : Kneg2) * (⟨1 / 2, 3 / 2⟩ : Kneg2) = ⟨-4, -12⟩ := by
    ext
    · simp
    · simp; norm_num
  have hy1 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨-1 / 2, 3 / 4⟩ : Kneg2) + (curve73a1.a₁ : Kneg2) * (⟨1 / 2, 3 / 2⟩ : Kneg2) +
        (curve73a1.a₃ : Kneg2)) = ⟨48, 4⟩ := by
    ext <;> (simp; norm_num)
  obtain ⟨h1, e1⟩ : ∃ h1,
      quadTwistEquiv curve73a1 (D := -2) (by norm_num) omega_sq_neg2_int_73 yK73 =
        Point.some (⟨-4, -12⟩ : Kneg2) (⟨48, 4⟩ : Kneg2) h1 :=
    ⟨_, (quadTwistEquiv_some curve73a1 (D := -2) (by norm_num) omega_sq_neg2_int_73
      nonsingular_yK73).trans (some_eq_some hx1 hy1)⟩
  have hxs : galConjKneg2.toAlgHom (⟨1 / 2, 3 / 2⟩ : Kneg2) = ⟨1 / 2, -3 / 2⟩ := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  have hys : galConjKneg2.toAlgHom (⟨-1 / 2, 3 / 4⟩ : Kneg2) = ⟨-1 / 2, -3 / 4⟩ := by
    ext
    · simp [galConjKneg2]
    · simp [galConjKneg2]; norm_num
  obtain ⟨hs, es⟩ : ∃ hs,
      Affine.Point.map galConjKneg2.toAlgHom yK73 =
        Point.some (W' := (E73Q⁄Kneg2).toAffine) (⟨1 / 2, -3 / 2⟩ : Kneg2)
          (⟨-1 / 2, -3 / 4⟩ : Kneg2) hs :=
    ⟨_, (Affine.Point.map_some _ nonsingular_yK73).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-2 : ℤ) : Kneg2) * (⟨1 / 2, -3 / 2⟩ : Kneg2) = ⟨-4, 12⟩ := by
    ext
    · simp
    · simp; norm_num
  have hy2 : 4 * ((-2 : ℤ) : Kneg2) * (QuadraticAlgebra.omega : Kneg2) *
      (2 * (⟨-1 / 2, -3 / 4⟩ : Kneg2) + (curve73a1.a₁ : Kneg2) * (⟨1 / 2, -3 / 2⟩ : Kneg2) +
        (curve73a1.a₃ : Kneg2)) = ⟨-48, 4⟩ := by
    ext <;> (simp; norm_num)
  obtain ⟨h2, e2⟩ : ∃ h2,
      quadTwistEquiv curve73a1 (D := -2) (by norm_num) omega_sq_neg2_int_73
          (Point.some (⟨1 / 2, -3 / 2⟩ : Kneg2) (⟨-1 / 2, -3 / 4⟩ : Kneg2) hs) =
        Point.some (⟨-4, 12⟩ : Kneg2) (⟨-48, 4⟩ : Kneg2) h2 :=
    ⟨_, (quadTwistEquiv_some curve73a1 (D := -2) (by norm_num) omega_sq_neg2_int_73 hs).trans
      (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ : ∃ h3,
      bcRat Kneg2 ((quadTwist curve73a1 (-2))⁄ℚ) (equivM73 (G73_pt + T2_M73)) =
        Point.some (⟨19 / 9, 0⟩ : Kneg2) (⟨-1241 / 27, 0⟩ : Kneg2) h3 := by
    rw [equivM73_G73_add_T2]
    obtain ⟨h3', e3'⟩ := bcK_some (K := Kneg2) nonsingular_equivM73_Pmin
    refine ⟨_, e3'.trans (some_eq_some ?_ ?_)⟩
    · ext
      · simp; norm_num [QuadraticAlgebra.norm_def]
      · simp
    · ext
      · simp; norm_num [QuadraticAlgebra.norm_def]
      · simp
  rw [map_sub, e1, es, e2, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := ⟨-1 / 3, 0⟩) ?_ ?_ ?_
  · intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him
    norm_num at him
  · ext
    · simp [Affine.negY, WeierstrassCurve.baseChange]
    · simp [Affine.negY, WeierstrassCurve.baseChange]; norm_num [QuadraticAlgebra.norm_def]
  · ext <;> simp [Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.b₂] <;>
      norm_num [QuadraticAlgebra.norm_def]
  · ext <;> simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.b₂] <;>
      norm_num [QuadraticAlgebra.norm_def]

/-! ## Infinite order of `G73_pt` via reduction modulo `3` (`#M73(𝔽₃) = 4`) -/

private theorem equation_M73_zmod_iff (p : ℕ) (x y : ZMod p) :
    (M73.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 244 * x + 1040 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_M73_zmod (p : ℕ) [Fact p.Prime]
    [(M73.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (M73.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 244 * xy.1 + 1040} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 = xy.1 ^ 3 + 244 * xy.1 + 1040)
      fun xy ↦ equation_M73_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

theorem isElliptic_M73_zmod_three : (M73.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#M73(𝔽₃) = 4`. -/
theorem card_M73_zmod_three :
    Nat.card (M73.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have := isElliptic_M73_zmod_three
  rw [card_point_M73_zmod]; decide +kernel

theorem card_torsion_M73_dvd_four :
    Nat.card (AddCommGroup.torsion (M73⁄ℚ).toAffine.Point) ∣ 4 := by
  classical
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))
  have hv : v.asIdeal = Ideal.span {(3 : ℤ)} := rfl
  have := M73.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [Δ_M73, hv, Ideal.mem_span_singleton]; norm_num)
  have hdvd := Point.card_torsion_dvd_card_reduction (W := (M73⁄ℚ).toAffine) v
    (fun p hp ↦ by rw [hv]; exact TauTrack.S48.natCast_notMem_span_three_pow p hp)
  rwa [M73.card_point_reduction_baseChange v 3 hv, card_M73_zmod_three] at hdvd

/-- **`G73_pt = (32, 204)` has infinite order in `M73(ℚ)`**: every torsion point satisfies
`4 • T = 0`, whereas `2 • G73_pt = (21385/10404, 41782715/1061208)` has nonzero `y`-coordinate. -/
theorem not_isOfFinAddOrder_G73 : ¬ IsOfFinAddOrder G73_pt := by
  intro hfin
  have hmem : G73_pt ∈ AddCommGroup.torsion (M73⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have hcard := card_nsmul_eq_zero' (x := (⟨G73_pt, hmem⟩ : AddCommGroup.torsion (M73⁄ℚ).toAffine.Point))
  obtain ⟨k, hk⟩ := card_torsion_M73_dvd_four
  have h4sub : 4 • (⟨G73_pt, hmem⟩ : AddCommGroup.torsion (M73⁄ℚ).toAffine.Point) = 0 := by
    rw [hk, mul_nsmul, hcard, smul_zero]
  have h4 : 4 • G73_pt = 0 := congrArg Subtype.val h4sub
  have h4' : 4 • G73_pt = 2 • (2 • G73_pt) := by rw [smul_smul]; rfl
  rw [h4', two_nsmul_G73, two_nsmul] at h4
  have hy : (41782715 / 1061208 : ℚ) ≠
      (M73⁄ℚ).toAffine.negY (21385 / 10404 : ℚ) (41782715 / 1061208 : ℚ) := by
    simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]
    norm_num
  rw [Point.add_self_of_Y_ne hy] at h4
  exact Point.some_ne_zero _ h4

/-! ## Explicit duplication height bounds for `M73` -/

theorem dupNum_M73 (a b : ℤ) :
    dupNum M73 a b = a ^ 4 - 488 * a ^ 2 * b ^ 2 - 8320 * a * b ^ 3 + 59536 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_M73 (a b : ℤ) :
    dupDen M73 a b = 4 * a ^ 3 * b + 976 * a * b ^ 3 + 4160 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **Duplication bounds for `M73`**: `ε = 2¹⁶ · 73² = 349241344`, `n₀ = 7`, `K = 68345`. -/
theorem dupBounds_M73 : DupBounds M73 349241344 7 68345 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨349241344 * a ^ 3 - 247669760 * a ^ 2 * b + 65758538752 * a * b ^ 2 +
          289281208320 * b ^ 3,
        61917440 * a ^ 3 + 26167809280 * a ^ 2 * b + 608778127360 * a * b ^ 2 -
          4140059139072 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b + 3904 * b ^ 3,
        -3 * a ^ 3 + 1220 * a * b ^ 2 + 28080 * b ^ 3, ?_⟩
    · rw [dupNum_M73, dupDen_M73]; push_cast; ring
    · rw [dupNum_M73, dupDen_M73]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_M73, dupDen_M73]
    push_cast
    rcases le_total a 0 with ha | ha
    · obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      rcases le_total s (20 * b) with hsb | hsb
      · obtain ⟨t, ht⟩ : ∃ t, 20 * b = s + t := ⟨20 * b - s, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 1175151 * s ^ 4 + 2428604 * s ^ 3 * t + 4628506 * s ^ 2 * t ^ 2 +
            2831804 * s * t ^ 3 + 416751 * t ^ 4 := by positivity
        have hid : 20 ^ 4 * (7 * ((-s) ^ 4 - 488 * (-s) ^ 2 * b ^ 2 - 8320 * (-s) * b ^ 3 +
            59536 * b ^ 4) - (-s) ^ 4 - b ^ 4) =
            1175151 * s ^ 4 + 2428604 * s ^ 3 * t + 4628506 * s ^ 2 * t ^ 2 +
            2831804 * s * t ^ 3 + 416751 * t ^ 4 := by
          obtain rfl : t = 20 * b - s := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
      · obtain ⟨u, rfl⟩ : ∃ u, s = u + 20 * b := ⟨s - 20 * b, by ring⟩
        have hu : 0 ≤ u := by linarith
        have key : 0 ≤ 6 * u ^ 4 + 480 * u ^ 3 * b + 10984 * u ^ 2 * b ^ 2 +
            113600 * u * b ^ 3 + 1175151 * b ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
    · rcases le_total a (30 * b) with hab | hab
      · obtain ⟨t, ht⟩ : ∃ t, 30 * b = a + t := ⟨30 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 180079 * a ^ 4 + 1487356 * a ^ 3 * t + 789594 * a ^ 2 * t ^ 2 +
            321436 * a * t ^ 3 + 29119 * t ^ 4 := by positivity
        have hid : 30 ^ 4 * (7 * (4 * a ^ 3 * b + 976 * a * b ^ 3 + 4160 * b ^ 4) -
            a ^ 4 - b ^ 4) =
            180079 * a ^ 4 + 1487356 * a ^ 3 * t + 789594 * a ^ 2 * t ^ 2 +
            321436 * a * t ^ 3 + 29119 * t ^ 4 := by
          obtain rfl : t = 30 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
          (by norm_num))
        linarith
      · obtain ⟨s, rfl⟩ : ∃ s, a = s + 30 * b := ⟨a - 30 * b, by ring⟩
        have hs : 0 ≤ s := by linarith
        have key : 0 ≤ 6 * s ^ 4 + 720 * s ^ 3 * b + 28984 * s ^ 2 * b ^ 2 +
            384800 * s * b ^ 3 + 455151 * b ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
  max_le a b := by
    rw [dupNum_M73, dupDen_M73]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ## Integral points of `M73` with `|X| ≤ 1969` -/

private theorem sieve_M73_0 : sieve 0 244 1040 [-4, 32] (-4) 1000 = true := by decide +kernel
private theorem sieve_M73_1 : sieve 0 244 1040 [-4, 32] 996 980 = true := by decide +kernel

private theorem cubic_M73_neg {x : ℤ} (hx : x < -4) : cubic 0 244 1040 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -5 - t := ⟨-5 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 0 244 1040 (-5 - t) = -(t ^ 3 + 15 * t ^ 2 + 319 * t + 305) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- Every integral point `(X, y)` on `M73` with `|X| ≤ 1969` has `X = −4` or `X = 32`. -/
theorem intCast_mem_of_nonsingular_M73 {X : ℤ} {y : ℚ}
    (h : (M73⁄ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 1969) :
    X ∈ ([-4, 32] : List ℤ) := by
  have hsq : IsSquare (cubic 0 244 1040 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]
    push_cast at heq ⊢
    linear_combination -heq
  have hhi : X ≤ 1969 := (le_abs_self X).trans hB
  have hlo : -4 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_M73_neg (not_le.mp hlt)))
  rcases lt_or_ge X 996 with h0 | h0
  · exact sieve_sound sieve_M73_0 X hlo (by omega) hsq
  · exact sieve_sound sieve_M73_1 X h0 (by omega) hsq

/-! ## Non-divisibility of `G73_pt`, `G73_pt + T2_M73`, and `yK73` -/

/-- **`G73_pt = (32, 204)` is not divisible by any `n ≥ 3` in `M73(ℚ)`.** -/
theorem nsmul_ne_G73 {n : ℕ} (hn : 3 ≤ n) (S : (M73⁄ℚ).toAffine.Point) : n • S ≠ G73_pt := by
  intro hS
  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some M73 S nonsingular_G73 hS
  have hB : |X| ≤ 1969 := by
    by_contra hlt
    have h0 : (1969 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 1970 ≤ X.natAbs := by omega
    have hpow := dupBounds_M73.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS
    have hptS : ptHeight (Point.some (X : ℚ) y h) = max X.natAbs 1 := by
      simp [ptHeight, ratHeight_intCast]
    have hpt2G : ptHeight (2 • G73_pt) = 21385 := by
      rw [two_nsmul_G73, ptHeight]
      have hdiv := ratHeight_intCast_div 21385 10404 (by norm_num)
      norm_num at hdiv
      exact hdiv
    rw [hptS, hpt2G] at hpow
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) (12 * 3 ^ 2)) hpow
    norm_num at h3
  have hmem := intCast_mem_of_nonsingular_M73 h hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hfin : ∀ k : ℤ, k ≠ 0 → k • G73_pt = 0 → False := fun k hk h0 ↦
    not_isOfFinAddOrder_G73 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G73_pt := by rw [natCast_zsmul, hS]
  have h2T : (2 : ℤ) • T2_M73 = 0 := by
    rw [two_zsmul, ← two_nsmul, two_nsmul_T2_M73]
  rcases hmem with rfl | rfl
  · rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((-4 : ℤ) : ℚ) y h) (Q := T2_M73) rfl with e | e
    · have h2G : (2 : ℤ) • G73_pt = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, h2T, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
    · have h2G : (2 : ℤ) • G73_pt = 0 := by
        rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, zsmul_neg, h2T, neg_zero, zsmul_zero]
      exact hfin 2 (by norm_num) h2G
  · rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some ((32 : ℤ) : ℚ) y h) (Q := G73_pt) rfl with e | e
    · rw [e] at hS'
      exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])
    · rw [e, zsmul_neg] at hS'
      exact hfin ((n : ℤ) + 1) (by omega)
        (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])

/-- **Kolyvagin `(h5)` for `73a1` over `Kneg2 = ℚ(√−2)` at every odd prime `p`**:
`yK73 ∉ p · (E73Q⁄Kneg2)(Kneg2)`. -/
theorem yK73_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (E73Q⁄Kneg2).toAffine.Point) : p • Q ≠ yK73 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  obtain ⟨k, hk⟩ : Odd p := hp.odd_of_ne_two hp2
  have hpT : p • T2_M73 = T2_M73 := by
    rw [hk, add_nsmul, mul_nsmul, two_nsmul_T2_M73, nsmul_zero, zero_add, one_nsmul]
  have hPm : ∀ S : (M73⁄ℚ).toAffine.Point, p • S ≠ G73_pt + T2_M73 := by
    intro S hS
    apply nsmul_ne_G73 hp3 (S + T2_M73)
    rw [nsmul_add, hS, hpT, add_assoc, ← two_nsmul, two_nsmul_T2_M73, add_zero]
  exact ne_nsmul_of_twistEquiv_sub curve73a1 (D := -2) (by norm_num) omega_sq_neg2_int_73
    galConjKneg2_ne_one_73 galConjKneg2_omega_73 quadTwistEquiv_yK73_sub
    (ne_nsmul_of_addEquiv equivM73 hPm) Q

end TauTrack.Level73
