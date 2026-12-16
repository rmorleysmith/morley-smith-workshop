/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.RankLower
import TauTrack.RankTwoTwist.PairRule

/-!
# The twist `19a1 ⊗ χ₋₈₃`: the curve, two points, no torsion, rank at least two

`E : y² + y = x³ + x² − 64297x + 6654710` (`curveE`, Cremona's minimal model), of discriminant
`−19³ · 83⁶` and conductor `130891 = 19 · 83²`, is the quadratic twist of
`19a1 : y² + y = x³ + x² − 9x − 15` by `χ₋₈₃` (`Twist.lean`). Under `X = 4x + 112`, `Y = 8y + 4`
it becomes `W : Y² = X³ − 332X² − 992016X + 539766928` (`curveW`), where
`X³ − 332X² − 992016X + 539766928 = 166³ g(X/166)`, `g = X³ − 2X² − 36X + 118`.

* `torsion_WQ_eq_bot`: **`W(ℚ)` is torsion-free.** `#W(𝔽₃) = 6` and `#W(𝔽₄₃) = 43`, counted by
  the kernel; `3 · 6` and `43 · 43` are coprime.
* `linearIndependent_pointsW`: **the points `P₁ = (−664, 27556)` and `P₂ = (581, 6889)` of `W`**
  (the points `(−194, 3444)` and `(469/4, 6885/8)` of `E`) **are linearly independent over `ℤ`.**
  Two parity functionals (`S51.even_sum_mul_of_sum_zsmul_eq_zero`): modulo 13 (`#W(𝔽₁₃) = 10`),
  `5P₁ = 0` and `5P₂ = (11, 0)`, so `a₂` is even in a relation `a₁P₁ + a₂P₂ = 0`; modulo 23
  (`#W(𝔽₂₃) = 12`), `6P₁ = 6P₂ = (16, 0)`, so `a₁ + a₂` is even.
* `two_le_finrank_point_WQ`: **`2 ≤ rank W(ℚ)`**.

The template is `RankTwoTwist/Curve.lean` (`19a1 ⊗ χ₋₂₃`); the certificates are recomputed by
`scripts/numerics/rank_two_twist/gen_pair.py`. The curve and its generators are in J. Cremona's
tables; the central zero of its `L`-function comes from B. Gross's formula (1987).
-/

open WeierstrassCurve Affine

namespace TauTrack.RankTwoTwist.P19m83

open TauTrack.S51 TauTrack.RankTwoTwist.Rule

/-- The curve `19a1 ⊗ χ₋₈₃`, `y² + y = x³ + x² − 64297x + 6654710` (Cremona's minimal model). -/
abbrev curveE : WeierstrassCurve ℤ := ⟨0, 1, 1, -64297, 6654710⟩

/-- The curve over `ℚ`. -/
abbrev EQ : WeierstrassCurve ℚ := curveE.baseChange ℚ

/-- The discriminant is `−19³ · 83⁶`. -/
theorem Δ_curveE : curveE.Δ = -2242484020937971 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveE_eq : curveE.Δ = -(19 ^ 3 * 83 ^ 6) := by
  rw [Δ_curveE]
  norm_num

/-- `c₄ = 2⁶ · 7 · 83²`. -/
theorem c₄_curveE : curveE.c₄ = 3086272 := by
  simp [c₄, b₂, b₄]

/-- The model `W : Y² = X³ − 332X² − 992016X + 539766928`, integral. -/
abbrev curveW : WeierstrassCurve ℤ := ⟨0, -332, 0, -992016, 539766928⟩

/-- `W` over `ℚ`. -/
abbrev WQ : WeierstrassCurve ℚ := curveW.baseChange ℚ

/-- The discriminant of `W` is `−2¹² · 19³ · 83⁶`. -/
theorem Δ_curveW : curveW.Δ = -9185214549761929216 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- Over any commutative ring, the affine points of `W` are the solutions of
`Y² = X³ − 332X² − 992016X + 539766928`. -/
theorem equation_curveW_iff {R : Type*} [CommRing R] (x y : R) :
    (curveW.baseChange R).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 332 * x ^ 2 - 992016 * x + 539766928 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `W` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveW {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveW.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveW, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-9185214549761929216 : ℚ) (by norm_num)).map _

/-! ### The two points -/

/-- The `X`-coordinates of `P₁ = (−664, 27556)` and `P₂ = (581, 6889)`. -/
def XW : Fin 2 → ℤ := ![-664, 581]

/-- The `Y`-coordinates of `P₁ = (−664, 27556)` and `P₂ = (581, 6889)`. -/
def YW : Fin 2 → ℤ := ![27556, 6889]

/-- `(−664, 27556)` and `(581, 6889)` are points of `W`. -/
theorem nonsingular_pointsW (i : Fin 2) :
    WQ.toAffine.Nonsingular (XW i : ℚ) (YW i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [equation_curveW_iff]
  fin_cases i <;> norm_num [XW, YW]

/-- The rational points `P₁ = (−664, 27556)` and `P₂ = (581, 6889)` of `W`. -/
def pointsW (i : Fin 2) : WQ.toAffine.Point :=
  .some _ _ (nonsingular_pointsW i)

/-! ### Torsion: the counts modulo 3 and 43 -/

private instance prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

private instance prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

private instance prime_twentythree : Fact (Nat.Prime 23) := ⟨by norm_num⟩

private instance prime_fortythree : Fact (Nat.Prime 43) := ⟨by norm_num⟩

theorem not_three_dvd_Δ_curveW : ¬ ((3 : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

theorem not_fortythree_dvd_Δ_curveW : ¬ ((43 : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

private instance ellipticW_zmod_three : (curveW.map (Int.castRingHom (ZMod 3))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW 3 not_three_dvd_Δ_curveW

private instance ellipticW_zmod_fortythree :
    (curveW.map (Int.castRingHom (ZMod 43))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW 43 not_fortythree_dvd_Δ_curveW

/-- `W` has 6 points over `𝔽₃`, including the point at infinity. -/
theorem card_point_curveW_zmod_three :
    Nat.card (curveW.map (Int.castRingHom (ZMod 3))).toAffine.Point = 6 := by
  rw [card_point_map_eq_card]
  decide +kernel

/-- `W` has 43 points over `𝔽₄₃`, including the point at infinity. -/
theorem card_point_curveW_zmod_fortythree :
    Nat.card (curveW.map (Int.castRingHom (ZMod 43))).toAffine.Point = 43 := by
  rw [card_point_map_eq_card]
  decide +kernel

/-- **The rational torsion of `W` is trivial.** -/
theorem torsion_WQ_eq_bot : AddCommGroup.torsion WQ.toAffine.Point = ⊥ :=
  torsion_eq_bot_of_coprime curveW not_three_dvd_Δ_curveW not_fortythree_dvd_Δ_curveW
    card_point_curveW_zmod_three card_point_curveW_zmod_fortythree (by norm_num)

/-! ### The certificate modulo 13 -/

private theorem nonsingularW_zmod_thirteen (i : Fin 2) :
    (curveW.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular (XW i : ZMod 13)
      (YW i : ZMod 13) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_thirteen :
    (curveW.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular 11 0 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 13: `5P₁ = 0` and `5P₂ = (11, 0)`. -/
private theorem certW_thirteen (i : Fin 2) :
    5 • (Point.some _ _ (nonsingularW_zmod_thirteen i) :
        (curveW.map (Int.castRingHom (ZMod 13))).toAffine.Point) =
      (![0, 1] : Fin 2 → ℕ) i • Point.some 11 0 nonsingularW_T_thirteen := by
  fin_cases i <;> decide +kernel

/-- Modulo 13, `(11, 0)` has order 2. -/
private theorem two_nsmulW_T_thirteen : 2 • Point.some 11 0 nonsingularW_T_thirteen = 0 := by
  decide +kernel

/-! ### The certificate modulo 23 -/

private theorem nonsingularW_zmod_twentythree (i : Fin 2) :
    (curveW.map (Int.castRingHom (ZMod 23))).toAffine.Nonsingular (XW i : ZMod 23)
      (YW i : ZMod 23) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_twentythree :
    (curveW.map (Int.castRingHom (ZMod 23))).toAffine.Nonsingular 16 0 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 23: `6P₁ = 6P₂ = (16, 0)`. -/
private theorem certW_twentythree (i : Fin 2) :
    6 • (Point.some _ _ (nonsingularW_zmod_twentythree i) :
        (curveW.map (Int.castRingHom (ZMod 23))).toAffine.Point) =
      (![1, 1] : Fin 2 → ℕ) i • Point.some 16 0 nonsingularW_T_twentythree := by
  fin_cases i <;> decide +kernel

/-- Modulo 23, `(16, 0)` has order 2. -/
private theorem two_nsmulW_T_twentythree :
    2 • Point.some 16 0 nonsingularW_T_twentythree = 0 := by
  decide +kernel

/-! ### Independence -/

/-- In a relation `a₁P₁ + a₂P₂ = 0` both coefficients are even. -/
theorem even_of_sum_zsmul_pointsW_eq_zero (a : Fin 2 → ℤ) (ha : ∑ i, a i • pointsW i = 0)
    (i : Fin 2) : Even (a i) := by
  have h13 := sum_zsmul_some_zmod_eq_zero curveW 13 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_thirteen a ha
  have e13 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 5 ![0, 1] (Point.some_ne_zero _)
    two_nsmulW_T_thirteen certW_thirteen a h13
  have h23 := sum_zsmul_some_zmod_eq_zero curveW 23 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_twentythree a ha
  have e23 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 6 ![1, 1] (Point.some_ne_zero _)
    two_nsmulW_T_twentythree certW_twentythree a h23
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one, zero_add] at e13 e23
  rw [Int.even_iff] at e13 e23 ⊢
  fin_cases i
  · change a 0 % 2 = 0
    omega
  · exact e13

/-- **The points `(−664, 27556)` and `(581, 6889)` of `W` are linearly independent over `ℤ`.** -/
theorem linearIndependent_pointsW : LinearIndependent ℤ pointsW :=
  linearIndependent_of_forall_even pointsW
    (two_nsmul_eq_zero_of_torsion_eq_bot torsion_WQ_eq_bot) even_of_sum_zsmul_pointsW_eq_zero

/-- **`W` has rank at least 2.** -/
theorem two_le_finrank_point_WQ : 2 ≤ Module.finrank ℤ WQ.toAffine.Point := by
  simpa using linearIndependent_pointsW.fintype_card_le_finrank

end TauTrack.RankTwoTwist.P19m83
