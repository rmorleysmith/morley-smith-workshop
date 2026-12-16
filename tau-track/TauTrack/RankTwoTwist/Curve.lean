/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.RankLower
import Mathlib.Tactic

/-!
# The twist `19a1 ⊗ χ₋₂₃`: the curve, two points, no torsion, rank at least two

`E : y² + y = x³ + x² − 4937x + 140415` (`curveT`), of discriminant `−19³ · 23⁶` and conductor
`10051 = 19 · 23²`, is the quadratic twist of `19a1 : y² + y = x³ + x² − 9x − 15` by the character
`χ₋₂₃` of `ℚ(√−23)` (`Twist.lean`).

* `torsion_curveT_eq_bot`: **`E(ℚ)` is torsion-free.** `#E(𝔽₂) = 3` and `#E(𝔽₇) = 7`, counted by
  the kernel; `2 · 3` and `7 · 7` are coprime.
* `linearIndependent_pointsT`: **the points `P₁ = (15, 264)` and `P₂ = (61, 264)` are linearly
  independent over `ℤ`.** Two parity functionals (`TauTrack.S51.even_sum_mul_of_sum_zsmul_eq_zero`):
  modulo 3 (`#E(𝔽₃) = 6`), `3P₁ = 0` and `3P₂ = (2, 1)`, of order 2, so `a₂` is even in a relation
  `a₁P₁ + a₂P₂ = 0`; modulo 13 (`#E(𝔽₁₃) = 18`), `9P₁ = 9P₂ = (4, 6)`, of order 2, so `a₁ + a₂` is
  even. Then descent, as there is no 2-torsion.
* `two_le_finrank_point_curveT`: **`2 ≤ rank E(ℚ)`**.

The template is `S51/Rank389.lean` (389a1); the certificates are recomputed by
`scripts/numerics/rank_two_twist/curve_data.py`. The curve and its generators are in J. Cremona's
tables; it is the first of the eight rank-two twists of `docs/RANK-TWO.md` §2.1, whose central
zero comes from B. Gross's formula (*Heights and the special values of L-series*, 1987).
-/

open WeierstrassCurve Affine

namespace TauTrack.RankTwoTwist

open TauTrack.S51

/-- The curve `19a1 ⊗ χ₋₂₃`, `y² + y = x³ + x² − 4937x + 140415`, as an integral Weierstrass model
(Cremona's minimal model). -/
abbrev curveT : WeierstrassCurve ℤ := ⟨0, 1, 1, -4937, 140415⟩

/-- The curve over `ℚ`. -/
abbrev ETQ : WeierstrassCurve ℚ := curveT.baseChange ℚ

/-- Over any commutative ring, the affine points are the solutions of
`y² + y = x³ + x² − 4937x + 140415`. -/
theorem equation_curveT_iff {R : Type*} [CommRing R] (x y : R) :
    (curveT.baseChange R).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 - 4937 * x + 140415 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- The discriminant is `−19³ · 23⁶ = −1015378162651`. -/
@[simp]
theorem Δ_curveT : curveT.Δ = -1015378162651 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveT_eq : curveT.Δ = -(19 ^ 3 * 23 ^ 6) := by
  rw [Δ_curveT]
  norm_num

/-- `c₄ = 2⁶ · 7 · 23² = 236992`. -/
theorem c₄_curveT : curveT.c₄ = 236992 := by
  simp [c₄, b₂, b₄]

/-- The curve is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveT {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveT.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveT, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-1015378162651 : ℚ) (by norm_num)).map _

/-! ### The two points -/

/-- The `x`-coordinates of `P₁ = (15, 264)` and `P₂ = (61, 264)`. -/
def XT : Fin 2 → ℤ := ![15, 61]

/-- The `y`-coordinates of `P₁ = (15, 264)` and `P₂ = (61, 264)`. -/
def YT : Fin 2 → ℤ := ![264, 264]

/-- `(15, 264)` and `(61, 264)` are points of the curve. -/
theorem nonsingular_pointsT (i : Fin 2) :
    ETQ.toAffine.Nonsingular (XT i : ℚ) (YT i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [equation_curveT_iff]
  fin_cases i <;> norm_num [XT, YT]

/-- The rational points `P₁ = (15, 264)` and `P₂ = (61, 264)`. -/
def pointsT (i : Fin 2) : ETQ.toAffine.Point :=
  .some _ _ (nonsingular_pointsT i)

/-! ### Torsion: the counts modulo 2 and 7 -/

private instance prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private instance prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

private instance prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

private instance ellipticT_zmod_two :
    (curveT.map (Int.castRingHom (ZMod 2))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private instance ellipticT_zmod_seven :
    (curveT.map (Int.castRingHom (ZMod 7))).IsElliptic := by
  rw [isElliptic_iff]
  decide

/-- Over `ℤ/p`, the affine points are the solutions of `y² + y = x³ + x² − 4937x + 140415`. -/
theorem equation_curveT_zmod_iff (p : ℕ) (x y : ZMod p) :
    (curveT.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 - 4937 * x + 140415 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- The affine points of `y² + y = x³ + x² − 4937x + 140415` over `ℤ/p`. -/
abbrev PtsT (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 4937 * q.1 + 140415}

private theorem card_point_curveT_zmod (p : ℕ) [Fact p.Prime]
    [(curveT.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (curveT.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card (PtsT p) + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦
        xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 4937 * xy.1 + 140415)
      fun xy ↦ equation_curveT_zmod_iff p xy.1 xy.2),
    Nat.card_eq_fintype_card]

/-- The curve has 3 points over `𝔽₂`, including the point at infinity. -/
theorem card_point_curveT_zmod_two :
    Nat.card (curveT.map (Int.castRingHom (ZMod 2))).toAffine.Point = 3 := by
  rw [card_point_curveT_zmod]
  decide

/-- The curve has 7 points over `𝔽₇`, including the point at infinity. -/
theorem card_point_curveT_zmod_seven :
    Nat.card (curveT.map (Int.castRingHom (ZMod 7))).toAffine.Point = 7 := by
  rw [card_point_curveT_zmod]
  decide

theorem not_two_dvd_Δ_curveT : ¬ ((2 : ℕ) : ℤ) ∣ curveT.Δ := by
  rw [Δ_curveT]; decide

/-- **The rational torsion of the twist is trivial.** -/
theorem torsion_curveT_eq_bot : AddCommGroup.torsion ETQ.toAffine.Point = ⊥ :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  torsion_eq_bot_of_coprime curveT (p := 2) (q := 7) not_two_dvd_Δ_curveT
    (by rw [Δ_curveT]; decide) card_point_curveT_zmod_two card_point_curveT_zmod_seven
    (by norm_num)

/-! ### The certificate modulo 3 -/

private theorem nonsingularT_zmod_three (i : Fin 2) :
    (curveT.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular (XT i : ZMod 3) (YT i : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide

private theorem nonsingularT_T_three :
    (curveT.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular 2 1 := by
  rw [nonsingular_iff, equation_iff]
  decide

/-- Modulo 3: `3P₁ = 0` and `3P₂ = (2, 1)`. -/
private theorem certT_three (i : Fin 2) :
    3 • (Point.some _ _ (nonsingularT_zmod_three i) :
        (curveT.map (Int.castRingHom (ZMod 3))).toAffine.Point) =
      (![0, 1] : Fin 2 → ℕ) i • Point.some 2 1 nonsingularT_T_three := by
  fin_cases i <;> decide +kernel

/-- Modulo 3, `(2, 1)` has order 2. -/
private theorem two_nsmulT_T_three : 2 • Point.some 2 1 nonsingularT_T_three = 0 := by
  decide +kernel

/-! ### The certificate modulo 13 -/

private theorem nonsingularT_zmod_thirteen (i : Fin 2) :
    (curveT.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular (XT i : ZMod 13)
      (YT i : ZMod 13) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide

private theorem nonsingularT_T_thirteen :
    (curveT.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular 4 6 := by
  rw [nonsingular_iff, equation_iff]
  decide

/-- Modulo 13: `9P₁ = 9P₂ = (4, 6)`. -/
private theorem certT_thirteen (i : Fin 2) :
    9 • (Point.some _ _ (nonsingularT_zmod_thirteen i) :
        (curveT.map (Int.castRingHom (ZMod 13))).toAffine.Point) =
      (![1, 1] : Fin 2 → ℕ) i • Point.some 4 6 nonsingularT_T_thirteen := by
  fin_cases i <;> decide +kernel

/-- Modulo 13, `(4, 6)` has order 2. -/
private theorem two_nsmulT_T_thirteen : 2 • Point.some 4 6 nonsingularT_T_thirteen = 0 := by
  decide +kernel

/-! ### Independence -/

/-- In a relation `a₁P₁ + a₂P₂ = 0` both coefficients are even. -/
theorem even_of_sum_zsmul_pointsT_eq_zero (a : Fin 2 → ℤ) (ha : ∑ i, a i • pointsT i = 0)
    (i : Fin 2) : Even (a i) := by
  have h3 := sum_zsmul_some_zmod_eq_zero curveT 3 (by rw [Δ_curveT]; decide) XT YT
    nonsingular_pointsT nonsingularT_zmod_three a ha
  have e3 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 3 ![0, 1] (Point.some_ne_zero _)
    two_nsmulT_T_three certT_three a h3
  have h13 := sum_zsmul_some_zmod_eq_zero curveT 13 (by rw [Δ_curveT]; decide) XT YT
    nonsingular_pointsT nonsingularT_zmod_thirteen a ha
  have e13 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 9 ![1, 1] (Point.some_ne_zero _)
    two_nsmulT_T_thirteen certT_thirteen a h13
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one, zero_add] at e3 e13
  rw [Int.even_iff] at e3 e13 ⊢
  fin_cases i
  · change a 0 % 2 = 0
    omega
  · exact e3

/-- **The points `(15, 264)` and `(61, 264)` are linearly independent over `ℤ`.** -/
theorem linearIndependent_pointsT : LinearIndependent ℤ pointsT :=
  linearIndependent_of_forall_even pointsT
    (two_nsmul_eq_zero_of_torsion_eq_bot torsion_curveT_eq_bot) even_of_sum_zsmul_pointsT_eq_zero

/-- **The twist `19a1 ⊗ χ₋₂₃` has rank at least 2.** -/
theorem two_le_finrank_point_curveT : 2 ≤ Module.finrank ℤ ETQ.toAffine.Point := by
  simpa using linearIndependent_pointsT.fintype_card_le_finrank

end TauTrack.RankTwoTwist
