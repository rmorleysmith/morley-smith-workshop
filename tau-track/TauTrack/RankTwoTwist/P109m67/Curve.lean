/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.RankLower
import TauTrack.RankTwoTwist.PairRule

/-!
# The twist `109a ⊗ χ₋67`: the curve, two points, no torsion, rank at least two

`E : y² + xy + y = x³ − x² − 36754x + 2725454` (`curveE`, Cremona's minimal model), of discriminant
`−109 · 67^6` and conductor `489301 = 109 · 67²`, is the quadratic twist of
`curve109a1` by `χ₋67` (`Twist.lean`). Under `X = 4x − 68`, `Y = 8y + 4x + 4` it becomes
`W : Y² = X³ + 201X² − 574592X + 134741824` (`curveW`), the twist by `−67` of the short model
`Y² = X³ − 3X² − 128X − 448` of `curve109a1`.

* `torsion_WQ_eq_bot`: **`W(ℚ)` is torsion-free.** `#W(𝔽_3) = 4` and `#W(𝔽_11) = 13`,
  counted by the kernel.
* `linearIndependent_pointsW`: **the points `P₁ = (603, -8978)` and `P₂ = (804, 17956)`
  of `W`** (the points `G₁ − G₂ = (671/4, -9653/8)` and `G₁ = (218, 2135)` of `E`, for the
  generators `G₁`, `G₂ = (1024/9, 695/27)`; `G₂` is not integral on `W`) **are linearly
  independent over `ℤ`**: two parity functionals (`S51.even_sum_mul_of_sum_zsmul_eq_zero`) modulo
  3 and 7.
* `two_le_finrank_point_WQ`: **`2 ≤ rank W(ℚ)`**.

The template is `RankTwoTwist/P19m83/Curve.lean`; the certificates are recomputed by
`scripts/numerics/rank_two_twist/gen_curve.py`. The curve and its generators are in J. Cremona's
tables; the central zero of its `L`-function comes from B. Gross's formula (1987).
-/

open WeierstrassCurve Affine

namespace TauTrack.RankTwoTwist.P109m67

open TauTrack.S51 TauTrack.RankTwoTwist.Rule

/-- The curve `109a ⊗ χ₋67`, `y² + xy + y = x³ − x² − 36754x + 2725454` (Cremona's minimal model). -/
abbrev curveE : WeierstrassCurve ℤ := ⟨1, -1, 1, -36754, 2725454⟩

/-- The curve over `ℚ`. -/
abbrev EQ : WeierstrassCurve ℚ := curveE.baseChange ℚ

theorem Δ_curveE : curveE.Δ = -9859963656421 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveE_eq : curveE.Δ = -(109 ^ 1 * 67 ^ 6) := by
  rw [Δ_curveE]
  norm_num

theorem c₄_curveE : curveE.c₄ = 1764177 := by
  simp [c₄, b₂, b₄]

/-- `E` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveE {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveE.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveE, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-9859963656421 : ℚ) (by norm_num)).map _

/-- The model `W : Y² = X³ + 201X² − 574592X + 134741824`, integral. -/
abbrev curveW : WeierstrassCurve ℤ := ⟨0, 201, 0, -574592, 134741824⟩

/-- `W` over `ℚ`. -/
abbrev WQ : WeierstrassCurve ℚ := curveW.baseChange ℚ

theorem Δ_curveW : curveW.Δ = -40386411136700416 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- Over any commutative ring, the affine points of `W` are the solutions of
`Y² = X³ + 201X² − 574592X + 134741824`. -/
theorem equation_curveW_iff {R : Type*} [CommRing R] (x y : R) :
    (curveW.baseChange R).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 201 * x ^ 2 - 574592 * x + 134741824 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `W` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveW {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveW.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveW, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-40386411136700416 : ℚ) (by norm_num)).map _

/-! ### The two points -/

/-- The `X`-coordinates of `P₁` and `P₂`. -/
def XW : Fin 2 → ℤ := ![603, 804]

/-- The `Y`-coordinates of `P₁` and `P₂`. -/
def YW : Fin 2 → ℤ := ![-8978, 17956]

theorem nonsingular_pointsW (i : Fin 2) :
    WQ.toAffine.Nonsingular (XW i : ℚ) (YW i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [equation_curveW_iff]
  fin_cases i <;> norm_num [XW, YW]

/-- The rational points `P₁ = (603, -8978)` and `P₂ = (804, 17956)` of `W`. -/
def pointsW (i : Fin 2) : WQ.toAffine.Point :=
  .some _ _ (nonsingular_pointsW i)

/-! ### Torsion: the counts modulo 3 and 11 -/

private instance prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

private instance prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private instance prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem not_three_dvd_Δ_curveW : ¬ ((3 : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

private instance ellipticW_zmod_three : (curveW.map (Int.castRingHom (ZMod 3))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW 3 not_three_dvd_Δ_curveW

/-- `W` has 4 points over `𝔽₃`, including the point at infinity. -/
theorem card_point_curveW_zmod_three :
    Nat.card (curveW.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  rw [card_point_map_eq_card]
  decide +kernel

theorem not_eleven_dvd_Δ_curveW : ¬ ((11 : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

private instance ellipticW_zmod_eleven : (curveW.map (Int.castRingHom (ZMod 11))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW 11 not_eleven_dvd_Δ_curveW

/-- `W` has 13 points over `𝔽₁₁`, including the point at infinity. -/
theorem card_point_curveW_zmod_eleven :
    Nat.card (curveW.map (Int.castRingHom (ZMod 11))).toAffine.Point = 13 := by
  rw [card_point_map_eq_card]
  decide +kernel

/-- **The rational torsion of `W` is trivial.** -/
theorem torsion_WQ_eq_bot : AddCommGroup.torsion WQ.toAffine.Point = ⊥ :=
  torsion_eq_bot_of_coprime curveW not_three_dvd_Δ_curveW not_eleven_dvd_Δ_curveW
    card_point_curveW_zmod_three card_point_curveW_zmod_eleven (by norm_num)

/-! ### The certificate modulo 3 -/

private theorem nonsingularW_zmod_three (i : Fin 2) :
    (curveW.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular (XW i : ZMod 3)
      (YW i : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_three :
    (curveW.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular 1 0 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 3: `2P₁ = 1T`, `2P₂ = 1T` with `T = (1, 0)`. -/
private theorem certW_three (i : Fin 2) :
    2 • (Point.some _ _ (nonsingularW_zmod_three i) :
        (curveW.map (Int.castRingHom (ZMod 3))).toAffine.Point) =
      (![1, 1] : Fin 2 → ℕ) i • Point.some 1 0 nonsingularW_T_three := by
  fin_cases i <;> decide +kernel

private theorem two_nsmulW_T_three : 2 • Point.some 1 0 nonsingularW_T_three = 0 := by
  decide +kernel

/-! ### The certificate modulo 7 -/

private theorem nonsingularW_zmod_seven (i : Fin 2) :
    (curveW.map (Int.castRingHom (ZMod 7))).toAffine.Nonsingular (XW i : ZMod 7)
      (YW i : ZMod 7) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_seven :
    (curveW.map (Int.castRingHom (ZMod 7))).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 7: `5P₁ = 0T`, `5P₂ = 1T` with `T = (0, 0)`. -/
private theorem certW_seven (i : Fin 2) :
    5 • (Point.some _ _ (nonsingularW_zmod_seven i) :
        (curveW.map (Int.castRingHom (ZMod 7))).toAffine.Point) =
      (![0, 1] : Fin 2 → ℕ) i • Point.some 0 0 nonsingularW_T_seven := by
  fin_cases i <;> decide +kernel

private theorem two_nsmulW_T_seven : 2 • Point.some 0 0 nonsingularW_T_seven = 0 := by
  decide +kernel

/-! ### Independence -/

/-- In a relation `a₁P₁ + a₂P₂ = 0` both coefficients are even. -/
theorem even_of_sum_zsmul_pointsW_eq_zero (a : Fin 2 → ℤ) (ha : ∑ i, a i • pointsW i = 0)
    (i : Fin 2) : Even (a i) := by
  have h1 := sum_zsmul_some_zmod_eq_zero curveW 3 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_three a ha
  have e1 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 2 ![1, 1] (Point.some_ne_zero _)
    two_nsmulW_T_three certW_three a h1
  have h2 := sum_zsmul_some_zmod_eq_zero curveW 7 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_seven a ha
  have e2 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 5 ![0, 1] (Point.some_ne_zero _)
    two_nsmulW_T_seven certW_seven a h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one] at e1 e2
  simp only [zero_add] at e1 e2
  rw [Int.even_iff] at e1 e2 ⊢
  fin_cases i
  · change a 0 % 2 = 0
    omega
  · change a 1 % 2 = 0
    omega

/-- **The points `P₁` and `P₂` of `W` are linearly independent over `ℤ`.** -/
theorem linearIndependent_pointsW : LinearIndependent ℤ pointsW :=
  linearIndependent_of_forall_even pointsW
    (two_nsmul_eq_zero_of_torsion_eq_bot torsion_WQ_eq_bot) even_of_sum_zsmul_pointsW_eq_zero

/-- **`W` has rank at least 2.** -/
theorem two_le_finrank_point_WQ : 2 ≤ Module.finrank ℤ WQ.toAffine.Point := by
  simpa using linearIndependent_pointsW.fintype_card_le_finrank

end TauTrack.RankTwoTwist.P109m67
