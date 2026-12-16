/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.RankLower
import TauTrack.RankTwoTwist.PairRule

/-!
# The twist `37b1 ⊗ χ₋₁₃₉`: the curve, three points, no torsion, rank at least three

`E : y² + y = x³ − x² − 450823x + 112971139` (`curveE`, J. Cremona's minimal model), of
discriminant `37³ · 139⁶` and conductor `714877 = 37 · 139²`, is the quadratic twist of
`curve37b1` by `χ₋₁₃₉` (`Twist.lean`). Under `X = 4x`, `Y = 8y + 4` it becomes
`W : Y² = X³ − 4X² − 7213168X + 7230152912` (`curveW`, `varW_smul`).

* `torsion_WQ_eq_bot`: **`W(ℚ)` is torsion-free.** `#W(𝔽₃) = 5` and `#W(𝔽₁₉) = 22`,
  counted by the kernel.
* `linearIndependent_pointsW`: **the points `P₁ = (1901, 19321)`, `P₂ = (2596, 77284)` and
  `P₃ = (−44, 86876)` of `W` are linearly independent over `ℤ`.** On `E` they are
  `G₁ = (1901/4, 19317/8)`, `G₂ = (649, 9660)` and `G₁ + G₂ − G₃` with
  `G₃ = (−5279/9, 357425/27)` (not integral on `W`); so `P₁, P₂, P₃` span the same subgroup as
  `G₁, G₂, G₃`. Three parity functionals (`S51.even_sum_mul_of_sum_zsmul_eq_zero`) modulo 5, 13
  and 23, with independent parity vectors `(1, 1, 1)`, `(1, 0, 1)`, `(1, 0, 0)`.
* `three_le_finrank_point_EQ`: **`3 ≤ rank E(ℚ)`**, through `pointEquivW`.

The template is `RankTwoTwist/P109m67/Curve.lean`; the points, counts and functionals were found
with PARI (`ellrank`, `ellmul`) and are re-checked by the kernel. The generators are those of
J. Cremona's tables.
-/

open WeierstrassCurve Affine

namespace TauTrack.RankThree.Neg139

open TauTrack.S51 TauTrack.RankTwoTwist.Rule

/-- The curve `37b1 ⊗ χ₋₁₃₉`, `y² + y = x³ − x² − 450823x + 112971139` (Cremona's minimal model). -/
abbrev curveE : WeierstrassCurve ℤ := ⟨0, -1, 1, -450823, 112971139⟩

/-- The curve over `ℚ`. -/
abbrev EQ : WeierstrassCurve ℚ := curveE.baseChange ℚ

theorem Δ_curveE : curveE.Δ = 365337265424844133 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveE_eq : curveE.Δ = 37 ^ 3 * 139 ^ 6 := by
  rw [Δ_curveE]
  norm_num

theorem c₄_curveE : curveE.c₄ = 21639520 := by
  simp [c₄, b₂, b₄]

/-- `E` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveE {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveE.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveE, map_ofNat,
    ← map_ofNat (algebraMap ℚ R)]
  exact (IsUnit.mk0 (365337265424844133 : ℚ) (by norm_num)).map _

/-- The model `W : Y² = X³ − 4X² − 7213168X + 7230152912`, integral. -/
abbrev curveW : WeierstrassCurve ℤ := ⟨0, -4, 0, -7213168, 7230152912⟩

/-- `W` over `ℚ`. -/
abbrev WQ : WeierstrassCurve ℚ := curveW.baseChange ℚ

theorem Δ_curveW : curveW.Δ = 1496421439180161568768 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- Over any commutative ring, the affine points of `W` are the solutions of
`Y² = X³ − 4X² − 7213168X + 7230152912`. -/
theorem equation_curveW_iff {R : Type*} [CommRing R] (x y : R) :
    (curveW.baseChange R).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 4 * x ^ 2 - 7213168 * x + 7230152912 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `W` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveW {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveW.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveW, map_ofNat,
    ← map_ofNat (algebraMap ℚ R)]
  exact (IsUnit.mk0 (1496421439180161568768 : ℚ) (by norm_num)).map _

/-! ### The three points -/

/-- The `X`-coordinates of `P₁`, `P₂`, `P₃`. -/
def XW : Fin 3 → ℤ := ![1901, 2596, -44]

/-- The `Y`-coordinates of `P₁`, `P₂`, `P₃`. -/
def YW : Fin 3 → ℤ := ![19321, 77284, 86876]

theorem nonsingular_pointsW (i : Fin 3) :
    WQ.toAffine.Nonsingular (XW i : ℚ) (YW i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [equation_curveW_iff]
  fin_cases i <;> norm_num [XW, YW]

/-- The rational points `P₁ = (1901, 19321)`, `P₂ = (2596, 77284)`, `P₃ = (−44, 86876)` of `W`. -/
def pointsW (i : Fin 3) : WQ.toAffine.Point :=
  .some _ _ (nonsingular_pointsW i)

/-! ### Torsion: the counts modulo 3 and 19 -/

private instance prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

private instance prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private instance prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

private instance prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

private instance prime_twentythree : Fact (Nat.Prime 23) := ⟨by norm_num⟩

theorem not_three_dvd_Δ_curveW : ¬ ((3 : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

private instance ellipticW_zmod_three : (curveW.map (Int.castRingHom (ZMod 3))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW 3 not_three_dvd_Δ_curveW

/-- `W` has 5 points over `𝔽₃`, including the point at infinity. -/
theorem card_point_curveW_zmod_three :
    Nat.card (curveW.map (Int.castRingHom (ZMod 3))).toAffine.Point = 5 := by
  rw [card_point_map_eq_card]
  decide +kernel

theorem not_nineteen_dvd_Δ_curveW : ¬ ((19 : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

private instance ellipticW_zmod_nineteen : (curveW.map (Int.castRingHom (ZMod 19))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW 19 not_nineteen_dvd_Δ_curveW

/-- `W` has 22 points over `𝔽₁₉`, including the point at infinity. -/
theorem card_point_curveW_zmod_nineteen :
    Nat.card (curveW.map (Int.castRingHom (ZMod 19))).toAffine.Point = 22 := by
  rw [card_point_map_eq_card]
  decide +kernel

/-- **The rational torsion of `W` is trivial.** -/
theorem torsion_WQ_eq_bot : AddCommGroup.torsion WQ.toAffine.Point = ⊥ :=
  torsion_eq_bot_of_coprime curveW not_three_dvd_Δ_curveW not_nineteen_dvd_Δ_curveW
    card_point_curveW_zmod_three card_point_curveW_zmod_nineteen (by norm_num)

/-! ### The certificate modulo 5 -/

private theorem nonsingularW_zmod_five (i : Fin 3) :
    (curveW.map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular (XW i : ZMod 5)
      (YW i : ZMod 5) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_five :
    (curveW.map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular 4 0 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 5: `3Pᵢ = 1T` for `i = 1, 2, 3`, with `T = (4, 0)`. -/
private theorem certW_five (i : Fin 3) :
    3 • (Point.some _ _ (nonsingularW_zmod_five i) :
        (curveW.map (Int.castRingHom (ZMod 5))).toAffine.Point) =
      (![1, 1, 1] : Fin 3 → ℕ) i • Point.some 4 0 nonsingularW_T_five := by
  fin_cases i <;> decide +kernel

private theorem two_nsmulW_T_five : 2 • Point.some 4 0 nonsingularW_T_five = 0 := by
  decide +kernel

/-! ### The certificate modulo 13 -/

private theorem nonsingularW_zmod_thirteen (i : Fin 3) :
    (curveW.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular (XW i : ZMod 13)
      (YW i : ZMod 13) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_thirteen :
    (curveW.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular 10 0 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 13: `9P₁ = 1T`, `9P₂ = 0T`, `9P₃ = 1T`, with `T = (10, 0)`. -/
private theorem certW_thirteen (i : Fin 3) :
    9 • (Point.some _ _ (nonsingularW_zmod_thirteen i) :
        (curveW.map (Int.castRingHom (ZMod 13))).toAffine.Point) =
      (![1, 0, 1] : Fin 3 → ℕ) i • Point.some 10 0 nonsingularW_T_thirteen := by
  fin_cases i <;> decide +kernel

private theorem two_nsmulW_T_thirteen : 2 • Point.some 10 0 nonsingularW_T_thirteen = 0 := by
  decide +kernel

/-! ### The certificate modulo 23 -/

private theorem nonsingularW_zmod_twentythree (i : Fin 3) :
    (curveW.map (Int.castRingHom (ZMod 23))).toAffine.Nonsingular (XW i : ZMod 23)
      (YW i : ZMod 23) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_twentythree :
    (curveW.map (Int.castRingHom (ZMod 23))).toAffine.Nonsingular 16 0 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 23: `15P₁ = 1T`, `15P₂ = 0T`, `15P₃ = 0T`, with `T = (16, 0)`. -/
private theorem certW_twentythree (i : Fin 3) :
    15 • (Point.some _ _ (nonsingularW_zmod_twentythree i) :
        (curveW.map (Int.castRingHom (ZMod 23))).toAffine.Point) =
      (![1, 0, 0] : Fin 3 → ℕ) i • Point.some 16 0 nonsingularW_T_twentythree := by
  fin_cases i <;> decide +kernel

private theorem two_nsmulW_T_twentythree : 2 • Point.some 16 0 nonsingularW_T_twentythree = 0 := by
  decide +kernel

/-! ### Independence -/

/-- In a relation `a₁P₁ + a₂P₂ + a₃P₃ = 0` all coefficients are even. -/
theorem even_of_sum_zsmul_pointsW_eq_zero (a : Fin 3 → ℤ) (ha : ∑ i, a i • pointsW i = 0)
    (i : Fin 3) : Even (a i) := by
  have h1 := sum_zsmul_some_zmod_eq_zero curveW 5 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_five a ha
  have e1 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 3 ![1, 1, 1] (Point.some_ne_zero _)
    two_nsmulW_T_five certW_five a h1
  have h2 := sum_zsmul_some_zmod_eq_zero curveW 13 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_thirteen a ha
  have e2 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 9 ![1, 0, 1] (Point.some_ne_zero _)
    two_nsmulW_T_thirteen certW_thirteen a h2
  have h3 := sum_zsmul_some_zmod_eq_zero curveW 23 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_twentythree a ha
  have e3 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 15 ![1, 0, 0] (Point.some_ne_zero _)
    two_nsmulW_T_twentythree certW_twentythree a h3
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
    add_zero] at e1 e2 e3
  rw [Int.even_iff] at e1 e2 e3 ⊢
  fin_cases i
  · change a 0 % 2 = 0
    omega
  · change a 1 % 2 = 0
    omega
  · change a 2 % 2 = 0
    omega

/-- **The points `P₁, P₂, P₃` of `W` are linearly independent over `ℤ`.** -/
theorem linearIndependent_pointsW : LinearIndependent ℤ pointsW :=
  linearIndependent_of_forall_even pointsW
    (two_nsmul_eq_zero_of_torsion_eq_bot torsion_WQ_eq_bot) even_of_sum_zsmul_pointsW_eq_zero

/-- **`W` has rank at least 3.** -/
theorem three_le_finrank_point_WQ : 3 ≤ Module.finrank ℤ WQ.toAffine.Point := by
  simpa using linearIndependent_pointsW.fintype_card_le_finrank

/-! ### Back to `E` -/

/-- The change of variables `x = X/4`, `y = Y/8 − 1/2` from `E` to `W`. -/
noncomputable def varW : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 0, 0, -1 / 2⟩

theorem varW_smul : varW • EQ = WQ := by
  ext <;> simp [varW, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- The points of `W` and of `E` correspond under `x = X/4`, `y = Y/8 − 1/2`. -/
noncomputable def pointEquivW : WQ.toAffine.Point ≃+ EQ.toAffine.Point := by
  rw [← varW_smul]
  exact Point.addEquivVariableChange EQ varW

/-- **`E = 37b1 ⊗ χ₋₁₃₉` has rank at least 3.** -/
theorem three_le_finrank_point_EQ : 3 ≤ Module.finrank ℤ EQ.toAffine.Point := by
  rw [← pointEquivW.toIntLinearEquiv.finrank_eq]
  exact three_le_finrank_point_WQ

end TauTrack.RankThree.Neg139
