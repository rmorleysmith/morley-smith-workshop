/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung4.RankLowerOdd
import TauTrack.RankTwoTwist.PairRule
import TauTrack.BSDLadder.Curve17a1

/-!
# The twist `17a1 ⊗ χ₋₃₀₁₉₉`: the curve, four points, rank at least four

`E : y² + xy + y = x³ − x² − 626985976x + 382990407587636` (`curveE`, PARI's minimal model of
`elltwist(17a1, −30199)`), of discriminant `−17⁴ · 13⁶ · 23⁶ · 101⁶` and conductor
`15503653217 = 17 · 30199²`. It is TauCeti's quadratic twist of `curve17a1` by `(t, n) = (1, 7550)`
(`t² − 4n = −30199`) after the change of variables `(1, −7550, 0, 18875)` (`varT_smul`).

`E(ℚ)` has a rational point of order `2`, so the parity certificate of `S51.RankLower` does not
apply; the certificate here is by `ℓ = 3` (`Rung4.RankLowerOdd`). The four points are integral on
the model `W = 11 · E` (`a_i ↦ 11^i a_i`, `curveW`; the fourth point of `E` has denominator
`11²`):

* `nsmul_three_WQ`: **`W(ℚ)` has no `3`-torsion**: `#W(𝔽₅) = 8`, counted by the kernel.
* `linearIndependent_pointsW`: **the points `P₁ = (−7518940, 17997638252)`,
  `P₂ = (7715202, 32621070383)`, `P₃ = (32486685, 186009741632)`, `P₄ = (41048021, 263336339908)`
  of `W` are linearly independent over `ℤ`.** On `E` they are `(−62140, 13521892)`,
  `(63762, 24508693)`, `(268485, 139751872)` and `(41048021/121, 263336339908/1331)`. Four
  functionals modulo `3`, from `W(𝔽_p)` at `p = 7, 19, 41, 43` (`#W(𝔽_p) = 12, 24, 48, 48`,
  `m = #W(𝔽_p)/3`, `mPᵢ = eᵢT` with `T` of order `3`), with vectors `(1, 1, 1, 2)`, `(1, 1, 1, 1)`,
  `(1, 1, 2, 0)`, `(1, 2, 1, 1)`, independent modulo `3`.
* `four_le_finrank_point_EQ`: **`4 ≤ rank E(ℚ)`**.

The points are those of PARI's `ellrank` (`lo = hi = 4`, the upper bound under GRH), and the
functionals were found with PARI; the kernel re-checks every one. Generator and exact checks:
`scripts/numerics/rank_ladder/gen_rung4_17m30199.py`.
-/

open WeierstrassCurve Affine

namespace TauTrack.RankLadder.Rung4.Neg30199

open TauTrack.S51 TauTrack.RankTwoTwist.Rule

/-- The curve `17a1 ⊗ χ₋₃₀₁₉₉`, `y² + xy + y = x³ − x² − 626985976x + 382990407587636`. -/
abbrev curveE : WeierstrassCurve ℤ := ⟨1, -1, 1, -626985976, 382990407587636⟩

/-- The curve over `ℚ`. -/
abbrev EQ : WeierstrassCurve ℚ := curveE.baseChange ℚ

theorem Δ_curveE : curveE.Δ = -63350647505434210839510898678321 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveE_eq : curveE.Δ = -(17 ^ 4 * 13 ^ 6 * 23 ^ 6 * 101 ^ 6) := by
  rw [Δ_curveE]
  norm_num

/-- `E` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveE {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveE.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveE, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-63350647505434210839510898678321 : ℚ) (by norm_num)).map _

/-- The change of variables `(u, r, s, t) = (1, −7550, 0, 18875)`. -/
def varT : VariableChange ℤ := ⟨1, -7550, 0, 18875⟩

/-- **`E` is the quadratic twist of `17a1` by `ℚ(√−30199)`**: TauCeti's `quadraticTwistOf 1 7550`,
`1 − 4 · 7550 = −30199`, after `varT`. -/
theorem varT_smul : varT • TauTrack.BSDLadder.Level17.curve17a1.quadraticTwistOf 1 7550 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

/-! ### The model `W = 11 · E` and the four points -/

/-- The model `W`, `a_i ↦ 11^i a_i`, on which the four points are integral. -/
abbrev curveW : WeierstrassCurve ℤ :=
  ⟨11, -121, 1331, -9179701674616, 678490869456360019796⟩

/-- `W` over `ℚ`. -/
abbrev WQ : WeierstrassCurve ℚ := curveW.baseChange ℚ

theorem Δ_curveW : curveW.Δ = -198821469814704158351305852388590880383765441 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveW_eq : curveW.Δ = 11 ^ 12 * curveE.Δ := by
  rw [Δ_curveW, Δ_curveE]
  norm_num

/-- `W` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveW {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveW.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveW, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-198821469814704158351305852388590880383765441 : ℚ) (by norm_num)).map _

/-- The `X`-coordinates of `P₁, …, P₄`. -/
def XW : Fin 4 → ℤ := ![-7518940, 7715202, 32486685, 41048021]

/-- The `Y`-coordinates of `P₁, …, P₄`. -/
def YW : Fin 4 → ℤ := ![17997638252, 32621070383, 186009741632, 263336339908]

theorem nonsingular_pointsW (i : Fin 4) :
    WQ.toAffine.Nonsingular (XW i : ℚ) (YW i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [Affine.equation_iff]
  fin_cases i <;> norm_num [XW, YW, WeierstrassCurve.baseChange]

/-- The four rational points `P₁, …, P₄` of `W`. -/
def pointsW (i : Fin 4) : WQ.toAffine.Point :=
  .some _ _ (nonsingular_pointsW i)

/-! ### No `3`-torsion: the count modulo 5 -/

private instance prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private instance prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private instance prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

private instance prime_fortyone : Fact (Nat.Prime 41) := ⟨by norm_num⟩

private instance prime_fortythree : Fact (Nat.Prime 43) := ⟨by norm_num⟩

theorem not_five_dvd_Δ_curveW : ¬ ((5 : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

private instance ellipticW_zmod_five : (curveW.map (Int.castRingHom (ZMod 5))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW 5 not_five_dvd_Δ_curveW

/-- `W` has 8 points over `𝔽₅`, including the point at infinity. -/
theorem card_point_curveW_zmod_five :
    Nat.card (curveW.map (Int.castRingHom (ZMod 5))).toAffine.Point = 8 := by
  rw [card_point_map_eq_card]
  decide +kernel

/-- **`W(ℚ)` has no `3`-torsion.** -/
theorem nsmul_three_WQ (x : WQ.toAffine.Point) (hx : 3 • x = 0) : x = 0 :=
  nsmul_eq_zero_of_not_dvd curveW (p := 5) (by norm_num) not_five_dvd_Δ_curveW
    card_point_curveW_zmod_five (by norm_num) x hx

/-! ### The functional modulo 7 -/

private theorem nonsingularW_zmod_seven (i : Fin 4) :
    (curveW.map (Int.castRingHom (ZMod 7))).toAffine.Nonsingular (XW i : ZMod 7)
      (YW i : ZMod 7) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_seven :
    (curveW.map (Int.castRingHom (ZMod 7))).toAffine.Nonsingular 0 1 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 7: `4Pᵢ = eᵢT`, `e = (1, 1, 1, 2)`, `T = (0, 1)`. -/
private theorem certW_seven (i : Fin 4) :
    4 • (Point.some _ _ (nonsingularW_zmod_seven i) :
        (curveW.map (Int.castRingHom (ZMod 7))).toAffine.Point) =
      (![1, 1, 1, 2] : Fin 4 → ℕ) i • Point.some 0 1 nonsingularW_T_seven := by
  fin_cases i <;> decide +kernel

private theorem three_nsmulW_T_seven : 3 • Point.some 0 1 nonsingularW_T_seven = 0 := by
  decide +kernel

/-! ### The functional modulo 19 -/

private theorem nonsingularW_zmod_nineteen (i : Fin 4) :
    (curveW.map (Int.castRingHom (ZMod 19))).toAffine.Nonsingular (XW i : ZMod 19)
      (YW i : ZMod 19) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_nineteen :
    (curveW.map (Int.castRingHom (ZMod 19))).toAffine.Nonsingular 10 9 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 19: `8Pᵢ = eᵢT`, `e = (1, 1, 1, 1)`, `T = (10, 9)`. -/
private theorem certW_nineteen (i : Fin 4) :
    8 • (Point.some _ _ (nonsingularW_zmod_nineteen i) :
        (curveW.map (Int.castRingHom (ZMod 19))).toAffine.Point) =
      (![1, 1, 1, 1] : Fin 4 → ℕ) i • Point.some 10 9 nonsingularW_T_nineteen := by
  fin_cases i <;> decide +kernel

private theorem three_nsmulW_T_nineteen : 3 • Point.some 10 9 nonsingularW_T_nineteen = 0 := by
  decide +kernel

/-! ### The functional modulo 41 -/

private theorem nonsingularW_zmod_fortyone (i : Fin 4) :
    (curveW.map (Int.castRingHom (ZMod 41))).toAffine.Nonsingular (XW i : ZMod 41)
      (YW i : ZMod 41) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_fortyone :
    (curveW.map (Int.castRingHom (ZMod 41))).toAffine.Nonsingular 7 1 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 41: `16Pᵢ = eᵢT`, `e = (1, 1, 2, 0)`, `T = (7, 1)`. -/
private theorem certW_fortyone (i : Fin 4) :
    16 • (Point.some _ _ (nonsingularW_zmod_fortyone i) :
        (curveW.map (Int.castRingHom (ZMod 41))).toAffine.Point) =
      (![1, 1, 2, 0] : Fin 4 → ℕ) i • Point.some 7 1 nonsingularW_T_fortyone := by
  fin_cases i <;> decide +kernel

private theorem three_nsmulW_T_fortyone : 3 • Point.some 7 1 nonsingularW_T_fortyone = 0 := by
  decide +kernel

/-! ### The functional modulo 43 -/

private theorem nonsingularW_zmod_fortythree (i : Fin 4) :
    (curveW.map (Int.castRingHom (ZMod 43))).toAffine.Nonsingular (XW i : ZMod 43)
      (YW i : ZMod 43) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_fortythree :
    (curveW.map (Int.castRingHom (ZMod 43))).toAffine.Nonsingular 16 28 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo 43: `16Pᵢ = eᵢT`, `e = (1, 2, 1, 1)`, `T = (16, 28)`. -/
private theorem certW_fortythree (i : Fin 4) :
    16 • (Point.some _ _ (nonsingularW_zmod_fortythree i) :
        (curveW.map (Int.castRingHom (ZMod 43))).toAffine.Point) =
      (![1, 2, 1, 1] : Fin 4 → ℕ) i • Point.some 16 28 nonsingularW_T_fortythree := by
  fin_cases i <;> decide +kernel

private theorem three_nsmulW_T_fortythree :
    3 • Point.some 16 28 nonsingularW_T_fortythree = 0 := by
  decide +kernel

/-! ### Independence -/

/-- In a relation `Σ aᵢPᵢ = 0` every coefficient is divisible by `3`. -/
theorem three_dvd_of_sum_zsmul_pointsW_eq_zero (a : Fin 4 → ℤ) (ha : ∑ i, a i • pointsW i = 0)
    (i : Fin 4) : (3 : ℤ) ∣ a i := by
  have h1 := sum_zsmul_some_zmod_eq_zero curveW 7 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_seven a ha
  have e1 := dvd_sum_mul_of_sum_zsmul_eq_zero (ℓ := 3) (by norm_num) _ _ 4 ![1, 1, 1, 2]
    (Point.some_ne_zero _) three_nsmulW_T_seven certW_seven a h1
  have h2 := sum_zsmul_some_zmod_eq_zero curveW 19 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_nineteen a ha
  have e2 := dvd_sum_mul_of_sum_zsmul_eq_zero (ℓ := 3) (by norm_num) _ _ 8 ![1, 1, 1, 1]
    (Point.some_ne_zero _) three_nsmulW_T_nineteen certW_nineteen a h2
  have h3 := sum_zsmul_some_zmod_eq_zero curveW 41 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_fortyone a ha
  have e3 := dvd_sum_mul_of_sum_zsmul_eq_zero (ℓ := 3) (by norm_num) _ _ 16 ![1, 1, 2, 0]
    (Point.some_ne_zero _) three_nsmulW_T_fortyone certW_fortyone a h3
  have h4 := sum_zsmul_some_zmod_eq_zero curveW 43 (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_fortythree a ha
  have e4 := dvd_sum_mul_of_sum_zsmul_eq_zero (ℓ := 3) (by norm_num) _ _ 16 ![1, 2, 1, 1]
    (Point.some_ne_zero _) three_nsmulW_T_fortythree certW_fortythree a h4
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, mul_zero, mul_one, add_zero, Nat.cast_ofNat] at e1 e2 e3 e4
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- **The points `P₁, …, P₄` of `W` are linearly independent over `ℤ`.** -/
theorem linearIndependent_pointsW : LinearIndependent ℤ pointsW :=
  linearIndependent_of_forall_dvd (ℓ := 3) (by norm_num) pointsW nsmul_three_WQ
    three_dvd_of_sum_zsmul_pointsW_eq_zero

/-- **`W` has rank at least 4.** -/
theorem four_le_finrank_point_WQ : 4 ≤ Module.finrank ℤ WQ.toAffine.Point := by
  simpa using linearIndependent_pointsW.fintype_card_le_finrank

/-! ### Back to `E` -/

/-- The change of variables `x = X/121`, `y = Y/1331` from `E` to `W` (`u = 1/11`). -/
noncomputable def varW : VariableChange ℚ := ⟨Units.mk0 (1 / 11) (by norm_num), 0, 0, 0⟩

theorem varW_smul : varW • EQ = WQ := by
  ext <;> simp [varW, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- The points of `W` and of `E` correspond under `x = X/121`, `y = Y/1331`. -/
noncomputable def pointEquivW : WQ.toAffine.Point ≃+ EQ.toAffine.Point := by
  rw [← varW_smul]
  exact Point.addEquivVariableChange EQ varW

/-- **`E = 17a1 ⊗ χ₋₃₀₁₉₉` has rank at least 4.** -/
theorem four_le_finrank_point_EQ : 4 ≤ Module.finrank ℤ EQ.toAffine.Point := by
  rw [← pointEquivW.toIntLinearEquiv.finrank_eq]
  exact four_le_finrank_point_WQ

end TauTrack.RankLadder.Rung4.Neg30199
