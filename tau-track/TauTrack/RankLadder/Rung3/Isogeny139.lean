/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung3.Descent139
import TauTrack.RankThree.Neg139.Instance
import TauTrack.IsogenyBSD.Transfer
import TauTrack.RankLadder.Rung3

/-!
# The 3-isogeny `37b3 ⊗ χ₋₁₃₉ → 37b1 ⊗ χ₋₁₃₉`, and `rank (37b1 ⊗ χ₋₁₃₉)(ℚ) = 3`

`Descent139` bounds the rank of `D = 37b3 ⊗ χ₋₁₃₉ : y² = x³ − 139x² − 57963x − 13428095/4` by a
2-descent over the cubic field of discriminant 148. This file transports the bound to
`E = 37b1 ⊗ χ₋₁₃₉ : Y² + Y = X³ − X² − 450823X + 112971139` (`Neg139.EQ`) along an explicit
isogeny of degree 3 defined over `ℚ`.

The isogeny is the quadratic twist by `χ₋₁₃₉` of the 3-isogeny `37b3 → 37b1`. Its kernel is
`{O, (−139, ±y₀)}`; the abscissa `−139` is a root of the 3-division polynomial of `D`, and the two
kernel points are conjugate over `ℚ(√−139)`. Vélu's formulas (Vélu, *Isogénies entre courbes
elliptiques*, C. R. Acad. Sci. Paris 273 (1971); Silverman, *The Arithmetic of Elliptic Curves*,
III.4.13), with `s = x + 139`, `v = 77284`, `u = −2685619`, give

  `X = x + v/s + u/s² − 46`,  `Y = y · (1 − v/s² − 2u/s³) − 1/2`,

the shift `X ↦ X − 46`, `Y ↦ Y − 1/2` moving Vélu's model to Cremona's minimal model of `E`.
The identity `f(x) M(x)² − 1/4 = X³ − X² − 450823X + 112971139` behind `equation_isoXY` is checked
by `ring` modulo `y² = f(x)` and `s · s⁻¹ = 1`.

## Main results

* `isogenyDE`: the isogeny `D → E` over `ℚ`, as a coordinate pullback mapping infinity to infinity.
* `finrank_point_EQ_eq_three`: **`rank E(ℚ) = 3`**, from `rank D(ℚ) ≤ 3` (`Descent139`), the
  isogeny invariance of the rank, and the three independent points of `Neg139.Curve`.
* `weakBSD_EQ_of_heegner`: weak BSD for `E`, given the finiteness of the order of the Heegner trace
  of discriminant `−139` on `37b1` and `GrossZagier bridge37b`.
* `weakBSD_EQ_of_deriv'`: weak BSD for `E`, given `L′(f_b ⊗ χ₋₁₃₉, 1) = 0`.
* `finrank_point_curveD_eq_three`: `rank D(ℚ) = 3`.
* `ord_139_eq_finrank`, `ladder139'`, `weakBSD_139_of_rule'`: rung 3 of `RankLadder.Rung3` with
  the field `rank E(ℚ) ≤ 3` discharged; the named inputs left are the finiteness of the order of
  the Heegner trace and `GrossZagier bridge37b`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti Module

namespace TauTrack.RankLadder.Rung3.Isogeny139

open TauTrack.RankLadder.Rung3.Descent139 TauTrack.RankThree TauTrack.RankThree.Neg139

/-- The numerator `(x − 46)(x + 139)² + 77284(x + 139) − 2685619` of the `X`-coordinate. -/
noncomputable abbrev polyP : ℚ[X] := X ^ 3 + 232 * X ^ 2 + 83817 * X + 7168091

/-- The numerator `s³ − 77284 s + 5371238`, `s = x + 139`, of the `Y`-multiplier. -/
noncomputable abbrev polyM : ℚ[X] := X ^ 3 + 417 * X ^ 2 - 19321 * X - 2685619

/-- The denominator `s = x + 139`. -/
noncomputable abbrev polyS : ℚ[X] := X + 139

/-- Vélu's `X`-coordinate, shifted to Cremona's model: `P(x) / (x + 139)²`. -/
noncomputable def isoX : curveD.toAffine.FunctionField :=
  algebraMap ℚ[X] _ polyP * (algebraMap ℚ[X] _ polyS)⁻¹ ^ 2

/-- Vélu's `Y`-coordinate, shifted to Cremona's model: `y M(x) / (x + 139)³ − 1/2`. -/
noncomputable def isoY : curveD.toAffine.FunctionField :=
  curveD.toAffine.genericY * algebraMap ℚ[X] _ polyM * (algebraMap ℚ[X] _ polyS)⁻¹ ^ 3 - 1 / 2

theorem natDegree_polyP : polyP.natDegree = 3 := by
  unfold polyP; compute_degree!

theorem natDegree_polyS : polyS.natDegree = 1 := by
  unfold polyS; compute_degree!

theorem polyP_ne_zero : polyP ≠ 0 := fun h ↦ by simpa [h] using natDegree_polyP

theorem polyS_ne_zero : polyS ≠ 0 := fun h ↦ by simpa [h] using natDegree_polyS

/-- **`X` has a double pole at infinity**, as a coordinate `x` must. -/
theorem infinityPlace_isoX : curveD.toAffine.infinityPlace isoX = WithZero.exp 2 := by
  rw [isoX, map_mul, map_pow, map_inv₀, infinityPlace_algebraMap_polynomial _ polyP_ne_zero,
    infinityPlace_algebraMap_polynomial _ polyS_ne_zero, natDegree_polyP, natDegree_polyS,
    ← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add]
  norm_num

theorem isoX_ne_zero : isoX ≠ 0 := by
  intro h
  have := infinityPlace_isoX
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem ord_infinity_isoX : (Place.infinity curveD.toAffine).ord isoX = -2 := by
  rw [(Place.infinity curveD.toAffine).ord_eq_iff_valuation_eq_exp_neg isoX_ne_zero]
  exact infinityPlace_isoX

theorem transcendental_isoX : Transcendental ℚ isoX :=
  (Place.infinity curveD.toAffine).transcendental_of_ord_ne_zero (by rw [ord_infinity_isoX]; decide)

theorem genericX_add_ne_zero : curveD.toAffine.genericX + 139 ≠ 0 := by
  intro h
  apply transcendental_genericX curveD.toAffine
  have : curveD.toAffine.genericX = algebraMap ℚ curveD.toAffine.FunctionField (-139) := by
    rw [map_neg, map_ofNat]; linear_combination h
  rw [this]
  exact isAlgebraic_algebraMap _

/-- **`(X, Y)` is a point of `E` over the function field of `D`.** -/
theorem equation_isoXY : (EQ.toAffine⁄curveD.toAffine.FunctionField).toAffine.Equation isoX isoY := by
  have heq := equation_genericX_genericY curveD.toAffine
  rw [equation_iff] at heq ⊢
  have hw : (curveD.toAffine.genericX + 139) * (curveD.toAffine.genericX + 139)⁻¹ = 1 :=
    mul_inv_cancel₀ genericX_add_ne_zero
  simp only [isoX, isoY, polyP, polyM, polyS, map_add, map_sub, map_mul, map_pow, map_ofNat,
    ← genericX_eq_algebraMap] at heq hw ⊢
  simp only [curveD, EQ, curveE, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_one, map_neg, map_ofNat, map_div₀] at heq ⊢
  have : CharZero curveD.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  set g := curveD.toAffine.genericX
  set h := curveD.toAffine.genericY
  set w := (g + 139)⁻¹
  linear_combination ((g ^ 3 + 417 * g ^ 2 - 19321 * g - 2685619) ^ 2 * w ^ 6) * heq +
    (w ^ 5 * (-g ^ 7 - 451426 * g ^ 6 - 719595767 * g ^ 5 / 4 - 116404693621 * g ^ 4 / 4 -
        8904609752991 * g ^ 3 / 2 - 1574672569445283 * g ^ 2 / 2 - 312589806680083755 * g / 4 -
        11295544526309565961 / 4) +
      w ^ 4 * (-g ^ 6 - 451287 * g ^ 5 - 468680195 * g ^ 4 / 4 - 12814536629 * g ^ 3 -
        5342168570129 * g ^ 2 / 2 - 416055569098676 * g - 81262910261219899 / 4) +
      w ^ 3 * (-450823 * g ^ 4 - 217136775 * g ^ 3 / 4 - 20863225711 * g ^ 2 / 4 -
        7742943631577 * g / 4 - 583146648538725 / 4) +
      w ^ 2 * (-450823 * g ^ 3 + 33520813 * g ^ 2 / 4 - 12761309359 * g / 2 - 4195299629775 / 4) +
      w * (451884557 * g / 4 + 62811953423 / 4) + 451884557 / 4) * hw

/-- **The 3-isogeny `37b3 ⊗ χ₋₁₃₉ → 37b1 ⊗ χ₋₁₃₉` over `ℚ`**: the coordinate pullback sending the
coordinates of `E` to `(isoX, isoY)`. It maps infinity to infinity because `isoX` has a pole there. -/
noncomputable def isogenyDE : Isogeny curveD.toAffine EQ.toAffine where
  pullback := (functionFieldLift equation_isoXY transcendental_isoX).comp
    (IsScalarTower.toAlgHom ℚ EQ.toAffine.CoordinateRing EQ.toAffine.FunctionField)
  mapsInfinity := by
    refine CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
      (algebraMap ℚ[X] EQ.toAffine.CoordinateRing Polynomial.X) ?_
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply,
      ← genericX_eq_algebraMap, functionFieldLift_genericX, infinityPlace_isoX,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num

/-- **`rank (37b1 ⊗ χ₋₁₃₉)(ℚ) = 3`.** The upper bound is the 2-descent on `37b3 ⊗ χ₋₁₃₉`
(`Descent139.finrank_point_curveD_le_three`) carried across `isogenyDE`; the lower bound is the
three independent points of `Neg139.three_le_finrank_point_EQ`. -/
theorem finrank_point_EQ_eq_three : finrank ℤ EQ.toAffine.Point = 3 := by
  classical
  refine le_antisymm ?_ three_le_finrank_point_EQ
  rw [← TauTrack.IsogenyBSD.finrank_point_eq_of_isogeny isogenyDE]
  exact finrank_point_curveD_le_three

/-- **Weak BSD for `37b1 ⊗ χ₋₁₃₉`**, `ord_{s=1} L(E, s) = rank E(ℚ) = 3`, given the finiteness of
the order of the Heegner trace of discriminant `−139` on `37b1` and the Gross–Zagier formula for
`bridge37b` (Gross–Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
Theorem I.6.3). The field `rank E(ℚ) ≤ 3` of `Neg139.weakBSD_EQ_of` is discharged here. -/
theorem weakBSD_EQ_of_heegner
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace TauTrack.Bridge37b.bridge37b heegnerQ = 0)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_EQ_of finrank_point_EQ_eq_three.le htors hGZ

/-- **Weak BSD for `37b1 ⊗ χ₋₁₃₉`**, given `L′(f_b ⊗ χ₋₁₃₉, 1) = 0`; the rank bound is discharged. -/
theorem weakBSD_EQ_of_deriv'
    (hL' : deriv (ModularForm.L two_pos (TauTrack.GrossZagier.RankinSelbergOne.twistChiD 37
      fund_m139 TauTrack.S52.cusp37b)) 1 = 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_EQ_of_deriv finrank_point_EQ_eq_three.le hL'

/-- **`rank (37b3 ⊗ χ₋₁₃₉)(ℚ) = 3`**, by the isogeny invariance of the rank. -/
theorem finrank_point_curveD_eq_three : finrank ℤ curveD.toAffine.Point = 3 :=
  (TauTrack.IsogenyBSD.finrank_point_eq_of_isogeny isogenyDE).trans finrank_point_EQ_eq_three

/-! ### Rung 3 with the rank bound discharged -/

/-- **`ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = rank (37b1 ⊗ χ₋₁₃₉)(ℚ)`**, given the finiteness of the order
of the Heegner trace and `GrossZagier bridge37b`: both sides are `3`. -/
theorem ord_139_eq_finrank
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace TauTrack.Bridge37b.bridge37b heegnerQ = 0)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) :
    analyticOrderAt (ModularForm.L two_pos (TauTrack.GrossZagier.RankinSelbergOne.twistChiD 37
      fund_m139 TauTrack.S52.cusp37b)) 1 = (finrank ℤ EQ.toAffine.Point : ℕ∞) := by
  rw [TauTrack.RankLadder.Rung3.ord_139 htors hGZ, finrank_point_EQ_eq_three]
  rfl

/-- **The ladder certificate of `37b1 ⊗ χ₋₁₃₉`**, rung `(1, 1)`, with `rank E(ℚ) ≤ 3` discharged. -/
noncomputable def ladder139'
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace TauTrack.Bridge37b.bridge37b heegnerQ = 0)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) : TauTrack.RankLadder.LadderCertificate :=
  TauTrack.RankLadder.Rung3.ladder139 finrank_point_EQ_eq_three.le htors hGZ

/-- **Weak BSD for `37b1 ⊗ χ₋₁₃₉` through the rule**, with `rank E(ℚ) ≤ 3` discharged. -/
theorem weakBSD_139_of_rule'
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace TauTrack.Bridge37b.bridge37b heegnerQ = 0)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  TauTrack.RankLadder.Rung3.weakBSD_139_of_rule finrank_point_EQ_eq_three.le htors hGZ

end TauTrack.RankLadder.Rung3.Isogeny139
