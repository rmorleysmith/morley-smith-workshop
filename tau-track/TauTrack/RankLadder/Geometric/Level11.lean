/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Geometric.Basic
import TauTrack.GrossPrime.Q11Gross

/-!
# Level `11`: where the CM points of discriminant `D` live, for every `−150 ≤ D < 0`

For each of the 47 fundamental discriminants `−150 ≤ D < 0` (`Geometric.fundList`), the embedding
vector `e(D) = (eᵢ(D))ᵢ` of the 2 maximal orders of the quaternion algebra ramified at `11` and `∞`
is computed by the kernel (2 box counts per `D`, `ncard_ternSet_eq_of_boxCheck`), and `χ_D(11)` is
evaluated as a Jacobi symbol.

`e(D)` is `GrossPrime.Q11.emb11` (`eᵢ(D) = #{y : yᵀ S11ᵢ y = |D|}`), `ψ = psi11_0`, and the input of
Gross's formula at `D` is Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`, B. Gross 1987).

* `level`: the level as a `GrossLevel`.
* `emb_m*`: **`e(D)` for every fundamental `−150 ≤ D < 0`**.
* `emb_eq_zero_iff`: **`e(D) = 0 ⟺ χ_D(11) = 1`**, i.e. `e(D)` vanishes exactly when `11` splits in
  `ℚ(√D)`, for every fundamental `D` with `−150 ≤ D < 0`. In this range `11` splits for
  23 discriminants, is inert for 19 and ramifies for 5.
* `eichlerVanishing`, `parityBit_eq_ite`: the same as `GrossLevel.EichlerVanishing`, and
  **`π_D = [e(D) = 0]`**.

The vectors and the agreement with Eichler's count `Σᵢ eᵢ(D)/2wᵢ = (1 − χ_D(11))·h(D)/#O_D^×` at
every `D` were checked first with PARI (`qfbclassno`, `kronecker`); the kernel checks here do not
use that computation. Classical links: M. Eichler (1955); B. Gross (1987), §1–§3.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
  TauCeti.Multiquadratic
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q11
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossPrime (GrossProp64 grossPoint)
open TauTrack.GrossPrime.Q11 (emb11 gross_formula_11)
open TauTrack

noncomputable section

namespace TauTrack.RankLadder.Geometric.L11

/-- **Level `11`** as a `GrossLevel`: the input at `D` is Gross's Proposition 6.4 for `c_D`. -/
def level : GrossLevel where
  N := 11
  n := 2
  f := eta11Form
  ψ := psi11_0
  w := w11
  w_pos := by decide
  emb := emb11
  q := 5
  hq := by norm_num
  input := @fun D _ hD ↦ GrossProp64 11 latAll11 hD (grossPoint w11 (emb11 D))
  formula := @fun _ _ hD hneg hχ hP ↦ gross_formula_11 hneg hD (by rwa [Nat.cast_ofNat] at hχ) hP

/-- `e(-3) = [0, 2]`. -/
theorem emb_m3 : emb11 (-3) = ![0, 2] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 3) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m3 : emb11 (-3) = 0 ↔ jacobiSym (-3) 11 = 1 := by
  rw [emb_m3, show jacobiSym (-3) 11 = -1 by norm_num]
  decide

/-- `e(-4) = [2, 0]`. -/
theorem emb_m4 : emb11 (-4) = ![2, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 4) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 4) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m4 : emb11 (-4) = 0 ↔ jacobiSym (-4) 11 = 1 := by
  rw [emb_m4, show jacobiSym (-4) 11 = -1 by norm_num]
  decide

/-- `e(-7) = [0, 0]`. -/
theorem emb_m7 : emb11 (-7) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 7) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 7) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m7 : emb11 (-7) = 0 ↔ jacobiSym (-7) 11 = 1 := by
  rw [emb_m7, show jacobiSym (-7) 11 = 1 by norm_num]
  decide

/-- `e(-8) = [0, 0]`. -/
theorem emb_m8 : emb11 (-8) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 8) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 8) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m8 : emb11 (-8) = 0 ↔ jacobiSym (-8) 11 = 1 := by
  rw [emb_m8, show jacobiSym (-8) 11 = 1 by norm_num]
  decide

/-- `e(-11) = [2, 0]`. -/
theorem emb_m11 : emb11 (-11) = ![2, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 11) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 11) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m11 : emb11 (-11) = 0 ↔ jacobiSym (-11) 11 = 1 := by
  rw [emb_m11, show jacobiSym (-11) 11 = 0 by norm_num]
  decide

/-- `e(-15) = [4, 6]`. -/
theorem emb_m15 : emb11 (-15) = ![4, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 15) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 15) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m15 : emb11 (-15) = 0 ↔ jacobiSym (-15) 11 = 1 := by
  rw [emb_m15, show jacobiSym (-15) 11 = -1 by norm_num]
  decide

/-- `e(-19) = [0, 0]`. -/
theorem emb_m19 : emb11 (-19) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 19) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 19) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m19 : emb11 (-19) = 0 ↔ jacobiSym (-19) 11 = 1 := by
  rw [emb_m19, show jacobiSym (-19) 11 = 1 by norm_num]
  decide

/-- `e(-20) = [4, 6]`. -/
theorem emb_m20 : emb11 (-20) = ![4, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 20) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 20) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m20 : emb11 (-20) = 0 ↔ jacobiSym (-20) 11 = 1 := by
  rw [emb_m20, show jacobiSym (-20) 11 = -1 by norm_num]
  decide

/-- `e(-23) = [8, 6]`. -/
theorem emb_m23 : emb11 (-23) = ![8, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 23) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 23) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m23 : emb11 (-23) = 0 ↔ jacobiSym (-23) 11 = 1 := by
  rw [emb_m23, show jacobiSym (-23) 11 = -1 by norm_num]
  decide

/-- `e(-24) = [0, 0]`. -/
theorem emb_m24 : emb11 (-24) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 24) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 24) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m24 : emb11 (-24) = 0 ↔ jacobiSym (-24) 11 = 1 := by
  rw [emb_m24, show jacobiSym (-24) 11 = 1 by norm_num]
  decide

/-- `e(-31) = [8, 6]`. -/
theorem emb_m31 : emb11 (-31) = ![8, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 31) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 31) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m31 : emb11 (-31) = 0 ↔ jacobiSym (-31) 11 = 1 := by
  rw [emb_m31, show jacobiSym (-31) 11 = -1 by norm_num]
  decide

/-- `e(-35) = [0, 0]`. -/
theorem emb_m35 : emb11 (-35) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 35) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 35) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m35 : emb11 (-35) = 0 ↔ jacobiSym (-35) 11 = 1 := by
  rw [emb_m35, show jacobiSym (-35) 11 = 1 by norm_num]
  decide

/-- `e(-39) = [0, 0]`. -/
theorem emb_m39 : emb11 (-39) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 39) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 39) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m39 : emb11 (-39) = 0 ↔ jacobiSym (-39) 11 = 1 := by
  rw [emb_m39, show jacobiSym (-39) 11 = 1 by norm_num]
  decide

/-- `e(-40) = [0, 0]`. -/
theorem emb_m40 : emb11 (-40) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 40) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 40) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m40 : emb11 (-40) = 0 ↔ jacobiSym (-40) 11 = 1 := by
  rw [emb_m40, show jacobiSym (-40) 11 = 1 by norm_num]
  decide

/-- `e(-43) = [0, 0]`. -/
theorem emb_m43 : emb11 (-43) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 43) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 43) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m43 : emb11 (-43) = 0 ↔ jacobiSym (-43) 11 = 1 := by
  rw [emb_m43, show jacobiSym (-43) 11 = 1 by norm_num]
  decide

/-- `e(-47) = [12, 12]`. -/
theorem emb_m47 : emb11 (-47) = ![12, 12] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 47) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 47) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m47 : emb11 (-47) = 0 ↔ jacobiSym (-47) 11 = 1 := by
  rw [emb_m47, show jacobiSym (-47) 11 = -1 by norm_num]
  decide

/-- `e(-51) = [0, 0]`. -/
theorem emb_m51 : emb11 (-51) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 51) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 51) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m51 : emb11 (-51) = 0 ↔ jacobiSym (-51) 11 = 1 := by
  rw [emb_m51, show jacobiSym (-51) 11 = 1 by norm_num]
  decide

/-- `e(-52) = [0, 0]`. -/
theorem emb_m52 : emb11 (-52) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 52) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 52) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m52 : emb11 (-52) = 0 ↔ jacobiSym (-52) 11 = 1 := by
  rw [emb_m52, show jacobiSym (-52) 11 = 1 by norm_num]
  decide

/-- `e(-55) = [4, 6]`. -/
theorem emb_m55 : emb11 (-55) = ![4, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 55) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 55) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m55 : emb11 (-55) = 0 ↔ jacobiSym (-55) 11 = 1 := by
  rw [emb_m55, show jacobiSym (-55) 11 = 0 by norm_num]
  decide

/-- `e(-56) = [8, 12]`. -/
theorem emb_m56 : emb11 (-56) = ![8, 12] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 56) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 56) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m56 : emb11 (-56) = 0 ↔ jacobiSym (-56) 11 = 1 := by
  rw [emb_m56, show jacobiSym (-56) 11 = -1 by norm_num]
  decide

/-- `e(-59) = [8, 6]`. -/
theorem emb_m59 : emb11 (-59) = ![8, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 59) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 59) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m59 : emb11 (-59) = 0 ↔ jacobiSym (-59) 11 = 1 := by
  rw [emb_m59, show jacobiSym (-59) 11 = -1 by norm_num]
  decide

/-- `e(-67) = [0, 6]`. -/
theorem emb_m67 : emb11 (-67) = ![0, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 67) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 67) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m67 : emb11 (-67) = 0 ↔ jacobiSym (-67) 11 = 1 := by
  rw [emb_m67, show jacobiSym (-67) 11 = -1 by norm_num]
  decide

/-- `e(-68) = [0, 0]`. -/
theorem emb_m68 : emb11 (-68) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 68) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 68) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m68 : emb11 (-68) = 0 ↔ jacobiSym (-68) 11 = 1 := by
  rw [emb_m68, show jacobiSym (-68) 11 = 1 by norm_num]
  decide

/-- `e(-71) = [16, 18]`. -/
theorem emb_m71 : emb11 (-71) = ![16, 18] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 71) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 71) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m71 : emb11 (-71) = 0 ↔ jacobiSym (-71) 11 = 1 := by
  rw [emb_m71, show jacobiSym (-71) 11 = -1 by norm_num]
  decide

/-- `e(-79) = [0, 0]`. -/
theorem emb_m79 : emb11 (-79) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 79) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 79) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m79 : emb11 (-79) = 0 ↔ jacobiSym (-79) 11 = 1 := by
  rw [emb_m79, show jacobiSym (-79) 11 = 1 by norm_num]
  decide

/-- `e(-83) = [0, 0]`. -/
theorem emb_m83 : emb11 (-83) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 83) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 83) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m83 : emb11 (-83) = 0 ↔ jacobiSym (-83) 11 = 1 := by
  rw [emb_m83, show jacobiSym (-83) 11 = 1 by norm_num]
  decide

/-- `e(-84) = [0, 0]`. -/
theorem emb_m84 : emb11 (-84) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 84) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 84) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m84 : emb11 (-84) = 0 ↔ jacobiSym (-84) 11 = 1 := by
  rw [emb_m84, show jacobiSym (-84) 11 = 1 by norm_num]
  decide

/-- `e(-87) = [0, 0]`. -/
theorem emb_m87 : emb11 (-87) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 87) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 87) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m87 : emb11 (-87) = 0 ↔ jacobiSym (-87) 11 = 1 := by
  rw [emb_m87, show jacobiSym (-87) 11 = 1 by norm_num]
  decide

/-- `e(-88) = [4, 0]`. -/
theorem emb_m88 : emb11 (-88) = ![4, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 88) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 88) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m88 : emb11 (-88) = 0 ↔ jacobiSym (-88) 11 = 1 := by
  rw [emb_m88, show jacobiSym (-88) 11 = 0 by norm_num]
  decide

/-- `e(-91) = [8, 0]`. -/
theorem emb_m91 : emb11 (-91) = ![8, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 91) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 91) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m91 : emb11 (-91) = 0 ↔ jacobiSym (-91) 11 = 1 := by
  rw [emb_m91, show jacobiSym (-91) 11 = -1 by norm_num]
  decide

/-- `e(-95) = [0, 0]`. -/
theorem emb_m95 : emb11 (-95) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 95) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 95) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m95 : emb11 (-95) = 0 ↔ jacobiSym (-95) 11 = 1 := by
  rw [emb_m95, show jacobiSym (-95) 11 = 1 by norm_num]
  decide

/-- `e(-103) = [12, 12]`. -/
theorem emb_m103 : emb11 (-103) = ![12, 12] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 103) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 103) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m103 : emb11 (-103) = 0 ↔ jacobiSym (-103) 11 = 1 := by
  rw [emb_m103, show jacobiSym (-103) 11 = -1 by norm_num]
  decide

/-- `e(-104) = [16, 12]`. -/
theorem emb_m104 : emb11 (-104) = ![16, 12] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 104) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 104) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m104 : emb11 (-104) = 0 ↔ jacobiSym (-104) 11 = 1 := by
  rw [emb_m104, show jacobiSym (-104) 11 = -1 by norm_num]
  decide

/-- `e(-107) = [0, 0]`. -/
theorem emb_m107 : emb11 (-107) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 107) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 107) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m107 : emb11 (-107) = 0 ↔ jacobiSym (-107) 11 = 1 := by
  rw [emb_m107, show jacobiSym (-107) 11 = 1 by norm_num]
  decide

/-- `e(-111) = [20, 18]`. -/
theorem emb_m111 : emb11 (-111) = ![20, 18] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 111) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 111) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m111 : emb11 (-111) = 0 ↔ jacobiSym (-111) 11 = 1 := by
  rw [emb_m111, show jacobiSym (-111) 11 = -1 by norm_num]
  decide

/-- `e(-115) = [4, 6]`. -/
theorem emb_m115 : emb11 (-115) = ![4, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 115) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 115) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m115 : emb11 (-115) = 0 ↔ jacobiSym (-115) 11 = 1 := by
  rw [emb_m115, show jacobiSym (-115) 11 = -1 by norm_num]
  decide

/-- `e(-116) = [0, 0]`. -/
theorem emb_m116 : emb11 (-116) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 116) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 116) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m116 : emb11 (-116) = 0 ↔ jacobiSym (-116) 11 = 1 := by
  rw [emb_m116, show jacobiSym (-116) 11 = 1 by norm_num]
  decide

/-- `e(-119) = [24, 24]`. -/
theorem emb_m119 : emb11 (-119) = ![24, 24] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 119) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 119) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m119 : emb11 (-119) = 0 ↔ jacobiSym (-119) 11 = 1 := by
  rw [emb_m119, show jacobiSym (-119) 11 = -1 by norm_num]
  decide

/-- `e(-120) = [0, 0]`. -/
theorem emb_m120 : emb11 (-120) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 120) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 120) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m120 : emb11 (-120) = 0 ↔ jacobiSym (-120) 11 = 1 := by
  rw [emb_m120, show jacobiSym (-120) 11 = 1 by norm_num]
  decide

/-- `e(-123) = [0, 0]`. -/
theorem emb_m123 : emb11 (-123) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 123) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 123) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m123 : emb11 (-123) = 0 ↔ jacobiSym (-123) 11 = 1 := by
  rw [emb_m123, show jacobiSym (-123) 11 = 1 by norm_num]
  decide

/-- `e(-127) = [0, 0]`. -/
theorem emb_m127 : emb11 (-127) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 127) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 127) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m127 : emb11 (-127) = 0 ↔ jacobiSym (-127) 11 = 1 := by
  rw [emb_m127, show jacobiSym (-127) 11 = 1 by norm_num]
  decide

/-- `e(-131) = [0, 0]`. -/
theorem emb_m131 : emb11 (-131) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 131) 5 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 131) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m131 : emb11 (-131) = 0 ↔ jacobiSym (-131) 11 = 1 := by
  rw [emb_m131, show jacobiSym (-131) 11 = 1 by norm_num]
  decide

/-- `e(-132) = [4, 6]`. -/
theorem emb_m132 : emb11 (-132) = ![4, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 132) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 132) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m132 : emb11 (-132) = 0 ↔ jacobiSym (-132) 11 = 1 := by
  rw [emb_m132, show jacobiSym (-132) 11 = 0 by norm_num]
  decide

/-- `e(-136) = [8, 12]`. -/
theorem emb_m136 : emb11 (-136) = ![8, 12] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 136) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 136) 7 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m136 : emb11 (-136) = 0 ↔ jacobiSym (-136) 11 = 1 := by
  rw [emb_m136, show jacobiSym (-136) 11 = -1 by norm_num]
  decide

/-- `e(-139) = [0, 0]`. -/
theorem emb_m139 : emb11 (-139) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 139) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 139) 7 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m139 : emb11 (-139) = 0 ↔ jacobiSym (-139) 11 = 1 := by
  rw [emb_m139, show jacobiSym (-139) 11 = 1 by norm_num]
  decide

/-- `e(-143) = [12, 12]`. -/
theorem emb_m143 : emb11 (-143) = ![12, 12] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 143) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 143) 7 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m143 : emb11 (-143) = 0 ↔ jacobiSym (-143) 11 = 1 := by
  rw [emb_m143, show jacobiSym (-143) 11 = 0 by norm_num]
  decide

/-- `e(-148) = [4, 6]`. -/
theorem emb_m148 : emb11 (-148) = ![4, 6] := by
  funext i
  fin_cases i
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 0) (n := 148) 6 3 3
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb11, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S11 1) (n := 148) 7 3 3
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m148 : emb11 (-148) = 0 ↔ jacobiSym (-148) 11 = 1 := by
  rw [emb_m148, show jacobiSym (-148) 11 = -1 by norm_num]
  decide

/-- **`e(D) = 0` exactly when `11` splits in `ℚ(√D)`**, for every fundamental `−150 ≤ D < 0`. -/
theorem emb_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D) (hneg : D < 0) :
    emb11 D = 0 ↔ fundamentalDiscriminantChar D hD ((11 : ℕ) : ZMod D.natAbs) = 1 := by
  rw [fundamentalDiscriminantChar_natCast_eq_jacobiSym hD ⟨5, by norm_num⟩]
  have h := mem_fundList hD hlo hneg
  simp only [fundList, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [split_m3, split_m4, split_m7, split_m8, split_m11, split_m15, split_m19, split_m20, split_m23, split_m24, split_m31, split_m35, split_m39, split_m40, split_m43, split_m47, split_m51, split_m52, split_m55, split_m56, split_m59, split_m67, split_m68, split_m71, split_m79, split_m83, split_m84, split_m87, split_m88, split_m91, split_m95, split_m103, split_m104, split_m107, split_m111, split_m115, split_m116, split_m119, split_m120, split_m123, split_m127, split_m131, split_m132, split_m136, split_m139, split_m143, split_m148]

/-- **Eichler's vanishing at level `11`** for every fundamental `−150 ≤ D < 0`. -/
theorem eichlerVanishing {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : level.EichlerVanishing hD :=
  emb_eq_zero_iff hD hlo hneg

/-- **`π_D = [e(D) = 0]` at level `11`** for every fundamental `−150 ≤ D < 0`. -/
theorem parityBit_eq_ite {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : parityBit hD 11 = if emb11 D = 0 then 1 else 0 :=
  GrossLevel.parityBit_eq_ite (Λ := level) (eichlerVanishing hD hlo hneg)

end TauTrack.RankLadder.Geometric.L11
