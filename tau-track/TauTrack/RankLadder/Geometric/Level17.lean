/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Geometric.Basic
import TauTrack.GrossPrime.Q17Gross

/-!
# Level `17`: where the CM points of discriminant `D` live, for every `−150 ≤ D < 0`

For each of the 47 fundamental discriminants `−150 ≤ D < 0` (`Geometric.fundList`), the embedding
vector `e(D) = (eᵢ(D))ᵢ` of the 2 maximal orders of the quaternion algebra ramified at `17` and `∞`
is computed by the kernel (2 box counts per `D`, `ncard_ternSet_eq_of_boxCheck`), and `χ_D(17)` is
evaluated as a Jacobi symbol.

`e(D)` is `GrossPrime.Q17.emb17` (`eᵢ(D) = #{y : yᵀ S17ᵢ y = |D|}`), `ψ = psi17_0`, and the input of
Gross's formula at `D` is Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`, B. Gross 1987).

* `level`: the level as a `GrossLevel`.
* `emb_m*`: **`e(D)` for every fundamental `−150 ≤ D < 0`**.
* `emb_eq_zero_iff`: **`e(D) = 0 ⟺ χ_D(17) = 1`**, i.e. `e(D)` vanishes exactly when `17` splits in
  `ℚ(√D)`, for every fundamental `D` with `−150 ≤ D < 0`. In this range `17` splits for
  22 discriminants, is inert for 21 and ramifies for 4.
* `eichlerVanishing`, `parityBit_eq_ite`: the same as `GrossLevel.EichlerVanishing`, and
  **`π_D = [e(D) = 0]`**.

The vectors and the agreement with Eichler's count `Σᵢ eᵢ(D)/2wᵢ = (1 − χ_D(17))·h(D)/#O_D^×` at
every `D` were checked first with PARI (`qfbclassno`, `kronecker`); the kernel checks here do not
use that computation. Classical links: M. Eichler (1955); B. Gross (1987), §1–§3.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
  TauCeti.Multiquadratic
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q17
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossPrime (GrossProp64 grossPoint)
open TauTrack.GrossPrime.Q17 (emb17 gross_formula_17)
open TauTrack.BSDLadder.Level17

noncomputable section

namespace TauTrack.RankLadder.Geometric.L17

/-- **Level `17`** as a `GrossLevel`: the input at `D` is Gross's Proposition 6.4 for `c_D`. -/
def level : GrossLevel where
  N := 17
  n := 2
  f := cusp17
  ψ := psi17_0
  w := w17
  w_pos := by decide
  emb := emb17
  q := 4
  hq := by norm_num
  input := @fun D _ hD ↦ GrossProp64 17 latAll17 hD (grossPoint w17 (emb17 D))
  formula := @fun _ _ hD hneg hχ hP ↦ gross_formula_17 hneg hD (by rwa [Nat.cast_ofNat] at hχ) hP

/-- `e(-3) = [2, 0]`. -/
theorem emb_m3 : emb17 (-3) = ![2, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 3) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m3 : emb17 (-3) = 0 ↔ jacobiSym (-3) 17 = 1 := by
  rw [emb_m3, show jacobiSym (-3) 17 = -1 by norm_num]
  decide

/-- `e(-4) = [0, 0]`. -/
theorem emb_m4 : emb17 (-4) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 4) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m4 : emb17 (-4) = 0 ↔ jacobiSym (-4) 17 = 1 := by
  rw [emb_m4, show jacobiSym (-4) 17 = 1 by norm_num]
  decide

/-- `e(-7) = [0, 2]`. -/
theorem emb_m7 : emb17 (-7) = ![0, 2] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 7) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 7) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m7 : emb17 (-7) = 0 ↔ jacobiSym (-7) 17 = 1 := by
  rw [emb_m7, show jacobiSym (-7) 17 = -1 by norm_num]
  decide

/-- `e(-8) = [0, 0]`. -/
theorem emb_m8 : emb17 (-8) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 8) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 8) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m8 : emb17 (-8) = 0 ↔ jacobiSym (-8) 17 = 1 := by
  rw [emb_m8, show jacobiSym (-8) 17 = 1 by norm_num]
  decide

/-- `e(-11) = [0, 2]`. -/
theorem emb_m11 : emb17 (-11) = ![0, 2] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 11) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 11) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m11 : emb17 (-11) = 0 ↔ jacobiSym (-11) 17 = 1 := by
  rw [emb_m11, show jacobiSym (-11) 17 = -1 by norm_num]
  decide

/-- `e(-15) = [0, 0]`. -/
theorem emb_m15 : emb17 (-15) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 15) 2 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 15) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m15 : emb17 (-15) = 0 ↔ jacobiSym (-15) 17 = 1 := by
  rw [emb_m15, show jacobiSym (-15) 17 = 1 by norm_num]
  decide

/-- `e(-19) = [0, 0]`. -/
theorem emb_m19 : emb17 (-19) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 19) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 19) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m19 : emb17 (-19) = 0 ↔ jacobiSym (-19) 17 = 1 := by
  rw [emb_m19, show jacobiSym (-19) 17 = 1 by norm_num]
  decide

/-- `e(-20) = [0, 4]`. -/
theorem emb_m20 : emb17 (-20) = ![0, 4] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 20) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 20) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m20 : emb17 (-20) = 0 ↔ jacobiSym (-20) 17 = 1 := by
  rw [emb_m20, show jacobiSym (-20) 17 = -1 by norm_num]
  decide

/-- `e(-23) = [6, 4]`. -/
theorem emb_m23 : emb17 (-23) = ![6, 4] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 23) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 23) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m23 : emb17 (-23) = 0 ↔ jacobiSym (-23) 17 = 1 := by
  rw [emb_m23, show jacobiSym (-23) 17 = -1 by norm_num]
  decide

/-- `e(-24) = [6, 2]`. -/
theorem emb_m24 : emb17 (-24) = ![6, 2] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 24) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 24) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m24 : emb17 (-24) = 0 ↔ jacobiSym (-24) 17 = 1 := by
  rw [emb_m24, show jacobiSym (-24) 17 = -1 by norm_num]
  decide

/-- `e(-31) = [6, 4]`. -/
theorem emb_m31 : emb17 (-31) = ![6, 4] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 31) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 31) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m31 : emb17 (-31) = 0 ↔ jacobiSym (-31) 17 = 1 := by
  rw [emb_m31, show jacobiSym (-31) 17 = -1 by norm_num]
  decide

/-- `e(-35) = [0, 0]`. -/
theorem emb_m35 : emb17 (-35) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 35) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 35) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m35 : emb17 (-35) = 0 ↔ jacobiSym (-35) 17 = 1 := by
  rw [emb_m35, show jacobiSym (-35) 17 = 1 by norm_num]
  decide

/-- `e(-39) = [6, 6]`. -/
theorem emb_m39 : emb17 (-39) = ![6, 6] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 39) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 39) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m39 : emb17 (-39) = 0 ↔ jacobiSym (-39) 17 = 1 := by
  rw [emb_m39, show jacobiSym (-39) 17 = -1 by norm_num]
  decide

/-- `e(-40) = [0, 4]`. -/
theorem emb_m40 : emb17 (-40) = ![0, 4] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 40) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 40) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m40 : emb17 (-40) = 0 ↔ jacobiSym (-40) 17 = 1 := by
  rw [emb_m40, show jacobiSym (-40) 17 = -1 by norm_num]
  decide

/-- `e(-43) = [0, 0]`. -/
theorem emb_m43 : emb17 (-43) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 43) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 43) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m43 : emb17 (-43) = 0 ↔ jacobiSym (-43) 17 = 1 := by
  rw [emb_m43, show jacobiSym (-43) 17 = 1 by norm_num]
  decide

/-- `e(-47) = [0, 0]`. -/
theorem emb_m47 : emb17 (-47) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 47) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 47) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m47 : emb17 (-47) = 0 ↔ jacobiSym (-47) 17 = 1 := by
  rw [emb_m47, show jacobiSym (-47) 17 = 1 by norm_num]
  decide

/-- `e(-51) = [0, 2]`. -/
theorem emb_m51 : emb17 (-51) = ![0, 2] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 51) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 51) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m51 : emb17 (-51) = 0 ↔ jacobiSym (-51) 17 = 1 := by
  rw [emb_m51, show jacobiSym (-51) 17 = 0 by norm_num]
  decide

/-- `e(-52) = [0, 0]`. -/
theorem emb_m52 : emb17 (-52) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 52) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 52) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m52 : emb17 (-52) = 0 ↔ jacobiSym (-52) 17 = 1 := by
  rw [emb_m52, show jacobiSym (-52) 17 = 1 by norm_num]
  decide

/-- `e(-55) = [0, 0]`. -/
theorem emb_m55 : emb17 (-55) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 55) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 55) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m55 : emb17 (-55) = 0 ↔ jacobiSym (-55) 17 = 1 := by
  rw [emb_m55, show jacobiSym (-55) 17 = 1 by norm_num]
  decide

/-- `e(-56) = [6, 6]`. -/
theorem emb_m56 : emb17 (-56) = ![6, 6] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 56) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 56) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m56 : emb17 (-56) = 0 ↔ jacobiSym (-56) 17 = 1 := by
  rw [emb_m56, show jacobiSym (-56) 17 = -1 by norm_num]
  decide

/-- `e(-59) = [0, 0]`. -/
theorem emb_m59 : emb17 (-59) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 59) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 59) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m59 : emb17 (-59) = 0 ↔ jacobiSym (-59) 17 = 1 := by
  rw [emb_m59, show jacobiSym (-59) 17 = 1 by norm_num]
  decide

/-- `e(-67) = [0, 0]`. -/
theorem emb_m67 : emb17 (-67) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 67) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 67) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m67 : emb17 (-67) = 0 ↔ jacobiSym (-67) 17 = 1 := by
  rw [emb_m67, show jacobiSym (-67) 17 = 1 by norm_num]
  decide

/-- `e(-68) = [6, 2]`. -/
theorem emb_m68 : emb17 (-68) = ![6, 2] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 68) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 68) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m68 : emb17 (-68) = 0 ↔ jacobiSym (-68) 17 = 1 := by
  rw [emb_m68, show jacobiSym (-68) 17 = 0 by norm_num]
  decide

/-- `e(-71) = [12, 10]`. -/
theorem emb_m71 : emb17 (-71) = ![12, 10] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 71) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 71) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m71 : emb17 (-71) = 0 ↔ jacobiSym (-71) 17 = 1 := by
  rw [emb_m71, show jacobiSym (-71) 17 = -1 by norm_num]
  decide

/-- `e(-79) = [6, 8]`. -/
theorem emb_m79 : emb17 (-79) = ![6, 8] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 79) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 79) 3 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m79 : emb17 (-79) = 0 ↔ jacobiSym (-79) 17 = 1 := by
  rw [emb_m79, show jacobiSym (-79) 17 = -1 by norm_num]
  decide

/-- `e(-83) = [0, 0]`. -/
theorem emb_m83 : emb17 (-83) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 83) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 83) 3 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m83 : emb17 (-83) = 0 ↔ jacobiSym (-83) 17 = 1 := by
  rw [emb_m83, show jacobiSym (-83) 17 = 1 by norm_num]
  decide

/-- `e(-84) = [0, 0]`. -/
theorem emb_m84 : emb17 (-84) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 84) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 84) 3 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m84 : emb17 (-84) = 0 ↔ jacobiSym (-84) 17 = 1 := by
  rw [emb_m84, show jacobiSym (-84) 17 = 1 by norm_num]
  decide

/-- `e(-87) = [0, 0]`. -/
theorem emb_m87 : emb17 (-87) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 87) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 87) 3 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m87 : emb17 (-87) = 0 ↔ jacobiSym (-87) 17 = 1 := by
  rw [emb_m87, show jacobiSym (-87) 17 = 1 by norm_num]
  decide

/-- `e(-88) = [6, 2]`. -/
theorem emb_m88 : emb17 (-88) = ![6, 2] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 88) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 88) 3 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m88 : emb17 (-88) = 0 ↔ jacobiSym (-88) 17 = 1 := by
  rw [emb_m88, show jacobiSym (-88) 17 = -1 by norm_num]
  decide

/-- `e(-91) = [6, 2]`. -/
theorem emb_m91 : emb17 (-91) = ![6, 2] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 91) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 91) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m91 : emb17 (-91) = 0 ↔ jacobiSym (-91) 17 = 1 := by
  rw [emb_m91, show jacobiSym (-91) 17 = -1 by norm_num]
  decide

/-- `e(-95) = [12, 12]`. -/
theorem emb_m95 : emb17 (-95) = ![12, 12] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 95) 5 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 95) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m95 : emb17 (-95) = 0 ↔ jacobiSym (-95) 17 = 1 := by
  rw [emb_m95, show jacobiSym (-95) 17 = -1 by norm_num]
  decide

/-- `e(-103) = [0, 0]`. -/
theorem emb_m103 : emb17 (-103) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 103) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 103) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m103 : emb17 (-103) = 0 ↔ jacobiSym (-103) 17 = 1 := by
  rw [emb_m103, show jacobiSym (-103) 17 = 1 by norm_num]
  decide

/-- `e(-104) = [0, 0]`. -/
theorem emb_m104 : emb17 (-104) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 104) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 104) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m104 : emb17 (-104) = 0 ↔ jacobiSym (-104) 17 = 1 := by
  rw [emb_m104, show jacobiSym (-104) 17 = 1 by norm_num]
  decide

/-- `e(-107) = [6, 4]`. -/
theorem emb_m107 : emb17 (-107) = ![6, 4] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 107) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 107) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m107 : emb17 (-107) = 0 ↔ jacobiSym (-107) 17 = 1 := by
  rw [emb_m107, show jacobiSym (-107) 17 = -1 by norm_num]
  decide

/-- `e(-111) = [0, 0]`. -/
theorem emb_m111 : emb17 (-111) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 111) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 111) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m111 : emb17 (-111) = 0 ↔ jacobiSym (-111) 17 = 1 := by
  rw [emb_m111, show jacobiSym (-111) 17 = 1 by norm_num]
  decide

/-- `e(-115) = [0, 0]`. -/
theorem emb_m115 : emb17 (-115) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 115) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 115) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m115 : emb17 (-115) = 0 ↔ jacobiSym (-115) 17 = 1 := by
  rw [emb_m115, show jacobiSym (-115) 17 = 1 by norm_num]
  decide

/-- `e(-116) = [12, 8]`. -/
theorem emb_m116 : emb17 (-116) = ![12, 8] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 116) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 116) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m116 : emb17 (-116) = 0 ↔ jacobiSym (-116) 17 = 1 := by
  rw [emb_m116, show jacobiSym (-116) 17 = -1 by norm_num]
  decide

/-- `e(-119) = [6, 8]`. -/
theorem emb_m119 : emb17 (-119) = ![6, 8] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 119) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 119) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m119 : emb17 (-119) = 0 ↔ jacobiSym (-119) 17 = 1 := by
  rw [emb_m119, show jacobiSym (-119) 17 = 0 by norm_num]
  decide

/-- `e(-120) = [0, 0]`. -/
theorem emb_m120 : emb17 (-120) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 120) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 120) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m120 : emb17 (-120) = 0 ↔ jacobiSym (-120) 17 = 1 := by
  rw [emb_m120, show jacobiSym (-120) 17 = 1 by norm_num]
  decide

/-- `e(-123) = [0, 0]`. -/
theorem emb_m123 : emb17 (-123) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 123) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 123) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m123 : emb17 (-123) = 0 ↔ jacobiSym (-123) 17 = 1 := by
  rw [emb_m123, show jacobiSym (-123) 17 = 1 by norm_num]
  decide

/-- `e(-127) = [0, 0]`. -/
theorem emb_m127 : emb17 (-127) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 127) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 127) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m127 : emb17 (-127) = 0 ↔ jacobiSym (-127) 17 = 1 := by
  rw [emb_m127, show jacobiSym (-127) 17 = 1 by norm_num]
  decide

/-- `e(-131) = [6, 8]`. -/
theorem emb_m131 : emb17 (-131) = ![6, 8] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 131) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 131) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m131 : emb17 (-131) = 0 ↔ jacobiSym (-131) 17 = 1 := by
  rw [emb_m131, show jacobiSym (-131) 17 = -1 by norm_num]
  decide

/-- `e(-132) = [0, 0]`. -/
theorem emb_m132 : emb17 (-132) = ![0, 0] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 132) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 132) 4 3 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m132 : emb17 (-132) = 0 ↔ jacobiSym (-132) 17 = 1 := by
  rw [emb_m132, show jacobiSym (-132) 17 = 1 by norm_num]
  decide

/-- `e(-136) = [0, 4]`. -/
theorem emb_m136 : emb17 (-136) = ![0, 4] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 136) 6 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 136) 4 4 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m136 : emb17 (-136) = 0 ↔ jacobiSym (-136) 17 = 1 := by
  rw [emb_m136, show jacobiSym (-136) 17 = 0 by norm_num]
  decide

/-- `e(-139) = [0, 6]`. -/
theorem emb_m139 : emb17 (-139) = ![0, 6] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 139) 7 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 139) 4 4 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m139 : emb17 (-139) = 0 ↔ jacobiSym (-139) 17 = 1 := by
  rw [emb_m139, show jacobiSym (-139) 17 = -1 by norm_num]
  decide

/-- `e(-143) = [18, 14]`. -/
theorem emb_m143 : emb17 (-143) = ![18, 14] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 143) 7 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 143) 5 4 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m143 : emb17 (-143) = 0 ↔ jacobiSym (-143) 17 = 1 := by
  rw [emb_m143, show jacobiSym (-143) 17 = -1 by norm_num]
  decide

/-- `e(-148) = [0, 4]`. -/
theorem emb_m148 : emb17 (-148) = ![0, 4] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 0) (n := 148) 7 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb17, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S17 1) (n := 148) 5 4 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m148 : emb17 (-148) = 0 ↔ jacobiSym (-148) 17 = 1 := by
  rw [emb_m148, show jacobiSym (-148) 17 = -1 by norm_num]
  decide

/-- **`e(D) = 0` exactly when `17` splits in `ℚ(√D)`**, for every fundamental `−150 ≤ D < 0`. -/
theorem emb_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D) (hneg : D < 0) :
    emb17 D = 0 ↔ fundamentalDiscriminantChar D hD ((17 : ℕ) : ZMod D.natAbs) = 1 := by
  rw [fundamentalDiscriminantChar_natCast_eq_jacobiSym hD ⟨8, by norm_num⟩]
  have h := mem_fundList hD hlo hneg
  simp only [fundList, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [split_m3, split_m4, split_m7, split_m8, split_m11, split_m15, split_m19, split_m20, split_m23, split_m24, split_m31, split_m35, split_m39, split_m40, split_m43, split_m47, split_m51, split_m52, split_m55, split_m56, split_m59, split_m67, split_m68, split_m71, split_m79, split_m83, split_m84, split_m87, split_m88, split_m91, split_m95, split_m103, split_m104, split_m107, split_m111, split_m115, split_m116, split_m119, split_m120, split_m123, split_m127, split_m131, split_m132, split_m136, split_m139, split_m143, split_m148]

/-- **Eichler's vanishing at level `17`** for every fundamental `−150 ≤ D < 0`. -/
theorem eichlerVanishing {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : level.EichlerVanishing hD :=
  emb_eq_zero_iff hD hlo hneg

/-- **`π_D = [e(D) = 0]` at level `17`** for every fundamental `−150 ≤ D < 0`. -/
theorem parityBit_eq_ite {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : parityBit hD 17 = if emb17 D = 0 then 1 else 0 :=
  GrossLevel.parityBit_eq_ite (Λ := level) (eichlerVanishing hD hlo hneg)

end TauTrack.RankLadder.Geometric.L17
