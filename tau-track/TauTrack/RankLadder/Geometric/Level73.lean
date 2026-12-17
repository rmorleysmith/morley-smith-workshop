/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Geometric.Basic
import TauTrack.GrossPrime.Q73Gross

/-!
# Level `73`: where the CM points of discriminant `D` live, for every `−150 ≤ D < 0`

For each of the 47 fundamental discriminants `−150 ≤ D < 0` (`Geometric.fundList`), the embedding
vector `e(D) = (eᵢ(D))ᵢ` of the 6 maximal orders of the quaternion algebra ramified at `73` and `∞`
is computed by the kernel (6 box counts per `D`, `ncard_ternSet_eq_of_boxCheck`), and `χ_D(73)` is
evaluated as a Jacobi symbol.

`e(D)` is `GrossPrime.Q73.emb73` (`eᵢ(D) = #{y : yᵀ S73ᵢ y = |D|}`), `ψ = psi73_0`, and the input of
Gross's formula at `D` is Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`, B. Gross 1987).

* `level`: the level as a `GrossLevel`.
* `emb_m*`: **`e(D)` for every fundamental `−150 ≤ D < 0`**.
* `emb_eq_zero_iff`: **`e(D) = 0 ⟺ χ_D(73) = 1`**, i.e. `e(D)` vanishes exactly when `73` splits in
  `ℚ(√D)`, for every fundamental `D` with `−150 ≤ D < 0`. In this range `73` splits for
  18 discriminants, is inert for 29 and ramifies for 0.
* `eichlerVanishing`, `parityBit_eq_ite`: the same as `GrossLevel.EichlerVanishing`, and
  **`π_D = [e(D) = 0]`**.

The vectors and the agreement with Eichler's count `Σᵢ eᵢ(D)/2wᵢ = (1 − χ_D(73))·h(D)/#O_D^×` at
every `D` were checked first with PARI (`qfbclassno`, `kronecker`); the kernel checks here do not
use that computation. Classical links: M. Eichler (1955); B. Gross (1987), §1–§3.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
  TauCeti.Multiquadratic
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q73
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossPrime (GrossProp64 grossPoint)
open TauTrack.GrossPrime.Q73 (emb73 gross_formula_73)
open TauTrack.Level73

noncomputable section

namespace TauTrack.RankLadder.Geometric.L73

/-- **Level `73`** as a `GrossLevel`: the input at `D` is Gross's Proposition 6.4 for `c_D`. -/
def level : GrossLevel where
  N := 73
  n := 6
  f := cusp73
  ψ := psi73_0
  w := w73
  w_pos := by decide
  emb := emb73
  q := 6
  hq := by norm_num
  input := @fun D _ hD ↦ GrossProp64 73 latAll73 hD (grossPoint w73 (emb73 D))
  formula := @fun _ _ hD hneg hχ hP ↦ gross_formula_73 hneg hD (by rwa [Nat.cast_ofNat] at hχ) hP

/-- `e(-3) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m3 : emb73 (-3) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m3 : emb73 (-3) = 0 ↔ jacobiSym (-3) 73 = 1 := by
  rw [emb_m3, show jacobiSym (-3) 73 = 1 by norm_num]
  decide

/-- `e(-4) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m4 : emb73 (-4) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m4 : emb73 (-4) = 0 ↔ jacobiSym (-4) 73 = 1 := by
  rw [emb_m4, show jacobiSym (-4) 73 = 1 by norm_num]
  decide

/-- `e(-7) = [2, 0, 0, 0, 0, 0]`. -/
theorem emb_m7 : emb73 (-7) = ![2, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 7) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 7) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 7) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 7) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 7) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 7) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m7 : emb73 (-7) = 0 ↔ jacobiSym (-7) 73 = 1 := by
  rw [emb_m7, show jacobiSym (-7) 73 = -1 by norm_num]
  decide

/-- `e(-8) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m8 : emb73 (-8) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 8) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 8) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 8) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 8) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 8) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 8) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m8 : emb73 (-8) = 0 ↔ jacobiSym (-8) 73 = 1 := by
  rw [emb_m8, show jacobiSym (-8) 73 = 1 by norm_num]
  decide

/-- `e(-11) = [0, 2, 0, 0, 0, 0]`. -/
theorem emb_m11 : emb73 (-11) = ![0, 2, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 11) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 11) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 11) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 11) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 11) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 11) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m11 : emb73 (-11) = 0 ↔ jacobiSym (-11) 73 = 1 := by
  rw [emb_m11, show jacobiSym (-11) 73 = -1 by norm_num]
  decide

/-- `e(-15) = [0, 0, 0, 0, 2, 2]`. -/
theorem emb_m15 : emb73 (-15) = ![0, 0, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 15) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 15) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 15) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 15) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 15) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 15) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m15 : emb73 (-15) = 0 ↔ jacobiSym (-15) 73 = 1 := by
  rw [emb_m15, show jacobiSym (-15) 73 = -1 by norm_num]
  decide

/-- `e(-19) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m19 : emb73 (-19) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 19) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 19) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 19) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 19) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 19) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 19) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m19 : emb73 (-19) = 0 ↔ jacobiSym (-19) 73 = 1 := by
  rw [emb_m19, show jacobiSym (-19) 73 = 1 by norm_num]
  decide

/-- `e(-20) = [0, 0, 2, 2, 0, 0]`. -/
theorem emb_m20 : emb73 (-20) = ![0, 0, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 20) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 20) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 20) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 20) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 20) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 20) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m20 : emb73 (-20) = 0 ↔ jacobiSym (-20) 73 = 1 := by
  rw [emb_m20, show jacobiSym (-20) 73 = -1 by norm_num]
  decide

/-- `e(-23) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m23 : emb73 (-23) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 23) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 23) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 23) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 23) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 23) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 23) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m23 : emb73 (-23) = 0 ↔ jacobiSym (-23) 73 = 1 := by
  rw [emb_m23, show jacobiSym (-23) 73 = 1 by norm_num]
  decide

/-- `e(-24) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m24 : emb73 (-24) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 24) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 24) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 24) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 24) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 24) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 24) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m24 : emb73 (-24) = 0 ↔ jacobiSym (-24) 73 = 1 := by
  rw [emb_m24, show jacobiSym (-24) 73 = 1 by norm_num]
  decide

/-- `e(-31) = [0, 2, 2, 2, 0, 0]`. -/
theorem emb_m31 : emb73 (-31) = ![0, 2, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 31) 2 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 31) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 31) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 31) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 31) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 31) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m31 : emb73 (-31) = 0 ↔ jacobiSym (-31) 73 = 1 := by
  rw [emb_m31, show jacobiSym (-31) 73 = -1 by norm_num]
  decide

/-- `e(-35) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m35 : emb73 (-35) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 35) 2 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 35) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 35) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 35) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 35) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 35) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m35 : emb73 (-35) = 0 ↔ jacobiSym (-35) 73 = 1 := by
  rw [emb_m35, show jacobiSym (-35) 73 = 1 by norm_num]
  decide

/-- `e(-39) = [0, 0, 2, 2, 2, 2]`. -/
theorem emb_m39 : emb73 (-39) = ![0, 0, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 39) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 39) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 39) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 39) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 39) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 39) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m39 : emb73 (-39) = 0 ↔ jacobiSym (-39) 73 = 1 := by
  rw [emb_m39, show jacobiSym (-39) 73 = -1 by norm_num]
  decide

/-- `e(-40) = [0, 0, 0, 0, 2, 2]`. -/
theorem emb_m40 : emb73 (-40) = ![0, 0, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 40) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 40) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 40) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 40) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 40) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 40) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m40 : emb73 (-40) = 0 ↔ jacobiSym (-40) 73 = 1 := by
  rw [emb_m40, show jacobiSym (-40) 73 = -1 by norm_num]
  decide

/-- `e(-43) = [2, 0, 0, 0, 0, 0]`. -/
theorem emb_m43 : emb73 (-43) = ![2, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 43) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 43) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 43) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 43) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 43) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 43) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m43 : emb73 (-43) = 0 ↔ jacobiSym (-43) 73 = 1 := by
  rw [emb_m43, show jacobiSym (-43) 73 = -1 by norm_num]
  decide

/-- `e(-47) = [0, 2, 2, 2, 2, 2]`. -/
theorem emb_m47 : emb73 (-47) = ![0, 2, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 47) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 47) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 47) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 47) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 47) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 47) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m47 : emb73 (-47) = 0 ↔ jacobiSym (-47) 73 = 1 := by
  rw [emb_m47, show jacobiSym (-47) 73 = -1 by norm_num]
  decide

/-- `e(-51) = [0, 0, 2, 2, 0, 0]`. -/
theorem emb_m51 : emb73 (-51) = ![0, 0, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 51) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 51) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 51) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 51) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 51) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 51) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m51 : emb73 (-51) = 0 ↔ jacobiSym (-51) 73 = 1 := by
  rw [emb_m51, show jacobiSym (-51) 73 = -1 by norm_num]
  decide

/-- `e(-52) = [0, 0, 0, 0, 2, 2]`. -/
theorem emb_m52 : emb73 (-52) = ![0, 0, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 52) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 52) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 52) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 52) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 52) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 52) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m52 : emb73 (-52) = 0 ↔ jacobiSym (-52) 73 = 1 := by
  rw [emb_m52, show jacobiSym (-52) 73 = -1 by norm_num]
  decide

/-- `e(-55) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m55 : emb73 (-55) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 55) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 55) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 55) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 55) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 55) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 55) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m55 : emb73 (-55) = 0 ↔ jacobiSym (-55) 73 = 1 := by
  rw [emb_m55, show jacobiSym (-55) 73 = 1 by norm_num]
  decide

/-- `e(-56) = [2, 2, 0, 0, 2, 2]`. -/
theorem emb_m56 : emb73 (-56) = ![2, 2, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 56) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 56) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 56) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 56) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 56) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 56) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m56 : emb73 (-56) = 0 ↔ jacobiSym (-56) 73 = 1 := by
  rw [emb_m56, show jacobiSym (-56) 73 = -1 by norm_num]
  decide

/-- `e(-59) = [2, 0, 0, 0, 2, 2]`. -/
theorem emb_m59 : emb73 (-59) = ![2, 0, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 59) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 59) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 59) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 59) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 59) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 59) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m59 : emb73 (-59) = 0 ↔ jacobiSym (-59) 73 = 1 := by
  rw [emb_m59, show jacobiSym (-59) 73 = -1 by norm_num]
  decide

/-- `e(-67) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m67 : emb73 (-67) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 67) 3 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 67) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 67) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 67) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 67) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 67) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m67 : emb73 (-67) = 0 ↔ jacobiSym (-67) 73 = 1 := by
  rw [emb_m67, show jacobiSym (-67) 73 = 1 by norm_num]
  decide

/-- `e(-68) = [0, 0, 2, 2, 2, 2]`. -/
theorem emb_m68 : emb73 (-68) = ![0, 0, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 68) 3 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 68) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 68) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 68) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 68) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 68) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m68 : emb73 (-68) = 0 ↔ jacobiSym (-68) 73 = 1 := by
  rw [emb_m68, show jacobiSym (-68) 73 = -1 by norm_num]
  decide

/-- `e(-71) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m71 : emb73 (-71) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 71) 3 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 71) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 71) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 71) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 71) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 71) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m71 : emb73 (-71) = 0 ↔ jacobiSym (-71) 73 = 1 := by
  rw [emb_m71, show jacobiSym (-71) 73 = 1 by norm_num]
  decide

/-- `e(-79) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m79 : emb73 (-79) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 79) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 79) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 79) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 79) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 79) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 79) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m79 : emb73 (-79) = 0 ↔ jacobiSym (-79) 73 = 1 := by
  rw [emb_m79, show jacobiSym (-79) 73 = 1 by norm_num]
  decide

/-- `e(-83) = [2, 0, 2, 2, 0, 0]`. -/
theorem emb_m83 : emb73 (-83) = ![2, 0, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 83) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 83) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 83) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 83) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 83) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 83) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m83 : emb73 (-83) = 0 ↔ jacobiSym (-83) 73 = 1 := by
  rw [emb_m83, show jacobiSym (-83) 73 = -1 by norm_num]
  decide

/-- `e(-84) = [4, 0, 0, 0, 2, 2]`. -/
theorem emb_m84 : emb73 (-84) = ![4, 0, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 84) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 84) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 84) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 84) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 84) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 84) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m84 : emb73 (-84) = 0 ↔ jacobiSym (-84) 73 = 1 := by
  rw [emb_m84, show jacobiSym (-84) 73 = -1 by norm_num]
  decide

/-- `e(-87) = [4, 4, 2, 2, 0, 0]`. -/
theorem emb_m87 : emb73 (-87) = ![4, 4, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 87) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 87) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 87) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 87) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 87) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 87) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m87 : emb73 (-87) = 0 ↔ jacobiSym (-87) 73 = 1 := by
  rw [emb_m87, show jacobiSym (-87) 73 = -1 by norm_num]
  decide

/-- `e(-88) = [2, 2, 0, 0, 0, 0]`. -/
theorem emb_m88 : emb73 (-88) = ![2, 2, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 88) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 88) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 88) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 88) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 88) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 88) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m88 : emb73 (-88) = 0 ↔ jacobiSym (-88) 73 = 1 := by
  rw [emb_m88, show jacobiSym (-88) 73 = -1 by norm_num]
  decide

/-- `e(-91) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m91 : emb73 (-91) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 91) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 91) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 91) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 91) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 91) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 91) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m91 : emb73 (-91) = 0 ↔ jacobiSym (-91) 73 = 1 := by
  rw [emb_m91, show jacobiSym (-91) 73 = 1 by norm_num]
  decide

/-- `e(-95) = [4, 4, 2, 2, 2, 2]`. -/
theorem emb_m95 : emb73 (-95) = ![4, 4, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 95) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 95) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 95) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 95) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 95) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 95) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m95 : emb73 (-95) = 0 ↔ jacobiSym (-95) 73 = 1 := by
  rw [emb_m95, show jacobiSym (-95) 73 = -1 by norm_num]
  decide

/-- `e(-103) = [0, 2, 2, 2, 2, 2]`. -/
theorem emb_m103 : emb73 (-103) = ![0, 2, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 103) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 103) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 103) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 103) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 103) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 103) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m103 : emb73 (-103) = 0 ↔ jacobiSym (-103) 73 = 1 := by
  rw [emb_m103, show jacobiSym (-103) 73 = -1 by norm_num]
  decide

/-- `e(-104) = [4, 0, 2, 2, 2, 2]`. -/
theorem emb_m104 : emb73 (-104) = ![4, 0, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 104) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 104) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 104) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 104) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 104) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 104) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m104 : emb73 (-104) = 0 ↔ jacobiSym (-104) 73 = 1 := by
  rw [emb_m104, show jacobiSym (-104) 73 = -1 by norm_num]
  decide

/-- `e(-107) = [0, 2, 0, 0, 2, 2]`. -/
theorem emb_m107 : emb73 (-107) = ![0, 2, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 107) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 107) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 107) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 107) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 107) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 107) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m107 : emb73 (-107) = 0 ↔ jacobiSym (-107) 73 = 1 := by
  rw [emb_m107, show jacobiSym (-107) 73 = -1 by norm_num]
  decide

/-- `e(-111) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m111 : emb73 (-111) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 111) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 111) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 111) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 111) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 111) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 111) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m111 : emb73 (-111) = 0 ↔ jacobiSym (-111) 73 = 1 := by
  rw [emb_m111, show jacobiSym (-111) 73 = 1 by norm_num]
  decide

/-- `e(-115) = [0, 0, 2, 2, 0, 0]`. -/
theorem emb_m115 : emb73 (-115) = ![0, 0, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 115) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 115) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 115) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 115) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 115) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 115) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m115 : emb73 (-115) = 0 ↔ jacobiSym (-115) 73 = 1 := by
  rw [emb_m115, show jacobiSym (-115) 73 = -1 by norm_num]
  decide

/-- `e(-116) = [0, 4, 2, 2, 2, 2]`. -/
theorem emb_m116 : emb73 (-116) = ![0, 4, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 116) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 116) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 116) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 116) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 116) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 116) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m116 : emb73 (-116) = 0 ↔ jacobiSym (-116) 73 = 1 := by
  rw [emb_m116, show jacobiSym (-116) 73 = -1 by norm_num]
  decide

/-- `e(-119) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m119 : emb73 (-119) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 119) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 119) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 119) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 119) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 119) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 119) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m119 : emb73 (-119) = 0 ↔ jacobiSym (-119) 73 = 1 := by
  rw [emb_m119, show jacobiSym (-119) 73 = 1 by norm_num]
  decide

/-- `e(-120) = [4, 0, 2, 2, 0, 0]`. -/
theorem emb_m120 : emb73 (-120) = ![4, 0, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 120) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 120) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 120) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 120) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 120) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 120) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m120 : emb73 (-120) = 0 ↔ jacobiSym (-120) 73 = 1 := by
  rw [emb_m120, show jacobiSym (-120) 73 = -1 by norm_num]
  decide

/-- `e(-123) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m123 : emb73 (-123) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 123) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 123) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 123) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 123) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 123) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 123) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m123 : emb73 (-123) = 0 ↔ jacobiSym (-123) 73 = 1 := by
  rw [emb_m123, show jacobiSym (-123) 73 = 1 by norm_num]
  decide

/-- `e(-127) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m127 : emb73 (-127) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 127) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 127) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 127) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 127) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 127) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 127) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m127 : emb73 (-127) = 0 ↔ jacobiSym (-127) 73 = 1 := by
  rw [emb_m127, show jacobiSym (-127) 73 = 1 by norm_num]
  decide

/-- `e(-131) = [2, 0, 2, 2, 2, 2]`. -/
theorem emb_m131 : emb73 (-131) = ![2, 0, 2, 2, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 131) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 131) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 131) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 131) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 131) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 131) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m131 : emb73 (-131) = 0 ↔ jacobiSym (-131) 73 = 1 := by
  rw [emb_m131, show jacobiSym (-131) 73 = -1 by norm_num]
  decide

/-- `e(-132) = [0, 4, 2, 2, 0, 0]`. -/
theorem emb_m132 : emb73 (-132) = ![0, 4, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 132) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 132) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 132) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 132) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 132) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 132) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m132 : emb73 (-132) = 0 ↔ jacobiSym (-132) 73 = 1 := by
  rw [emb_m132, show jacobiSym (-132) 73 = -1 by norm_num]
  decide

/-- `e(-136) = [0, 4, 2, 2, 0, 0]`. -/
theorem emb_m136 : emb73 (-136) = ![0, 4, 2, 2, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 136) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 136) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 136) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 136) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 136) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 136) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m136 : emb73 (-136) = 0 ↔ jacobiSym (-136) 73 = 1 := by
  rw [emb_m136, show jacobiSym (-136) 73 = -1 by norm_num]
  decide

/-- `e(-139) = [0, 2, 0, 0, 2, 2]`. -/
theorem emb_m139 : emb73 (-139) = ![0, 2, 0, 0, 2, 2] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 139) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 139) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 139) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 139) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 139) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 139) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m139 : emb73 (-139) = 0 ↔ jacobiSym (-139) 73 = 1 := by
  rw [emb_m139, show jacobiSym (-139) 73 = -1 by norm_num]
  decide

/-- `e(-143) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m143 : emb73 (-143) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 143) 4 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 143) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 143) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 143) 2 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 143) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 143) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m143 : emb73 (-143) = 0 ↔ jacobiSym (-143) 73 = 1 := by
  rw [emb_m143, show jacobiSym (-143) 73 = 1 by norm_num]
  decide

/-- `e(-148) = [0, 0, 0, 0, 0, 0]`. -/
theorem emb_m148 : emb73 (-148) = ![0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 0) (n := 148) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 1) (n := 148) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 2) (n := 148) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 3) (n := 148) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 4) (n := 148) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  · rw [emb73, neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := S73 5) (n := 148) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)

theorem split_m148 : emb73 (-148) = 0 ↔ jacobiSym (-148) 73 = 1 := by
  rw [emb_m148, show jacobiSym (-148) 73 = 1 by norm_num]
  decide

/-- **`e(D) = 0` exactly when `73` splits in `ℚ(√D)`**, for every fundamental `−150 ≤ D < 0`. -/
theorem emb_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D) (hneg : D < 0) :
    emb73 D = 0 ↔ fundamentalDiscriminantChar D hD ((73 : ℕ) : ZMod D.natAbs) = 1 := by
  rw [fundamentalDiscriminantChar_natCast_eq_jacobiSym hD ⟨36, by norm_num⟩]
  have h := mem_fundList hD hlo hneg
  simp only [fundList, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [split_m3, split_m4, split_m7, split_m8, split_m11, split_m15, split_m19, split_m20, split_m23, split_m24, split_m31, split_m35, split_m39, split_m40, split_m43, split_m47, split_m51, split_m52, split_m55, split_m56, split_m59, split_m67, split_m68, split_m71, split_m79, split_m83, split_m84, split_m87, split_m88, split_m91, split_m95, split_m103, split_m104, split_m107, split_m111, split_m115, split_m116, split_m119, split_m120, split_m123, split_m127, split_m131, split_m132, split_m136, split_m139, split_m143, split_m148]

/-- **Eichler's vanishing at level `73`** for every fundamental `−150 ≤ D < 0`. -/
theorem eichlerVanishing {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : level.EichlerVanishing hD :=
  emb_eq_zero_iff hD hlo hneg

/-- **`π_D = [e(D) = 0]` at level `73`** for every fundamental `−150 ≤ D < 0`. -/
theorem parityBit_eq_ite {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : parityBit hD 73 = if emb73 D = 0 then 1 else 0 :=
  GrossLevel.parityBit_eq_ite (Λ := level) (eichlerVanishing hD hlo hneg)

end TauTrack.RankLadder.Geometric.L73
