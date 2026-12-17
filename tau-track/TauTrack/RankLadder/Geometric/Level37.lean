/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Geometric.Basic
import TauTrack.GrossPrime.Agree

/-!
# Level `37`: where the CM points of discriminant `D` live, for every `−150 ≤ D < 0`

For each of the 47 fundamental discriminants `−150 ≤ D < 0` (`Geometric.fundList`), the embedding
vector `e(D) = (eᵢ(D))ᵢ` of the 3 maximal orders of the quaternion algebra ramified at `37` and `∞`
is computed by the kernel (3 box counts per `D`, `ncard_ternSet_eq_of_boxCheck`), and `χ_D(37)` is
evaluated as a Jacobi symbol.

At `37` the three maximal orders have `#O_i^× = 2`, `e(D) = (e_A(D), e_C(D), e_C(D))`
(`GrossPrime.emb37`, counted on `GrossZagier.SA` and `SC` by `ncard_embSet_R1`/`R2`), and `ψ = (2, −1, −1)`
is the line of `37b1`. Gross's formula at `37` is unconditional
(`GrossPrime.gross_formula_37b_uniform`), so `level.input` is `True`.

* `level`: the level as a `GrossLevel`.
* `emb_m*`: **`e(D)` for every fundamental `−150 ≤ D < 0`**.
* `emb_eq_zero_iff`: **`e(D) = 0 ⟺ χ_D(37) = 1`**, i.e. `e(D)` vanishes exactly when `37` splits in
  `ℚ(√D)`, for every fundamental `D` with `−150 ≤ D < 0`. In this range `37` splits for
  20 discriminants, is inert for 25 and ramifies for 2.
* `eichlerVanishing`, `parityBit_eq_ite`: the same as `GrossLevel.EichlerVanishing`, and
  **`π_D = [e(D) = 0]`**.

The vectors and the agreement with Eichler's count `Σᵢ eᵢ(D)/2wᵢ = (1 − χ_D(37))·h(D)/#O_D^×` at
every `D` were checked first with PARI (`qfbclassno`, `kronecker`); the kernel checks here do not
use that computation. Classical links: M. Eichler (1955); B. Gross (1987), §1–§3.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
  TauCeti.Multiquadratic
open scoped MatrixGroups ComplexConjugate
open TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossPrime (emb37 w37 psi37b grossPoint wpair wpair_grossPoint gross_formula_37b_uniform)

noncomputable section

namespace TauTrack.RankLadder.Geometric.L37

/-- `⟨ψ, ψ⟩ = 6` at `37`. -/
theorem wpair_psi37b : wpair w37 (fun j ↦ (psi37b j : ℚ)) (fun j ↦ (psi37b j : ℚ)) = 6 := by
  simp [wpair, Fin.sum_univ_succ, w37, psi37b]
  norm_num

/-- **Level `37`, line `37b1`**: Gross's formula at `37` is unconditional. -/
def level : GrossLevel where
  N := 37
  n := 3
  f := TauTrack.S52.cusp37b
  ψ := psi37b
  w := w37
  w_pos := by decide
  emb := emb37
  q := 6
  hq := by norm_num
  input := fun _ ↦ True
  formula := @fun D _ hD hneg hχ _ ↦ by
    have h := gross_formula_37b_uniform hneg hD (by rwa [Nat.cast_ofNat] at hχ)
    rw [h, wpair_grossPoint (by decide), wpair_psi37b]
    push_cast
    ring

/-- `e(-3) = [0, 0, 0]`. -/
theorem emb_m3 : emb37 (-3) = ![0, 0, 0] := by
  have hA : embA (-3) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-3) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 3) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m3 : emb37 (-3) = 0 ↔ jacobiSym (-3) 37 = 1 := by
  rw [emb_m3, show jacobiSym (-3) 37 = 1 by norm_num]
  decide

/-- `e(-4) = [0, 0, 0]`. -/
theorem emb_m4 : emb37 (-4) = ![0, 0, 0] := by
  have hA : embA (-4) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-4) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 4) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m4 : emb37 (-4) = 0 ↔ jacobiSym (-4) 37 = 1 := by
  rw [emb_m4, show jacobiSym (-4) 37 = 1 by norm_num]
  decide

/-- `e(-7) = [0, 0, 0]`. -/
theorem emb_m7 : emb37 (-7) = ![0, 0, 0] := by
  have hA : embA (-7) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 7) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-7) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 7) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m7 : emb37 (-7) = 0 ↔ jacobiSym (-7) 37 = 1 := by
  rw [emb_m7, show jacobiSym (-7) 37 = 1 by norm_num]
  decide

/-- `e(-8) = [2, 0, 0]`. -/
theorem emb_m8 : emb37 (-8) = ![2, 0, 0] := by
  have hA : embA (-8) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 8) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-8) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 8) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m8 : emb37 (-8) = 0 ↔ jacobiSym (-8) 37 = 1 := by
  rw [emb_m8, show jacobiSym (-8) 37 = -1 by norm_num]
  decide

/-- `e(-11) = [0, 0, 0]`. -/
theorem emb_m11 : emb37 (-11) = ![0, 0, 0] := by
  have hA : embA (-11) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 11) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-11) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 11) 0 0 0
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m11 : emb37 (-11) = 0 ↔ jacobiSym (-11) 37 = 1 := by
  rw [emb_m11, show jacobiSym (-11) 37 = 1 by norm_num]
  decide

/-- `e(-15) = [0, 2, 2]`. -/
theorem emb_m15 : emb37 (-15) = ![0, 2, 2] := by
  have hA : embA (-15) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 15) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-15) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 15) 1 0 0
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m15 : emb37 (-15) = 0 ↔ jacobiSym (-15) 37 = 1 := by
  rw [emb_m15, show jacobiSym (-15) 37 = -1 by norm_num]
  decide

/-- `e(-19) = [2, 0, 0]`. -/
theorem emb_m19 : emb37 (-19) = ![2, 0, 0] := by
  have hA : embA (-19) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 19) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-19) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 19) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m19 : emb37 (-19) = 0 ↔ jacobiSym (-19) 37 = 1 := by
  rw [emb_m19, show jacobiSym (-19) 37 = -1 by norm_num]
  decide

/-- `e(-20) = [0, 2, 2]`. -/
theorem emb_m20 : emb37 (-20) = ![0, 2, 2] := by
  have hA : embA (-20) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 20) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-20) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 20) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m20 : emb37 (-20) = 0 ↔ jacobiSym (-20) 37 = 1 := by
  rw [emb_m20, show jacobiSym (-20) 37 = -1 by norm_num]
  decide

/-- `e(-23) = [2, 2, 2]`. -/
theorem emb_m23 : emb37 (-23) = ![2, 2, 2] := by
  have hA : embA (-23) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 23) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-23) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 23) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m23 : emb37 (-23) = 0 ↔ jacobiSym (-23) 37 = 1 := by
  rw [emb_m23, show jacobiSym (-23) 37 = -1 by norm_num]
  decide

/-- `e(-24) = [0, 2, 2]`. -/
theorem emb_m24 : emb37 (-24) = ![0, 2, 2] := by
  have hA : embA (-24) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 24) 1 1 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-24) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 24) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m24 : emb37 (-24) = 0 ↔ jacobiSym (-24) 37 = 1 := by
  rw [emb_m24, show jacobiSym (-24) 37 = -1 by norm_num]
  decide

/-- `e(-31) = [2, 2, 2]`. -/
theorem emb_m31 : emb37 (-31) = ![2, 2, 2] := by
  have hA : embA (-31) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 31) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-31) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 31) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m31 : emb37 (-31) = 0 ↔ jacobiSym (-31) 37 = 1 := by
  rw [emb_m31, show jacobiSym (-31) 37 = -1 by norm_num]
  decide

/-- `e(-35) = [0, 2, 2]`. -/
theorem emb_m35 : emb37 (-35) = ![0, 2, 2] := by
  have hA : embA (-35) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 35) 2 1 0
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-35) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 35) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m35 : emb37 (-35) = 0 ↔ jacobiSym (-35) 37 = 1 := by
  rw [emb_m35, show jacobiSym (-35) 37 = -1 by norm_num]
  decide

/-- `e(-39) = [4, 2, 2]`. -/
theorem emb_m39 : emb37 (-39) = ![4, 2, 2] := by
  have hA : embA (-39) = 4 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 39) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-39) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 39) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m39 : emb37 (-39) = 0 ↔ jacobiSym (-39) 37 = 1 := by
  rw [emb_m39, show jacobiSym (-39) 37 = -1 by norm_num]
  decide

/-- `e(-40) = [0, 0, 0]`. -/
theorem emb_m40 : emb37 (-40) = ![0, 0, 0] := by
  have hA : embA (-40) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 40) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-40) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 40) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m40 : emb37 (-40) = 0 ↔ jacobiSym (-40) 37 = 1 := by
  rw [emb_m40, show jacobiSym (-40) 37 = 1 by norm_num]
  decide

/-- `e(-43) = [2, 0, 0]`. -/
theorem emb_m43 : emb37 (-43) = ![2, 0, 0] := by
  have hA : embA (-43) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 43) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-43) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 43) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m43 : emb37 (-43) = 0 ↔ jacobiSym (-43) 37 = 1 := by
  rw [emb_m43, show jacobiSym (-43) 37 = -1 by norm_num]
  decide

/-- `e(-47) = [0, 0, 0]`. -/
theorem emb_m47 : emb37 (-47) = ![0, 0, 0] := by
  have hA : embA (-47) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 47) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-47) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 47) 1 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m47 : emb37 (-47) = 0 ↔ jacobiSym (-47) 37 = 1 := by
  rw [emb_m47, show jacobiSym (-47) 37 = 1 by norm_num]
  decide

/-- `e(-51) = [0, 2, 2]`. -/
theorem emb_m51 : emb37 (-51) = ![0, 2, 2] := by
  have hA : embA (-51) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 51) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-51) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 51) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m51 : emb37 (-51) = 0 ↔ jacobiSym (-51) 37 = 1 := by
  rw [emb_m51, show jacobiSym (-51) 37 = -1 by norm_num]
  decide

/-- `e(-52) = [0, 2, 2]`. -/
theorem emb_m52 : emb37 (-52) = ![0, 2, 2] := by
  have hA : embA (-52) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 52) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-52) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 52) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m52 : emb37 (-52) = 0 ↔ jacobiSym (-52) 37 = 1 := by
  rw [emb_m52, show jacobiSym (-52) 37 = -1 by norm_num]
  decide

/-- `e(-55) = [4, 2, 2]`. -/
theorem emb_m55 : emb37 (-55) = ![4, 2, 2] := by
  have hA : embA (-55) = 4 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 55) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-55) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 55) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m55 : emb37 (-55) = 0 ↔ jacobiSym (-55) 37 = 1 := by
  rw [emb_m55, show jacobiSym (-55) 37 = -1 by norm_num]
  decide

/-- `e(-56) = [4, 2, 2]`. -/
theorem emb_m56 : emb37 (-56) = ![4, 2, 2] := by
  have hA : embA (-56) = 4 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 56) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-56) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 56) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m56 : emb37 (-56) = 0 ↔ jacobiSym (-56) 37 = 1 := by
  rw [emb_m56, show jacobiSym (-56) 37 = -1 by norm_num]
  decide

/-- `e(-59) = [2, 2, 2]`. -/
theorem emb_m59 : emb37 (-59) = ![2, 2, 2] := by
  have hA : embA (-59) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 59) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-59) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 59) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m59 : emb37 (-59) = 0 ↔ jacobiSym (-59) 37 = 1 := by
  rw [emb_m59, show jacobiSym (-59) 37 = -1 by norm_num]
  decide

/-- `e(-67) = [0, 0, 0]`. -/
theorem emb_m67 : emb37 (-67) = ![0, 0, 0] := by
  have hA : embA (-67) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 67) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-67) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 67) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m67 : emb37 (-67) = 0 ↔ jacobiSym (-67) 37 = 1 := by
  rw [emb_m67, show jacobiSym (-67) 37 = 1 by norm_num]
  decide

/-- `e(-68) = [4, 2, 2]`. -/
theorem emb_m68 : emb37 (-68) = ![4, 2, 2] := by
  have hA : embA (-68) = 4 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 68) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-68) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 68) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m68 : emb37 (-68) = 0 ↔ jacobiSym (-68) 37 = 1 := by
  rw [emb_m68, show jacobiSym (-68) 37 = -1 by norm_num]
  decide

/-- `e(-71) = [0, 0, 0]`. -/
theorem emb_m71 : emb37 (-71) = ![0, 0, 0] := by
  have hA : embA (-71) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 71) 3 1 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-71) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 71) 2 1 1
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m71 : emb37 (-71) = 0 ↔ jacobiSym (-71) 37 = 1 := by
  rw [emb_m71, show jacobiSym (-71) 37 = 1 by norm_num]
  decide

/-- `e(-79) = [2, 4, 4]`. -/
theorem emb_m79 : emb37 (-79) = ![2, 4, 4] := by
  have hA : embA (-79) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 79) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-79) = 4 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 79) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m79 : emb37 (-79) = 0 ↔ jacobiSym (-79) 37 = 1 := by
  rw [emb_m79, show jacobiSym (-79) 37 = -1 by norm_num]
  decide

/-- `e(-83) = [0, 0, 0]`. -/
theorem emb_m83 : emb37 (-83) = ![0, 0, 0] := by
  have hA : embA (-83) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 83) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-83) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 83) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m83 : emb37 (-83) = 0 ↔ jacobiSym (-83) 37 = 1 := by
  rw [emb_m83, show jacobiSym (-83) 37 = 1 by norm_num]
  decide

/-- `e(-84) = [0, 0, 0]`. -/
theorem emb_m84 : emb37 (-84) = ![0, 0, 0] := by
  have hA : embA (-84) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 84) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-84) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 84) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m84 : emb37 (-84) = 0 ↔ jacobiSym (-84) 37 = 1 := by
  rw [emb_m84, show jacobiSym (-84) 37 = 1 by norm_num]
  decide

/-- `e(-87) = [4, 4, 4]`. -/
theorem emb_m87 : emb37 (-87) = ![4, 4, 4] := by
  have hA : embA (-87) = 4 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 87) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-87) = 4 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 87) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m87 : emb37 (-87) = 0 ↔ jacobiSym (-87) 37 = 1 := by
  rw [emb_m87, show jacobiSym (-87) 37 = -1 by norm_num]
  decide

/-- `e(-88) = [0, 2, 2]`. -/
theorem emb_m88 : emb37 (-88) = ![0, 2, 2] := by
  have hA : embA (-88) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 88) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-88) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 88) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m88 : emb37 (-88) = 0 ↔ jacobiSym (-88) 37 = 1 := by
  rw [emb_m88, show jacobiSym (-88) 37 = -1 by norm_num]
  decide

/-- `e(-91) = [0, 2, 2]`. -/
theorem emb_m91 : emb37 (-91) = ![0, 2, 2] := by
  have hA : embA (-91) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 91) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-91) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 91) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m91 : emb37 (-91) = 0 ↔ jacobiSym (-91) 37 = 1 := by
  rw [emb_m91, show jacobiSym (-91) 37 = -1 by norm_num]
  decide

/-- `e(-95) = [0, 0, 0]`. -/
theorem emb_m95 : emb37 (-95) = ![0, 0, 0] := by
  have hA : embA (-95) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 95) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-95) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 95) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m95 : emb37 (-95) = 0 ↔ jacobiSym (-95) 37 = 1 := by
  rw [emb_m95, show jacobiSym (-95) 37 = 1 by norm_num]
  decide

/-- `e(-103) = [2, 4, 4]`. -/
theorem emb_m103 : emb37 (-103) = ![2, 4, 4] := by
  have hA : embA (-103) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 103) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-103) = 4 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 103) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m103 : emb37 (-103) = 0 ↔ jacobiSym (-103) 37 = 1 := by
  rw [emb_m103, show jacobiSym (-103) 37 = -1 by norm_num]
  decide

/-- `e(-104) = [0, 0, 0]`. -/
theorem emb_m104 : emb37 (-104) = ![0, 0, 0] := by
  have hA : embA (-104) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 104) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-104) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 104) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m104 : emb37 (-104) = 0 ↔ jacobiSym (-104) 37 = 1 := by
  rw [emb_m104, show jacobiSym (-104) 37 = 1 by norm_num]
  decide

/-- `e(-107) = [0, 0, 0]`. -/
theorem emb_m107 : emb37 (-107) = ![0, 0, 0] := by
  have hA : embA (-107) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 107) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-107) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 107) 2 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m107 : emb37 (-107) = 0 ↔ jacobiSym (-107) 37 = 1 := by
  rw [emb_m107, show jacobiSym (-107) 37 = 1 by norm_num]
  decide

/-- `e(-111) = [4, 2, 2]`. -/
theorem emb_m111 : emb37 (-111) = ![4, 2, 2] := by
  have hA : embA (-111) = 4 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 111) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-111) = 2 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 111) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m111 : emb37 (-111) = 0 ↔ jacobiSym (-111) 37 = 1 := by
  rw [emb_m111, show jacobiSym (-111) 37 = 0 by norm_num]
  decide

/-- `e(-115) = [0, 0, 0]`. -/
theorem emb_m115 : emb37 (-115) = ![0, 0, 0] := by
  have hA : embA (-115) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 115) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-115) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 115) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m115 : emb37 (-115) = 0 ↔ jacobiSym (-115) 37 = 1 := by
  rw [emb_m115, show jacobiSym (-115) 37 = 1 by norm_num]
  decide

/-- `e(-116) = [4, 4, 4]`. -/
theorem emb_m116 : emb37 (-116) = ![4, 4, 4] := by
  have hA : embA (-116) = 4 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 116) 3 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-116) = 4 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 116) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m116 : emb37 (-116) = 0 ↔ jacobiSym (-116) 37 = 1 := by
  rw [emb_m116, show jacobiSym (-116) 37 = -1 by norm_num]
  decide

/-- `e(-119) = [8, 6, 6]`. -/
theorem emb_m119 : emb37 (-119) = ![8, 6, 6] := by
  have hA : embA (-119) = 8 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 119) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-119) = 6 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 119) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m119 : emb37 (-119) = 0 ↔ jacobiSym (-119) 37 = 1 := by
  rw [emb_m119, show jacobiSym (-119) 37 = -1 by norm_num]
  decide

/-- `e(-120) = [0, 0, 0]`. -/
theorem emb_m120 : emb37 (-120) = ![0, 0, 0] := by
  have hA : embA (-120) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 120) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-120) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 120) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m120 : emb37 (-120) = 0 ↔ jacobiSym (-120) 37 = 1 := by
  rw [emb_m120, show jacobiSym (-120) 37 = 1 by norm_num]
  decide

/-- `e(-123) = [0, 0, 0]`. -/
theorem emb_m123 : emb37 (-123) = ![0, 0, 0] := by
  have hA : embA (-123) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 123) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-123) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 123) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m123 : emb37 (-123) = 0 ↔ jacobiSym (-123) 37 = 1 := by
  rw [emb_m123, show jacobiSym (-123) 37 = 1 by norm_num]
  decide

/-- `e(-127) = [0, 0, 0]`. -/
theorem emb_m127 : emb37 (-127) = ![0, 0, 0] := by
  have hA : embA (-127) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 127) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-127) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 127) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m127 : emb37 (-127) = 0 ↔ jacobiSym (-127) 37 = 1 := by
  rw [emb_m127, show jacobiSym (-127) 37 = 1 by norm_num]
  decide

/-- `e(-131) = [2, 4, 4]`. -/
theorem emb_m131 : emb37 (-131) = ![2, 4, 4] := by
  have hA : embA (-131) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 131) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-131) = 4 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 131) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m131 : emb37 (-131) = 0 ↔ jacobiSym (-131) 37 = 1 := by
  rw [emb_m131, show jacobiSym (-131) 37 = -1 by norm_num]
  decide

/-- `e(-132) = [0, 0, 0]`. -/
theorem emb_m132 : emb37 (-132) = ![0, 0, 0] := by
  have hA : embA (-132) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 132) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-132) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 132) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m132 : emb37 (-132) = 0 ↔ jacobiSym (-132) 37 = 1 := by
  rw [emb_m132, show jacobiSym (-132) 37 = 1 by norm_num]
  decide

/-- `e(-136) = [0, 0, 0]`. -/
theorem emb_m136 : emb37 (-136) = ![0, 0, 0] := by
  have hA : embA (-136) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 136) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-136) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 136) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m136 : emb37 (-136) = 0 ↔ jacobiSym (-136) 37 = 1 := by
  rw [emb_m136, show jacobiSym (-136) 37 = 1 by norm_num]
  decide

/-- `e(-139) = [0, 0, 0]`. -/
theorem emb_m139 : emb37 (-139) = ![0, 0, 0] := by
  have hA : embA (-139) = 0 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 139) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-139) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 139) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m139 : emb37 (-139) = 0 ↔ jacobiSym (-139) 37 = 1 := by
  rw [emb_m139, show jacobiSym (-139) 37 = 1 by norm_num]
  decide

/-- `e(-143) = [8, 6, 6]`. -/
theorem emb_m143 : emb37 (-143) = ![8, 6, 6] := by
  have hA : embA (-143) = 8 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 143) 4 2 1
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-143) = 6 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 143) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m143 : emb37 (-143) = 0 ↔ jacobiSym (-143) 37 = 1 := by
  rw [emb_m143, show jacobiSym (-143) 37 = -1 by norm_num]
  decide

/-- `e(-148) = [2, 0, 0]`. -/
theorem emb_m148 : emb37 (-148) = ![2, 0, 0] := by
  have hA : embA (-148) = 2 := by
    rw [embA, ncard_embSet_R1 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SA) (n := 148) 4 2 2
      (by decide +kernel)).trans (by decide +kernel)
  have hC : embC (-148) = 0 := by
    rw [embC, ncard_embSet_R2 (by norm_num), neg_neg]
    exact (ncard_ternSet_eq_of_boxCheck (S := SC) (n := 148) 3 2 2
      (by decide +kernel)).trans (by decide +kernel)
  rw [emb37, hA, hC]

theorem split_m148 : emb37 (-148) = 0 ↔ jacobiSym (-148) 37 = 1 := by
  rw [emb_m148, show jacobiSym (-148) 37 = 0 by norm_num]
  decide

/-- **`e(D) = 0` exactly when `37` splits in `ℚ(√D)`**, for every fundamental `−150 ≤ D < 0`. -/
theorem emb_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D) (hneg : D < 0) :
    emb37 D = 0 ↔ fundamentalDiscriminantChar D hD ((37 : ℕ) : ZMod D.natAbs) = 1 := by
  rw [fundamentalDiscriminantChar_natCast_eq_jacobiSym hD ⟨18, by norm_num⟩]
  have h := mem_fundList hD hlo hneg
  simp only [fundList, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [split_m3, split_m4, split_m7, split_m8, split_m11, split_m15, split_m19, split_m20, split_m23, split_m24, split_m31, split_m35, split_m39, split_m40, split_m43, split_m47, split_m51, split_m52, split_m55, split_m56, split_m59, split_m67, split_m68, split_m71, split_m79, split_m83, split_m84, split_m87, split_m88, split_m91, split_m95, split_m103, split_m104, split_m107, split_m111, split_m115, split_m116, split_m119, split_m120, split_m123, split_m127, split_m131, split_m132, split_m136, split_m139, split_m143, split_m148]

/-- **Eichler's vanishing at level `37`** for every fundamental `−150 ≤ D < 0`. -/
theorem eichlerVanishing {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : level.EichlerVanishing hD :=
  emb_eq_zero_iff hD hlo hneg

/-- **`π_D = [e(D) = 0]` at level `37`** for every fundamental `−150 ≤ D < 0`. -/
theorem parityBit_eq_ite {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D)
    (hneg : D < 0) : parityBit hD 37 = if emb37 D = 0 then 1 else 0 :=
  GrossLevel.parityBit_eq_ite (Λ := level) (eichlerVanishing hD hlo hneg)

end TauTrack.RankLadder.Geometric.L37
