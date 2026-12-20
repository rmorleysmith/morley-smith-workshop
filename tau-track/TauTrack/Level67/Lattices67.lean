/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# Six quaternary maximal-order Gram matrices of discriminant 67

Six reduced positive-definite even quaternary Gram matrices `g67_0, …, g67_5 : EvenQuatGram 67`
of level 67 and determinant `67²`, spanning `M₂(Γ₀(67))` (`dim = 6`):

* `f₆₇ = (θ₃ − θ₁)/4 + (θ₅ − θ₁)/4 = (−2θ₁ + θ₃ + θ₅)/4` is the rational weight-2 newform of `67a1`.
* `F₆₇` and `G₆₇` are sparse weight-4 quadratic theta combinations satisfying `x(67a1) = G₆₇ / F₆₇`
  and the weight-20 Weierstrass relation (`Sturm 113`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Level67

open TauTrack.Siegel

theorem prime_67 : Nat.Prime 67 := by norm_num

/-- Lattice `0` of level 67. -/
def g67_0 : EvenQuatGram 67 where
  G := !![8, 0, -2, -3; 0, 8, 3, -2; -2, 3, 10, 0; -3, -2, 0, 10]
  A := !![10, 0, 2, 3; 0, 10, -3, 2; 2, -3, 8, 0; 3, 2, 0, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := 8) (d2 := (67 / 8)) (d3 := (67 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 4) (-3 / 8) (3 / 8) (-1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 67. -/
def g67_1 : EvenQuatGram 67 where
  G := !![6, 0, 1, -2; 0, 6, -2, -1; 1, -2, 12, 0; -2, -1, 0, 12]
  A := !![12, 0, -1, 2; 0, 12, 2, 1; -1, 2, 6, 0; 2, 1, 0, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := 6) (d2 := (67 / 6)) (d3 := (67 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 6) (-1 / 3) (-1 / 3) (-1 / 6) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 67. -/
def g67_2 : EvenQuatGram 67 where
  G := !![6, 3, -1, -2; 3, 8, -3, -2; -1, -3, 8, -1; -2, -2, -1, 18]
  A := !![14, -5, 0, 1; -5, 12, 4, 1; 0, 4, 10, 1; 1, 1, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (13 / 2)) (d2 := (268 / 39)) (d3 := (67 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (-1 / 6) (-1 / 3) (-5 / 13) (-2 / 13) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 67. -/
def g67_3 : EvenQuatGram 67 where
  G := !![4, 0, -2, 1; 0, 4, -1, -2; -2, -1, 18, 0; 1, -2, 0, 18]
  A := !![18, 0, 2, -1; 0, 18, 1, 2; 2, 1, 4, 0; -1, 2, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 4) (d2 := (67 / 4)) (d3 := (67 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 2) (1 / 4) (-1 / 4) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 67. -/
def g67_4 : EvenQuatGram 67 where
  G := !![4, 1, 0, -2; 1, 6, 1, 0; 0, 1, 6, 3; -2, 0, 3, 36]
  A := !![18, -3, 0, 1; -3, 12, -2, 0; 0, -2, 12, -1; 1, 0, -1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (23 / 4)) (d2 := (134 / 23)) (d3 := (67 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) 0 (-1 / 2) (4 / 23) (2 / 23) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 67. -/
def g67_5 : EvenQuatGram 67 where
  G := !![2, 0, 0, -1; 0, 2, 1, 0; 0, 1, 34, 0; -1, 0, 0, 34]
  A := !![34, 0, 0, 1; 0, 34, -1, 0; 0, -1, 2, 0; 1, 0, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 2) (d2 := (67 / 2)) (d3 := (67 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 0 (-1 / 2) (1 / 2) 0 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the six level-67 lattices. -/
def lat67 : ℕ → EvenQuatGram 67
  | 0 => g67_0
  | 1 => g67_1
  | 2 => g67_2
  | 3 => g67_3
  | 4 => g67_4
  | _ => g67_5

end TauTrack.Level67
