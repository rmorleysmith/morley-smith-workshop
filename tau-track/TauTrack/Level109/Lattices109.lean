/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# Nine quaternary maximal-order Gram matrices of discriminant 109

Nine reduced positive-definite even quaternary Gram matrices `g109_0, …, g109_8 : EvenQuatGram 109`
of level 109 and determinant `109²`, spanning `M₂(Γ₀(109))` (`dim = 9`):

* `f₁₀₉ = (θ₂ + θ₈)/2 + θ₃ − 2 θ₅` is the rational weight-2 newform of `109a1`.
* `F₁₀₉ = 2(θ₇ − θ₂) = 4q² + ⋯` and `G₁₀₉ = 2(−2θ₀ + 2θ₂ + 2θ₃ + θ₇ − θ₈) = 4 − 4q + ⋯`
  are weight-2 theta combinations satisfying `x(109a1) = G₁₀₉ / F₁₀₉` and the weight-12
  Weierstrass relation (`Sturm 110`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Level109

open TauTrack.Siegel

theorem prime_109 : Nat.Prime 109 := by norm_num

/-- Lattice `0` of level 109. -/
def g109_0 : EvenQuatGram 109 where
  G := !![8, 1, 1, 1; 1, 10, 3, 1; 1, 3, 12, -1; 1, 1, -1, 14]
  A := !![14, -1, -1, -1; -1, 12, -3, -1; -1, -3, 10, 1; -1, -1, 1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (79 / 8)) (d2 := (872 / 79)) (d3 := (109 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 8) (1 / 8) (1 / 8) (23 / 79) (7 / 79) (-1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 109. -/
def g109_1 : EvenQuatGram 109 where
  G := !![10, -2, 3, 0; -2, 10, -5, -1; 3, -5, 12, 5; 0, -1, 5, 16]
  A := !![12, 1, -3, 1; 1, 14, 6, -1; -3, 6, 14, -4; 1, -1, -4, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (48 / 5)) (d2 := (109 / 12)) (d3 := (109 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 5) (3 / 10) 0 (-11 / 24) (-5 / 48) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 109. -/
def g109_2 : EvenQuatGram 109 where
  G := !![8, -3, 0, 1; -3, 8, 1, 0; 0, 1, 16, 6; 1, 0, 6, 16]
  A := !![16, 6, 0, -1; 6, 16, -1, 0; 0, -1, 8, -3; -1, 0, -3, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (55 / 8)) (d2 := (872 / 55)) (d3 := (109 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 8) 0 (1 / 8) (8 / 55) (3 / 55) (3 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 109. -/
def g109_3 : EvenQuatGram 109 where
  G := !![6, -1, 0, 3; -1, 10, 3, -1; 0, 3, 12, -2; 3, -1, -2, 20]
  A := !![20, 2, -1, -3; 2, 12, -3, 0; -1, -3, 10, 1; -3, 0, 1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (59 / 6)) (d2 := (654 / 59)) (d3 := (109 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) 0 (1 / 2) (18 / 59) (-3 / 59) (-1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 109. -/
def g109_4 : EvenQuatGram 109 where
  G := !![6, -1, 2, -1; -1, 8, -1, 0; 2, -1, 10, 2; -1, 0, 2, 28]
  A := !![20, 2, -4, 1; 2, 14, 1, 0; -4, 1, 12, -1; 1, 0, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (47 / 6)) (d2 := (436 / 47)) (d3 := (109 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (1 / 3) (-1 / 6) (-4 / 47) (-1 / 47) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 109. -/
def g109_5 : EvenQuatGram 109 where
  G := !![6, 1, -2, -1; 1, 8, 3, 3; -2, 3, 16, 4; -1, 3, 4, 20]
  A := !![20, -4, 3, 1; -4, 16, -3, -2; 3, -3, 8, -1; 1, -2, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (47 / 6)) (d2 := (654 / 47)) (d3 := (109 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 6) (-1 / 3) (-1 / 6) (20 / 47) (19 / 47) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `6` of level 109. -/
def g109_6 : EvenQuatGram 109 where
  G := !![6, -2, -1, 1; -2, 6, -2, -3; -1, -2, 8, 1; 1, -3, 1, 56]
  A := !![22, 9, 5, 0; 9, 24, 7, 1; 5, 7, 16, 0; 0, 1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (16 / 3)) (d2 := (109 / 16)) (d3 := (109 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 3) (-1 / 6) (1 / 6) (-7 / 16) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `7` of level 109. -/
def g109_7 : EvenQuatGram 109 where
  G := !![4, 0, -1, 1; 0, 8, 1, 2; -1, 1, 14, 0; 1, 2, 0, 28]
  A := !![28, 0, 2, -1; 0, 14, -1, -1; 2, -1, 8, 0; -1, -1, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 8) (d2 := (109 / 8)) (d3 := (109 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 4) (1 / 4) (1 / 8) (1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `8` of level 109. -/
def g109_8 : EvenQuatGram 109 where
  G := !![2, 0, 1, 1; 0, 4, 1, 2; 1, 1, 28, 1; 1, 2, 1, 56]
  A := !![56, 1, -2, -1; 1, 28, -1, -1; -2, -1, 4, 0; -1, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 4) (d2 := (109 / 4)) (d3 := (109 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the nine level-109 lattices. -/
def lat109 : ℕ → EvenQuatGram 109
  | 0 => g109_0
  | 1 => g109_1
  | 2 => g109_2
  | 3 => g109_3
  | 4 => g109_4
  | 5 => g109_5
  | 6 => g109_6
  | 7 => g109_7
  | _ => g109_8

end TauTrack.Level109
