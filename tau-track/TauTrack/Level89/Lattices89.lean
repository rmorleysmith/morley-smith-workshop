/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# 10 quaternary maximal-order Gram matrices of discriminant 89

Fricke-closed family `g89_0, …, g89_9 : EvenQuatGram 89` of level 89
and determinant `89²`, spanning `M₂(Γ₀(89))` (`dim = 8`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Level89

open TauTrack.Siegel

theorem prime_89 : Nat.Prime 89 := by norm_num

/-- Lattice `0` of level 89. -/
def g89_0 : EvenQuatGram 89 where
  G := !![4, 2, 0, 1; 2, 4, -1, 0; 0, -1, 30, 15; 1, 0, 15, 30]
  A := !![30, -15, 0, -1; -15, 30, 1, 0; 0, 1, 4, -2; -1, 0, -2, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 3) (d2 := (89 / 3)) (d3 := (89 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (1 / 4) (-1 / 3) (-1 / 6) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 89. -/
def g89_1 : EvenQuatGram 89 where
  G := !![2, 0, 1, 0; 0, 6, -2, -3; 1, -2, 16, 1; 0, -3, 1, 46]
  A := !![46, -1, -3, 0; -1, 16, 2, 1; -3, 2, 6, 0; 0, 1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 6) (d2 := (89 / 6)) (d3 := (89 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) 0 (-1 / 3) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 89. -/
def g89_2 : EvenQuatGram 89 where
  G := !![4, -1, 0, 2; -1, 8, -2, -1; 0, -2, 12, 3; 2, -1, 3, 24]
  A := !![24, 3, 1, -2; 3, 12, 2, 0; 1, 2, 8, -1; -2, 0, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (31 / 4)) (d2 := (356 / 31)) (d3 := (89 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) 0 (1 / 2) (-8 / 31) (-2 / 31) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 89. -/
def g89_3 : EvenQuatGram 89 where
  G := !![4, 1, 0, 2; 1, 8, 2, 0; 0, 2, 12, -3; 2, 0, -3, 24]
  A := !![24, -3, 0, -2; -3, 12, -2, 0; 0, -2, 8, 1; -2, 0, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (31 / 4)) (d2 := (356 / 31)) (d3 := (89 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) 0 (1 / 2) (8 / 31) (-2 / 31) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 89. -/
def g89_4 : EvenQuatGram 89 where
  G := !![8, -1, 1, 2; -1, 8, 2, 1; 1, 2, 12, 2; 2, 1, 2, 12]
  A := !![12, 2, -1, -2; 2, 12, -2, -1; -1, -2, 8, -1; -2, -1, -1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (63 / 8)) (d2 := (712 / 63)) (d3 := (89 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 8) (1 / 8) (1 / 4) (17 / 63) (10 / 63) (1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 89. -/
def g89_5 : EvenQuatGram 89 where
  G := !![6, -1, -1, 2; -1, 6, 2, -1; -1, 2, 16, 2; 2, -1, 2, 16]
  A := !![16, 2, 1, -2; 2, 16, -2, 1; 1, -2, 6, -1; -2, 1, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (35 / 6)) (d2 := (534 / 35)) (d3 := (89 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (-1 / 6) (1 / 3) (11 / 35) (-4 / 35) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `6` of level 89. -/
def g89_6 : EvenQuatGram 89 where
  G := !![12, -5, -5, -6; -5, 12, 7, 2; -5, 7, 12, 3; -6, 2, 3, 12]
  A := !![12, 3, 2, 5; 3, 12, -6, 1; 2, -6, 12, -1; 5, 1, -1, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (119 / 12)) (d2 := (890 / 119)) (d3 := (89 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-5 / 12) (-5 / 12) (-1 / 2) (59 / 119) (-6 / 119) (1 / 10)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `7` of level 89. -/
def g89_7 : EvenQuatGram 89 where
  G := !![6, 3, -3, -2; 3, 10, -2, 3; -3, -2, 12, 6; -2, 3, 6, 20]
  A := !![20, -6, 3, 2; -6, 12, 2, -3; 3, 2, 10, -3; 2, -3, -3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (17 / 2)) (d2 := (178 / 17)) (d3 := (89 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (-1 / 2) (-1 / 3) (-1 / 17) (8 / 17) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `8` of level 89. -/
def g89_8 : EvenQuatGram 89 where
  G := !![2, -1, 1, 0; -1, 12, -1, -3; 1, -1, 16, 4; 0, -3, 4, 24]
  A := !![48, 4, -3, 1; 4, 8, 0, 1; -3, 0, 6, -1; 1, 1, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := (23 / 2)) (d2 := (356 / 23)) (d3 := (89 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 2) 0 (-1 / 23) (-6 / 23) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `9` of level 89. -/
def g89_9 : EvenQuatGram 89 where
  G := !![4, -1, 1, 1; -1, 6, 0, -3; 1, 0, 8, 4; 1, -3, 4, 48]
  A := !![24, 4, -3, 0; 4, 16, -1, 1; -3, -1, 12, -1; 0, 1, -1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (23 / 4)) (d2 := (178 / 23)) (d3 := (89 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) (1 / 4) (1 / 4) (1 / 23) (-11 / 23) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the 10 level-89 lattices. -/
def lat89 : ℕ → EvenQuatGram 89
  | 0 => g89_0
  | 1 => g89_1
  | 2 => g89_2
  | 3 => g89_3
  | 4 => g89_4
  | 5 => g89_5
  | 6 => g89_6
  | 7 => g89_7
  | 8 => g89_8
  | _ => g89_9

end TauTrack.Level89
