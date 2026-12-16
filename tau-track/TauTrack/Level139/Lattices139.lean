/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Siegel.EvenQuatGramCusp

/-!
# 14 quaternary maximal-order Gram matrices of discriminant 139

Fricke-closed family `g139_0, …, g139_13 : EvenQuatGram 139` of level 139
and determinant `139²`, spanning `M₂(Γ₀(139))` (`dim = 12`).
-/

open Matrix

namespace TauTrack.Level139

open TauTrack.Siegel

theorem prime_139 : Nat.Prime 139 := by norm_num

/-- Lattice `0` of level 139. -/
def g139_0 : EvenQuatGram 139 where
  G := !![2, 0, 1, -1; 0, 12, 2, -3; 1, 2, 24, -1; -1, -3, -1, 36]
  A := !![72, 1, -3, 2; 1, 12, -1, 1; -3, -1, 6, 0; 2, 1, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 12) (d2 := (139 / 6)) (d3 := (139 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) (-1 / 2) (1 / 6) (-1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 139. -/
def g139_1 : EvenQuatGram 139 where
  G := !![8, -3, 1, -1; -3, 10, 1, 2; 1, 1, 16, 6; -1, 2, 6, 20]
  A := !![20, 6, -2, 1; 6, 16, -1, -1; -2, -1, 10, -3; 1, -1, -3, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (71 / 8)) (d2 := (1112 / 71)) (d3 := (139 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 8) (1 / 8) (-1 / 8) (11 / 71) (13 / 71) (3 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 139. -/
def g139_2 : EvenQuatGram 139 where
  G := !![4, 0, 1, -2; 0, 6, 1, 3; 1, 1, 12, 0; -2, 3, 0, 72]
  A := !![36, 0, -3, 1; 0, 24, -2, -1; -3, -2, 12, 0; 1, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 6) (d2 := (139 / 12)) (d3 := (139 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 4) (-1 / 2) (1 / 6) (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 139. -/
def g139_3 : EvenQuatGram 139 where
  G := !![10, -2, 4, 1; -2, 12, -3, 4; 4, -3, 14, 2; 1, 4, 2, 16]
  A := !![16, 2, -4, -1; 2, 14, 3, -4; -4, 3, 12, -2; -1, -4, -2, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (58 / 5)) (d2 := (695 / 58)) (d3 := (139 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 5) (2 / 5) (1 / 10) (-11 / 58) (21 / 58) (1 / 5)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 139. -/
def g139_4 : EvenQuatGram 139 where
  G := !![8, -1, 2, 0; -1, 10, -4, -2; 2, -4, 16, -1; 0, -2, -1, 18]
  A := !![18, 1, -2, 0; 1, 16, 4, 2; -2, 4, 10, 1; 0, 2, 1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (79 / 8)) (d2 := (1112 / 79)) (d3 := (139 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 8) (1 / 4) 0 (-30 / 79) (-16 / 79) (-1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 139. -/
def g139_5 : EvenQuatGram 139 where
  G := !![6, -3, -1, -3; -3, 12, 3, 1; -1, 3, 14, 7; -3, 1, 7, 28]
  A := !![28, 7, -1, 3; 7, 14, -3, 1; -1, -3, 12, -3; 3, 1, -3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (21 / 2)) (d2 := (278 / 21)) (d3 := (139 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 6) (-1 / 2) (5 / 21) (-1 / 21) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `6` of level 139. -/
def g139_6 : EvenQuatGram 139 where
  G := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 70, 0; 0, 1, 0, 70]
  A := !![70, 0, -1, 0; 0, 70, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 2) (d2 := (139 / 2)) (d3 := (139 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) 0 0 (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `7` of level 139. -/
def g139_7 : EvenQuatGram 139 where
  G := !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 36, 1; 2, 1, 1, 36]
  A := !![36, 1, -1, -2; 1, 36, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 4) (d2 := (139 / 4)) (d3 := (139 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 4) (1 / 2) (1 / 2) (1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `8` of level 139. -/
def g139_8 : EvenQuatGram 139 where
  G := !![8, 0, 1, -2; 0, 8, 2, 1; 1, 2, 18, 0; -2, 1, 0, 18]
  A := !![18, 0, -1, 2; 0, 18, -2, -1; -1, -2, 8, 0; 2, -1, 0, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := 8) (d2 := (139 / 8)) (d3 := (139 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 8) (-1 / 4) (1 / 4) (1 / 8) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `9` of level 139. -/
def g139_9 : EvenQuatGram 139 where
  G := !![6, 0, -1, 2; 0, 6, -2, -1; -1, -2, 24, 0; 2, -1, 0, 24]
  A := !![24, 0, 1, -2; 0, 24, 2, 1; 1, 2, 6, 0; -2, 1, 0, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := 6) (d2 := (139 / 6)) (d3 := (139 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 6) (1 / 3) (-1 / 3) (-1 / 6) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `10` of level 139. -/
def g139_10 : EvenQuatGram 139 where
  G := !![2, 0, -1, 1; 0, 22, 10, 7; -1, 10, 24, 9; 1, 7, 9, 28]
  A := !![74, -1, 5, -4; -1, 8, -3, -1; 5, -3, 8, -2; -4, -1, -2, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 22) (d2 := (417 / 22)) (d3 := (139 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 2) (1 / 2) (5 / 11) (7 / 22) (1 / 3)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `11` of level 139. -/
def g139_11 : EvenQuatGram 139 where
  G := !![4, 1, -1, 0; 1, 12, 0, 2; -1, 0, 18, 3; 0, 2, 3, 24]
  A := !![36, -3, 2, 0; -3, 12, 0, -1; 2, 0, 8, -1; 0, -1, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (47 / 4)) (d2 := (834 / 47)) (d3 := (139 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (-1 / 4) 0 (1 / 47) (8 / 47) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `12` of level 139. -/
def g139_12 : EvenQuatGram 139 where
  G := !![6, -2, -1, -4; -2, 8, -3, 5; -1, -3, 8, -1; -4, 5, -1, 74]
  A := !![28, 9, 7, 1; 9, 24, 10, -1; 7, 10, 22, 0; 1, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (22 / 3)) (d2 := (139 / 22)) (d3 := (139 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 3) (-1 / 6) (-2 / 3) (-5 / 11) (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `13` of level 139. -/
def g139_13 : EvenQuatGram 139 where
  G := !![6, -1, -1, 0; -1, 8, 0, 2; -1, 0, 12, -3; 0, 2, -3, 36]
  A := !![24, 3, 2, 0; 3, 18, 0, -1; 2, 0, 12, 1; 0, -1, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (47 / 6)) (d2 := (556 / 47)) (d3 := (139 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (-1 / 6) 0 (-1 / 47) (12 / 47) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the 14 level-139 lattices. -/
def lat139 : ℕ → EvenQuatGram 139
  | 0 => g139_0
  | 1 => g139_1
  | 2 => g139_2
  | 3 => g139_3
  | 4 => g139_4
  | 5 => g139_5
  | 6 => g139_6
  | 7 => g139_7
  | 8 => g139_8
  | 9 => g139_9
  | 10 => g139_10
  | 11 => g139_11
  | 12 => g139_12
  | _ => g139_13

end TauTrack.Level139
