/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# 16 quaternary maximal-order Gram matrices of discriminant 113

Fricke-closed family `g113_0, …, g113_15 : EvenQuatGram 113` of level 113
and determinant `113²`, spanning `M₂(Γ₀(113))` (`dim = 10`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Level113

open TauTrack.Siegel

theorem prime_113 : Nat.Prime 113 := by norm_num

/-- Lattice `0` of level 113. -/
def g113_0 : EvenQuatGram 113 where
  G := !![4, 2, 0, 1; 2, 4, -1, 0; 0, -1, 38, 19; 1, 0, 19, 38]
  A := !![38, -19, 0, -1; -19, 38, 1, 0; 0, 1, 4, -2; -1, 0, -2, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 3) (d2 := (113 / 3)) (d3 := (113 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (1 / 4) (-1 / 3) (-1 / 6) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 113. -/
def g113_1 : EvenQuatGram 113 where
  G := !![2, 0, 1, 0; 0, 6, -2, -3; 1, -2, 20, 1; 0, -3, 1, 58]
  A := !![58, -1, -3, 0; -1, 20, 2, 1; -3, 2, 6, 0; 0, 1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 6) (d2 := (113 / 6)) (d3 := (113 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) 0 (-1 / 3) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 113. -/
def g113_2 : EvenQuatGram 113 where
  G := !![4, -1, 0, 2; -1, 10, -2, -1; 0, -2, 12, 3; 2, -1, 3, 30]
  A := !![30, 3, 1, -2; 3, 12, 2, 0; 1, 2, 10, -1; -2, 0, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (39 / 4)) (d2 := (452 / 39)) (d3 := (113 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) 0 (1 / 2) (-8 / 39) (-2 / 39) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 113. -/
def g113_3 : EvenQuatGram 113 where
  G := !![4, 1, 0, 2; 1, 10, 2, 0; 0, 2, 12, -3; 2, 0, -3, 30]
  A := !![30, -3, 0, -2; -3, 12, -2, 0; 0, -2, 10, 1; -2, 0, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (39 / 4)) (d2 := (452 / 39)) (d3 := (113 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) 0 (1 / 2) (8 / 39) (-2 / 39) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 113. -/
def g113_4 : EvenQuatGram 113 where
  G := !![6, 3, 0, -2; 3, 8, -2, 0; 0, -2, 18, -9; -2, 0, -9, 24]
  A := !![24, -9, 0, 2; -9, 18, 2, 0; 0, 2, 8, 3; 2, 0, 3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (13 / 2)) (d2 := (226 / 13)) (d3 := (113 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (-1 / 3) (-4 / 13) (2 / 13) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 113. -/
def g113_5 : EvenQuatGram 113 where
  G := !![8, 3, -3, -2; 3, 10, 0, 3; -3, 0, 14, 6; -2, 3, 6, 18]
  A := !![18, -6, 3, 2; -6, 14, 0, -3; 3, 0, 10, -3; 2, -3, -3, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (71 / 8)) (d2 := (904 / 71)) (d3 := (113 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (3 / 8) (-3 / 8) (-1 / 4) (9 / 71) (30 / 71) (3 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `6` of level 113. -/
def g113_6 : EvenQuatGram 113 where
  G := !![8, -3, -3, -2; -3, 10, 0, -3; -3, 0, 14, 6; -2, -3, 6, 18]
  A := !![18, 6, 3, 2; 6, 14, 0, 3; 3, 0, 10, -3; 2, 3, -3, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (71 / 8)) (d2 := (904 / 71)) (d3 := (113 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 8) (-3 / 8) (-1 / 4) (-9 / 71) (-30 / 71) (3 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `7` of level 113. -/
def g113_7 : EvenQuatGram 113 where
  G := !![12, 6, 4, -3; 6, 12, 3, -4; 4, 3, 14, 5; -3, -4, 5, 14]
  A := !![14, -5, -4, 3; -5, 14, -3, 4; -4, -3, 12, -6; 3, 4, -6, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := 9) (d2 := (113 / 9)) (d3 := (113 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (1 / 3) (-1 / 4) (1 / 9) (-5 / 18) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `8` of level 113. -/
def g113_8 : EvenQuatGram 113 where
  G := !![6, -1, 1, 2; -1, 10, -2, 1; 1, -2, 12, 2; 2, 1, 2, 20]
  A := !![20, 2, -1, -2; 2, 12, 2, -1; -1, 2, 10, -1; -2, -1, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (59 / 6)) (d2 := (678 / 59)) (d3 := (113 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (1 / 6) (1 / 3) (-11 / 59) (8 / 59) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `9` of level 113. -/
def g113_9 : EvenQuatGram 113 where
  G := !![6, 1, -1, 2; 1, 10, -2, -1; -1, -2, 12, -2; 2, -1, -2, 20]
  A := !![20, -2, 1, -2; -2, 12, 2, 1; 1, 2, 10, 1; -2, 1, 1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (59 / 6)) (d2 := (678 / 59)) (d3 := (113 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 6) (-1 / 6) (1 / 3) (-11 / 59) (-8 / 59) (-1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `10` of level 113. -/
def g113_10 : EvenQuatGram 113 where
  G := !![2, -1, -1, 1; -1, 18, -8, 1; -1, -8, 24, 2; 1, 1, 2, 20]
  A := !![64, 6, 5, -4; 6, 8, 3, -1; 5, 3, 6, -1; -4, -1, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := (35 / 2)) (d2 := (678 / 35)) (d3 := (113 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 2) (1 / 2) (-17 / 35) (3 / 35) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `11` of level 113. -/
def g113_11 : EvenQuatGram 113 where
  G := !![4, 1, 2, 0; 1, 12, 6, -3; 2, 6, 18, 1; 0, -3, 1, 20]
  A := !![30, -1, -3, 0; -1, 12, -4, 2; -3, -4, 8, -1; 0, 2, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (47 / 4)) (d2 := (678 / 47)) (d3 := (113 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (1 / 2) 0 (22 / 47) (-12 / 47) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `12` of level 113. -/
def g113_12 : EvenQuatGram 113 where
  G := !![8, -3, 0, 1; -3, 10, -2, -3; 0, -2, 10, -1; 1, -3, -1, 20]
  A := !![16, 5, 1, 0; 5, 14, 3, 2; 1, 3, 12, 1; 0, 2, 1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (71 / 8)) (d2 := (678 / 71)) (d3 := (113 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 8) 0 (1 / 8) (-16 / 71) (-21 / 71) (-1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `13` of level 113. -/
def g113_13 : EvenQuatGram 113 where
  G := !![6, -1, 3, 5; -1, 6, -1, -4; 3, -1, 8, 6; 5, -4, 6, 64]
  A := !![24, 2, -8, -1; 2, 20, 1, 1; -8, 1, 18, -1; -1, 1, -1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (35 / 6)) (d2 := (226 / 35)) (d3 := (113 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (1 / 2) (5 / 6) (-3 / 35) (-19 / 35) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `14` of level 113. -/
def g113_14 : EvenQuatGram 113 where
  G := !![6, -1, 2, 0; -1, 8, -4, -3; 2, -4, 12, -1; 0, -3, -1, 30]
  A := !![20, 1, -3, 0; 1, 18, 6, 2; -3, 6, 12, 1; 0, 2, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (47 / 6)) (d2 := (452 / 47)) (d3 := (113 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (1 / 3) 0 (-22 / 47) (-18 / 47) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `15` of level 113. -/
def g113_15 : EvenQuatGram 113 where
  G := !![6, 2, 1, 0; 2, 14, 3, 5; 1, 3, 12, 1; 0, 5, 1, 16]
  A := !![20, -3, -1, 1; -3, 10, -2, -3; -1, -2, 10, 0; 1, -3, 0, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (40 / 3)) (d2 := (113 / 10)) (d3 := (113 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 3) (1 / 6) 0 (1 / 5) (3 / 8) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the 16 level-113 lattices. -/
def lat113 : ℕ → EvenQuatGram 113
  | 0 => g113_0
  | 1 => g113_1
  | 2 => g113_2
  | 3 => g113_3
  | 4 => g113_4
  | 5 => g113_5
  | 6 => g113_6
  | 7 => g113_7
  | 8 => g113_8
  | 9 => g113_9
  | 10 => g113_10
  | 11 => g113_11
  | 12 => g113_12
  | 13 => g113_13
  | 14 => g113_14
  | _ => g113_15

end TauTrack.Level113
