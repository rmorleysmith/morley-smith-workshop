/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Siegel.EvenQuatGramCusp

/-!
# 27 quaternary maximal-order Gram matrices of discriminant 233

Fricke-closed family `g233_0, …, g233_26 : EvenQuatGram 233` of level 233
and determinant `233²`, spanning `M₂(Γ₀(233))` (`dim = 20`).
-/

open Matrix

namespace TauTrack.Level233

open TauTrack.Siegel

theorem prime_233 : Nat.Prime 233 := by norm_num

/-- Lattice `0` of level 233. -/
def g233_0 : EvenQuatGram 233 where
  G := !![4, 2, 0, 1; 2, 4, -1, 0; 0, -1, 78, 39; 1, 0, 39, 78]
  A := !![78, -39, 0, -1; -39, 78, 1, 0; 0, 1, 4, -2; -1, 0, -2, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 3) (d2 := (233 / 3)) (d3 := (233 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (1 / 4) (-1 / 3) (-1 / 6) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 233. -/
def g233_1 : EvenQuatGram 233 where
  G := !![2, 0, 1, 0; 0, 6, -2, -3; 1, -2, 40, 1; 0, -3, 1, 118]
  A := !![118, -1, -3, 0; -1, 40, 2, 1; -3, 2, 6, 0; 0, 1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 6) (d2 := (233 / 6)) (d3 := (233 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) 0 (-1 / 3) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 233. -/
def g233_2 : EvenQuatGram 233 where
  G := !![4, 0, -1, 2; 0, 12, -2, 3; -1, -2, 20, -1; 2, 3, -1, 60]
  A := !![60, 1, 3, -2; 1, 20, 2, -1; 3, 2, 12, 0; -2, -1, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 12) (d2 := (233 / 12)) (d3 := (233 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 4) (1 / 2) (-1 / 6) (1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 233. -/
def g233_3 : EvenQuatGram 233 where
  G := !![8, -1, 1, 2; -1, 14, -4, 1; 1, -4, 18, 2; 2, 1, 2, 30]
  A := !![30, 2, -1, -2; 2, 18, 4, -1; -1, 4, 14, -1; -2, -1, -1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (111 / 8)) (d2 := (1864 / 111)) (d3 := (233 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 8) (1 / 8) (1 / 4) (-31 / 111) (10 / 111) (1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 233. -/
def g233_4 : EvenQuatGram 233 where
  G := !![8, -1, 0, 2; -1, 10, -2, 0; 0, -2, 24, -3; 2, 0, -3, 30]
  A := !![30, 3, 0, -2; 3, 24, 2, 0; 0, 2, 10, 1; -2, 0, 1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (79 / 8)) (d2 := (1864 / 79)) (d3 := (233 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 8) 0 (1 / 4) (-16 / 79) (2 / 79) (-1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 233. -/
def g233_5 : EvenQuatGram 233 where
  G := !![10, -3, 3, 0; -3, 12, -2, 3; 3, -2, 22, 6; 0, 3, 6, 26]
  A := !![26, 6, -3, 0; 6, 22, 2, -3; -3, 2, 12, -3; 0, -3, -3, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (111 / 10)) (d2 := (2330 / 111)) (d3 := (233 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 10) (3 / 10) 0 (-11 / 111) (10 / 37) (3 / 10)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `6` of level 233. -/
def g233_6 : EvenQuatGram 233 where
  G := !![12, -5, 5, 2; -5, 14, 0, 5; 5, 0, 22, 10; 2, 5, 10, 26]
  A := !![26, 10, -5, -2; 10, 22, 0, -5; -5, 0, 14, -5; -2, -5, -5, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (143 / 12)) (d2 := (2796 / 143)) (d3 := (233 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-5 / 12) (5 / 12) (1 / 6) (25 / 143) (70 / 143) (5 / 12)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `7` of level 233. -/
def g233_7 : EvenQuatGram 233 where
  G := !![18, -11, -7, 4; -11, 20, 9, -7; -7, 9, 20, -10; 4, -7, -10, 20]
  A := !![20, 10, 3, 1; 10, 20, -4, 3; 3, -4, 18, 7; 1, 3, 7, 16]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 18) (d1 := (239 / 18)) (d2 := (3728 / 239)) (d3 := (233 / 16))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-11 / 18) (-7 / 18) (2 / 9) (85 / 239) (-82 / 239) (-7 / 16)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `8` of level 233. -/
def g233_8 : EvenQuatGram 233 where
  G := !![6, -3, 0, -2; -3, 18, 8, 5; 0, 8, 18, 9; -2, 5, 9, 44]
  A := !![44, 9, -5, 2; 9, 18, -8, 0; -5, -8, 18, -3; 2, 0, -3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (33 / 2)) (d2 := (466 / 33)) (d3 := (233 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) 0 (-1 / 3) (16 / 33) (8 / 33) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `9` of level 233. -/
def g233_9 : EvenQuatGram 233 where
  G := !![6, 1, 0, -2; 1, 14, -4, -1; 0, -4, 18, 3; -2, -1, 3, 40]
  A := !![40, -3, -1, 2; -3, 18, 4, 0; -1, 4, 14, -1; 2, 0, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (83 / 6)) (d2 := (1398 / 83)) (d3 := (233 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 6) 0 (-1 / 3) (-24 / 83) (-4 / 83) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `10` of level 233. -/
def g233_10 : EvenQuatGram 233 where
  G := !![10, -1, 1, 2; -1, 10, -2, -1; 1, -2, 24, -2; 2, -1, -2, 24]
  A := !![24, 2, -1, -2; 2, 24, 2, 1; -1, 2, 10, 1; -2, 1, 1, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (99 / 10)) (d2 := (2330 / 99)) (d3 := (233 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 10) (1 / 10) (1 / 5) (-19 / 99) (-8 / 99) (-1 / 10)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `11` of level 233. -/
def g233_11 : EvenQuatGram 233 where
  G := !![12, 6, 0, -5; 6, 12, -1, -2; 0, -1, 26, -13; -5, -2, -13, 28]
  A := !![28, -13, 2, 5; -13, 26, 1, 0; 2, 1, 12, 6; 5, 0, 6, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := 9) (d2 := (233 / 9)) (d3 := (233 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (-5 / 12) (-1 / 9) (1 / 18) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `12` of level 233. -/
def g233_12 : EvenQuatGram 233 where
  G := !![12, -1, -1, -2; -1, 12, -2, -1; -1, -2, 20, 2; -2, -1, 2, 20]
  A := !![20, 2, 1, 2; 2, 20, 2, 1; 1, 2, 12, -1; 2, 1, -1, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (143 / 12)) (d2 := (2796 / 143)) (d3 := (233 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 12) (-1 / 12) (-1 / 6) (-25 / 143) (-14 / 143) (1 / 12)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `13` of level 233. -/
def g233_13 : EvenQuatGram 233 where
  G := !![2, 0, -1, 1; 0, 24, -3, 4; -1, -3, 30, -1; 1, 4, -1, 40]
  A := !![120, 1, 4, -3; 1, 10, 1, -1; 4, 1, 8, 0; -3, -1, 0, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 24) (d2 := (233 / 8)) (d3 := (233 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 2) (1 / 2) (-1 / 8) (1 / 6) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `14` of level 233. -/
def g233_14 : EvenQuatGram 233 where
  G := !![4, -1, -1, 2; -1, 24, 9, -12; -1, 9, 28, -17; 2, -12, -17, 36]
  A := !![60, 1, 0, -3; 1, 12, -2, 3; 0, -2, 12, 5; -3, 3, 5, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (95 / 4)) (d2 := (466 / 19)) (d3 := (233 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) (-1 / 4) (1 / 2) (7 / 19) (-46 / 95) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `15` of level 233. -/
def g233_15 : EvenQuatGram 233 where
  G := !![4, -1, -1, -1; -1, 20, 2, -2; -1, 2, 24, 3; -1, -2, 3, 30]
  A := !![60, 3, 2, 2; 3, 12, -1, 1; 2, -1, 10, -1; 2, 1, -1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (79 / 4)) (d2 := (1864 / 79)) (d3 := (233 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) (-1 / 4) (-1 / 4) (7 / 79) (-9 / 79) (1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `16` of level 233. -/
def g233_16 : EvenQuatGram 233 where
  G := !![8, 1, -3, -4; 1, 14, -6, -1; -3, -6, 16, 8; -4, -1, 8, 44]
  A := !![32, 0, 5, 2; 0, 20, 8, -1; 5, 8, 20, -3; 2, -1, -3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (111 / 8)) (d2 := (466 / 37)) (d3 := (233 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 8) (-3 / 8) (-1 / 2) (-15 / 37) (-4 / 111) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `17` of level 233. -/
def g233_17 : EvenQuatGram 233 where
  G := !![8, 1, 2, 0; 1, 12, 6, 3; 2, 6, 18, -1; 0, 3, -1, 40]
  A := !![30, -1, -3, 0; -1, 24, -8, -2; -3, -8, 16, 1; 0, -2, 1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (95 / 8)) (d2 := (1398 / 95)) (d3 := (233 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 8) (1 / 4) 0 (46 / 95) (24 / 95) (-1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `18` of level 233. -/
def g233_18 : EvenQuatGram 233 where
  G := !![8, -3, 4, 2; -3, 16, -4, -1; 4, -4, 22, 3; 2, -1, 3, 24]
  A := !![34, 5, -5, -2; 5, 16, 2, 0; -5, 2, 12, -1; -2, 0, -1, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (119 / 8)) (d2 := (2330 / 119)) (d3 := (233 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 8) (1 / 2) (1 / 4) (-20 / 119) (-2 / 119) (1 / 10)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `19` of level 233. -/
def g233_19 : EvenQuatGram 233 where
  G := !![12, 5, 2, -5; 5, 14, 2, 0; 2, 2, 20, 1; -5, 0, 1, 22]
  A := !![26, -9, -2, 6; -9, 20, -1, -2; -2, -1, 12, -1; 6, -2, -1, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (143 / 12)) (d2 := (2796 / 143)) (d3 := (233 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (5 / 12) (1 / 6) (-5 / 12) (14 / 143) (25 / 143) (1 / 12)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `20` of level 233. -/
def g233_20 : EvenQuatGram 233 where
  G := !![6, 0, -1, -3; 0, 8, 1, 4; -1, 1, 10, 1; -3, 4, 1, 120]
  A := !![40, -1, 4, 1; -1, 30, -3, -1; 4, -3, 24, 0; 1, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := 8) (d2 := (233 / 24)) (d3 := (233 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 6) (-1 / 2) (1 / 8) (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `21` of level 233. -/
def g233_21 : EvenQuatGram 233 where
  G := !![10, 5, 3, -3; 5, 12, -2, 0; 3, -2, 12, 1; -3, 0, 1, 60]
  A := !![36, -17, -12, 2; -17, 28, 9, -1; -12, 9, 24, -1; 2, -1, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (19 / 2)) (d2 := (932 / 95)) (d3 := (233 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (3 / 10) (-3 / 10) (-7 / 19) (3 / 19) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `22` of level 233. -/
def g233_22 : EvenQuatGram 233 where
  G := !![8, -1, 1, 2; -1, 10, -1, 2; 1, -1, 12, 3; 2, 2, 3, 60]
  A := !![30, 3, -2, -1; 3, 24, 2, -1; -2, 2, 20, -1; -1, -1, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (79 / 8)) (d2 := (932 / 79)) (d3 := (233 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 8) (1 / 8) (1 / 4) (-7 / 79) (18 / 79) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `23` of level 233. -/
def g233_23 : EvenQuatGram 233 where
  G := !![6, -3, -1, 2; -3, 20, 8, 5; -1, 8, 20, 0; 2, 5, 0, 32]
  A := !![44, 8, -1, -4; 8, 16, -6, -3; -1, -6, 14, 1; -4, -3, 1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (37 / 2)) (d2 := (1864 / 111)) (d3 := (233 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 6) (1 / 3) (15 / 37) (12 / 37) (-1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `24` of level 233. -/
def g233_24 : EvenQuatGram 233 where
  G := !![6, 1, -2, 0; 1, 16, -8, -3; -2, -8, 24, -1; 0, -3, -1, 30]
  A := !![40, -1, 3, 0; -1, 18, 6, 2; 3, 6, 12, 1; 0, 2, 1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (95 / 6)) (d2 := (1864 / 95)) (d3 := (233 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 6) (-1 / 3) 0 (-46 / 95) (-18 / 95) (-1 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `25` of level 233. -/
def g233_25 : EvenQuatGram 233 where
  G := !![10, -1, 0, -2; -1, 12, 2, -5; 0, 2, 16, 5; -2, -5, 5, 34]
  A := !![24, 3, -1, 2; 3, 22, -4, 4; -1, -4, 16, -3; 2, 4, -3, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (119 / 10)) (d2 := (1864 / 119)) (d3 := (233 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 10) 0 (-1 / 5) (20 / 119) (-52 / 119) (3 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `26` of level 233. -/
def g233_26 : EvenQuatGram 233 where
  G := !![12, -1, -2, 6; -1, 12, -1, -2; -2, -1, 20, -9; 6, -2, -9, 26]
  A := !![22, 1, 0, -5; 1, 20, 2, 2; 0, 2, 14, 5; -5, 2, 5, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (143 / 12)) (d2 := (2796 / 143)) (d3 := (233 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 12) (-1 / 6) (1 / 2) (-14 / 143) (-18 / 143) (-5 / 12)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the 27 level-233 lattices. -/
def lat233 : ℕ → EvenQuatGram 233
  | 0 => g233_0
  | 1 => g233_1
  | 2 => g233_2
  | 3 => g233_3
  | 4 => g233_4
  | 5 => g233_5
  | 6 => g233_6
  | 7 => g233_7
  | 8 => g233_8
  | 9 => g233_9
  | 10 => g233_10
  | 11 => g233_11
  | 12 => g233_12
  | 13 => g233_13
  | 14 => g233_14
  | 15 => g233_15
  | 16 => g233_16
  | 17 => g233_17
  | 18 => g233_18
  | 19 => g233_19
  | 20 => g233_20
  | 21 => g233_21
  | 22 => g233_22
  | 23 => g233_23
  | 24 => g233_24
  | 25 => g233_25
  | _ => g233_26

end TauTrack.Level233
