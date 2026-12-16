/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Lattices353_Raw
import TauTrack.Siegel.EvenQuatGramCusp

/-!
# 41 quaternary Gram matrices of level 353 (`r_genus = 19`, `dim M₂ = 30`)
-/

open Matrix TauTrack.Siegel

namespace TauTrack.Level353

theorem prime_353 : Nat.Prime 353 := by norm_num

/-- Lattice `0` of level 353. -/
def g353_0 : EvenQuatGram 353 where
  G := Gmat353_0
  A := !![236, -118, 0, -1; -118, 236, -1, 1; 0, -1, 2, -1; -1, 1, -1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_0, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := (3 / 2)) (d2 := (706 / 3)) (d3 := (353 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (1 / 2) (1 / 2) (1 / 3) (-1 / 3) (1 / 2)) ?_
    simp [Gmat353_0, Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 353. -/
def g353_1 : EvenQuatGram 353 where
  G := Gmat353_1
  A := !![118, -59, -1, 0; -59, 118, 0, 1; -1, 0, 4, -2; 0, 1, -2, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_1, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 3) (d2 := (353 / 3)) (d3 := (353 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (1 / 4) 0 (-1 / 6) (-1 / 3) (1 / 2)) ?_
    simp [Gmat353_1, Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 353. -/
def g353_2 : EvenQuatGram 353 where
  G := Gmat353_2
  A := !![60, -30, 3, -2; -30, 60, -2, -1; 3, -2, 8, -4; -2, -1, -4, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_2, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := 6) (d2 := (353 / 6)) (d3 := (353 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (-1 / 8) (1 / 4) (5 / 12) (1 / 3) (1 / 2)) ?_
    simp [Gmat353_2, Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 353. -/
def g353_3 : EvenQuatGram 353 where
  G := Gmat353_3
  A := !![32, 16, 5, 1; 16, 32, 6, -5; 5, 6, 16, -8; 1, -5, -8, 16]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_3, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 16) (d1 := 12) (d2 := (353 / 12)) (d3 := (353 / 16))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-5 / 16) (-3 / 8) (-7 / 24) (1 / 6) (1 / 2)) ?_
    simp [Gmat353_3, Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 353. -/
def g353_4 : EvenQuatGram 353 where
  G := Gmat353_4
  A := !![30, 15, 1, 3; 15, 30, -2, 1; 1, -2, 16, 8; 3, 1, 8, 16]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 16) (d1 := 12) (d2 := (353 / 12)) (d3 := (353 / 16))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 16) (-1 / 8) (5 / 24) (-1 / 6) (-1 / 2)) ?_
    simp [Gmat353_4, Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 353. -/
def g353_5 : EvenQuatGram 353 where
  G := Gmat353_5
  A := !![44, 23, -15, 16; 23, 32, -7, 10; -15, -7, 18, -9; 16, 10, -9, 18]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_5, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 18) (d1 := (27 / 2)) (d2 := (706 / 27)) (d3 := (353 / 18))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (4 / 9) (-7 / 18) (4 / 27) (-13 / 27) (1 / 2)) ?_
    simp [Gmat353_5, Fin.sum_univ_four]
    ring

/-- Lattice `6` of level 353. -/
def g353_6 : EvenQuatGram 353 where
  G := Gmat353_6
  A := !![26, 13, 7, -4; 13, 26, 3, -7; 7, 3, 20, -10; -4, -7, -10, 20]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_6, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 20) (d1 := 15) (d2 := (353 / 15)) (d3 := (353 / 20))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-7 / 20) (-3 / 20) (1 / 30) (11 / 30) (1 / 2)) ?_
    simp [Gmat353_6, Fin.sum_univ_four]
    ring

/-- Lattice `7` of level 353. -/
def g353_7 : EvenQuatGram 353 where
  G := Gmat353_7
  A := !![24, 12, 1, 6; 12, 24, -6, 7; 1, -6, 22, -11; 6, 7, -11, 22]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_7, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 22) (d1 := (33 / 2)) (d2 := (706 / 33)) (d3 := (353 / 22))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-7 / 22) (-3 / 11) (5 / 33) (-8 / 33) (1 / 2)) ?_
    simp [Gmat353_7, Fin.sum_univ_four]
    ring

/-- Lattice `8` of level 353. -/
def g353_8 : EvenQuatGram 353 where
  G := Gmat353_8
  A := !![26, -13, 6, 10; -13, 26, -10, -4; 6, -10, 22, 11; 10, -4, 11, 22]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_8, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 22) (d1 := (33 / 2)) (d2 := (706 / 33)) (d3 := (353 / 22))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (2 / 11) (-5 / 11) (16 / 33) (-2 / 33) (-1 / 2)) ?_
    simp [Gmat353_8, Fin.sum_univ_four]
    ring

/-- Lattice `9` of level 353. -/
def g353_9 : EvenQuatGram 353 where
  G := Gmat353_9
  A := !![48, -24, 3, -2; -24, 48, -1, 3; 3, -1, 10, -5; -2, 3, -5, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_9, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (15 / 2)) (d2 := (706 / 15)) (d3 := (353 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (-3 / 10) (-1 / 10) (-1 / 15) (-1 / 3) (1 / 2)) ?_
    simp [Gmat353_9, Fin.sum_univ_four]
    ring

/-- Lattice `10` of level 353. -/
def g353_10 : EvenQuatGram 353 where
  G := Gmat353_10
  A := !![42, -21, 0, 5; -21, 42, 5, -5; 0, 5, 12, -6; 5, -5, -6, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_10, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := 9) (d2 := (353 / 9)) (d3 := (353 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (-5 / 12) (-5 / 12) (-5 / 18) (5 / 18) (1 / 2)) ?_
    simp [Gmat353_10, Fin.sum_univ_four]
    ring

/-- Lattice `11` of level 353. -/
def g353_11 : EvenQuatGram 353 where
  G := Gmat353_11
  A := !![44, 23, 17, -18; 23, 30, 8, -11; 17, 8, 20, -10; -18, -11, -10, 20]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_11, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 20) (d1 := 15) (d2 := (353 / 15)) (d3 := (353 / 20))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-9 / 20) (2 / 5) (-1 / 6) (7 / 15) (1 / 2)) ?_
    simp [Gmat353_11, Fin.sum_univ_four]
    ring

/-- Lattice `12` of level 353. -/
def g353_12 : EvenQuatGram 353 where
  G := Gmat353_12
  A := !![34, -17, -2, -2; -17, 34, 2, 0; -2, 2, 14, 7; -2, 0, 7, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_12, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := (21 / 2)) (d2 := (706 / 21)) (d3 := (353 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (1 / 7) (-4 / 21) (2 / 21) (-1 / 2)) ?_
    simp [Gmat353_12, Fin.sum_univ_four]
    ring

/-- Lattice `13` of level 353. -/
def g353_13 : EvenQuatGram 353 where
  G := Gmat353_13
  A := !![20, 10, 1, 2; 10, 20, -2, 3; 1, -2, 24, -12; 2, 3, -12, 24]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_13, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 24) (d1 := 18) (d2 := (353 / 18)) (d3 := (353 / 24))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 8) (-1 / 12) (1 / 36) (-1 / 9) (1 / 2)) ?_
    simp [Gmat353_13, Fin.sum_univ_four]
    ring

/-- Lattice `14` of level 353. -/
def g353_14 : EvenQuatGram 353 where
  G := Gmat353_14
  A := !![84, 42, 5, 5; 42, 80, 3, 2; 5, 3, 6, 3; 5, 2, 3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_14, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (9 / 2)) (d2 := (706 / 9)) (d3 := (353 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 3) (-1 / 2) (-4 / 9) (-1 / 9) (-1 / 2)) ?_
    simp [Gmat353_14, Fin.sum_univ_four]
    ring

/-- Lattice `15` of level 353. -/
def g353_15 : EvenQuatGram 353 where
  G := Gmat353_15
  A := !![36, 18, 0, -5; 18, 36, -5, -5; 0, -5, 14, 7; -5, -5, 7, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_15, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := (21 / 2)) (d2 := (706 / 21)) (d3 := (353 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-5 / 14) (5 / 14) (5 / 21) (5 / 21) (-1 / 2)) ?_
    simp [Gmat353_15, Fin.sum_univ_four]
    ring

/-- Lattice `16` of level 353. -/
def g353_16 : EvenQuatGram 353 where
  G := Gmat353_16
  A := !![24, 12, 10, 3; 12, 24, 7, 10; 10, 7, 24, 12; 3, 10, 12, 24]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_16, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 24) (d1 := 18) (d2 := (353 / 18)) (d3 := (353 / 24))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-5 / 12) (7 / 24) (-1 / 9) (-13 / 36) (-1 / 2)) ?_
    simp [Gmat353_16, Fin.sum_univ_four]
    ring

/-- Lattice `17` of level 353. -/
def g353_17 : EvenQuatGram 353 where
  G := Gmat353_17
  A := !![40, 20, -1, -2; 20, 40, 2, -3; -1, 2, 12, -6; -2, -3, -6, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_17, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := 9) (d2 := (353 / 9)) (d3 := (353 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 4) (1 / 6) (-1 / 18) (2 / 9) (1 / 2)) ?_
    simp [Gmat353_17, Fin.sum_univ_four]
    ring

/-- Lattice `18` of level 353. -/
def g353_18 : EvenQuatGram 353 where
  G := Gmat353_18
  A := !![28, -14, 5, 0; -14, 28, -5, -5; 5, -5, 18, 9; 0, -5, 9, 18]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_18, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 18) (d1 := (27 / 2)) (d2 := (706 / 27)) (d3 := (353 / 18))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (-5 / 18) (5 / 18) (5 / 27) (5 / 27) (-1 / 2)) ?_
    simp [Gmat353_18, Fin.sum_univ_four]
    ring

/-- Lattice `19` of level 353. -/
def g353_19 : EvenQuatGram 353 where
  G := Gmat353_19
  A := !![180, -1, 4, -3; -1, 16, -3, -1; 4, -3, 8, 0; -3, -1, 0, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_19, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 24) (d2 := (353 / 8)) (d3 := (353 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 2) (1 / 2) (3 / 8) (1 / 6) 0) ?_
    simp [Gmat353_19, Fin.sum_univ_four]
    ring

/-- Lattice `20` of level 353. -/
def g353_20 : EvenQuatGram 353 where
  G := Gmat353_20
  A := !![90, -4, -3, 1; -4, 16, 0, -3; -3, 0, 12, -1; 1, -3, -1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_20, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (95 / 4)) (d2 := (2824 / 95)) (d3 := (353 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (1 / 4) 0 (3 / 95) (36 / 95) (1 / 8)) ?_
    simp [Gmat353_20, Fin.sum_univ_four]
    ring

/-- Lattice `21` of level 353. -/
def g353_21 : EvenQuatGram 353 where
  G := Gmat353_21
  A := !![90, -4, -3, -2; -4, 16, 0, 3; -3, 0, 12, 5; -2, 3, 5, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_21, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (95 / 4)) (d2 := (706 / 19)) (d3 := (353 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (1 / 4) 0 (3 / 19) (-36 / 95) (-1 / 2)) ?_
    simp [Gmat353_21, Fin.sum_univ_four]
    ring

/-- Lattice `22` of level 353. -/
def g353_22 : EvenQuatGram 353 where
  G := Gmat353_22
  A := !![48, 3, -7, 5; 3, 16, -6, 3; -7, -6, 16, -4; 5, 3, -4, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_22, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := 26) (d2 := (2471 / 104)) (d3 := (353 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (3 / 8) (-1 / 4) (9 / 26) (-3 / 26) (2 / 7)) ?_
    simp [Gmat353_22, Fin.sum_univ_four]
    ring

/-- Lattice `23` of level 353. -/
def g353_23 : EvenQuatGram 353 where
  G := Gmat353_23
  A := !![52, 12, 9, 3; 12, 24, 8, 5; 9, 8, 16, 3; 3, 5, 3, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_23, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (151 / 8)) (d2 := (3530 / 151)) (d3 := (353 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 8) (-3 / 8) 0 (-65 / 151) (-56 / 151) (-3 / 10)) ?_
    simp [Gmat353_23, Fin.sum_univ_four]
    ring

/-- Lattice `24` of level 353. -/
def g353_24 : EvenQuatGram 353 where
  G := Gmat353_24
  A := !![48, 4, 5, -3; 4, 32, -4, -3; 5, -4, 16, 1; -3, -3, 1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_24, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (95 / 8)) (d2 := (2118 / 95)) (d3 := (353 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 8) (-3 / 8) (1 / 2) (21 / 95) (44 / 95) (-1 / 6)) ?_
    simp [Gmat353_24, Fin.sum_univ_four]
    ring

/-- Lattice `25` of level 353. -/
def g353_25 : EvenQuatGram 353 where
  G := Gmat353_25
  A := !![28, -5, -7, -1; -5, 24, 5, 2; -7, 5, 22, 0; -1, 2, 0, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_25, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := (110 / 7)) (d2 := (353 / 22)) (d3 := (353 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 7) (2 / 7) (1 / 14) (-5 / 22) (-1 / 5) 0) ?_
    simp [Gmat353_25, Fin.sum_univ_four]
    ring

/-- Lattice `26` of level 353. -/
def g353_26 : EvenQuatGram 353 where
  G := Gmat353_26
  A := !![32, 9, 6, -8; 9, 26, 3, -6; 6, 3, 20, -5; -8, -6, -5, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_26, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := (215 / 14)) (d2 := (4236 / 215)) (d3 := (353 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3 / 14) (-1 / 7) (1 / 2) (-6 / 215) (21 / 43) (5 / 12)) ?_
    simp [Gmat353_26, Fin.sum_univ_four]
    ring

/-- Lattice `27` of level 353. -/
def g353_27 : EvenQuatGram 353 where
  G := Gmat353_27
  A := !![28, -1, -7, -5; -1, 18, 0, -2; -7, 0, 20, 9; -5, -2, 9, 18]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_27, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := (279 / 14)) (d2 := (706 / 31)) (d3 := (353 / 18))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 14) (2 / 7) (1 / 7) (-2 / 31) (40 / 279) (-1 / 2)) ?_
    simp [Gmat353_27, Fin.sum_univ_four]
    ring

/-- Lattice `28` of level 353. -/
def g353_28 : EvenQuatGram 353 where
  G := Gmat353_28
  A := !![36, 3, 2, -1; 3, 30, 2, 1; 2, 2, 20, 1; -1, 1, 1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_28, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (119 / 10)) (d2 := (2118 / 119)) (d3 := (353 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 10) (-1 / 10) (1 / 5) (-11 / 119) (-18 / 119) (-1 / 6)) ?_
    simp [Gmat353_28, Fin.sum_univ_four]
    ring

/-- Lattice `29` of level 353. -/
def g353_29 : EvenQuatGram 353 where
  G := Gmat353_29
  A := !![36, -3, 0, 2; -3, 30, 2, -1; 0, 2, 12, -5; 2, -1, -5, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_29, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (119 / 10)) (d2 := (4236 / 119)) (d3 := (353 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 10) (-1 / 10) (-1 / 5) (-19 / 119) (2 / 119) (5 / 12)) ?_
    simp [Gmat353_29, Fin.sum_univ_four]
    ring

/-- Lattice `30` of level 353. -/
def g353_30 : EvenQuatGram 353 where
  G := Gmat353_30
  A := !![60, 1, 4, 1; 1, 48, 9, -1; 4, 9, 24, 0; 1, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_30, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := 8) (d2 := (353 / 24)) (d3 := (353 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 6) (-1 / 2) (-3 / 8) (1 / 2) 0) ?_
    simp [Gmat353_30, Fin.sum_univ_four]
    ring

/-- Lattice `31` of level 353. -/
def g353_31 : EvenQuatGram 353 where
  G := Gmat353_31
  A := !![48, 4, 9, 0; 4, 30, 1, 1; 9, 1, 24, 1; 0, 1, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_31, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (95 / 8)) (d2 := (1412 / 95)) (d3 := (353 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 8) (-3 / 8) (1 / 8) (-3 / 95) (-23 / 95) (-1 / 4)) ?_
    simp [Gmat353_31, Fin.sum_univ_four]
    ring

/-- Lattice `32` of level 353. -/
def g353_32 : EvenQuatGram 353 where
  G := Gmat353_32
  A := !![48, -20, -9, 0; -20, 38, 4, 1; -9, 4, 24, 1; 0, 1, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_32, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (19 / 2)) (d2 := (1412 / 95)) (d3 := (353 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (3 / 10) (-1 / 5) (-3 / 19) (-4 / 19) (-1 / 4)) ?_
    simp [Gmat353_32, Fin.sum_univ_four]
    ring

/-- Lattice `33` of level 353. -/
def g353_33 : EvenQuatGram 353 where
  G := Gmat353_33
  A := !![28, 5, -3, -2; 5, 28, 9, 3; -3, 9, 26, 0; -2, 3, 0, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_33, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := (104 / 7)) (d2 := (353 / 26)) (d3 := (353 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-2 / 7) (3 / 14) (5 / 14) (-9 / 26) (-3 / 8) 0) ?_
    simp [Gmat353_33, Fin.sum_univ_four]
    ring

/-- Lattice `34` of level 353. -/
def g353_34 : EvenQuatGram 353 where
  G := Gmat353_34
  A := !![40, -4, -7, 0; -4, 30, -10, 5; -7, -10, 20, -3; 0, 5, -3, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_34, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (151 / 10)) (d2 := (2824 / 151)) (d3 := (353 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (3 / 10) (1 / 2) 0 (65 / 151) (-70 / 151) (3 / 8)) ?_
    simp [Gmat353_34, Fin.sum_univ_four]
    ring

/-- Lattice `35` of level 353. -/
def g353_35 : EvenQuatGram 353 where
  G := Gmat353_35
  A := !![64, -4, 5, 4; -4, 24, 3, -3; 5, 3, 12, -1; 4, -3, -1, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_35, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (95 / 6)) (d2 := (2824 / 95)) (d3 := (353 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 6) (-1 / 2) (-1 / 2) (-21 / 95) (33 / 95) (1 / 8)) ?_
    simp [Gmat353_35, Fin.sum_univ_four]
    ring

/-- Lattice `36` of level 353. -/
def g353_36 : EvenQuatGram 353 where
  G := Gmat353_36
  A := !![36, 1, -3, 1; 1, 18, -3, 4; -3, -3, 16, 2; 1, 4, 2, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_36, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := 22) (d2 := (2471 / 110)) (d3 := (353 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 5) (-1 / 10) (5 / 22) (-7 / 22) (-1 / 7)) ?_
    simp [Gmat353_36, Fin.sum_univ_four]
    ring

/-- Lattice `37` of level 353. -/
def g353_37 : EvenQuatGram 353 where
  G := Gmat353_37
  A := !![40, 9, 9, -7; 9, 20, 0, -2; 9, 0, 16, -3; -7, -2, -3, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_37, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (215 / 12)) (d2 := (4942 / 215)) (d3 := (353 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-5 / 12) (-1 / 2) (1 / 3) (6 / 215) (32 / 215) (3 / 14)) ?_
    simp [Gmat353_37, Fin.sum_univ_four]
    ring

/-- Lattice `38` of level 353. -/
def g353_38 : EvenQuatGram 353 where
  G := Gmat353_38
  A := !![20, 3, -1, 1; 3, 26, -11, 2; -1, -11, 24, 4; 1, 2, 4, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_38, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 18) (d1 := (160 / 9)) (d2 := (2471 / 160)) (d3 := (353 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 9) 0 (-1 / 18) (81 / 160) (-23 / 80) (-2 / 7)) ?_
    simp [Gmat353_38, Fin.sum_univ_four]
    ring

/-- Lattice `39` of level 353. -/
def g353_39 : EvenQuatGram 353 where
  G := Gmat353_39
  A := !![60, -3, -2, 2; -3, 18, -1, -1; -2, -1, 12, -1; 2, -1, -1, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_39, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (119 / 6)) (d2 := (3530 / 119)) (d3 := (353 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 6) (1 / 6) (-1 / 6) (11 / 119) (13 / 119) (1 / 10)) ?_
    simp [Gmat353_39, Fin.sum_univ_four]
    ring

/-- Lattice `40` of level 353. -/
def g353_40 : EvenQuatGram 353 where
  G := Gmat353_40
  A := !![36, 15, -2, -1; 15, 36, 0, -2; -2, 0, 12, 1; -1, -2, 1, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Gmat353_40, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (119 / 12)) (d2 := (3530 / 119)) (d3 := (353 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-5 / 12) (1 / 6) 0 (-2 / 119) (24 / 119) (-1 / 10)) ?_
    simp [Gmat353_40, Fin.sum_univ_four]
    ring

/-- The 19 maximal-order genus lattices `L_0, …, L_18`. -/
def genusLat353 (k : Fin 19) : EvenQuatGram 353 :=
  match k.val with
  | 0 => g353_0
  | 1 => g353_1
  | 2 => g353_2
  | 3 => g353_3
  | 4 => g353_4
  | 5 => g353_5
  | 6 => g353_6
  | 7 => g353_7
  | 8 => g353_8
  | 9 => g353_9
  | 10 => g353_10
  | 11 => g353_11
  | 12 => g353_12
  | 13 => g353_13
  | 14 => g353_14
  | 15 => g353_15
  | 16 => g353_16
  | 17 => g353_17
  | _ => g353_18

theorem genusLat353_G (j : ℕ) :
    (if hj : j < 19 then (genusLat353 ⟨j, hj⟩).G else 0) = Gs353 j := by
  by_cases hj : j < 19
  · interval_cases j <;> rfl
  · simp only [hj, ↓reduceDIte]
    rcases Nat.exists_eq_add_of_le' (Nat.not_lt.mp hj) with ⟨m, rfl⟩
    rfl

/-- Fricke dual involution on `Fin 19`. -/
def dualIdx353 (k : Fin 19) : Fin 19 :=
  match k.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨7, by decide⟩
  | 8 => ⟨8, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨12, by decide⟩
  | 13 => ⟨13, by decide⟩
  | 14 => ⟨14, by decide⟩
  | 15 => ⟨15, by decide⟩
  | 16 => ⟨16, by decide⟩
  | 17 => ⟨17, by decide⟩
  | _ => ⟨18, by decide⟩

theorem dualIdx353_inv (k : Fin 19) : dualIdx353 (dualIdx353 k) = k := by
  fin_cases k <;> rfl

def dualU353_0 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
def dualU353_1 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
def dualU353_2 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
def dualU353_3 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, 1; 0, 0, -1, 0; 1, 1, 0, 0; -1, 0, 0, 0]
def dualU353_4 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 1; 0, 0, 1, 0; -1, -1, 0, 0; -1, 0, 0, 0]
def dualU353_5 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 1; -1, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def dualU353_6 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, 1; 0, 0, -1, 0; 1, 1, 0, 0; -1, 0, 0, 0]
def dualU353_7 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_8 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_9 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, 1; 0, 0, 1, 0; 1, -1, 0, 0; -1, 0, 0, 0]
def dualU353_10 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
def dualU353_11 : Matrix (Fin 4) (Fin 4) ℤ := !![0, -1, 0, 1; 1, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def dualU353_12 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 1; 0, 0, -1, 0; -1, 1, 0, 0; -1, 0, 0, 0]
def dualU353_13 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_14 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 1; 0, 0, 1, 0; -1, -1, 0, 0; -1, 0, 0, 0]
def dualU353_15 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 1; 0, 0, 1, 0; 1, 0, 0, 0; 0, -1, 0, 0]
def dualU353_16 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 1; 0, 0, 1, 0; -1, -1, 0, 0; -1, 0, 0, 0]
def dualU353_17 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_18 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 1; 0, 0, -1, 0; -1, 1, 0, 0; -1, 0, 0, 0]
def dualU353_19 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_20 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_21 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_22 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_23 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_24 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_25 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_26 : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_27 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 1, 0, 0, 0]
def dualU353_28 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_29 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_30 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_31 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_32 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_33 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_34 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_35 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_36 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_37 : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_38 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0]
def dualU353_39 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def dualU353_40 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0]

theorem dualU353_0_det : dualU353_0.det = 1 ∨ dualU353_0.det = -1 := by
  simp [dualU353_0, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_0_isom : dualU353_0ᵀ * g353_0.G * dualU353_0 = g353_0.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_1_det : dualU353_1.det = 1 ∨ dualU353_1.det = -1 := by
  simp [dualU353_1, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_1_isom : dualU353_1ᵀ * g353_1.G * dualU353_1 = g353_1.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_2_det : dualU353_2.det = 1 ∨ dualU353_2.det = -1 := by
  simp [dualU353_2, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_2_isom : dualU353_2ᵀ * g353_2.G * dualU353_2 = g353_2.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_3_det : dualU353_3.det = 1 ∨ dualU353_3.det = -1 := by
  simp [dualU353_3, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_3_isom : dualU353_3ᵀ * g353_3.G * dualU353_3 = g353_3.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_4_det : dualU353_4.det = 1 ∨ dualU353_4.det = -1 := by
  simp [dualU353_4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_4_isom : dualU353_4ᵀ * g353_4.G * dualU353_4 = g353_4.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_5_det : dualU353_5.det = 1 ∨ dualU353_5.det = -1 := by
  simp [dualU353_5, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_5_isom : dualU353_5ᵀ * g353_5.G * dualU353_5 = g353_5.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_6_det : dualU353_6.det = 1 ∨ dualU353_6.det = -1 := by
  simp [dualU353_6, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_6_isom : dualU353_6ᵀ * g353_6.G * dualU353_6 = g353_6.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_7_det : dualU353_7.det = 1 ∨ dualU353_7.det = -1 := by
  simp [dualU353_7, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_7_isom : dualU353_7ᵀ * g353_7.G * dualU353_7 = g353_7.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_8_det : dualU353_8.det = 1 ∨ dualU353_8.det = -1 := by
  simp [dualU353_8, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_8_isom : dualU353_8ᵀ * g353_8.G * dualU353_8 = g353_8.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_9_det : dualU353_9.det = 1 ∨ dualU353_9.det = -1 := by
  simp [dualU353_9, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_9_isom : dualU353_9ᵀ * g353_9.G * dualU353_9 = g353_9.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_10_det : dualU353_10.det = 1 ∨ dualU353_10.det = -1 := by
  simp [dualU353_10, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_10_isom : dualU353_10ᵀ * g353_10.G * dualU353_10 = g353_10.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_11_det : dualU353_11.det = 1 ∨ dualU353_11.det = -1 := by
  simp [dualU353_11, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_11_isom : dualU353_11ᵀ * g353_11.G * dualU353_11 = g353_11.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_12_det : dualU353_12.det = 1 ∨ dualU353_12.det = -1 := by
  simp [dualU353_12, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_12_isom : dualU353_12ᵀ * g353_12.G * dualU353_12 = g353_12.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_13_det : dualU353_13.det = 1 ∨ dualU353_13.det = -1 := by
  simp [dualU353_13, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_13_isom : dualU353_13ᵀ * g353_13.G * dualU353_13 = g353_13.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_14_det : dualU353_14.det = 1 ∨ dualU353_14.det = -1 := by
  simp [dualU353_14, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_14_isom : dualU353_14ᵀ * g353_14.G * dualU353_14 = g353_14.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_15_det : dualU353_15.det = 1 ∨ dualU353_15.det = -1 := by
  simp [dualU353_15, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_15_isom : dualU353_15ᵀ * g353_15.G * dualU353_15 = g353_15.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_16_det : dualU353_16.det = 1 ∨ dualU353_16.det = -1 := by
  simp [dualU353_16, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_16_isom : dualU353_16ᵀ * g353_16.G * dualU353_16 = g353_16.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_17_det : dualU353_17.det = 1 ∨ dualU353_17.det = -1 := by
  simp [dualU353_17, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_17_isom : dualU353_17ᵀ * g353_17.G * dualU353_17 = g353_17.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_18_det : dualU353_18.det = 1 ∨ dualU353_18.det = -1 := by
  simp [dualU353_18, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_18_isom : dualU353_18ᵀ * g353_18.G * dualU353_18 = g353_18.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_19_det : dualU353_19.det = 1 ∨ dualU353_19.det = -1 := by
  simp [dualU353_19, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_19_isom : dualU353_19ᵀ * g353_30.G * dualU353_19 = g353_19.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_20_det : dualU353_20.det = 1 ∨ dualU353_20.det = -1 := by
  simp [dualU353_20, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_20_isom : dualU353_20ᵀ * g353_31.G * dualU353_20 = g353_20.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_21_det : dualU353_21.det = 1 ∨ dualU353_21.det = -1 := by
  simp [dualU353_21, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_21_isom : dualU353_21ᵀ * g353_32.G * dualU353_21 = g353_21.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_22_det : dualU353_22.det = 1 ∨ dualU353_22.det = -1 := by
  simp [dualU353_22, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_22_isom : dualU353_22ᵀ * g353_33.G * dualU353_22 = g353_22.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_23_det : dualU353_23.det = 1 ∨ dualU353_23.det = -1 := by
  simp [dualU353_23, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_23_isom : dualU353_23ᵀ * g353_34.G * dualU353_23 = g353_23.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_24_det : dualU353_24.det = 1 ∨ dualU353_24.det = -1 := by
  simp [dualU353_24, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_24_isom : dualU353_24ᵀ * g353_35.G * dualU353_24 = g353_24.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_25_det : dualU353_25.det = 1 ∨ dualU353_25.det = -1 := by
  simp [dualU353_25, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_25_isom : dualU353_25ᵀ * g353_36.G * dualU353_25 = g353_25.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_26_det : dualU353_26.det = 1 ∨ dualU353_26.det = -1 := by
  simp [dualU353_26, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_26_isom : dualU353_26ᵀ * g353_37.G * dualU353_26 = g353_26.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_27_det : dualU353_27.det = 1 ∨ dualU353_27.det = -1 := by
  simp [dualU353_27, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_27_isom : dualU353_27ᵀ * g353_38.G * dualU353_27 = g353_27.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_28_det : dualU353_28.det = 1 ∨ dualU353_28.det = -1 := by
  simp [dualU353_28, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_28_isom : dualU353_28ᵀ * g353_39.G * dualU353_28 = g353_28.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_29_det : dualU353_29.det = 1 ∨ dualU353_29.det = -1 := by
  simp [dualU353_29, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_29_isom : dualU353_29ᵀ * g353_40.G * dualU353_29 = g353_29.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_30_det : dualU353_30.det = 1 ∨ dualU353_30.det = -1 := by
  simp [dualU353_30, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_30_isom : dualU353_30ᵀ * g353_19.G * dualU353_30 = g353_30.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_31_det : dualU353_31.det = 1 ∨ dualU353_31.det = -1 := by
  simp [dualU353_31, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_31_isom : dualU353_31ᵀ * g353_20.G * dualU353_31 = g353_31.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_32_det : dualU353_32.det = 1 ∨ dualU353_32.det = -1 := by
  simp [dualU353_32, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_32_isom : dualU353_32ᵀ * g353_21.G * dualU353_32 = g353_32.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_33_det : dualU353_33.det = 1 ∨ dualU353_33.det = -1 := by
  simp [dualU353_33, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_33_isom : dualU353_33ᵀ * g353_22.G * dualU353_33 = g353_33.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_34_det : dualU353_34.det = 1 ∨ dualU353_34.det = -1 := by
  simp [dualU353_34, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_34_isom : dualU353_34ᵀ * g353_23.G * dualU353_34 = g353_34.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_35_det : dualU353_35.det = 1 ∨ dualU353_35.det = -1 := by
  simp [dualU353_35, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_35_isom : dualU353_35ᵀ * g353_24.G * dualU353_35 = g353_35.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_36_det : dualU353_36.det = 1 ∨ dualU353_36.det = -1 := by
  simp [dualU353_36, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_36_isom : dualU353_36ᵀ * g353_25.G * dualU353_36 = g353_36.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_37_det : dualU353_37.det = 1 ∨ dualU353_37.det = -1 := by
  simp [dualU353_37, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_37_isom : dualU353_37ᵀ * g353_26.G * dualU353_37 = g353_37.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_38_det : dualU353_38.det = 1 ∨ dualU353_38.det = -1 := by
  simp [dualU353_38, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_38_isom : dualU353_38ᵀ * g353_27.G * dualU353_38 = g353_38.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_39_det : dualU353_39.det = 1 ∨ dualU353_39.det = -1 := by
  simp [dualU353_39, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_39_isom : dualU353_39ᵀ * g353_28.G * dualU353_39 = g353_39.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem dualU353_40_det : dualU353_40.det = 1 ∨ dualU353_40.det = -1 := by
  simp [dualU353_40, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
theorem dualU353_40_isom : dualU353_40ᵀ * g353_29.G * dualU353_40 = g353_40.A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

def dualU353 (k : Fin 19) : Matrix (Fin 4) (Fin 4) ℤ :=
  match k.val with
  | 0 => dualU353_0
  | 1 => dualU353_1
  | 2 => dualU353_2
  | 3 => dualU353_3
  | 4 => dualU353_4
  | 5 => dualU353_5
  | 6 => dualU353_6
  | 7 => dualU353_7
  | 8 => dualU353_8
  | 9 => dualU353_9
  | 10 => dualU353_10
  | 11 => dualU353_11
  | 12 => dualU353_12
  | 13 => dualU353_13
  | 14 => dualU353_14
  | 15 => dualU353_15
  | 16 => dualU353_16
  | 17 => dualU353_17
  | _ => dualU353_18

theorem dualU353_det (k : Fin 19) : (dualU353 k).det = 1 ∨ (dualU353 k).det = -1 := by
  fin_cases k
  · exact dualU353_0_det
  · exact dualU353_1_det
  · exact dualU353_2_det
  · exact dualU353_3_det
  · exact dualU353_4_det
  · exact dualU353_5_det
  · exact dualU353_6_det
  · exact dualU353_7_det
  · exact dualU353_8_det
  · exact dualU353_9_det
  · exact dualU353_10_det
  · exact dualU353_11_det
  · exact dualU353_12_det
  · exact dualU353_13_det
  · exact dualU353_14_det
  · exact dualU353_15_det
  · exact dualU353_16_det
  · exact dualU353_17_det
  · exact dualU353_18_det

theorem dualU353_isom (k : Fin 19) :
    (dualU353 k)ᵀ * (genusLat353 (dualIdx353 k)).G * dualU353 k = (genusLat353 k).A := by
  fin_cases k
  · exact dualU353_0_isom
  · exact dualU353_1_isom
  · exact dualU353_2_isom
  · exact dualU353_3_isom
  · exact dualU353_4_isom
  · exact dualU353_5_isom
  · exact dualU353_6_isom
  · exact dualU353_7_isom
  · exact dualU353_8_isom
  · exact dualU353_9_isom
  · exact dualU353_10_isom
  · exact dualU353_11_isom
  · exact dualU353_12_isom
  · exact dualU353_13_isom
  · exact dualU353_14_isom
  · exact dualU353_15_isom
  · exact dualU353_16_isom
  · exact dualU353_17_isom
  · exact dualU353_18_isom

end TauTrack.Level353
