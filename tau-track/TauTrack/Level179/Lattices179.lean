/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Siegel.EvenQuatGramCusp

/-!
# 19 quaternary maximal-order Gram matrices of discriminant 179

Fricke-closed family `g179_0, …, g179_18 : EvenQuatGram 179` of level 179
and determinant `179²`, spanning `M₂(Γ₀(179))` (`dim = 16`).
-/

open Matrix

namespace TauTrack.Level179

open TauTrack.Siegel

theorem prime_179 : Nat.Prime 179 := by norm_num

/-- Lattice `0` of level 179. -/
def g179_0 : EvenQuatGram 179 where
  G := !![4, 0, -1, 2; 0, 4, -2, 1; -1, -2, 46, -1; 2, 1, -1, 46]
  A := !![46, 1, 1, -2; 1, 46, 2, -1; 1, 2, 4, 0; -2, -1, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 4) (d2 := (179 / 4)) (d3 := (179 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 4) (1 / 2) (-1 / 2) (1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 179. -/
def g179_1 : EvenQuatGram 179 where
  G := !![2, 0, -1, 1; 0, 8, -3, 4; -1, -3, 24, -2; 1, 4, -2, 92]
  A := !![92, 2, 4, -1; 2, 24, 3, -1; 4, 3, 8, 0; -1, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 8) (d2 := (179 / 8)) (d3 := (179 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 2) (1 / 2) (-3 / 8) (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 179. -/
def g179_2 : EvenQuatGram 179 where
  G := !![8, 3, -3, -3; 3, 12, 1, -6; -3, 1, 18, -6; -3, -6, -6, 28]
  A := !![28, -6, 6, 3; -6, 18, -1, 3; 6, -1, 12, 3; 3, 3, 3, 8]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 8) (d1 := (87 / 8)) (d2 := (1432 / 87)) (d3 := (179 / 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (3 / 8) (-3 / 8) (-3 / 8) (17 / 87) (-13 / 29) (-3 / 8)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 179. -/
def g179_3 : EvenQuatGram 179 where
  G := !![10, -5, 5, -4; -5, 16, -8, 6; 5, -8, 18, 3; -4, 6, 3, 24]
  A := !![24, 3, -6, 4; 3, 18, 8, -5; -6, 8, 16, -5; 4, -5, -5, 10]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 10) (d1 := (27 / 2)) (d2 := (358 / 27)) (d3 := (179 / 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 2) (-2 / 5) (-11 / 27) (8 / 27) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 179. -/
def g179_4 : EvenQuatGram 179 where
  G := !![6, -3, 3, 1; -3, 14, -3, 5; 3, -3, 16, 7; 1, 5, 7, 36]
  A := !![36, 7, -5, -1; 7, 16, 3, -3; -5, 3, 14, -3; -1, -3, -3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (25 / 2)) (d2 := (358 / 25)) (d3 := (179 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 2) (1 / 6) (-3 / 25) (11 / 25) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `5` of level 179. -/
def g179_5 : EvenQuatGram 179 where
  G := !![6, -3, -3, -1; -3, 10, 5, -2; -3, 5, 24, 10; -1, -2, 10, 36]
  A := !![36, 10, 2, 1; 10, 24, -5, 3; 2, -5, 10, -3; 1, 3, -3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (17 / 2)) (d2 := (358 / 17)) (d3 := (179 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 2) (-1 / 6) (7 / 17) (-5 / 17) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `6` of level 179. -/
def g179_6 : EvenQuatGram 179 where
  G := !![12, -3, 5, 6; -3, 12, -6, -5; 5, -6, 20, 0; 6, -5, 0, 20]
  A := !![20, 0, -5, -6; 0, 20, 6, 5; -5, 6, 12, 3; -6, 5, 3, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := (45 / 4)) (d2 := (716 / 45)) (d3 := (179 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) (5 / 12) (1 / 2) (-19 / 45) (-14 / 45) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `7` of level 179. -/
def g179_7 : EvenQuatGram 179 where
  G := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 90, 0; 0, 1, 0, 90]
  A := !![90, 0, -1, 0; 0, 90, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 2) (d2 := (179 / 2)) (d3 := (179 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) 0 0 (1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `8` of level 179. -/
def g179_8 : EvenQuatGram 179 where
  G := !![12, 0, -3, 2; 0, 12, -2, -3; -3, -2, 16, 0; 2, -3, 0, 16]
  A := !![16, 0, 3, -2; 0, 16, 2, 3; 3, 2, 12, 0; -2, 3, 0, 12]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 12) (d1 := 12) (d2 := (179 / 12)) (d3 := (179 / 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 4) (1 / 6) (-1 / 6) (-1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `9` of level 179. -/
def g179_9 : EvenQuatGram 179 where
  G := !![14, 0, -6, -3; 0, 14, -3, 6; -6, -3, 16, 0; -3, 6, 0, 16]
  A := !![16, 0, 6, 3; 0, 16, 3, -6; 6, 3, 14, 0; 3, -6, 0, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := 14) (d2 := (179 / 14)) (d3 := (179 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-3 / 7) (-3 / 14) (-3 / 14) (3 / 7) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `10` of level 179. -/
def g179_10 : EvenQuatGram 179 where
  G := !![6, 0, -3, 2; 0, 6, -2, -3; -3, -2, 32, 0; 2, -3, 0, 32]
  A := !![32, 0, 3, -2; 0, 32, 2, 3; 3, 2, 6, 0; -2, 3, 0, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := 6) (d2 := (179 / 6)) (d3 := (179 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (-1 / 2) (1 / 3) (-1 / 3) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `11` of level 179. -/
def g179_11 : EvenQuatGram 179 where
  G := !![14, -1, 0, -4; -1, 14, -4, 0; 0, -4, 14, 1; -4, 0, 1, 14]
  A := !![14, 1, 0, 4; 1, 14, 4, 0; 0, 4, 14, -1; 4, 0, -1, 14]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 14) (d1 := (195 / 14)) (d2 := (2506 / 195)) (d3 := (179 / 14))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 14) 0 (-2 / 7) (-56 / 195) (-4 / 195) (1 / 14)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `12` of level 179. -/
def g179_12 : EvenQuatGram 179 where
  G := !![18, -9, -8, 0; -9, 18, 8, -8; -8, 8, 18, -9; 0, -8, -9, 18]
  A := !![18, 9, 8, 8; 9, 18, 0, 8; 8, 0, 18, 9; 8, 8, 9, 18]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 18) (d1 := (27 / 2)) (d2 := (358 / 27)) (d3 := (179 / 18))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-4 / 9) 0 (8 / 27) (-16 / 27) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `13` of level 179. -/
def g179_13 : EvenQuatGram 179 where
  G := !![2, -1, 0, 0; -1, 24, -11, 6; 0, -11, 28, 1; 0, 6, 1, 32]
  A := !![92, 5, 2, -1; 5, 10, 4, -2; 2, 4, 8, -1; -1, -2, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := (47 / 2)) (d2 := (1074 / 47)) (d3 := (179 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) 0 0 (-22 / 47) (12 / 47) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `14` of level 179. -/
def g179_14 : EvenQuatGram 179 where
  G := !![4, 1, 1, -2; 1, 12, -3, -3; 1, -3, 24, 4; -2, -3, 4, 32]
  A := !![48, -4, -3, 3; -4, 16, 2, 1; -3, 2, 8, -1; 3, 1, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := (47 / 4)) (d2 := (1074 / 47)) (d3 := (179 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (1 / 4) (-1 / 2) (-13 / 47) (-10 / 47) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `15` of level 179. -/
def g179_15 : EvenQuatGram 179 where
  G := !![4, 0, 1, 1; 0, 14, -6, -5; 1, -6, 22, -4; 1, -5, -4, 34]
  A := !![46, -2, -3, -2; -2, 16, 5, 3; -3, 5, 10, 2; -2, 3, 2, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 14) (d2 := (537 / 28)) (d3 := (179 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 4) (1 / 4) (-3 / 7) (-5 / 14) (-1 / 3)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `16` of level 179. -/
def g179_16 : EvenQuatGram 179 where
  G := !![6, -1, -2, -1; -1, 8, 4, 2; -2, 4, 10, 5; -1, 2, 5, 92]
  A := !![32, 1, 6, 0; 1, 28, -11, 0; 6, -11, 24, -1; 0, 0, -1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (47 / 6)) (d2 := (358 / 47)) (d3 := (179 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (-1 / 3) (-1 / 6) (22 / 47) (11 / 47) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `17` of level 179. -/
def g179_17 : EvenQuatGram 179 where
  G := !![6, -1, 1, 3; -1, 8, 2, -3; 1, 2, 16, -4; 3, -3, -4, 48]
  A := !![32, 4, -3, -2; 4, 24, -3, 1; -3, -3, 12, 1; -2, 1, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (47 / 6)) (d2 := (716 / 47)) (d3 := (179 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 6) (1 / 6) (1 / 2) (13 / 47) (-15 / 47) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `18` of level 179. -/
def g179_18 : EvenQuatGram 179 where
  G := !![6, 2, 3, -2; 2, 10, 5, -3; 3, 5, 16, -2; -2, -3, -2, 46]
  A := !![34, -4, -5, 1; -4, 22, -6, 1; -5, -6, 14, 0; 1, 1, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (28 / 3)) (d2 := (179 / 14)) (d3 := (179 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 3) (1 / 2) (-1 / 3) (3 / 7) (-1 / 4) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the 19 level-179 lattices. -/
def lat179 : ℕ → EvenQuatGram 179
  | 0 => g179_0
  | 1 => g179_1
  | 2 => g179_2
  | 3 => g179_3
  | 4 => g179_4
  | 5 => g179_5
  | 6 => g179_6
  | 7 => g179_7
  | 8 => g179_8
  | 9 => g179_9
  | 10 => g179_10
  | 11 => g179_11
  | 12 => g179_12
  | 13 => g179_13
  | 14 => g179_14
  | 15 => g179_15
  | 16 => g179_16
  | 17 => g179_17
  | _ => g179_18

end TauTrack.Level179
