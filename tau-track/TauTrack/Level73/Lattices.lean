/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# Five quaternary maximal-order Gram matrices of discriminant 73

Five reduced positive-definite even quaternary Gram matrices `g73_0, …, g73_4 : EvenQuatGram 73`
of level 73 and determinant `73²`, arising as norm forms of ideal classes of a maximal order in
the definite quaternion algebra `(−7, −73 / ℚ)` ramified at 73 and `∞`.

* `g73_0, …, g73_3` express the rational newform of 73a1 as
  `f₇₃ = (θ₀ − θ₁)/2 + (θ₂ − θ₃)`.
* Adding `g73_4` gives weight-4 quadratic theta combinations `F, G ∈ M₄(Γ₀(73))` with
  `F = 4q³ + ⋯`, `G = 4q + ⋯` and `x(73a1) = G / F`, as well as weight-12 cusp-form
  representations of `A = x · d²` and `C = y · d³`.
-/

@[expose] public section

open Matrix

namespace TauTrack.Level73

open TauTrack.Siegel

theorem prime_73 : Nat.Prime 73 := by norm_num

/-- Lattice `0` of level 73 (`O₀`). -/
def g73_0 : EvenQuatGram 73 where
  G := !![2, -1, 1, 0; -1, 4, 1, -1; 1, 1, 22, 10; 0, -1, 10, 42]
  A := !![44, 12, -3, 1; 12, 22, -2, 1; -3, -2, 4, -1; 1, 1, -1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := (7 / 2)) (d2 := (146 / 7)) (d3 := (73 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 2) 0 (3 / 7) (-2 / 7) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `1` of level 73 (norm-2 ideal class). -/
def g73_1 : EvenQuatGram 73 where
  G := !![4, -2, 2, 1; -2, 8, -3, 2; 2, -3, 12, 5; 1, 2, 5, 22]
  A := !![22, 5, -2, -1; 5, 12, 3, -2; -2, 3, 8, -2; -1, -2, -2, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 4) (d1 := 7) (d2 := (73 / 7)) (d3 := (73 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 2) (1 / 4) (-2 / 7) (5 / 14) (1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `2` of level 73 (first norm-3 ideal class). -/
def g73_2 : EvenQuatGram 73 where
  G := !![6, -2, 1, 0; -2, 10, 4, 3; 1, 4, 10, 4; 0, 3, 4, 14]
  A := !![14, 4, -3, 0; 4, 10, -4, -1; -3, -4, 10, -2; 0, -1, -2, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (28 / 3)) (d2 := (219 / 28)) (d3 := (73 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 3) (1 / 6) 0 (13 / 28) (9 / 28) (1 / 3)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `3` of level 73 (second norm-3 ideal class). -/
def g73_3 : EvenQuatGram 73 where
  G := !![6, -2, -3, 3; -2, 8, 3, -4; -3, 3, 12, 1; 3, -4, 1, 16]
  A := !![16, 1, 4, -3; 1, 12, -3, 3; 4, -3, 8, -2; -3, 3, -2, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 6) (d1 := (22 / 3)) (d2 := (219 / 22)) (d3 := (73 / 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 3) (-1 / 2) (1 / 2) (3 / 11) (-9 / 22) (1 / 3)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Lattice `4` of level 73 (connecting ideal class `I₂⁻¹ I₂`). -/
def g73_4 : EvenQuatGram 73 where
  G := !![2, 1, 0, 1; 1, 8, 2, 1; 0, 2, 20, 5; 1, 1, 5, 20]
  A := !![40, -5, 1, -2; -5, 10, -1, 0; 1, -1, 4, -1; -2, 0, -1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := (15 / 2)) (d2 := (292 / 15)) (d3 := (73 / 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (1 / 2) (4 / 15) (1 / 15) (1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- Indexed family of the five level-73 lattices. -/
def lat73 : ℕ → EvenQuatGram 73
  | 0 => g73_0
  | 1 => g73_1
  | 2 => g73_2
  | 3 => g73_3
  | _ => g73_4

end TauTrack.Level73
