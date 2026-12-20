module

public import TauTrack.Siegel.EvenQuatGram

/-!
# Four lattices of rank 4 and level 37, and their theta series on `Γ₀(37)`

No eta quotient of weight 2 lives on `Γ₀(37)` (S51 stage 14). The forms of level 37 come from
theta series instead. The first lattice is the maximal order of the quaternion algebra
`(−2, −37)` over `ℚ` (ramified at 37 and at infinity) with twice its reduced norm; the other three
are its neighbours at 2 (Kneser), found by `scripts/numerics/genus37.py`. Each has determinant
`37²` and level 37.

* `Gram37`: a symmetric even integer matrix `G` of size 4 with `G·A = 37`, `A` integral with even
  diagonal, `det G = 37²`, and `G` positive definite.
* `Gram37.lattice`: the lattice `ℤ⁴ ⊂ ℚ⁴` with this form. It is even, positive definite, and of
  level exactly 37 (`Gram37.level_lattice`).
* `Gram37.thetaForm : ModularForm (Γ₀(37)) 2`: its theta series, from TauCeti's general-level
  theorem `ZLattice.thetaFormGamma0`; the nebentypus is trivial because the discriminant `37²` is
  a square.
* `Gram37.qExpansion_thetaForm_coeff`: the `m`-th coefficient is the number of lattice vectors
  with `Q = 2m`.
* `gramA`, `gramB`, `gramC`, `gramD`: the four lattices. Positivity is by completing the square
  (`pos_of_squares`); for `gramA`,
  `Q = 2(a + c/2 + d/2)² + 4(b − c/4 − d/2)² + (37/4)c² + (37/2)d²`.
* `form37a = (θ_C − θ_D)/2` and `form37b = (θ_A − θ_B)/2`: two modular forms of weight 2 on
  `Γ₀(37)` with constant term 0 (`qExpansion_form37a_coeff`, `qExpansion_form37a_coeff_zero`).

S52 step 3(a) (`docs/S52-PROGRESS.md`, CS-L37).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.S52

open TauCeti.IntegralLattice TauTrack.Siegel

export TauTrack.Siegel (pos_of_squares)

/-- The data of an even positive definite quaternary form of determinant `37²` and level
dividing 37: a Gram matrix `G` and the integral matrix `A = 37·G⁻¹` with even diagonal. -/
abbrev Gram37 := TauTrack.Siegel.EvenQuatGram 37

namespace Gram37

/-- **The level is 37.** It divides 37, and it is not 1 because the lattice is not unimodular. -/
theorem level_lattice (c : Gram37) : c.lattice.level = 37 :=
  @EvenQuatGram.level_lattice 37 c ⟨by decide⟩

/-- Half the difference of two of the theta series. -/
noncomputable abbrev halfDiff (c d : Gram37) : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • (c.thetaForm - d.thetaForm)

/-- The coefficients of half the difference of two theta series. -/
theorem qExpansion_halfDiff_coeff (c d : Gram37) (m : ℕ) :
    (qExpansion 1 (c.halfDiff d)).coeff m =
      ((c.lattice.representationNumber (2 * m) : ℂ) - d.lattice.representationNumber (2 * m)) / 2 :=
  EvenQuatGram.qExpansion_halfDiff_coeff c d m

end Gram37

/-- The maximal order of the quaternion algebra `(−2, −37)` with twice its reduced norm. -/
def gramA : Gram37 where
  G := !![2, 0, 1, 1; 0, 4, -1, -2; 1, -1, 10, 1; 1, -2, 1, 20]
  A := !![20, -1, -2, -1; -1, 10, 1, 1; -2, 1, 4, 0; -1, 1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 4) (d2 := 37 / 4) (d3 := 37 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 (1 / 2) (1 / 2) (-1 / 4) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The second lattice of the genus (no vector with `Q = 2`). -/
def gramB : Gram37 where
  G := !![4, 1, -1, -1; 1, 6, -3, 2; -1, -3, 8, 4; -1, 2, 4, 14]
  A := !![10, -2, 0, 1; -2, 10, 5, -3; 0, 5, 8, -3; 1, -3, -3, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 4) (d1 := 23 / 4) (d2 := 148 / 23)
      (d3 := 37 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (-1 / 4) (-1 / 4) (-11 / 23) (9 / 23) (3 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The third lattice of the genus (two vectors with `Q = 2`). -/
def gramC : Gram37 where
  G := !![2, 1, 0, 1; 1, 8, 1, 4; 0, 1, 10, -2; 1, 4, -2, 12]
  A := !![20, -2, 0, -1; -2, 6, -1, -2; 0, -1, 4, 1; -1, -2, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 15 / 2) (d2 := 148 / 15)
      (d3 := 37 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (1 / 2) (2 / 15) (7 / 15) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The fourth lattice of the genus (no vector with `Q = 2`). -/
def gramD : Gram37 where
  G := !![4, -1, -1, 0; -1, 4, 2, 1; -1, 2, 6, -2; 0, 1, -2, 20]
  A := !![10, 2, 1, 0; 2, 12, -4, -1; 1, -4, 8, 1; 0, -1, 1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 4) (d1 := 15 / 4) (d2 := 74 / 15)
      (d3 := 37 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) (-1 / 4) 0 (7 / 15) (4 / 15) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- **The candidate for the rank-1 form of level 37**: `(θ_C − θ_D)/2`, a modular form of weight 2
on `Γ₀(37)` whose `q`-expansion begins `q − 2q² − 3q³ + 2q⁴ − 2q⁵ + …`
(`scripts/numerics/genus37.py`). -/
noncomputable def form37a : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 := gramC.halfDiff gramD

/-- **The candidate for the rank-0 form of level 37**: `(θ_A − θ_B)/2`, with `q`-expansion
beginning `q + q³ − 2q⁴ − q⁷ + …`. -/
noncomputable def form37b : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 := gramA.halfDiff gramB

/-- The coefficients of `form37a` are half-differences of representation numbers. -/
theorem qExpansion_form37a_coeff (m : ℕ) :
    (qExpansion 1 form37a).coeff m =
      ((gramC.lattice.representationNumber (2 * m) : ℂ) -
        gramD.lattice.representationNumber (2 * m)) / 2 :=
  gramC.qExpansion_halfDiff_coeff gramD m

theorem qExpansion_form37a_coeff_zero : (qExpansion 1 form37a).coeff 0 = 0 :=
  gramC.qExpansion_halfDiff_coeff_zero gramD

theorem qExpansion_form37b_coeff (m : ℕ) :
    (qExpansion 1 form37b).coeff m =
      ((gramA.lattice.representationNumber (2 * m) : ℂ) -
        gramB.lattice.representationNumber (2 * m)) / 2 :=
  gramA.qExpansion_halfDiff_coeff gramB m

theorem qExpansion_form37b_coeff_zero : (qExpansion 1 form37b).coeff 0 = 0 :=
  gramA.qExpansion_halfDiff_coeff_zero gramB

end TauTrack.S52
