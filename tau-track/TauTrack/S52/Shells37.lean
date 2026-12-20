module

public import TauTrack.S52.Theta37

/-!
# Shell counts of the level-37 lattices, and the first coefficients of `form37a`

The `m`-th coefficient of the theta series of a lattice is the number of lattice points with
`Q = 2m`. This file counts them in Lean.

* `Gram37.coord_sq_le`: **the box.** For every vector `x`, `37·xᵢ² ≤ Q(x)·Aᵢᵢ`, where
  `A = 37·G⁻¹`. This is the Cauchy–Schwarz inequality for `Q`, between `x` and the `i`-th column of
  `G⁻¹`: their pairing is `xᵢ`, and `Q` of the column is `Aᵢᵢ/37`.
* `shellCount G b₀ b₁ b₂ b₃ n`: the number of integer points of the box `|xᵢ| ≤ bᵢ` with
  `xᵀGx = n`, as a function the kernel can evaluate.
* `Gram37.representationNumber_eq_shellCount`: if the box is large enough
  (`n·Aᵢᵢ < 37·(bᵢ + 1)²`), the representation number is the count over the box.
* `shells_gramC`, `shells_gramD`: the shells `Q = 2m`, `m ≤ 12`, of the lattices `C` and `D`.
* `qExpansion_form37a_coeff_eq`: **the coefficients of `form37a = (θ_C − θ_D)/2` up to `q¹²` are
  `0, 1, −2, −3, 2, −2, 6, −1, 0, 6, 4, −5, −6`.**
* `shells_gramA`, `shells_gramB`, `qExpansion_form37b_coeff_eq`: the same for `A`, `B` and
  `form37b = (θ_A − θ_B)/2`; `shells_add_eq`: the shells of `A` and `B` add up to those of `C` and
  `D`, up to `Q = 24`.

S52 step 3(b) (`docs/S52-PROGRESS.md`, CS-L37).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.S52

open TauCeti.IntegralLattice

export TauTrack.Siegel.LatticeCholesky (qf)
export TauTrack.Siegel (sumZ shellCount sumZ_eq)

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `C`. -/
def shellsC : List ℕ := [1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12]

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `D`. -/
def shellsD : List ℕ := [1, 0, 4, 6, 2, 6, 2, 6, 10, 2, 8, 14, 24]

theorem shellCount_gramC : ∀ m : ℕ, m < 13 →
    shellCount gramC.G 3 1 1 1 (2 * (m : ℤ)) = shellsC.getD m 0 := by decide +kernel

theorem shellCount_gramD : ∀ m : ℕ, m < 13 →
    shellCount gramD.G 2 2 2 1 (2 * (m : ℤ)) = shellsD.getD m 0 := by decide +kernel

/-- **The shells of `C`**: `r_C(2m)` for `m ≤ 12`. -/
theorem shells_gramC (m : ℕ) (hm : m < 13) :
    gramC.lattice.representationNumber (2 * m) = shellsC.getD m 0 := by
  have h := gramC.representationNumber_eq_shellCount (2 * m) 3 1 1 1
    (by simp [gramC]; omega) (by simp [gramC]; omega) (by simp [gramC]; omega)
    (by simp [gramC]; omega)
  push_cast at h
  rw [h, shellCount_gramC m hm]

/-- **The shells of `D`**: `r_D(2m)` for `m ≤ 12`. -/
theorem shells_gramD (m : ℕ) (hm : m < 13) :
    gramD.lattice.representationNumber (2 * m) = shellsD.getD m 0 := by
  have h := gramD.representationNumber_eq_shellCount (2 * m) 2 2 2 1
    (by simp [gramD]; omega) (by simp [gramD]; omega) (by simp [gramD]; omega)
    (by simp [gramD]; omega)
  push_cast at h
  rw [h, shellCount_gramD m hm]

/-- The first thirteen coefficients of the form of 37a1. -/
def coeffs37a : List ℤ := [0, 1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6]

/-- **The `q`-expansion of `form37a = (θ_C − θ_D)/2` begins
`q − 2q² − 3q³ + 2q⁴ − 2q⁵ + 6q⁶ − q⁷ + 6q⁹ + 4q¹⁰ − 5q¹¹ − 6q¹²`.** -/
theorem qExpansion_form37a_coeff_eq (m : ℕ) (hm : m < 13) :
    (qExpansion 1 form37a).coeff m = (coeffs37a.getD m 0 : ℤ) := by
  rw [qExpansion_form37a_coeff, shells_gramC m hm, shells_gramD m hm]
  interval_cases m <;> simp [shellsC, shellsD, coeffs37a] <;> norm_num

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `A`. -/
def shellsA : List ℕ := [1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16]

/-- The shells `Q = 2m`, `m = 0, …, 12`, of the lattice `B`. -/
def shellsB : List ℕ := [1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20]

theorem shellCount_gramA : ∀ m : ℕ, m < 13 →
    shellCount gramA.G 3 2 1 1 (2 * (m : ℤ)) = shellsA.getD m 0 := by decide +kernel

theorem shellCount_gramB : ∀ m : ℕ, m < 13 →
    shellCount gramB.G 2 2 2 1 (2 * (m : ℤ)) = shellsB.getD m 0 := by decide +kernel

/-- **The shells of `A`**: `r_A(2m)` for `m ≤ 12`. -/
theorem shells_gramA (m : ℕ) (hm : m < 13) :
    gramA.lattice.representationNumber (2 * m) = shellsA.getD m 0 := by
  have h := gramA.representationNumber_eq_shellCount (2 * m) 3 2 1 1
    (by simp [gramA]; omega) (by simp [gramA]; omega) (by simp [gramA]; omega)
    (by simp [gramA]; omega)
  push_cast at h
  rw [h, shellCount_gramA m hm]

/-- **The shells of `B`**: `r_B(2m)` for `m ≤ 12`. -/
theorem shells_gramB (m : ℕ) (hm : m < 13) :
    gramB.lattice.representationNumber (2 * m) = shellsB.getD m 0 := by
  have h := gramB.representationNumber_eq_shellCount (2 * m) 2 2 2 1
    (by simp [gramB]; omega) (by simp [gramB]; omega) (by simp [gramB]; omega)
    (by simp [gramB]; omega)
  push_cast at h
  rw [h, shellCount_gramB m hm]

/-- The first thirteen coefficients of the form of 37b1. -/
def coeffs37b : List ℤ := [0, 1, 0, 1, -2, 0, 0, -1, 0, -2, 0, 3, -2]

/-- **The `q`-expansion of `form37b = (θ_A − θ_B)/2` begins
`q + q³ − 2q⁴ − q⁷ − 2q⁹ + 3q¹¹ − 2q¹²`.** -/
theorem qExpansion_form37b_coeff_eq (m : ℕ) (hm : m < 13) :
    (qExpansion 1 form37b).coeff m = (coeffs37b.getD m 0 : ℤ) := by
  rw [qExpansion_form37b_coeff, shells_gramA m hm, shells_gramB m hm]
  interval_cases m <;> simp [shellsA, shellsB, coeffs37b] <;> norm_num

/-- `θ_A + θ_B` and `θ_C + θ_D` have the same shells up to `Q = 24`. -/
theorem shells_add_eq (m : ℕ) (hm : m < 13) :
    gramA.lattice.representationNumber (2 * m) + gramB.lattice.representationNumber (2 * m) =
      gramC.lattice.representationNumber (2 * m) + gramD.lattice.representationNumber (2 * m) := by
  rw [shells_gramA m hm, shells_gramB m hm, shells_gramC m hm, shells_gramD m hm]
  interval_cases m <;> rfl

end TauTrack.S52
