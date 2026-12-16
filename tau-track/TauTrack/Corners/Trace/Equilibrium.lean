/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.MassFormula.ClassList
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Equilibrium and fluctuations for matrices with detailed balance

The Brandt matrices `B(m)_ij = r_ij(2m)/(2 w_j)` of a list of maximal orders satisfy detailed
balance, `w_j B_ij = w_i B_ji` (both are `r_ij(2m)/2`), and have constant row sums `σ_p(m)`: the
constant vector is the equilibrium. Three general facts follow.

* `sum_div_eq_zero_of_eigen`: **every eigenvector `ψ` of `B` for an eigenvalue other than the row
  sum satisfies `Σ_i ψ_i/w_i = 0`**: the weights `1/w_i` form a left eigenvector for the row sum, so
  the fluctuations are orthogonal to it. Any field, any finite index set.
* `trace_fin_two_of_eigen`: with two classes, the trace is the row sum plus the other eigenvalue.
* `sum_div_mul_eq_of_row_sum`: **the `1/w`-weighted total `Σ_{i,j} r_ij/(w_i w_j)` is
  `2 σ · Σ_i 1/w_i`**: the weighted average of the theta series is the Eisenstein series.
* `ClassList.sum_inv_r2_one`: **`Σ_i 1/r_ii(2) = (p − 1)/24`**: the number of norm-one vectors of
  the lattice `O_i` (its kissing number, as `2 nrd` takes the value `2`) is `#O_i^×`, so Eichler's
  mass formula is a sum of inverse kissing numbers.

Classical: M. Eichler (1955, 1973), J. Voight, *Quaternion Algebras*, ch. 25 and 41. The
`BrandtSystem` form over `ℚ` is `CauchyDirichlet.BrandtSystem.cusp_orthogonality`.
-/

open Matrix Finset

namespace TauTrack.Corners.Trace

section General

variable {ι K : Type*} [Fintype ι] [Field K]

/-- **Fluctuations are orthogonal to the equilibrium.** If `w_j B_ij = w_i B_ji`, every row of `B`
sums to `λ`, and `B ψ = μ ψ` with `μ ≠ λ`, then `Σ_i ψ_i/w_i = 0`. -/
theorem sum_div_eq_zero_of_eigen (B : Matrix ι ι K) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (hbal : ∀ i j, w j * B i j = w i * B j i) {lam : K} (hrow : ∀ i, ∑ j, B i j = lam)
    {ψ : ι → K} {μ : K} (hψ : B *ᵥ ψ = μ • ψ) (hμ : μ ≠ lam) : ∑ i, ψ i / w i = 0 := by
  have key : ∑ i, (B *ᵥ ψ) i / w i = lam * ∑ i, ψ i / w i := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : ∀ i, B i j * ψ j / w i = B j i * ψ j / w j := by
      intro i
      have := hbal i j
      field_simp [hw i, hw j]
      linear_combination ψ j * this
    simp_rw [h]
    rw [← Finset.sum_div, ← Finset.sum_mul, hrow j]
    ring
  rw [hψ] at key
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum] at key
  have h0 : (μ - lam) * ∑ i, ψ i / w i = 0 := by rw [sub_mul, key, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h) hμ
  · exact h

/-- **Two classes**: the trace is the row sum plus the other eigenvalue. -/
theorem trace_fin_two_of_eigen (B : Matrix (Fin 2) (Fin 2) K) {lam : K}
    (hrow : ∀ i, ∑ j, B i j = lam) {v : Fin 2 → K} {μ : K} (hv : B *ᵥ v = μ • v)
    (hne : v 0 ≠ v 1) : B.trace = lam + μ := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have r0 := hrow 0
  have r1 := hrow 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1 r0 r1
  rw [Matrix.trace_fin_two]
  have hsub : v 0 - v 1 ≠ 0 := sub_ne_zero.mpr hne
  refine mul_right_cancel₀ hsub ?_
  linear_combination h0 - h1 - v 1 * r0 + v 0 * r1

/-- **The weighted total of the theta coefficients**: if `Σ_j r_ij/(2 w_j) = σ` for every `i`,
then `Σ_{i,j} r_ij/(w_i w_j) = 2σ · Σ_i 1/w_i`. -/
theorem sum_div_mul_eq_of_row_sum (r : ι → ι → K) (w : ι → K) {σ : K}
    (hrow : ∀ i, ∑ j, r i j / (2 * w j) = σ) (h2 : (2 : K) ≠ 0) :
    ∑ i, ∑ j, r i j / (w i * w j) = 2 * σ * ∑ i, 1 / w i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ∑ j, r i j / w j = 2 * σ := by
    rw [← hrow i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hw : w j = 0
    · simp [hw]
    · field_simp
  calc ∑ j, r i j / (w i * w j) = 1 / w i * ∑ j, r i j / w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_mul_div_comm, one_mul]
    _ = 2 * σ * (1 / w i) := by rw [hi, mul_comm]

end General

/-! ## Inverse kissing numbers -/

namespace ClassList

open TauTrack.MassFormula TauTrack.TernarySplit TauTrack.TernarySplit.General
open TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.QuatZ

variable {p h : ℕ} [NeZero h] {c₁ c₃ : ℚ} (C : MassFormula.ClassList p c₁ c₃ h)

/-- **`#O_i^×` is the number of norm-one vectors of `O_i`**: `r_ii(2)`, the kissing number of the
lattice `O_i` with the form `2 nrd`. -/
theorem card_units_eq_r2_one (i : Fin h) : Nat.card (C.O i)ˣ = r2 (C.glue i i).L 1 := by
  rw [r2, Nat.cast_one, mul_one]
  refine QuatGlue.card_units (C.glue i i) (C.n_glue_diag i) (C.O i) ?_ (C.star_mem i)
  rw [← coe_latt, C.latt_glue_diag i]
  rfl

/-- **Eichler's mass formula as a sum of inverse kissing numbers**:
`Σ_i 1/r_ii(2) = (p − 1)/24`, where `r_ii(2)` counts the vectors of norm one in `O_i`. -/
theorem sum_inv_r2_one [NeZero p] :
    ∑ i, (1 : ℚ) / r2 (C.glue i i).L 1 = ((p : ℚ) - 1) / 24 := by
  rw [← C.mass]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_eq_r2_one C i]

end ClassList

end TauTrack.Corners.Trace
