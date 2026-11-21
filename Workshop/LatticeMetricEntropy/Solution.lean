module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.NumberTheory.Modular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Workshop.LatticeMetricEntropy.Basic
import Mathlib.Tactic

/-!
# Solution: the relative entropy of two lattice metrics

A point `z = x + iy` of the upper half-plane is a lattice `ℤ + ℤz` up to scale. Its metric, the
quadratic form `(m, n) ↦ |m z + n|² / y` normalised to determinant one, has matrix
`M(z) = (1/y) · [[x² + y², x], [x, 1]]` (`latticeMetric`, the one auxiliary definition).

For two points `z`, `w` put `G = M(z) · M(w)⁻¹`. The statements say:

1. `det_mul_inv`, `trace_mul_inv`: `det G = 1` and `tr G = 2 cosh d(z, w)`, with `d` the
   hyperbolic distance;
2. `eigenvalue_equation`: `e^{d}` and `e^{−d}` satisfy `λ² − (tr G) λ + det G = 0`, so they are
   the eigenvalues of `G`;
3. `entropy_eigenvalues`: `(e^d − 1 − log e^d) + (e^{−d} − 1 − log e^{−d}) = 2 cosh d − 2`.
   The left side is `∑ (λ − 1 − log λ)` over the eigenvalues of `G`, that is
   `tr (G − 1 − log G)`: the relative entropy of the two metrics in its logarithmic-determinant
   form. With 1 it equals `tr G − 2`;
4. `entropy_smul`: for a change of basis `γ = (a b; c d) ∈ SL(2, ℤ)` with trace `t`,
   `tr (M(z) · M(γz)⁻¹) − 2 = t² − 4 + (c(x² + y²) + (d − a)x − b)² / y²`;
5. `five_le_entropy`, `exists_entropy_eq_five`: for `|t| > 2` this is at least `5`, and `5` is
   attained.

So the relative entropy between a lattice metric and its transform under a hyperbolic change of
basis is at least the discriminant `t² − 4` of the corresponding real quadratic order, with
equality on the axis of `γ`; the least value is `5`, the discriminant of `ℚ(√5)`.

The functional `tr (G − 1 − log G)` is the one that appears, for metrics of spacetime, as the
emergent cosmological term of G. Bianconi's *Gravity from entropy* (Phys. Rev. D 111 (2025),
066001); here it is evaluated on flat metrics of a two-dimensional lattice only. The matrix
logarithm is not used in the statements: 3 is stated for the eigenvalues. This file restates
`Challenge.lean` and proves it from `Workshop.LatticeMetricEntropy.Basic`.
-/

@[expose] public section

open UpperHalfPlane Matrix
open scoped MatrixGroups

namespace LatticeMetricEntropy

/-- The metric of the lattice `ℤ + ℤz`, normalised to determinant one. -/
noncomputable def latticeMetric (z : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z.re ^ 2 + z.im ^ 2) / z.im, z.re / z.im; z.re / z.im, 1 / z.im]

theorem det_mul_inv (z w : ℍ) : (latticeMetric z * (latticeMetric w)⁻¹).det = 1 :=
  Workshop.LatticeMetricEntropy.det_mul_inv z w

theorem trace_mul_inv (z w : ℍ) :
    (latticeMetric z * (latticeMetric w)⁻¹).trace = 2 * Real.cosh (dist z w) :=
  Workshop.LatticeMetricEntropy.trace_mul_inv z w

theorem eigenvalue_equation (z w : ℍ) (s : ℝ) (hs : s = dist z w ∨ s = -dist z w) :
    Real.exp s ^ 2 - (latticeMetric z * (latticeMetric w)⁻¹).trace * Real.exp s +
      (latticeMetric z * (latticeMetric w)⁻¹).det = 0 :=
  Workshop.LatticeMetricEntropy.eigenvalue_equation z w s hs

theorem entropy_eigenvalues (d : ℝ) :
    (Real.exp d - 1 - Real.log (Real.exp d)) + (Real.exp (-d) - 1 - Real.log (Real.exp (-d))) =
      2 * Real.cosh d - 2 :=
  Workshop.LatticeMetricEntropy.entropy_eigenvalues d

theorem entropy_smul (γ : SL(2, ℤ)) (z : ℍ) :
    (latticeMetric z * (latticeMetric (γ • z))⁻¹).trace - 2 =
      (((γ 0 0 + γ 1 1 : ℤ) : ℝ)) ^ 2 - 4 +
        (((γ 1 0 : ℤ) : ℝ) * (z.re ^ 2 + z.im ^ 2) + (((γ 1 1 : ℤ) : ℝ) - (γ 0 0 : ℤ)) * z.re -
          (γ 0 1 : ℤ)) ^ 2 / z.im ^ 2 := by
  rw [show (latticeMetric z * (latticeMetric (γ • z))⁻¹).trace = 2 * Real.cosh (dist z (γ • z)) from
    Workshop.LatticeMetricEntropy.trace_mul_inv z (γ • z)]
  exact Workshop.LatticeMetricEntropy.entropy_smul γ z

theorem five_le_entropy (γ : SL(2, ℤ)) (h : 2 < |γ 0 0 + γ 1 1|) (z : ℍ) :
    5 ≤ (latticeMetric z * (latticeMetric (γ • z))⁻¹).trace - 2 := by
  rw [show (latticeMetric z * (latticeMetric (γ • z))⁻¹).trace = 2 * Real.cosh (dist z (γ • z)) from
    Workshop.LatticeMetricEntropy.trace_mul_inv z (γ • z)]
  exact Workshop.LatticeMetricEntropy.five_le_entropy γ h z

theorem exists_entropy_eq_five :
    ∃ (γ : SL(2, ℤ)) (z : ℍ), 2 < |γ 0 0 + γ 1 1| ∧
      (latticeMetric z * (latticeMetric (γ • z))⁻¹).trace - 2 = 5 := by
  refine ⟨Workshop.ModularSystole.golden, UpperHalfPlane.I, by decide, ?_⟩
  rw [show (latticeMetric UpperHalfPlane.I *
      (latticeMetric (Workshop.ModularSystole.golden • UpperHalfPlane.I))⁻¹).trace =
      2 * Real.cosh (dist UpperHalfPlane.I (Workshop.ModularSystole.golden • UpperHalfPlane.I)) from
    Workshop.LatticeMetricEntropy.trace_mul_inv _ _]
  exact Workshop.LatticeMetricEntropy.entropy_golden

end LatticeMetricEntropy
