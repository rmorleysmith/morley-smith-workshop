/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Compound

/-!
# Cauchy–Binet for a Gram determinant: `det Gram(v₁, v₂) = ⟨v₁ ∧ v₂, v₁ ∧ v₂⟩_{Λ²G}`

Let `R` be a commutative ring, `G` an `n × n` matrix over `R` (the matrix of a bilinear form) and
`X` an `n × 2` matrix with columns `v₁, v₂`. The Gram matrix of `v₁, v₂` is `Xᵀ G X`, and its
determinant is the value of the induced form `Λ²G` on `v₁ ∧ v₂`:

  `det (Xᵀ G X) = ∑_{i<j, k<l} p_{ij}(X) (G_{ik} G_{jl} − G_{il} G_{jk}) p_{kl}(X)`,

with `p_{ij}(X) = X_{i0} X_{j1} − X_{i1} X_{j0}` the Plücker coordinates of `v₁ ∧ v₂`. Symmetry
of `G` is not needed. This is the Cauchy–Binet formula applied twice to `Xᵀ · G · X`
(J. Binet, A.-L. Cauchy, 1812, recalled); Tau Ceti supplies it for `2 × 2` minors as
`Matrix.pairMinor_mul`, and for `r × r` minors as `Matrix.compound_mul`.

* `det_transpose_mul_mul_eq_sum_plucker`: **the identity above, over any commutative ring and any
  linearly ordered finite index type.**
* `det_transpose_mul_mul_eq_sum_compound`: the same for `r` vectors,
  `det (Xᵀ G X) = ∑_{S, T} X_{S} (Λ^r G)_{S T} X_{T}`, with `r × r` minors (compound matrices).

The corpus identity `det_gramMat2_eq_wedge2Gram` of `GrossZagier/OrbitalBocherer37.lean` is the
case `n = 4`, `R = ℤ` (`RankLattice/CauchyBinetCorpus.lean`).

Over `ℝ`, with `G` the Néron–Tate Gram matrix of a basis of `E(ℚ)/E(ℚ)_tors`, the identity reads
`Reg = ĥ_{Λ²}(P₁ ∧ P₂)` (`RankLattice/RegulatorRankTwo.lean`). Experiment E3 of
`docs/RANK-AND-GENUS.md`.
-/

namespace TauTrack.RankLattice

open Matrix

section Plucker

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The Plücker coordinate `p_{ij}(X) = X_{i0} X_{j1} − X_{i1} X_{j0}` of the two columns of
`X`, the `(i, j)` coordinate of the bivector `X_{·0} ∧ X_{·1}`. -/
def plucker2 (X : Matrix ι (Fin 2) R) (ij : ι × ι) : R :=
  X.pairMinor ij (0, 1)

theorem plucker2_apply (X : Matrix ι (Fin 2) R) (i j : ι) :
    plucker2 X (i, j) = X i 0 * X j 1 - X i 1 * X j 0 := by
  simp [plucker2, pairMinor_eq]

theorem det_fin_two_eq_pairMinor (A : Matrix (Fin 2) (Fin 2) R) :
    A.det = A.pairMinor (0, 1) (0, 1) := by
  rw [det_fin_two, pairMinor_eq]

end Plucker

section General

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Cauchy–Binet for a Gram determinant of two vectors.** For `G : Matrix ι ι R` and
`X : Matrix ι (Fin 2) R`, `det (Xᵀ G X) = ∑_{i<j, k<l} p_{ij}(X) (G_{ik} G_{jl} − G_{il} G_{jk})
p_{kl}(X)`: the determinant of the Gram matrix of the columns of `X` is the value of `Λ²G` on their
wedge. -/
theorem det_transpose_mul_mul_eq_sum_plucker (G : Matrix ι ι R) (X : Matrix ι (Fin 2) R) :
    (Xᵀ * G * X).det =
      ∑ ij ∈ {ij : ι × ι | ij.1 < ij.2}, ∑ kl ∈ {kl : ι × ι | kl.1 < kl.2},
        plucker2 X ij * (G ij.1 kl.1 * G ij.2 kl.2 - G ij.1 kl.2 * G ij.2 kl.1) *
          plucker2 X kl := by
  rw [det_fin_two_eq_pairMinor, pairMinor_mul]
  simp_rw [pairMinor_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [pairMinor_transpose, pairMinor_eq G, plucker2, plucker2]

/-- **Cauchy–Binet for a Gram determinant of `r` vectors.** `det (Xᵀ G X)` is the value of the
`r`-th compound `Λ^r G` on the `r × r` minors of `X`. The index `U` is the unique `r`-subset of
`Fin r`. -/
theorem det_transpose_mul_mul_eq_sum_compound {r : ℕ} (G : Matrix ι ι R)
    (X : Matrix ι (Fin r) R) (U : Set.powersetCard (Fin r) r) :
    (Xᵀ * G * X).det =
      ∑ S : Set.powersetCard ι r, ∑ T : Set.powersetCard ι r,
        X.compound r S U * G.compound r S T * X.compound r T U := by
  rw [← compound_self_fin_apply (Xᵀ * G * X) U U, compound_mul, compound_mul, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← compound_transpose, transpose_apply]

end General

end TauTrack.RankLattice
