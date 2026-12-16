/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLattice.CauchyBinet
import TauTrack.GrossZagier.OrbitalBocherer37

/-!
# The corpus Cauchy–Binet identity is the case `n = 4` over `ℤ`

`GrossZagier/OrbitalBocherer37.lean` (from `KleinOrbitalBocherer.lean`, proved there by
`KleinQuadric.cauchyBinet_int`) states, for `G : Matrix (Fin 4) (Fin 4) ℤ` and
`X : Fin 2 → Fin 4 → ℤ`,

  `(gramMat2 G X).det = pluckerInt X ⬝ᵥ (wedge2Gram G *ᵥ pluckerInt X)`.

* `det_gramMat2_eq_wedge2Gram_of_cauchyBinet`: **this identity, deduced from the general
  `det_transpose_mul_mul_eq_sum_plucker` of `RankLattice/CauchyBinet.lean` at `n = 4`, `R = ℤ`.**

The conventions agree up to a transpose and a listing of the pairs:
* the corpus stores `v₁, v₂` as the rows of `X : Fin 2 → Fin 4 → ℤ`; the general statement takes
  them as the columns of `(Matrix.of X)ᵀ` (`gramMat2_eq_transpose_mul_mul`);
* `pluckerInt X k = plucker2 (Matrix.of X)ᵀ (pluckerPair k)`, with the same sign, where
  `pluckerPair` lists the six increasing pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`
  lexicographically (`pluckerInt_eq_plucker2`);
* `wedge2Gram G k l = G.pairMinor (pluckerPair k) (pluckerPair l)`, the entry
  `G_{ik} G_{jl} − G_{il} G_{jk}` of `Λ²G` (`wedge2Gram_eq_pairMinor`);
* the sum over `i < j` in `Fin 4` is the sum over `pluckerPair` (`sum_lt_fin_four`).

Experiment E3 of `docs/RANK-AND-GENUS.md` (STRUCTURES 1.302).
-/

namespace TauTrack.RankLattice

open Matrix

section Corpus

open TauTrack.GrossZagier.KleinOrbitalBocherer
open TauTrack.Siegel.KleinQuadric (pluckerVec_apply pluckerPair_fst pluckerPair_snd
  wedge2_apply_pluckerPair)

/-- A sum over the six increasing pairs of `Fin 4` is a sum over `pluckerPair`. -/
theorem sum_lt_fin_four {M : Type*} [AddCommMonoid M] (f : Fin 4 × Fin 4 → M) :
    ∑ ij ∈ {ij : Fin 4 × Fin 4 | ij.1 < ij.2}, f ij = ∑ k : Fin 6, f (pluckerPair k) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, Fin.sum_univ_six, pluckerPair, add_assoc]

/-- The corpus stores two vectors of `ℤ⁴` as the rows of `X : Fin 2 → Fin 4 → ℤ`; here they are
the columns of `(Matrix.of X)ᵀ`. The two Gram matrices agree. -/
theorem gramMat2_eq_transpose_mul_mul (G : Matrix (Fin 4) (Fin 4) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    gramMat2 G X = ((Matrix.of X)ᵀ)ᵀ * G * (Matrix.of X)ᵀ := by
  ext i j
  rw [transpose_transpose, mul_mul_apply, transpose_transpose]
  rfl

/-- The corpus' Plücker vector is `plucker2` on the lexicographic pairs `pluckerPair`. -/
theorem pluckerInt_eq_plucker2 (X : Fin 2 → Fin 4 → ℤ) (k : Fin 6) :
    pluckerInt X k = plucker2 (Matrix.of X)ᵀ (pluckerPair k) := by
  rw [pluckerInt, pluckerVec_apply, ← Prod.mk.eta (p := pluckerPair k), plucker2_apply]
  simp only [pluckerPair_fst, pluckerPair_snd, transpose_apply, of_apply]
  ring

/-- The corpus' `Λ²G` is the matrix of `2 × 2` minors of `G` on the lexicographic pairs. -/
theorem wedge2Gram_eq_pairMinor (G : Matrix (Fin 4) (Fin 4) ℤ) (k l : Fin 6) :
    wedge2Gram G k l = G.pairMinor (pluckerPair k) (pluckerPair l) := by
  rw [wedge2Gram, wedge2_apply_pluckerPair, pairMinor_eq]

/-- The corpus identity `det_gramMat2_eq_wedge2Gram` of `OrbitalBocherer37.lean`, deduced from
`det_transpose_mul_mul_eq_sum_plucker` at `n = 4` over `ℤ`. -/
theorem det_gramMat2_eq_wedge2Gram_of_cauchyBinet (G : Matrix (Fin 4) (Fin 4) ℤ)
    (X : Fin 2 → Fin 4 → ℤ) :
    (gramMat2 G X).det = dotProduct (pluckerInt X) ((wedge2Gram G).mulVec (pluckerInt X)) := by
  rw [gramMat2_eq_transpose_mul_mul, det_transpose_mul_mul_eq_sum_plucker, sum_lt_fin_four]
  simp_rw [sum_lt_fin_four]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pluckerInt_eq_plucker2, pluckerInt_eq_plucker2, wedge2Gram_eq_pairMinor, pairMinor_eq,
    mul_assoc]

end Corpus

end TauTrack.RankLattice
