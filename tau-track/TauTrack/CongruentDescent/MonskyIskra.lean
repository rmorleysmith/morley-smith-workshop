/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.MonskyBasic

/-!
# Iskra's family: Monsky's matrix is invertible

Let `p₁, …, p_k` be primes `≡ 3 (mod 8)` with `(p_j/p_i) = -1` for all `j < i` (Iskra 1996,
recalled). Then Monsky's matrix `M_n` of `n = p₁ ⋯ p_k` is invertible over `𝔽₂`
(`monskyMatrix_det_ne_zero_of_iskra`), for every `k`.

The proof is linear algebra over `𝔽₂`.

* For `p ≡ 3 (mod 8)`, `[2/p] = 1` and `[-2/p] = 0`, so `D₂ = 1`, `D₋₂ = 0` and
  `M_n = [[A + 1, 1], [1, A]]`.
* For `i < j`, quadratic reciprocity for two primes `≡ 3 (mod 4)` gives
  `[p_j/p_i] = 1 + [p_i/p_j] = 0`, so `A` is lower triangular.
* `det [[P, 1], [1, Q]] = det (P Q - 1)` over any commutative ring (`det_fromBlocks_one_one`),
  so `det M_n = det (A² + A + 1)`.
* `A² + A + 1` is lower triangular with diagonal entries `a² + a + 1 = 1` in `𝔽₂`.

With the descent side of T015 (`det M_n ≠ 0` implies rank zero and `Ш(E_n)[2] = 0`), this is
Iskra's theorem on the congruent number curves `E_n` (STRUCTURES 1.301).
-/

namespace TauTrack.CongruentDescent

open Matrix

/-! ### Two lemmas on matrices -/

section Matrices

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **`det [[P, 1], [1, Q]] = det (P Q - 1)`**, over any commutative ring: multiply on the right
by the unipotent matrix `[[1, 1 - Q], [0, 1]]` and take the Schur complement of the corner `1`. -/
theorem det_fromBlocks_one_one (P Q : Matrix n n R) :
    (fromBlocks P 1 1 Q).det = (P * Q - 1).det := by
  have h : fromBlocks P 1 1 Q * fromBlocks 1 (1 - Q) 0 1 = fromBlocks P (P * (1 - Q) + 1) 1 1 := by
    rw [fromBlocks_multiply]
    simp
  have hd := congrArg det h
  have h1 : (fromBlocks (1 : Matrix n n R) (1 - Q) 0 1).det = 1 := by
    rw [det_fromBlocks_zero₂₁, det_one, one_mul]
  rw [det_mul, h1, mul_one, det_fromBlocks_one₂₂] at hd
  rw [hd]
  congr 1
  noncomm_ring

omit [DecidableEq n] in
/-- The diagonal of a product of lower triangular matrices is the product of the diagonals. -/
theorem mul_apply_self_of_isLowerTriangular [LinearOrder n] {X Y : Matrix n n R}
    (hX : X.IsLowerTriangular) (hY : Y.IsLowerTriangular) (i : n) :
    (X * Y) i i = X i i * Y i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
  rcases lt_or_gt_of_ne hji with h | h
  · rw [hY (OrderDual.toDual_lt_toDual.mpr h), mul_zero]
  · rw [hX (OrderDual.toDual_lt_toDual.mpr h), zero_mul]

end Matrices

/-! ### Iskra's family -/

variable {k : ℕ} (ps : Fin k → ℕ)

theorem legAdd_two_of_three_mod_eight {p : ℕ} (h8 : p % 8 = 3) : legAdd 2 p = 1 := by
  rw [legAdd_two (Nat.odd_iff.mpr (by omega))]
  simp [h8]

theorem legAdd_neg_one_of_three_mod_eight {p : ℕ} (h8 : p % 8 = 3) : legAdd (-1) p = 1 := by
  rw [legAdd_neg_one (Nat.odd_iff.mpr (by omega))]
  have : p % 4 = 3 := by omega
  simp [this]

theorem legAdd_neg_two_of_three_mod_eight {p : ℕ} (h8 : p % 8 = 3) : legAdd (-2) p = 0 := by
  rw [legAdd_neg_two (Nat.odd_iff.mpr (by omega))]
  simp [h8]

/-- For primes `≡ 3 (mod 8)`, `D₂ = 1`. -/
theorem monskyD_two_of_three_mod_eight (h8 : ∀ i, ps i % 8 = 3) : monskyD ps 2 = 1 := by
  rw [monskyD, ← diagonal_one]
  congr 1
  funext i
  exact legAdd_two_of_three_mod_eight (h8 i)

/-- For primes `≡ 3 (mod 8)`, `D₋₂ = 0`. -/
theorem monskyD_neg_two_of_three_mod_eight (h8 : ∀ i, ps i % 8 = 3) : monskyD ps (-2) = 0 := by
  rw [monskyD, ← diagonal_zero]
  congr 1
  funext i
  exact legAdd_neg_two_of_three_mod_eight (h8 i)

/-- For Iskra's chain, `A` is lower triangular: `[p_j/p_i] = 0` for `i < j`. -/
theorem monskyA_isLowerTriangular_of_iskra (hps : OddPrimes ps) (h8 : ∀ i, ps i % 8 = 3)
    (hchain : ∀ i j, j < i → jacobiSym (ps j) (ps i) = -1) :
    (monskyA ps).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  rw [monskyA_of_ne ps hij'.ne]
  have hrec := legAdd_add_legAdd (hps.prime j) (hps.prime i) (hps.ne_two j) (hps.ne_two i)
    (fun e => hij'.ne (hps.injective e).symm)
  rw [legAdd_neg_one_of_three_mod_eight (h8 i), legAdd_neg_one_of_three_mod_eight (h8 j),
    legAdd_eq_one_iff.mpr (hchain j i hij'), mul_one] at hrec
  calc legAdd (ps j) (ps i) = legAdd (ps j) (ps i) + 1 + 1 := by
        rw [add_assoc, zmod2_one_add_one, add_zero]
    _ = 0 := by rw [hrec, zmod2_one_add_one]

/-- For primes `≡ 3 (mod 8)`, `det M_n = det (A² + A + 1)` over `𝔽₂`. -/
theorem monskyMatrix_det_of_three_mod_eight (h8 : ∀ i, ps i % 8 = 3) :
    (monskyMatrix ps false).det = ((monskyA ps + 1) * monskyA ps - 1).det := by
  rw [monskyMatrix_false, monskyD_two_of_three_mod_eight ps h8,
    monskyD_neg_two_of_three_mod_eight ps h8, add_zero, det_fromBlocks_one_one]

/-- **Iskra's family** (Iskra 1996, recalled). For distinct primes `p₁, …, p_k ≡ 3 (mod 8)` with
`(p_j/p_i) = -1` whenever `j < i`, Monsky's matrix of `n = p₁ ⋯ p_k` is invertible over `𝔽₂`. -/
theorem monskyMatrix_det_ne_zero_of_iskra (hps : OddPrimes ps) (h8 : ∀ i, ps i % 8 = 3)
    (hchain : ∀ i j, j < i → jacobiSym (ps j) (ps i) = -1) :
    (monskyMatrix ps false).det ≠ 0 := by
  have hA := monskyA_isLowerTriangular_of_iskra ps hps h8 hchain
  have hA1 : (monskyA ps + 1).IsLowerTriangular := hA.add blockTriangular_one
  have hN : ((monskyA ps + 1) * monskyA ps - 1).IsLowerTriangular :=
    (hA1.mul hA).sub blockTriangular_one
  rw [monskyMatrix_det_of_three_mod_eight ps h8, det_of_isLowerTriangular _ hN]
  have hdiag : ∀ i, ((monskyA ps + 1) * monskyA ps - 1) i i = 1 := fun i => by
    rw [Matrix.sub_apply, mul_apply_self_of_isLowerTriangular hA1 hA, Matrix.add_apply,
      one_apply_eq]
    generalize monskyA ps i i = a
    revert a; decide
  simp [hdiag]

/-- **Iskra's family**, with the chain condition in terms of Legendre symbols:
`legendreSym p_i p_j = (p_j/p_i) = -1` for `j < i`. -/
theorem monskyMatrix_det_ne_zero_of_iskra' [hf : ∀ i, Fact (ps i).Prime] (hne : ∀ i, ps i ≠ 2)
    (hinj : Function.Injective ps) (h8 : ∀ i, ps i % 8 = 3)
    (hchain : ∀ i j, j < i → legendreSym (ps i) (ps j) = -1) :
    (monskyMatrix ps false).det ≠ 0 :=
  monskyMatrix_det_ne_zero_of_iskra ps ⟨fun i => (hf i).out, hne, hinj⟩ h8
    fun i j hji => by rw [← jacobiSym.legendreSym.to_jacobiSym]; exact hchain i j hji

/-- **Iskra's family, corank form**: `2k - rank M_n = 0`. -/
theorem monskyCorank_eq_zero_of_iskra (hps : OddPrimes ps) (h8 : ∀ i, ps i % 8 = 3)
    (hchain : ∀ i j, j < i → jacobiSym (ps j) (ps i) = -1) :
    monskyCorank ps false = 0 :=
  (monskyCorank_eq_zero_iff ps false).mpr (monskyMatrix_det_ne_zero_of_iskra ps hps h8 hchain)

end TauTrack.CongruentDescent
