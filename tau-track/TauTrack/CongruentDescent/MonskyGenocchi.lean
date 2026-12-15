/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.MonskyIskra

/-!
# Genocchi's four families as instances of Monsky's matrix

The corpus proves rank zero for Genocchi's four families (Genocchi 1855, recalled; STRUCTURES
1.295, `RankFamilies.lean`, `RankFamiliesPQ.lean`), each from its own local obstructions:

* **F1** `n = p`, `p ≡ 3 (mod 8)`;
* **F2** `n = 2p`, `p ≡ 5 (mod 8)`;
* **F3** `n = pq`, `p ≡ q ≡ 3 (mod 8)`, `p ≠ q`;
* **F4** `n = 2pq`, `p ≡ q ≡ 5 (mod 8)`, `p ≠ q`.

Here each family is recovered on the matrix side: Monsky's matrix `M_n` is invertible over `𝔽₂`
under exactly the same congruences, with no further condition. With the descent side of T015
(`det M_n ≠ 0` implies rank zero and `Ш(E_n)[2] = 0`) this links the two folders.

* `monskyMatrix_comp_equiv`: `M_n` depends on the ordering of the primes only through a
  simultaneous permutation of rows and columns, so its determinant and rank do not.
* F1 and F3 are Iskra's family (`MonskyIskra.lean`) for `k = 1, 2`. For F3 one of the two
  orderings of `p, q` is a Legendre chain, by reciprocity.
* For F2 and F4 (`p_i ≡ 5 (mod 8)`): `D₂ = 1` and `D₋₁ = 0`, so
  `det M_n = ± det (A + 1)²` (`monskyMatrix_true_det_ne_zero_iff_of_five_mod_eight`). For
  `k = 1`, `A = 0`. For `k = 2`, reciprocity gives `A = [[a, a], [a, a]]` and
  `det (A + 1) = 1`.
-/

namespace TauTrack.CongruentDescent

open Matrix

/-! ### Reordering the primes -/

section Reorder

variable {k : ℕ} (ps : Fin k → ℕ) (σ : Fin k ≃ Fin k)

theorem monskyA_comp_equiv : monskyA (ps ∘ σ) = (monskyA ps).submatrix σ σ := by
  refine Matrix.ext fun i j => ?_
  rw [submatrix_apply]
  by_cases h : i = j
  · subst h
    rw [monskyA_diag, monskyA_diag, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun j => legAdd (ps j) (ps (σ i)))]
  · rw [monskyA_of_ne _ h, monskyA_of_ne _ (σ.injective.ne h)]
    rfl

theorem monskyD_comp_equiv (u : ℤ) : monskyD (ps ∘ σ) u = (monskyD ps u).submatrix σ σ := by
  rw [monskyD, monskyD, submatrix_diagonal_equiv]
  rfl

/-- **Reordering the primes** permutes the rows and the columns of `M_n` simultaneously. -/
theorem monskyMatrix_comp_equiv (even : Bool) :
    monskyMatrix (ps ∘ σ) even =
      (monskyMatrix ps even).submatrix (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ) := by
  cases even <;>
    · simp only [monskyMatrix, monskyA_comp_equiv, monskyD_comp_equiv]
      ext (i | i) (j | j) <;> simp

theorem det_monskyMatrix_comp_equiv (even : Bool) :
    (monskyMatrix (ps ∘ σ) even).det = (monskyMatrix ps even).det := by
  rw [monskyMatrix_comp_equiv, det_submatrix_equiv_self]

theorem monskyCorank_comp_equiv (even : Bool) :
    monskyCorank (ps ∘ σ) even = monskyCorank ps even := by
  rw [monskyCorank, monskyCorank, monskyMatrix_comp_equiv, rank_submatrix]

end Reorder

/-! ### One and two primes -/

theorem monskyA_fin_one (p : ℕ) : monskyA ![p] = 0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i; fin_cases j
  simp [monskyA]

theorem monskyA_fin_two (p q : ℕ) :
    monskyA ![p, q] = !![legAdd q p, legAdd q p; legAdd p q, legAdd p q] := by
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by ext i; fin_cases i <;> simp
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [monskyA, e0, e1]

theorem oddPrimes_fin_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) : OddPrimes ![p, q] where
  prime := Fin.forall_fin_two.mpr ⟨hp, hq⟩
  ne_two := Fin.forall_fin_two.mpr ⟨hp2, hq2⟩
  injective i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem monskyN_fin_one (p : ℕ) (even : Bool) :
    monskyN ![p] even = (if even then 2 else 1) * p := by
  simp [monskyN]

theorem monskyN_fin_two (p q : ℕ) (even : Bool) :
    monskyN ![p, q] even = (if even then 2 else 1) * (p * q) := by
  simp [monskyN, Fin.prod_univ_two]

/-! ### `n` even, primes `≡ 5 (mod 8)` -/

section FiveModEight

variable {k : ℕ} (ps : Fin k → ℕ)

theorem legAdd_two_of_five_mod_eight {p : ℕ} (h8 : p % 8 = 5) : legAdd 2 p = 1 := by
  rw [legAdd_two (Nat.odd_iff.mpr (by omega))]
  simp [h8]

theorem legAdd_neg_one_of_five_mod_eight {p : ℕ} (h8 : p % 8 = 5) : legAdd (-1) p = 0 := by
  rw [legAdd_neg_one (Nat.odd_iff.mpr (by omega))]
  have : p % 4 = 1 := by omega
  simp [this]

/-- For primes `≡ 5 (mod 8)` and `n` even, `det M_n ≠ 0` exactly when `det (A + 1) ≠ 0`:
`M_n = [[1, A + 1], [Aᵀ + 1, 0]]` has determinant `± det (A + 1)²`. -/
theorem monskyMatrix_true_det_ne_zero_iff_of_five_mod_eight (h8 : ∀ i, ps i % 8 = 5) :
    (monskyMatrix ps true).det ≠ 0 ↔ (monskyA ps + 1).det ≠ 0 := by
  have hU : monskyD ps 2 = 1 := by
    rw [monskyD, ← diagonal_one]
    congr 1
    funext i
    exact legAdd_two_of_five_mod_eight (h8 i)
  have hV : monskyD ps (-1) = 0 := by
    rw [monskyD, ← diagonal_zero]
    congr 1
    funext i
    exact legAdd_neg_one_of_five_mod_eight (h8 i)
  have hT : (monskyA ps)ᵀ + 1 = (monskyA ps + 1)ᵀ := by rw [transpose_add, transpose_one]
  rw [monskyMatrix_true, hU, hV, det_fromBlocks_one₁₁, zero_sub, det_neg, hT, det_mul,
    det_transpose]
  constructor
  · intro h h0
    exact h (by rw [h0, mul_zero, mul_zero])
  · intro h
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero h h)

end FiveModEight

/-! ### The four families -/

/-- **F1** (`n = p`, `p ≡ 3 (mod 8)`): `M_n` is invertible. This is Iskra's family for `k = 1`;
primality of `p` is not needed on the matrix side. -/
theorem monskyMatrix_det_ne_zero_of_three_mod_eight {p : ℕ} (h8 : p % 8 = 3) :
    (monskyMatrix ![p] false).det ≠ 0 := by
  rw [monskyMatrix_det_of_three_mod_eight ![p] (Fin.forall_fin_one.mpr h8), monskyA_fin_one]
  simp

/-- **F2** (`n = 2p`, `p ≡ 5 (mod 8)`): `M_n` is invertible; primality of `p` is not needed on the
matrix side. -/
theorem monskyMatrix_det_ne_zero_two_mul_of_five_mod_eight {p : ℕ} (h8 : p % 8 = 5) :
    (monskyMatrix ![p] true).det ≠ 0 := by
  rw [monskyMatrix_true_det_ne_zero_iff_of_five_mod_eight ![p] (Fin.forall_fin_one.mpr h8),
    monskyA_fin_one]
  simp

/-- **F3** (`n = pq`, `p ≡ q ≡ 3 (mod 8)`, `p ≠ q`): `M_n` is invertible. One of the orderings
`(p, q)`, `(q, p)` is an Iskra chain of length two, by quadratic reciprocity. -/
theorem monskyMatrix_det_ne_zero_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    (monskyMatrix ![p, q] false).det ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hchain : ∀ {a b : ℕ}, jacobiSym a b = -1 → ∀ i j : Fin 2, j < i →
      jacobiSym (![a, b] j) (![a, b] i) = -1 := by
    intro a b h i j hji
    fin_cases i <;> fin_cases j <;> simp_all
  by_cases h : jacobiSym p q = -1
  · exact monskyMatrix_det_ne_zero_of_iskra ![p, q] (oddPrimes_fin_two hp hq hp2 hq2 hpq)
      (Fin.forall_fin_two.mpr ⟨hp8, hq8⟩) (hchain h)
  · have hqp : jacobiSym q p = -1 := by
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
      have hr := jacobiSym.quadratic_reciprocity_three_mod_four (a := p) (b := q) (by omega)
        (by omega)
      rcases jacobiSym.eq_one_or_neg_one (a := q) (b := p)
          (by rw [Int.gcd_natCast_natCast]; exact hcop.symm) with e | e
      · exact absurd (by rw [hr, e]) h
      · exact e
    have hswap : ![p, q] ∘ (Equiv.swap (0 : Fin 2) 1) = ![q, p] := by
      funext i; fin_cases i <;> simp
    rw [← det_monskyMatrix_comp_equiv ![p, q] (Equiv.swap 0 1), hswap]
    exact monskyMatrix_det_ne_zero_of_iskra ![q, p]
      (oddPrimes_fin_two hq hp hq2 hp2 (Ne.symm hpq)) (Fin.forall_fin_two.mpr ⟨hq8, hp8⟩)
      (hchain hqp)

/-- **F4** (`n = 2pq`, `p ≡ q ≡ 5 (mod 8)`, `p ≠ q`): `M_n` is invertible. Reciprocity for two
primes `≡ 1 (mod 4)` makes `A = [[a, a], [a, a]]`, and `det (A + 1) = (a + 1)² - a² = 1`. -/
theorem monskyMatrix_det_ne_zero_two_mul_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) :
    (monskyMatrix ![p, q] true).det ≠ 0 := by
  rw [monskyMatrix_true_det_ne_zero_iff_of_five_mod_eight ![p, q]
    (Fin.forall_fin_two.mpr ⟨hp8, hq8⟩), monskyA_fin_two]
  have hrec := legAdd_add_legAdd hp hq (by omega) (by omega) hpq
  rw [legAdd_neg_one_of_five_mod_eight hp8, zero_mul] at hrec
  have hba : legAdd p q = legAdd q p := by
    rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, hrec]
  rw [hba, det_fin_two]
  simp only [Matrix.add_apply, one_apply_eq, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, ne_eq, Fin.isValue]
  rw [one_apply_ne (by simp), one_apply_ne (by simp)]
  generalize legAdd q p = a
  revert a; decide

/-- The four families on the matrix side, with the `n` each matrix belongs to. -/
theorem monskyN_genocchi (p q : ℕ) :
    monskyN ![p] false = p ∧ monskyN ![p] true = 2 * p ∧
      monskyN ![p, q] false = p * q ∧ monskyN ![p, q] true = 2 * (p * q) := by
  simp [monskyN_fin_one, monskyN_fin_two]

end TauTrack.CongruentDescent
