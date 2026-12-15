/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.MonskyBasic
import TauTrack.CongruentDescent.RankParity

/-!
# The parity law for Monsky's matrix

For distinct odd primes `p₁, …, p_k` and `n = p₁ ⋯ p_k` or `n = 2 p₁ ⋯ p_k`, the corank
`2k - rank M_n` of Monsky's matrix is even exactly when `n ≡ 1, 2, 3 (mod 8)`
(`monskyCorank_mod_two_eq_zero_iff`; Monsky, appendix to Heath-Brown 1994, recalled). Together
with Monsky's formula `dim Sel₂(E_n) = 2 + 2k - rank M_n` (recalled; checked against PARI in
STRUCTURES 1.301, not formalised here) this is the `2`-parity of `E_n`, and it agrees with the sign
`ε(n)` of `RootNumber.lean`, Theorem 10.1. Consequences: `M_n` is singular for
`n ≡ 5, 6, 7 (mod 8)` (`monskyMatrix_det_eq_zero_of_mod_eight`), and an invertible `M_n` forces
`n ≡ 1, 2, 3 (mod 8)` (`monskyN_mod_eight_of_det_ne_zero`).

Write `u_i = [2/p_i]`, `v_i = [-1/p_i]`, `w_i = [-2/p_i] = u_i + v_i`. The proof reads the rank of
`M_n` modulo `2` from `rank_cast_eq_diag_dotProduct` (`RankParity.lean`): a symmetric `S` over
`𝔽₂` with `S y = diag S` has `rank S ≡ diag S · y`.

* **`n` even** (`monskyMatrix_true_rank_cast`). `M_n = [[D₂, A + D₂], [Aᵀ + D₂, D₋₁]]` is
  symmetric with diagonal `(u, v)`, and `M_n (0, 𝟙) = (u, v)` because `A 𝟙 = 0`. So
  `rank M_n ≡ Σ v_i`, which is `0` exactly when `n/2 ≡ 1 (mod 4)`. Reciprocity is not used.
* **`n` odd** (`monskyMatrix_false_rank_cast`). Swapping the two column blocks gives
  `[[D₂, A + D₂], [A + D₋₂, D₂]] = S + e fᵀ` with `S = [[D₂, A + D₂], [Aᵀ + D₂, D₂]]` symmetric,
  `e = (0, v)` and `f = (v, 0)`, by reciprocity (`A + Aᵀ = v vᵀ + diag v`). Here
  `rank S ≡ Σ u_i` (take `y = (0, 𝟙)`), and `S (𝟙, 𝟙) = (0, (|v| + 1) v)` with `|v| = Σ v_i`.
  If `|v|` is even, then `e = S (𝟙, 𝟙)` and `f · (𝟙, 𝟙) = 0`, so the update keeps the rank. If
  `|v|` is odd, then `(𝟙, 𝟙)` spans a direction of `ker S` with `f · (𝟙, 𝟙) = 1`, while
  `e · (𝟙, 𝟙) = 1` puts `e` outside the column space, so the update raises the rank by one. In
  both cases `rank M_n ≡ Σ u_i + Σ v_i = Σ w_i`, which is `0` exactly when `n ≡ 1, 3 (mod 8)`.
-/

namespace TauTrack.CongruentDescent

open Matrix

variable {k : ℕ} (ps : Fin k → ℕ)

/-! ### Vectors and dot products on `Fin k ⊕ Fin k` -/

theorem diagonal_mulVec_one (d : Fin k → ZMod 2) : diagonal d *ᵥ (fun _ => 1) = d := by
  funext i
  rw [mulVec_diagonal, mul_one]

theorem sumElim_dotProduct_sumElim (a b c d : Fin k → ZMod 2) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem dotProduct_one_right (a : Fin k → ZMod 2) : a ⬝ᵥ (fun _ => 1) = ∑ i, a i := by
  simp [dotProduct]

theorem odd_prod_of_oddPrimes (hps : OddPrimes ps) : Odd (∏ i, ps i) :=
  Finset.prod_induction ps Odd (fun _ _ ha hb => ha.mul hb) odd_one
    fun i _ => (hps.prime i).odd_of_ne_two (hps.ne_two i)

/-- `Σ [a/p_i] = [a/∏ p_i]` for `a = 2, -1, -2`. -/
theorem sum_legAdd_eq_legAdd_prod (hps : OddPrimes ps) {a : ℤ} (ha : a = 2 ∨ a = -1 ∨ a = -2) :
    ∑ i, legAdd a (ps i) = legAdd a (∏ i, ps i) :=
  (legAdd_prod a Finset.univ ps (fun i _ => (hps.prime i).ne_zero)
    fun i _ => jacobiSym_ne_zero_of_odd ((hps.prime i).odd_of_ne_two (hps.ne_two i)) ha).symm

/-! ### `n` even -/

theorem monskyMatrix_true_transpose : (monskyMatrix ps true)ᵀ = monskyMatrix ps true := by
  simp [monskyMatrix_true, fromBlocks_transpose, monskyD, transpose_add]

theorem monskyMatrix_true_diag :
    (monskyMatrix ps true).diag = Sum.elim (monskyU ps) (monskyV ps) := by
  funext i
  rcases i with i | i <;> simp [monskyMatrix_true, monskyD, monskyU, monskyV]

theorem monskyMatrix_true_mulVec :
    monskyMatrix ps true *ᵥ Sum.elim 0 (fun _ => 1) = Sum.elim (monskyU ps) (monskyV ps) := by
  rw [monskyMatrix_true, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add, add_mulVec,
    monskyA_mulVec_one, monskyD, diagonal_mulVec_one]
  rfl

/-- **The rank of `M_n` modulo `2`, `n` even**: `rank M_n ≡ Σ [-1/p_i]`, for any `p_i`. -/
theorem monskyMatrix_true_rank_cast :
    ((monskyMatrix ps true).rank : ZMod 2) = ∑ i, legAdd (-1) (ps i) := by
  have h := rank_cast_eq_diag_dotProduct (monskyMatrix ps true) (monskyMatrix_true_transpose ps)
    (Sum.elim 0 fun _ => 1) (by rw [monskyMatrix_true_diag, monskyMatrix_true_mulVec])
  rw [h, monskyMatrix_true_diag, sumElim_dotProduct_sumElim, dotProduct_zero, zero_add,
    dotProduct_one_right]
  rfl

/-! ### `n` odd -/

/-- The symmetric part `S = [[D₂, A + D₂], [Aᵀ + D₂, D₂]]` for odd `n`. -/
def monskySym : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) :=
  fromBlocks (monskyD ps 2) (monskyA ps + monskyD ps 2) ((monskyA ps)ᵀ + monskyD ps 2)
    (monskyD ps 2)

theorem monskySym_transpose : (monskySym ps)ᵀ = monskySym ps := by
  simp [monskySym, fromBlocks_transpose, monskyD, transpose_add]

theorem monskySym_diag : (monskySym ps).diag = Sum.elim (monskyU ps) (monskyU ps) := by
  funext i
  rcases i with i | i <;> simp [monskySym, monskyD, monskyU]

theorem monskySym_mulVec_inr :
    monskySym ps *ᵥ Sum.elim 0 (fun _ => 1) = Sum.elim (monskyU ps) (monskyU ps) := by
  rw [monskySym, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add, add_mulVec,
    monskyA_mulVec_one, monskyD, diagonal_mulVec_one]
  rfl

theorem monskySym_mulVec_one (hps : OddPrimes ps) :
    monskySym ps *ᵥ Sum.elim (fun _ => 1) (fun _ => 1) =
      Sum.elim (0 : Fin k → ZMod 2) ((∑ i, monskyV ps i + 1) • monskyV ps) := by
  rw [monskySym, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, monskyA_mulVec_one, monskyD,
    diagonal_mulVec_one, zero_add, monskyA_transpose_mulVec_one ps hps]
  congr 1
  · funext i
    rw [Pi.add_apply, Pi.zero_apply, CharTwo.add_self_eq_zero]
  · funext i
    rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Swapping the column blocks of `M_n` (`n` odd) gives `S + e fᵀ` with `e = (0, v)`,
`f = (v, 0)`. -/
theorem monskyMatrix_false_swap (hps : OddPrimes ps) :
    (monskyMatrix ps false).submatrix (Equiv.refl _) (Equiv.sumComm (Fin k) (Fin k)) =
      monskySym ps + vecMulVec (Sum.elim 0 (monskyV ps)) (Sum.elim (monskyV ps) 0) := by
  rw [Equiv.coe_refl, Equiv.sumComm_apply, monskyMatrix_false, fromBlocks_submatrix_sum_swap_right,
    submatrix_id_id]
  have hrec := monskyA_add_transpose ps hps
  have hw := monskyW_eq_add ps hps
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext (i | i) (j | j)
  · simp [monskySym, vecMulVec_apply]
  · simp [monskySym, vecMulVec_apply]
  · have hij := congrFun (congrFun hrec i) j
    simp only [Matrix.add_apply, transpose_apply, vecMulVec_apply, diagonal_apply] at hij
    have hwi := congrFun hw i
    simp only [Pi.add_apply] at hwi
    simp only [monskySym, fromBlocks_apply₂₁, Matrix.add_apply, transpose_apply, vecMulVec_apply,
      Sum.elim_inl, Sum.elim_inr, monskyD, diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte] at hij ⊢
      rw [monskyW, monskyU] at hwi
      rw [hwi]
      linear_combination hij + (monskyV ps i - monskyA ps i i) * h2
    · simp only [h, ↓reduceIte, add_zero] at hij ⊢
      linear_combination hij - monskyA ps j i * h2
  · simp [monskySym, vecMulVec_apply]

/-- **The rank of `M_n` modulo `2`, `n` odd**: `rank M_n ≡ Σ [-2/p_i]`. -/
theorem monskyMatrix_false_rank_cast (hps : OddPrimes ps) :
    ((monskyMatrix ps false).rank : ZMod 2) = ∑ i, legAdd (-2) (ps i) := by
  set S := monskySym ps with hSdef
  set e : Fin k ⊕ Fin k → ZMod 2 := Sum.elim 0 (monskyV ps) with he
  set f : Fin k ⊕ Fin k → ZMod 2 := Sum.elim (monskyV ps) 0 with hf
  set z : Fin k ⊕ Fin k → ZMod 2 := Sum.elim (fun _ => 1) (fun _ => 1) with hz
  set nv : ZMod 2 := ∑ i, monskyV ps i with hnv
  have hrank : (monskyMatrix ps false).rank = (S + vecMulVec e f).rank := by
    rw [← monskyMatrix_false_swap ps hps, rank_submatrix]
  have hS : (S.rank : ZMod 2) = ∑ i, monskyU ps i := by
    rw [rank_cast_eq_diag_dotProduct S (monskySym_transpose ps) (Sum.elim 0 fun _ => 1)
      (by rw [monskySym_diag, monskySym_mulVec_inr]), monskySym_diag, sumElim_dotProduct_sumElim,
      dotProduct_zero, zero_add, dotProduct_one_right]
  have hSz : S *ᵥ z = Sum.elim (0 : Fin k → ZMod 2) ((nv + 1) • monskyV ps) :=
    monskySym_mulVec_one ps hps
  have hfz : f ⬝ᵥ z = nv := by
    rw [hf, hz, sumElim_dotProduct_sumElim, dotProduct_one_right, zero_dotProduct, add_zero]
  have hez : e ⬝ᵥ z = nv := by
    rw [he, hz, sumElim_dotProduct_sumElim, zero_dotProduct, zero_add, dotProduct_one_right]
  have hsum : ∑ i, legAdd (-2) (ps i) = ∑ i, monskyU ps i + nv := by
    rw [hnv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun (monskyW_eq_add ps hps) i
  rw [hrank, hsum]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) nv with h0 | h1
  · -- `e = S z` and `f · z = 0`: the rank is unchanged.
    have heS : e = S *ᵥ z := by
      rw [hSz, h0, zero_add, one_smul]
    rw [heS, rank_add_vecMulVec_mulVec S z f (by rw [hfz, h0]), hS, h0, add_zero]
  · -- `S z = 0`, `f · z = 1`, and `e` is not in the column space: the rank goes up by one.
    have hSz0 : S *ᵥ z = 0 := by
      rw [hSz, h1, CharTwo.add_self_eq_zero, zero_smul]
      funext i
      rcases i with i | i <;> rfl
    have he' : e ∉ LinearMap.range S.mulVecLin := by
      rintro ⟨x, hx⟩
      rw [mulVecLin_apply] at hx
      have : e ⬝ᵥ z = 0 := by
        rw [← hx, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
          monskySym_transpose ps, hSz0, zero_dotProduct]
      rw [hez, h1] at this
      exact one_ne_zero this
    rw [rank_add_vecMulVec_of_not_mem_range S e f z hSz0 (by rw [hfz, h1]) he', Nat.cast_add,
      Nat.cast_one, hS, h1]

/-! ### The parity law -/

theorem monskyCorank_mod_two_eq_zero_iff_rank_cast (even : Bool) :
    monskyCorank ps even % 2 = 0 ↔ ((monskyMatrix ps even).rank : ZMod 2) = 0 := by
  have hle := (monskyMatrix ps even).rank_le_card_width
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp [two_mul]
  rw [ZMod.natCast_eq_zero_iff_even, Nat.even_iff, monskyCorank]
  omega

/-- **The parity law** (Monsky, recalled). For distinct odd primes `p_i`, the corank
`2k - rank M_n` is even exactly when `n ≡ 1, 2, 3 (mod 8)`. -/
theorem monskyCorank_mod_two_eq_zero_iff (hps : OddPrimes ps) (even : Bool) :
    monskyCorank ps even % 2 = 0 ↔ monskyN ps even % 8 ∈ ({1, 2, 3} : Finset ℕ) := by
  have hodd := odd_prod_of_oddPrimes ps hps
  have hodd2 : (∏ i, ps i) % 2 = 1 := Nat.odd_iff.mp hodd
  rw [monskyCorank_mod_two_eq_zero_iff_rank_cast]
  cases even
  · rw [monskyMatrix_false_rank_cast ps hps, sum_legAdd_eq_legAdd_prod ps hps (by simp),
      legAdd_neg_two_eq_zero_iff hodd, monskyN_false]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [monskyMatrix_true_rank_cast ps, sum_legAdd_eq_legAdd_prod ps hps (by simp),
      legAdd_neg_one_eq_zero_iff hodd, monskyN_true]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- **The parity law, odd corank**: `2k - rank M_n` is odd exactly when `n ≡ 5, 6, 7 (mod 8)`. -/
theorem monskyCorank_mod_two_eq_one_iff (hps : OddPrimes ps) (even : Bool) :
    monskyCorank ps even % 2 = 1 ↔ monskyN ps even % 8 ∈ ({5, 6, 7} : Finset ℕ) := by
  have h := monskyCorank_mod_two_eq_zero_iff ps hps even
  have hodd := odd_prod_of_oddPrimes ps hps
  have hodd2 : (∏ i, ps i) % 2 = 1 := Nat.odd_iff.mp hodd
  have hn : monskyN ps even % 8 ≠ 0 ∧ monskyN ps even % 8 ≠ 4 := by
    cases even
    · rw [monskyN_false]; omega
    · rw [monskyN_true]; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

/-- For `n ≡ 5, 6, 7 (mod 8)` the corank is odd, so `M_n` is singular. -/
theorem monskyMatrix_det_eq_zero_of_mod_eight (hps : OddPrimes ps) (even : Bool)
    (h : monskyN ps even % 8 ∈ ({5, 6, 7} : Finset ℕ)) : (monskyMatrix ps even).det = 0 := by
  have h1 := (monskyCorank_mod_two_eq_one_iff ps hps even).mpr h
  by_contra hdet
  rw [(monskyCorank_eq_zero_iff ps even).mpr hdet] at h1
  exact absurd h1 (by norm_num)

/-- **An invertible `M_n` forces `n ≡ 1, 2, 3 (mod 8)`.** -/
theorem monskyN_mod_eight_of_det_ne_zero (hps : OddPrimes ps) (even : Bool)
    (hdet : (monskyMatrix ps even).det ≠ 0) : monskyN ps even % 8 ∈ ({1, 2, 3} : Finset ℕ) := by
  rw [← monskyCorank_mod_two_eq_zero_iff ps hps even, (monskyCorank_eq_zero_iff ps even).mpr hdet]

end TauTrack.CongruentDescent
