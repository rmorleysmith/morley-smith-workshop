/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.FullDescentLocal
import TauTrack.CongruentDescent.MonskyBasic

/-!
# The rows of Monsky's matrix from the local conditions at `p | n`

Let `n = c ∏ p_i` with `c ∈ {1, 2}` and distinct odd primes `p_i`, and let `A = ∏ p_j^{X_j}`,
`B = ∏ p_j^{Y_j}` with `X, Y ∈ 𝔽₂^k`. At `p = p_i` the invariant `lam p A` is
`(X_i, Σ_{j ≠ i} X_j [p_j/p_i])` (`lam_primeProd`), and the invariants of `±n`, `±2n` are
`(1, [u/p] + [c/p] + A_ii)` with `A_ii = [m/p]`, `m = n / (c p)` (`lam_mul_monskyN`). The local
conditions of the full 2-descent at `p_i` (`lam_of_localTriple`) say that the invariants of the
coordinates are those of a 2-torsion point; each such condition makes the two rows of Monsky's
matrix at `i` vanish on `(X, Y)`:

* `monskyMatrix_false_mulVec_eq_zero`, for odd `n`, with the coordinates `(x + n, x - n)`;
* `monskyMatrix_true_mulVec_eq_zero`, for even `n`, with the coordinates `(x, x + n)`, where the
  first coordinate is `σ ∏ p_j^{X_j}` with the sign `σ` fixed by `σ ∏ p_j^{X_j} ≡ 1 (mod 4)`
  (`sign_of_emod_four`); the second row then uses quadratic reciprocity in the form
  `A + Aᵀ = v vᵀ + diag v` (`monskyA_add_transpose`).

`eq_primeProd` writes a positive squarefree integer whose prime factors are among the `p_j` as
`∏ p_j^{X_j}`, `X_j = v_{p_j} mod 2`. The computation is Monsky's (appendix to Heath-Brown,
Invent. Math. 118 (1994), recalled).
-/

open Matrix

namespace TauTrack.CongruentDescent

/-! ### The additive Legendre symbol in the numerator -/

theorem legAdd_one (p : ℕ) : legAdd 1 p = 0 := by
  simp [legAdd, jacobiSym.one_left]

theorem legAdd_prod_left {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, ¬ (p : ℤ) ∣ f i) : legAdd (∏ i ∈ s, f i) p = ∑ i ∈ s, legAdd (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [legAdd_one]
  | insert i s hi ih =>
    have hf' : ∀ j ∈ s, ¬ (p : ℤ) ∣ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hprod : ¬ (p : ℤ) ∣ ∏ j ∈ s, f j :=
      Prime.not_dvd_finsetProd (Nat.prime_iff_prime_int.mp hp) hf'
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      legAdd_mul hp (hf i (Finset.mem_insert_self i s)) hprod, ih hf']

theorem legAdd_pow_val {p : ℕ} (a : ℤ) (e : ZMod 2) :
    legAdd (a ^ e.val) p = e * legAdd a p := by
  fin_cases e
  · show legAdd (a ^ 0) p = 0 * legAdd a p
    rw [pow_zero, legAdd_one, zero_mul]
  · show legAdd (a ^ 1) p = 1 * legAdd a p
    rw [pow_one, one_mul]

/-! ### Products of the primes -/

variable {k : ℕ} (ps : Fin k → ℕ)

/-- `∏ p_j^{X_j}` for `X ∈ 𝔽₂^k`. -/
def primeProd (X : Fin k → ZMod 2) : ℤ := ∏ j, (ps j : ℤ) ^ (X j).val

/-- `m_i = ∏_{j ≠ i} p_j`. -/
def primeProdErase (i : Fin k) : ℤ := ∏ j ∈ Finset.univ.erase i, (ps j : ℤ)

/-- `Σ_{j ≠ i} X_j [p_j / p_i]`. -/
def offSum (X : Fin k → ZMod 2) (i : Fin k) : ZMod 2 :=
  ∑ j ∈ Finset.univ.erase i, X j * legAdd (ps j) (ps i)

variable {ps}

theorem not_dvd_of_ne (hps : OddPrimes ps) {i j : Fin k} (h : j ≠ i) :
    ¬ (ps i : ℤ) ∣ (ps j : ℤ) := by
  intro hdvd
  have hdvd' : ps i ∣ ps j := by exact_mod_cast hdvd
  exact h (hps.injective ((Nat.prime_dvd_prime_iff_eq (hps.prime i) (hps.prime j)).mp hdvd').symm)

theorem not_dvd_pow_of_ne (hps : OddPrimes ps) {i j : Fin k} (h : j ≠ i) (e : ℕ) :
    ¬ (ps i : ℤ) ∣ (ps j : ℤ) ^ e := fun hdvd ↦
  not_dvd_of_ne hps h ((Nat.prime_iff_prime_int.mp (hps.prime i)).dvd_of_dvd_pow hdvd)

theorem not_dvd_primeProdErase (hps : OddPrimes ps) (i : Fin k) :
    ¬ (ps i : ℤ) ∣ primeProdErase ps i := by
  rw [primeProdErase]
  exact Prime.not_dvd_finsetProd (Nat.prime_iff_prime_int.mp (hps.prime i))
    fun j hj ↦ not_dvd_of_ne hps (Finset.ne_of_mem_erase hj)

theorem not_dvd_two_ps (hps : OddPrimes ps) (i : Fin k) : ¬ (ps i : ℤ) ∣ 2 := by
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  exact not_dvd_two_of_ne_two (hps.ne_two i)

theorem not_dvd_neg_one_ps (hps : OddPrimes ps) (i : Fin k) : ¬ (ps i : ℤ) ∣ -1 := by
  rw [dvd_neg, ← Int.natCast_one, Int.natCast_dvd_natCast]
  exact (hps.prime i).one_lt.ne' ∘ Nat.dvd_one.mp

theorem primeProd_pos (hps : OddPrimes ps) (X : Fin k → ZMod 2) : 0 < primeProd ps X :=
  Finset.prod_pos fun j _ ↦ pow_pos (by exact_mod_cast (hps.prime j).pos) _

/-- `[m_i / p_i] = A_ii`. -/
theorem legAdd_primeProdErase (hps : OddPrimes ps) (i : Fin k) :
    legAdd (primeProdErase ps i) (ps i) = monskyA ps i i := by
  rw [primeProdErase, legAdd_prod_left (hps.prime i) _ _
    fun j hj ↦ not_dvd_of_ne hps (Finset.ne_of_mem_erase hj), monskyA_diag]

/-- **`lam` of `∏ p_j^{X_j}` at `p_i`**: `(X_i, Σ_{j ≠ i} X_j [p_j/p_i])`. -/
theorem lam_primeProd (hps : OddPrimes ps) (X : Fin k → ZMod 2) (i : Fin k) :
    lam (ps i) (primeProd ps X) = (X i, offSum ps X i) := by
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  have hrest : ¬ (ps i : ℤ) ∣ ∏ j ∈ Finset.univ.erase i, (ps j : ℤ) ^ (X j).val :=
    Prime.not_dvd_finsetProd (Nat.prime_iff_prime_int.mp (hps.prime i))
      fun j hj ↦ not_dvd_pow_of_ne hps (Finset.ne_of_mem_erase hj) _
  rw [lam_eq (k := (X i).val) (by rw [primeProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)])
    hrest, ZMod.natCast_zmod_val, legAdd_prod_left (hps.prime i) _ _
      fun j hj ↦ not_dvd_pow_of_ne hps (Finset.ne_of_mem_erase hj) _, offSum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ legAdd_pow_val _ _

/-- **`lam` of `u n` at `p_i`**, for `p_i ∤ u`: `(1, [u/p_i] + [c/p_i] + A_ii)`, `n = c ∏ p_j`. -/
theorem lam_mul_monskyN (hps : OddPrimes ps) (even : Bool) (i : Fin k) {u : ℤ}
    (hu : ¬ (ps i : ℤ) ∣ u) :
    lam (ps i) (u * (monskyN ps even : ℤ)) =
      (1, legAdd u (ps i) + legAdd (if even then 2 else 1) (ps i) + monskyA ps i i) := by
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  set c : ℤ := if even then 2 else 1 with hc
  have hcd : ¬ (ps i : ℤ) ∣ c := by
    rw [hc]
    split_ifs
    · exact not_dvd_two_ps hps i
    · rw [← Int.natCast_one, Int.natCast_dvd_natCast]
      exact (hps.prime i).one_lt.ne' ∘ Nat.dvd_one.mp
  have hn : (monskyN ps even : ℤ) = c * ((ps i : ℤ) * primeProdErase ps i) := by
    rw [primeProdErase, Finset.mul_prod_erase _ (fun j ↦ (ps j : ℤ)) (Finset.mem_univ i), monskyN,
      hc]
    split_ifs <;> push_cast <;> ring
  have hm := not_dvd_primeProdErase hps i
  rw [lam_eq (k := 1) (N' := u * c * primeProdErase ps i) (by rw [hn]; ring)
    (not_dvd_mul_of_prime (hps.prime i) (not_dvd_mul_of_prime (hps.prime i) hu hcd) hm),
    legAdd_mul (hps.prime i) (not_dvd_mul_of_prime (hps.prime i) hu hcd) hm,
    legAdd_mul (hps.prime i) hu hcd, legAdd_primeProdErase hps]
  simp

theorem lam_ps_of_not_dvd (hps : OddPrimes ps) (i : Fin k) {u : ℤ} (hu : ¬ (ps i : ℤ) ∣ u) :
    lam (ps i) u = (0, legAdd u (ps i)) := by
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  exact lam_of_not_dvd hu

/-! ### The rows of `M_n *ᵥ (X, Y)` -/

theorem monskyA_mulVec_apply (X : Fin k → ZMod 2) (i : Fin k) :
    (monskyA ps *ᵥ X) i = monskyA ps i i * X i + offSum ps X i := by
  simp only [mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), offSum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [monskyA_of_ne ps (Finset.ne_of_mem_erase hj).symm, mul_comm]

theorem monskyMatrix_false_mulVec_inl (X Y : Fin k → ZMod 2) (i : Fin k) :
    (monskyMatrix ps false *ᵥ Sum.elim X Y) (Sum.inl i) =
      monskyA ps i i * X i + offSum ps X i + legAdd 2 (ps i) * X i +
        legAdd 2 (ps i) * Y i := by
  rw [monskyMatrix_false, fromBlocks_mulVec]
  simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, add_mulVec,
    monskyD, mulVec_diagonal, monskyA_mulVec_apply]

theorem monskyMatrix_false_mulVec_inr (X Y : Fin k → ZMod 2) (i : Fin k) :
    (monskyMatrix ps false *ᵥ Sum.elim X Y) (Sum.inr i) =
      legAdd 2 (ps i) * X i + (monskyA ps i i * Y i + offSum ps Y i) +
        legAdd (-2) (ps i) * Y i := by
  rw [monskyMatrix_false, fromBlocks_mulVec]
  simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, add_mulVec,
    monskyD, mulVec_diagonal, monskyA_mulVec_apply]
  ring

theorem monskyMatrix_true_mulVec_inl (X Y : Fin k → ZMod 2) (i : Fin k) :
    (monskyMatrix ps true *ᵥ Sum.elim X Y) (Sum.inl i) =
      legAdd 2 (ps i) * X i + (monskyA ps i i * Y i + offSum ps Y i) +
        legAdd 2 (ps i) * Y i := by
  rw [monskyMatrix_true, fromBlocks_mulVec]
  simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, add_mulVec,
    monskyD, mulVec_diagonal, monskyA_mulVec_apply]
  ring

theorem monskyA_transpose_mulVec_apply (hps : OddPrimes ps) (X : Fin k → ZMod 2) (i : Fin k) :
    ((monskyA ps)ᵀ *ᵥ X) i = monskyA ps i i * X i + offSum ps X i +
      monskyV ps i * (∑ j, monskyV ps j * X j) + monskyV ps i * X i := by
  have h := monskyA_add_transpose ps hps
  have h2 : ∀ Z : Matrix (Fin k) (Fin k) (ZMod 2), Z + Z = 0 := fun Z ↦ by
    ext a b
    rw [Matrix.add_apply, Matrix.zero_apply, CharTwo.add_self_eq_zero]
  have hT : (monskyA ps)ᵀ = monskyA ps + vecMulVec (monskyV ps) (monskyV ps) +
      diagonal (monskyV ps) := by
    rw [add_assoc, ← h, ← add_assoc, h2, zero_add]
  rw [hT, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, monskyA_mulVec_apply,
    mulVec_diagonal]
  congr 2
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]

theorem monskyMatrix_true_mulVec_inr (hps : OddPrimes ps) (X Y : Fin k → ZMod 2) (i : Fin k) :
    (monskyMatrix ps true *ᵥ Sum.elim X Y) (Sum.inr i) =
      (monskyA ps i i * X i + offSum ps X i + monskyV ps i * (∑ j, monskyV ps j * X j) +
        monskyV ps i * X i) + legAdd 2 (ps i) * X i + legAdd (-1) (ps i) * Y i := by
  rw [monskyMatrix_true, fromBlocks_mulVec]
  simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, add_mulVec,
    monskyD, mulVec_diagonal, monskyA_transpose_mulVec_apply hps]

/-! ### The rows vanish -/

/-- **Odd `n`**: if at each `p_i` the invariants of `B = ∏ p_j^{Y_j}` (the class of `x - n`) and
`A = ∏ p_j^{X_j}` (the class of `x + n`) are those of a 2-torsion point, then
`M_n (X, Y) = 0`. -/
theorem monskyMatrix_false_mulVec_eq_zero (hps : OddPrimes ps) (X Y : Fin k → ZMod 2)
    (hloc : ∀ i,
      (lam (ps i) (primeProd ps Y) = 0 ∧ lam (ps i) (primeProd ps X) = 0) ∨
      (lam (ps i) (primeProd ps Y) = lam (ps i) (-(monskyN ps false : ℤ)) ∧
        lam (ps i) (primeProd ps X) = lam (ps i) (monskyN ps false : ℤ)) ∨
      (lam (ps i) (primeProd ps Y) = lam (ps i) 2 ∧
        lam (ps i) (primeProd ps X) = lam (ps i) (2 * (monskyN ps false : ℤ))) ∨
      (lam (ps i) (primeProd ps Y) = lam (ps i) (-2 * (monskyN ps false : ℤ)) ∧
        lam (ps i) (primeProd ps X) = lam (ps i) 2)) :
    monskyMatrix ps false *ᵥ Sum.elim X Y = 0 := by
  funext idx
  have key : ∀ α a' β b' u v a : ZMod 2,
      (((β, b') = ((0 : ZMod 2), (0 : ZMod 2)) ∧ (α, a') = ((0 : ZMod 2), (0 : ZMod 2))) ∨
        ((β, b') = ((1 : ZMod 2), v + 0 + a) ∧ (α, a') = ((1 : ZMod 2), 0 + 0 + a)) ∨
        ((β, b') = ((0 : ZMod 2), u) ∧ (α, a') = ((1 : ZMod 2), u + 0 + a)) ∨
        ((β, b') = ((1 : ZMod 2), (u + v) + 0 + a) ∧ (α, a') = ((0 : ZMod 2), u))) →
      a * α + a' + u * α + u * β = 0 ∧ u * α + (a * β + b') + (u + v) * β = 0 := by
    decide
  have : Fact (ps (match idx with | Sum.inl i => i | Sum.inr i => i)).Prime :=
    ⟨hps.prime _⟩
  rcases idx with i | i <;>
  · have hodd : Odd (ps i) := (hps.prime i).odd_of_ne_two (hps.ne_two i)
    have hl := hloc i
    rw [lam_primeProd hps, lam_primeProd hps, lam_ps_of_not_dvd hps i (not_dvd_two_ps hps i),
      neg_eq_neg_one_mul, lam_mul_monskyN hps false i (not_dvd_neg_one_ps hps i),
      lam_mul_monskyN hps false i (not_dvd_two_ps hps i),
      lam_mul_monskyN hps false i (by
        rw [show (-2 : ℤ) = -1 * 2 by norm_num]
        exact not_dvd_mul_of_prime (hps.prime i) (not_dvd_neg_one_ps hps i)
          (not_dvd_two_ps hps i)),
      show (monskyN ps false : ℤ) = 1 * monskyN ps false by ring,
      lam_mul_monskyN hps false i (by
        rw [← Int.natCast_one, Int.natCast_dvd_natCast]
        exact (hps.prime i).one_lt.ne' ∘ Nat.dvd_one.mp)] at hl
    simp only [Bool.false_eq_true, ↓reduceIte, legAdd_one, legAdd_neg_two_eq_add hodd] at hl
    have k := key (X i) (offSum ps X i) (Y i) (offSum ps Y i) (legAdd 2 (ps i))
      (legAdd (-1) (ps i)) (monskyA ps i i) hl
    first
    | rw [monskyMatrix_false_mulVec_inl, Pi.zero_apply]; exact k.1
    | rw [monskyMatrix_false_mulVec_inr, Pi.zero_apply, legAdd_neg_two_eq_add hodd]; exact k.2

/-! ### The sign of the coordinate of `x` for even `n` -/

theorem legAdd_pow_val_right {p : ℕ} (a : ℤ) (e : ZMod 2) :
    legAdd a (p ^ e.val) = e * legAdd a p := by
  fin_cases e
  · show legAdd a (p ^ 0) = 0 * legAdd a p
    rw [pow_zero, zero_mul]
    simp [legAdd]
  · show legAdd a (p ^ 1) = 1 * legAdd a p
    rw [pow_one, one_mul]

variable (ps) in
/-- `∏ p_j^{X_j}` as a natural number. -/
def primeProdNat (X : Fin k → ZMod 2) : ℕ := ∏ j, ps j ^ (X j).val

theorem primeProd_eq_natCast (X : Fin k → ZMod 2) : primeProd ps X = (primeProdNat ps X : ℤ) := by
  simp [primeProd, primeProdNat]

theorem odd_primeProdNat (hps : OddPrimes ps) (X : Fin k → ZMod 2) : Odd (primeProdNat ps X) := by
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  exact Prime.not_dvd_finsetProd Nat.prime_two.prime fun j _ h ↦
    (hps.ne_two j) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hps.prime j)).mp
      (Nat.prime_two.prime.dvd_of_dvd_pow h)).symm

/-- `[-1 / ∏ p_j^{X_j}] = Σ_j v_j X_j`. -/
theorem legAdd_neg_one_primeProdNat (hps : OddPrimes ps) (X : Fin k → ZMod 2) :
    legAdd (-1) (primeProdNat ps X) = ∑ j, monskyV ps j * X j := by
  have hodd : ∀ j, Odd (ps j) := fun j ↦ (hps.prime j).odd_of_ne_two (hps.ne_two j)
  rw [primeProdNat, legAdd_prod (-1) Finset.univ (fun j ↦ ps j ^ (X j).val)
    (fun j _ ↦ pow_ne_zero _ (hps.prime j).ne_zero)
    (fun j _ ↦ jacobiSym_ne_zero_of_odd (hodd j).pow (Or.inr (Or.inl rfl)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [legAdd_pow_val_right, mul_comm]
  rfl

/-- **The sign**: if `σ ∏ p_j^{X_j} ≡ 1 (mod 4)` with `σ = ±1`, then
`[σ / p_i] = v_i Σ_j v_j X_j`. -/
theorem legAdd_sign (hps : OddPrimes ps) {X : Fin k → ZMod 2} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h4 : σ * primeProd ps X % 4 = 1) (i : Fin k) :
    legAdd σ (ps i) = monskyV ps i * ∑ j, monskyV ps j * X j := by
  have hodd := odd_primeProdNat hps X
  rw [← legAdd_neg_one_primeProdNat hps X]
  rw [primeProd_eq_natCast] at h4
  rcases hσ with rfl | rfl
  · have h : primeProdNat ps X % 4 = 1 := by omega
    rw [(legAdd_neg_one_eq_zero_iff hodd).mpr h, mul_zero, legAdd_one]
  · have h : ¬ primeProdNat ps X % 4 = 1 := by omega
    have h1 : legAdd (-1) (primeProdNat ps X) = 1 := by
      have h0 := mt (legAdd_neg_one_eq_zero_iff hodd).mp h
      generalize legAdd (-1) (primeProdNat ps X) = x at h0 ⊢
      revert x
      decide
    rw [h1, mul_one]
    rfl

theorem lam_sign_mul_primeProd (hps : OddPrimes ps) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (X : Fin k → ZMod 2) (i : Fin k) :
    lam (ps i) (σ * primeProd ps X) = (X i, legAdd σ (ps i) + offSum ps X i) := by
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσd : ¬ (ps i : ℤ) ∣ σ := by
    rcases hσ with rfl | rfl
    · rw [← Int.natCast_one, Int.natCast_dvd_natCast]
      exact (hps.prime i).one_lt.ne' ∘ Nat.dvd_one.mp
    · exact not_dvd_neg_one_ps hps i
  rw [lam_mul hσ0 (primeProd_pos hps X).ne', lam_of_not_dvd hσd, lam_primeProd hps]
  ext <;> simp

/-- **Even `n`**: if `σ ∏ p_j^{X_j}` (the class of `x`, `σ = ±1`, `≡ 1 (mod 4)`) and
`∏ p_j^{Y_j}` (the class of `x + n`) have at each `p_i` the invariants of a 2-torsion point, then
`M_n (X, Y) = 0`. -/
theorem monskyMatrix_true_mulVec_eq_zero (hps : OddPrimes ps) (X Y : Fin k → ZMod 2) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (h4 : σ * primeProd ps X % 4 = 1)
    (hloc : ∀ i,
      (lam (ps i) (σ * primeProd ps X) = 0 ∧ lam (ps i) (primeProd ps Y) = 0) ∨
      (lam (ps i) (σ * primeProd ps X) = lam (ps i) (-1) ∧
        lam (ps i) (primeProd ps Y) = lam (ps i) (monskyN ps true : ℤ)) ∨
      (lam (ps i) (σ * primeProd ps X) = lam (ps i) (monskyN ps true : ℤ) ∧
        lam (ps i) (primeProd ps Y) = lam (ps i) (2 * (monskyN ps true : ℤ))) ∨
      (lam (ps i) (σ * primeProd ps X) = lam (ps i) (-(monskyN ps true : ℤ)) ∧
        lam (ps i) (primeProd ps Y) = lam (ps i) 2)) :
    monskyMatrix ps true *ᵥ Sum.elim X Y = 0 := by
  have key : ∀ α w o β b' u v a : ZMod 2,
      (((α, w + o) = ((0 : ZMod 2), (0 : ZMod 2)) ∧ (β, b') = ((0 : ZMod 2), (0 : ZMod 2))) ∨
        ((α, w + o) = ((0 : ZMod 2), v) ∧ (β, b') = ((1 : ZMod 2), u + a)) ∨
        ((α, w + o) = ((1 : ZMod 2), u + a) ∧ (β, b') = ((1 : ZMod 2), a)) ∨
        ((α, w + o) = ((1 : ZMod 2), v + u + a) ∧ (β, b') = ((0 : ZMod 2), u))) →
      u * α + (a * β + b') + u * β = 0 ∧ a * α + o + w + v * α + u * α + v * β = 0 := by
    decide
  have row : ∀ i,
      (monskyMatrix ps true *ᵥ Sum.elim X Y) (Sum.inl i) = 0 ∧
      (monskyMatrix ps true *ᵥ Sum.elim X Y) (Sum.inr i) = 0 := by
    intro i
    have : Fact (ps i).Prime := ⟨hps.prime i⟩
    have h2d := not_dvd_two_ps hps i
    have h1d := not_dvd_neg_one_ps hps i
    have h1d' : ¬ (ps i : ℤ) ∣ 1 := by
      rw [← Int.natCast_one, Int.natCast_dvd_natCast]
      exact (hps.prime i).one_lt.ne' ∘ Nat.dvd_one.mp
    have hm1 : lam (ps i) (-1) = (0, monskyV ps i) := lam_ps_of_not_dvd hps i h1d
    have h2 : lam (ps i) 2 = (0, legAdd 2 (ps i)) := lam_ps_of_not_dvd hps i h2d
    have hn : lam (ps i) (monskyN ps true : ℤ) = (1, legAdd 2 (ps i) + monskyA ps i i) := by
      rw [show (monskyN ps true : ℤ) = 1 * monskyN ps true by ring,
        lam_mul_monskyN hps true i h1d']
      simp only [↓reduceIte, legAdd_one, zero_add]
    have h2n : lam (ps i) (2 * (monskyN ps true : ℤ)) = (1, monskyA ps i i) := by
      rw [lam_mul_monskyN hps true i h2d]
      simp only [↓reduceIte, CharTwo.add_self_eq_zero, zero_add]
    have hmn : lam (ps i) (-(monskyN ps true : ℤ)) =
        (1, monskyV ps i + legAdd 2 (ps i) + monskyA ps i i) := by
      rw [neg_eq_neg_one_mul, lam_mul_monskyN hps true i h1d]
      simp only [↓reduceIte]
      rfl
    have hl := hloc i
    rw [lam_sign_mul_primeProd hps hσ, lam_primeProd hps, legAdd_sign hps hσ h4, hm1, h2, hn, h2n,
      hmn] at hl
    have k := key (X i) (monskyV ps i * ∑ j, monskyV ps j * X j) (offSum ps X i) (Y i)
      (offSum ps Y i) (legAdd 2 (ps i)) (monskyV ps i) (monskyA ps i i) hl
    refine ⟨?_, ?_⟩
    · rw [monskyMatrix_true_mulVec_inl]
      exact k.1
    · rw [monskyMatrix_true_mulVec_inr hps]
      exact k.2
  funext idx
  rcases idx with i | i
  · exact (row i).1
  · exact (row i).2

/-! ### Positive squarefree integers supported on the primes `p_j` -/

theorem padicValInt_monskyN (hps : OddPrimes ps) (even : Bool) (i : Fin k) :
    padicValInt (ps i) (monskyN ps even : ℤ) = 1 := by
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  have hcd : ¬ (ps i : ℤ) ∣ (if even then 2 else 1) := by
    split_ifs
    · exact not_dvd_two_ps hps i
    · rw [← Int.natCast_one, Int.natCast_dvd_natCast]
      exact (hps.prime i).one_lt.ne' ∘ Nat.dvd_one.mp
  refine padicValInt_eq_of_eq (N' := (if even then 2 else 1) * primeProdErase ps i) ?_
    (not_dvd_mul_of_prime (hps.prime i) hcd (not_dvd_primeProdErase hps i))
  rw [primeProdErase, pow_one, mul_left_comm,
    Finset.mul_prod_erase _ (fun j ↦ (ps j : ℤ)) (Finset.mem_univ i), monskyN]
  split_ifs <;> push_cast <;> ring

theorem padicValInt_le_one_of_squarefree {p : ℕ} [hp : Fact p.Prime] {N : ℤ}
    (hsq : Squarefree N) : padicValInt p N ≤ 1 := by
  by_contra h
  have hdvd : (p : ℤ) ^ 2 ∣ N := (padicValInt_dvd_iff 2 N).mpr (Or.inr (by omega))
  have hu := hsq (p : ℤ) (by rwa [sq] at hdvd)
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · exact hp.out.one_lt.ne' (by exact_mod_cast h1)
  · have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    omega

theorem dvd_of_padicValInt_ne_zero {p : ℕ} [Fact p.Prime] {N : ℤ} (h : padicValInt p N ≠ 0) :
    (p : ℤ) ∣ N := by
  by_contra hd
  exact h (padicValInt.eq_zero_of_not_dvd hd)

/-- **A positive squarefree integer whose prime factors are among the `p_j` is `∏ p_j^{X_j}`**,
`X_j = v_{p_j}(N) mod 2`. -/
theorem eq_primeProd (hps : OddPrimes ps) {N : ℤ} (hN : 0 < N) (hsq : Squarefree N)
    (hprime : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ N → ∃ j, ps j = p) :
    N = primeProd ps (fun j ↦ (padicValInt (ps j) N : ZMod 2)) := by
  have hval : ∀ j, ((padicValInt (ps j) N : ZMod 2)).val = padicValInt (ps j) N := by
    intro j
    have : Fact (ps j).Prime := ⟨hps.prime j⟩
    have hle := padicValInt_le_one_of_squarefree (p := ps j) hsq
    interval_cases h : padicValInt (ps j) N <;> rfl
  refine Int.dvd_antisymm hN.le (primeProd_pos hps _).le ?_ ?_
  · -- `N ∣ ∏ p_j^{X_j}`: every prime factor of the squarefree `N` divides the product.
    rw [← Int.natAbs_dvd_natAbs]
    have hna_d : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN.ne'
    have hna_b : (primeProd ps (fun j ↦ (padicValInt (ps j) N : ZMod 2))).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (primeProd_pos hps _).ne'
    rw [← Nat.factorization_le_iff_dvd hna_d hna_b]
    intro p
    by_cases hpr : p.Prime
    · have : Fact p.Prime := ⟨hpr⟩
      by_cases hpd : p ∣ N.natAbs
      · have hle1 : N.natAbs.factorization p ≤ 1 := by
          rw [Nat.factorization_def _ hpr]
          exact padicValInt_le_one_of_squarefree hsq
        obtain ⟨j, rfl⟩ := hprime p hpr (Int.natCast_dvd.mpr hpd)
        have hv : padicValInt (ps j) N = 1 := by
          have hle := padicValInt_le_one_of_squarefree (p := ps j) hsq
          have hne : padicValInt (ps j) N ≠ 0 := by
            intro h0
            have := (padicValInt_dvd_iff (p := ps j) 1 N).mp (by
              simpa using (Int.natCast_dvd.mpr hpd))
            omega
          omega
        have hpb : ps j ∣ (primeProd ps (fun j ↦ (padicValInt (ps j) N : ZMod 2))).natAbs := by
          rw [← Int.natCast_dvd]
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
          show (ps j : ℤ) ∣ (ps j : ℤ) ^ ((padicValInt (ps j) N : ZMod 2)).val
          rw [hval, hv, pow_one]
        exact hle1.trans ((hpr.pow_dvd_iff_le_factorization hna_b).mp (by simpa using hpb))
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]
      exact Nat.zero_le _
  · -- `∏ p_j^{X_j} ∣ N`: pairwise coprime factors, each dividing `N`.
    refine Fintype.prod_dvd_of_coprime ?_ fun j ↦ ?_
    · intro i j hij
      refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes (hps.prime i) (hps.prime j)).mpr (hps.injective.ne hij)
    · have : Fact (ps j).Prime := ⟨hps.prime j⟩
      rw [hval]
      have hle := padicValInt_le_one_of_squarefree (p := ps j) hsq
      interval_cases h : padicValInt (ps j) N
      · simp
      · simpa using dvd_of_padicValInt_ne_zero (p := ps j) (N := N) (by omega)

end TauTrack.CongruentDescent
