/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.MonskyMatrix

/-!
# Monsky's matrix: basic facts

Elementary facts about the additive Legendre symbol `[a/p] = legAdd a p ∈ 𝔽₂` and the blocks of
Monsky's matrix `M_n` (`MonskyMatrix.lean`; Monsky, appendix to Heath-Brown 1994, recalled).

* `monskyCorank_eq_zero_iff`: the corank `2k - rank M_n` vanishes exactly when `det M_n ≠ 0`.
* `legAdd_two_eq_zero_iff`, `legAdd_neg_one_eq_zero_iff`, `legAdd_neg_two_eq_zero_iff`: for odd
  `p`, `[2/p] = 0 ↔ p ≡ ±1 (mod 8)`, `[-1/p] = 0 ↔ p ≡ 1 (mod 4)`,
  `[-2/p] = 0 ↔ p ≡ 1, 3 (mod 8)` (the supplementary laws, recalled; Mathlib's `jacobiSym.at_two`,
  `jacobiSym.at_neg_one`, `jacobiSym.at_neg_two`).
* `legAdd_neg_two`: `[-2/p] = [2/p] + [-1/p]`.
* `legAdd_add_legAdd`: **quadratic reciprocity in additive form**: for distinct odd primes,
  `[p/q] + [q/p] = [-1/p]·[-1/q]` (Gauss, recalled; Mathlib's
  `jacobiSym.quadratic_reciprocity_one_mod_four` and `..._three_mod_four`).
* `legAdd_prod`: `a ↦ [a/b]` is additive in `b` across a finite product, when no symbol vanishes.
* `monskyA_mulVec_one`: every row of `A` sums to `0`, so `A 𝟙 = 0`.
* `monskyA_add_transpose`: `A + Aᵀ = v vᵀ + diag v` with `v_i = [-1/p_i]`, by reciprocity.
-/

namespace TauTrack.CongruentDescent

open Matrix

/-! ### Corank zero and the determinant -/

/-- **Corank zero is invertibility**: `2k - rank M_n = 0` exactly when `det M_n ≠ 0` over `𝔽₂`. -/
theorem monskyCorank_eq_zero_iff {k : ℕ} (ps : Fin k → ℕ) (even : Bool) :
    monskyCorank ps even = 0 ↔ (monskyMatrix ps even).det ≠ 0 := by
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp [two_mul]
  have hle := (monskyMatrix ps even).rank_le_card_width
  unfold monskyCorank
  constructor
  · intro h
    have hr : (monskyMatrix ps even).rank = Fintype.card (Fin k ⊕ Fin k) := by omega
    rw [← mulVec_surjective_iff_rank_eq_card, mulVec_surjective_iff_isUnit,
      isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hr
    exact hr
  · intro h
    rw [rank_of_det_ne_zero h]
    omega

/-! ### The additive Legendre symbol -/

theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem legAdd_eq_one_iff {a : ℤ} {p : ℕ} : legAdd a p = 1 ↔ jacobiSym a p = -1 := by
  unfold legAdd
  split_ifs with h <;> simp [h]

theorem legAdd_eq_zero_iff {a : ℤ} {p : ℕ} : legAdd a p = 0 ↔ jacobiSym a p ≠ -1 := by
  unfold legAdd
  split_ifs with h <;> simp [h]

theorem legAdd_two {p : ℕ} (hp : Odd p) :
    legAdd 2 p = if p % 8 = 1 ∨ p % 8 = 7 then 0 else 1 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp hp
  unfold legAdd
  rw [jacobiSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight]
  by_cases h : p % 8 = 1 ∨ p % 8 = 7 <;> simp [h, h2]

theorem legAdd_neg_one {p : ℕ} (hp : Odd p) :
    legAdd (-1) p = if p % 4 = 1 then 0 else 1 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp hp
  unfold legAdd
  rw [jacobiSym.at_neg_one hp, ZMod.χ₄_nat_eq_if_mod_four]
  by_cases h : p % 4 = 1 <;> simp [h, h2]

theorem legAdd_neg_two {p : ℕ} (hp : Odd p) :
    legAdd (-2) p = if p % 8 = 1 ∨ p % 8 = 3 then 0 else 1 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp hp
  unfold legAdd
  rw [jacobiSym.at_neg_two hp, ZMod.χ₈'_nat_eq_if_mod_eight]
  by_cases h : p % 8 = 1 ∨ p % 8 = 3 <;> simp [h, h2]

/-- `[2/p] = 0` exactly when `p ≡ ±1 (mod 8)`. -/
theorem legAdd_two_eq_zero_iff {p : ℕ} (hp : Odd p) :
    legAdd 2 p = 0 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  rw [legAdd_two hp]
  split_ifs with h <;> simp [h]

/-- `[-1/p] = 0` exactly when `p ≡ 1 (mod 4)`. -/
theorem legAdd_neg_one_eq_zero_iff {p : ℕ} (hp : Odd p) :
    legAdd (-1) p = 0 ↔ p % 4 = 1 := by
  rw [legAdd_neg_one hp]
  split_ifs with h <;> simp [h]

/-- `[-2/p] = 0` exactly when `p ≡ 1, 3 (mod 8)`. -/
theorem legAdd_neg_two_eq_zero_iff {p : ℕ} (hp : Odd p) :
    legAdd (-2) p = 0 ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  rw [legAdd_neg_two hp]
  split_ifs with h <;> simp [h]

/-- `[-2/p] = [2/p] + [-1/p]` for odd `p`. -/
theorem legAdd_neg_two_eq_add {p : ℕ} (hp : Odd p) :
    legAdd (-2) p = legAdd 2 p + legAdd (-1) p := by
  rw [legAdd_neg_two hp, legAdd_two hp, legAdd_neg_one hp]
  have h2 : p % 2 = 1 := Nat.odd_iff.mp hp
  have h4 : p % 4 = p % 8 % 4 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [h, h4, zmod2_one_add_one]

/-- **Quadratic reciprocity, additive form.** For distinct odd primes `p, q`,
`[p/q] + [q/p] = [-1/p]·[-1/q]`. -/
theorem legAdd_add_legAdd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    legAdd p q + legAdd q p = legAdd (-1) p * legAdd (-1) q := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hJpq : jacobiSym p q = 1 ∨ jacobiSym p q = -1 :=
    jacobiSym.eq_one_or_neg_one (by rw [Int.gcd_natCast_natCast]; exact hcop)
  have hJqp : jacobiSym q p = 1 ∨ jacobiSym q p = -1 :=
    jacobiSym.eq_one_or_neg_one (by rw [Int.gcd_natCast_natCast]; exact hcop.symm)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hpo; omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
    have := Nat.odd_iff.mp hqo; omega
  rw [legAdd_neg_one hpo, legAdd_neg_one hqo]
  unfold legAdd
  rcases hp4 with hp4 | hp4
  · have hr := jacobiSym.quadratic_reciprocity_one_mod_four hp4 hqo
    rw [hr]
    simp only [hp4, ↓reduceIte, zero_mul]
    split_ifs <;> decide
  · rcases hq4 with hq4 | hq4
    · have hr := jacobiSym.quadratic_reciprocity_one_mod_four hq4 hpo
      rw [hr]
      simp only [hq4, ↓reduceIte, mul_zero]
      split_ifs <;> decide
    · have hr := jacobiSym.quadratic_reciprocity_three_mod_four hp4 hq4
      rw [hr]
      have h3p : ¬ p % 4 = 1 := by omega
      have h3q : ¬ q % 4 = 1 := by omega
      simp only [h3p, h3q, ↓reduceIte]
      rcases hJqp with h | h <;> rw [h] <;> decide

/-- `b ↦ [a/b]` turns products into sums, when neither symbol vanishes. -/
theorem legAdd_mul_right (a : ℤ) {b₁ b₂ : ℕ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h₁ : jacobiSym a b₁ ≠ 0) (h₂ : jacobiSym a b₂ ≠ 0) :
    legAdd a (b₁ * b₂) = legAdd a b₁ + legAdd a b₂ := by
  have : NeZero b₁ := ⟨hb₁⟩
  have : NeZero b₂ := ⟨hb₂⟩
  unfold legAdd
  rw [jacobiSym.mul_right]
  rcases jacobiSym.trichotomy a b₁ with e₁ | e₁ | e₁ <;>
    rcases jacobiSym.trichotomy a b₂ with e₂ | e₂ | e₂ <;>
    simp_all [zmod2_one_add_one]

theorem jacobiSym_prod_ne_zero (a : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (ha : ∀ i ∈ s, jacobiSym a (f i) ≠ 0) :
    jacobiSym a (∏ i ∈ s, f i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have : NeZero (f i) := ⟨hf i (Finset.mem_insert_self i s)⟩
    have : NeZero (∏ i ∈ s, f i) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)⟩
    rw [jacobiSym.mul_right]
    exact mul_ne_zero (ha i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

/-- `[a/∏ b_i] = Σ [a/b_i]` when no `b_i` vanishes and no symbol `(a/b_i)` vanishes. -/
theorem legAdd_prod (a : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (ha : ∀ i ∈ s, jacobiSym a (f i) ≠ 0) :
    legAdd a (∏ i ∈ s, f i) = ∑ i ∈ s, legAdd a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [legAdd]
  | insert i s hi ih =>
    have hf' : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have ha' : ∀ j ∈ s, jacobiSym a (f j) ≠ 0 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      legAdd_mul_right a (hf i (Finset.mem_insert_self i s))
        (Finset.prod_ne_zero_iff.mpr hf') (ha i (Finset.mem_insert_self i s))
        (jacobiSym_prod_ne_zero a s f hf' ha'), ih hf' ha']

/-- For odd `b`, the symbols `(2/b)`, `(-1/b)`, `(-2/b)` do not vanish. -/
theorem jacobiSym_ne_zero_of_odd {a : ℤ} {b : ℕ} (hb : Odd b) (ha : a = 2 ∨ a = -1 ∨ a = -2) :
    jacobiSym a b ≠ 0 := by
  have h2 : b % 2 = 1 := Nat.odd_iff.mp hb
  rcases ha with rfl | rfl | rfl
  · rw [jacobiSym.at_two hb, ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> simp_all
  · rw [jacobiSym.at_neg_one hb, ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> simp_all
  · rw [jacobiSym.at_neg_two hb, ZMod.χ₈'_nat_eq_if_mod_eight]; split_ifs <;> simp_all

/-! ### The blocks of Monsky's matrix -/

variable {k : ℕ} (ps : Fin k → ℕ)

/-- `v_i = [-1/p_i]`, the vector of the diagonal block `D₋₁`. -/
def monskyV : Fin k → ZMod 2 := fun i => legAdd (-1) (ps i)

/-- `u_i = [2/p_i]`, the vector of the diagonal block `D₂`. -/
def monskyU : Fin k → ZMod 2 := fun i => legAdd 2 (ps i)

/-- `w_i = [-2/p_i]`, the vector of the diagonal block `D₋₂`. -/
def monskyW : Fin k → ZMod 2 := fun i => legAdd (-2) (ps i)

theorem monskyD_two : monskyD ps 2 = diagonal (monskyU ps) := rfl

theorem monskyD_neg_one : monskyD ps (-1) = diagonal (monskyV ps) := rfl

theorem monskyD_neg_two : monskyD ps (-2) = diagonal (monskyW ps) := rfl

theorem monskyA_diag (i : Fin k) :
    monskyA ps i i = ∑ j ∈ Finset.univ.erase i, legAdd (ps j) (ps i) := by
  simp [monskyA]

theorem monskyA_of_ne {i j : Fin k} (h : i ≠ j) : monskyA ps i j = legAdd (ps j) (ps i) := by
  simp [monskyA, h]

/-- **Every row of `A` sums to zero**: `A 𝟙 = 0`. -/
theorem monskyA_mulVec_one : monskyA ps *ᵥ (fun _ => 1) = 0 := by
  funext i
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), monskyA_diag]
  rw [Finset.sum_congr rfl fun j hj => monskyA_of_ne ps (Finset.ne_of_mem_erase hj).symm]
  exact CharTwo.add_self_eq_zero _

theorem monskyW_eq_add (hps : OddPrimes ps) : monskyW ps = monskyU ps + monskyV ps := by
  funext i
  exact legAdd_neg_two_eq_add ((hps.prime i).odd_of_ne_two (hps.ne_two i))

/-- **`A + Aᵀ = v vᵀ + diag v`**, with `v_i = [-1/p_i]`: off the diagonal this is quadratic
reciprocity, on it both sides vanish in characteristic `2`. -/
theorem monskyA_add_transpose (hps : OddPrimes ps) :
    monskyA ps + (monskyA ps)ᵀ = vecMulVec (monskyV ps) (monskyV ps) + diagonal (monskyV ps) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.add_apply, transpose_apply, vecMulVec_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, CharTwo.add_self_eq_zero]
    generalize monskyV ps i = x
    revert x; decide
  · rw [monskyA_of_ne ps h, monskyA_of_ne ps (Ne.symm h), ite_eq_right h, add_zero, monskyV,
      monskyV, mul_comm]
    exact legAdd_add_legAdd (hps.prime j) (hps.prime i) (hps.ne_two j) (hps.ne_two i)
      (fun e => h (hps.injective e).symm)

/-- The column sums of `A`: `Aᵀ 𝟙 = (|v| + 1) v`, where `|v| = Σ v_i`. -/
theorem monskyA_transpose_mulVec_one (hps : OddPrimes ps) :
    (monskyA ps)ᵀ *ᵥ (fun _ => 1) = (∑ i, monskyV ps i + 1) • monskyV ps := by
  have h := monskyA_add_transpose ps hps
  have h2 : ∀ X : Matrix (Fin k) (Fin k) (ZMod 2), X + X = 0 := fun X => by
    ext i j; rw [Matrix.add_apply, Matrix.zero_apply, CharTwo.add_self_eq_zero]
  have hT : (monskyA ps)ᵀ = monskyA ps + vecMulVec (monskyV ps) (monskyV ps)
      + diagonal (monskyV ps) := by
    rw [add_assoc, ← h, ← add_assoc, h2, zero_add]
  rw [hT, add_mulVec, add_mulVec, monskyA_mulVec_one, zero_add]
  funext i
  simp [mulVec, dotProduct, vecMulVec_apply, diagonal_apply, add_mul]
  rw [← Finset.mul_sum, mul_comm]

end TauTrack.CongruentDescent
