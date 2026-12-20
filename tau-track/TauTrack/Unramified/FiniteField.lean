module

public import TauTrack.Unramified.Approximation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index

/-!
# Additive Hilbert 90 for the Frobenius of a finite field, by counting

Let `F` be a finite field with `q ^ n` elements on which `x ↦ x ^ q` is additive. An element `u`
of `F` with `∑ i < n, u ^ q ^ i = 0` is of the form `v ^ q - v`.

The map `v ↦ v ^ q - v` is additive with kernel the roots of `X ^ q - X`, at most `q` elements,
so its image has at least `q ^ (n - 1)` elements. The image lies in the kernel of
`u ↦ ∑ i < n, u ^ q ^ i`, which consists of roots of a monic polynomial of degree `q ^ (n - 1)`.
The two subgroups are therefore equal.

## Main result

* `TauTrack.Unramified.exists_pow_sub_eq_of_sum_pow_eq_zero`.
-/

@[expose] public section

namespace TauTrack.Unramified

open Finset Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- **Additive Hilbert 90 for the Frobenius of a finite field.** If `F` has `q ^ n` elements,
`x ↦ x ^ q` is additive on `F` and `∑ i < n, u ^ q ^ i = 0`, then `u = v ^ q - v` for some
`v ∈ F`. -/
theorem exists_pow_sub_eq_of_sum_pow_eq_zero (q n : ℕ)
    (hadd : ∀ x y : F, (x + y) ^ q = x ^ q + y ^ q) (hcard : Nat.card F = q ^ n) {u : F}
    (hu : ∑ i ∈ range n, u ^ q ^ i = 0) : ∃ v : F, u = v ^ q - v := by
  classical
  have := Fintype.ofFinite F
  have hF2 : 1 < Nat.card F := Finite.one_lt_card
  have hq : 1 < q := by
    by_contra h
    have hq1 : q ≤ 1 := not_lt.1 h
    have : q ^ n ≤ 1 ^ n := Nat.pow_le_pow_left hq1 n
    rw [one_pow] at this
    omega
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    omega
  have hq0 : q ≠ 0 := by omega
  -- the Frobenius as an additive map
  let f : F →+ F := AddMonoidHom.mk' (fun x => x ^ q) hadd
  have hf : ∀ (i : ℕ) (x : F), (f^[i]) x = x ^ q ^ i := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
      rfl
  have hfn : ∀ x : F, (f^[n]) x = x := by
    intro x
    rw [hf, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  let A : F →+ F := f - AddMonoidHom.id F
  have hpowadd : ∀ (i : ℕ) (x y : F), (x + y) ^ q ^ i = x ^ q ^ i + y ^ q ^ i := by
    intro i x y
    rw [← hf, ← hf, ← hf, iterate_map_add]
  let T : F →+ F := AddMonoidHom.mk' (fun x => ∑ i ∈ range n, x ^ q ^ i)
    (fun x y => by simp only [hpowadd, sum_add_distrib])
  have hT : ∀ x, T x = ∑ i ∈ range n, x ^ q ^ i := fun x => rfl
  have hAT : A.range ≤ T.ker := by
    rintro _ ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker, hT]
    have h := cyclicNorm_map_sub_self f n v
    rw [hfn, sub_self] at h
    rw [← h, cyclicNorm]
    refine sum_congr rfl fun i _ => ?_
    rw [hf]
    rfl
  -- the kernel of `A` has at most `q` elements
  have hXq : (X ^ q - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero hq
  have hkerA : Nat.card A.ker ≤ q := by
    rw [Nat.card_eq_fintype_card]
    have hsub : (Finset.univ : Finset A.ker).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (X ^ q - X : F[X]).roots.toFinset := by
      intro x hx
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_map.1 hx
      rw [Multiset.mem_toFinset, mem_roots hXq]
      have : y ^ q - y = 0 := hy
      simp [this]
    calc Fintype.card A.ker = ((Finset.univ : Finset A.ker).map
            ⟨Subtype.val, Subtype.val_injective⟩).card := by rw [Finset.card_map]; rfl
      _ ≤ (X ^ q - X : F[X]).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (X ^ q - X : F[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ q - X : F[X]).natDegree := card_roots' _
      _ = q := natDegree_X_pow_sub_X hq
  -- the kernel of `T` has at most `q ^ (n - 1)` elements
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  set g : F[X] := ∑ i ∈ range m, X ^ q ^ i with hg
  have hgdeg : g.degree < (q ^ m : ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro i hi
    rw [degree_X_pow]
    exact_mod_cast Nat.pow_lt_pow_right hq (Finset.mem_range.1 hi)
  have hmonic : (X ^ q ^ m + g).Monic := monic_X_pow_add hgdeg
  have hnatdeg : (X ^ q ^ m + g).natDegree = q ^ m := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hkerT : Nat.card T.ker ≤ q ^ m := by
    rw [Nat.card_eq_fintype_card]
    have hsub : (Finset.univ : Finset T.ker).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (X ^ q ^ m + g).roots.toFinset := by
      intro x hx
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_map.1 hx
      rw [Multiset.mem_toFinset, mem_roots hmonic.ne_zero]
      have h1 : T y = 0 := hy
      rw [hT, sum_range_succ] at h1
      change eval y (X ^ q ^ m + g) = 0
      rw [hg, eval_add, eval_finsetSum, add_comm]
      simpa only [eval_pow, eval_X] using h1
    calc Fintype.card T.ker = ((Finset.univ : Finset T.ker).map
            ⟨Subtype.val, Subtype.val_injective⟩).card := by rw [Finset.card_map]; rfl
      _ ≤ (X ^ q ^ m + g).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (X ^ q ^ m + g).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ q ^ m + g).natDegree := card_roots' _
      _ = q ^ m := hnatdeg
  -- counting
  have hmul : Nat.card A.ker * Nat.card A.range = q ^ (m + 1) := by
    rw [AddSubgroup.card_ker_mul_card_range, hcard]
  have hrange : q ^ m ≤ Nat.card A.range := by
    by_contra h
    have h1 : Nat.card A.range < q ^ m := not_le.1 h
    have h2 : Nat.card A.ker * Nat.card A.range < q * q ^ m := by
      calc Nat.card A.ker * Nat.card A.range ≤ q * Nat.card A.range :=
            Nat.mul_le_mul_right _ hkerA
        _ < q * q ^ m := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    rw [hmul, pow_succ, mul_comm] at h2
    exact lt_irrefl _ h2
  have heq : A.range = T.ker := by
    have hle : Nat.card T.ker ≤ Nat.card A.range := hkerT.trans hrange
    have hfin : (T.ker : Set F).Finite := Set.toFinite _
    have h1 : (T.ker : Set F).ncard ≤ (A.range : Set F).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact hle
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hAT h1 hfin)
  have hmem : u ∈ T.ker := by rw [AddMonoidHom.mem_ker, hT]; exact hu
  rw [← heq] at hmem
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, hv.symm⟩

end TauTrack.Unramified
