/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

@[expose] public section

open Finset Polynomial Module

/-!
# The index of a cyclic difference on a lattice

For a fixed-point-free action of prime order, the norm vanishes. Thus
the cyclic description of first cohomology is the full coinvariant
quotient. Compute its order by the product formula at a primitive root,
without assuming an integral basis over a cyclotomic ring.
-/

namespace TauTrack.Corners.InertTwists.Capitulation

variable {M : Type} [AddCommGroup M] {p : ℕ} [hp : Fact p.Prime]
  (s : Module.End ℤ M)

abbrev Difference := LinearMap.range (1 - s)

omit hp in
theorem norm_zero (h : s ^ p = 1) (hf : ∀ x, s x = x → x = 0) :
    ∑ i ∈ range p, s ^ i = 0 := by
  apply LinearMap.ext
  intro x
  apply hf
  have hmul := mul_geom_sum s p
  rw [h, sub_self, sub_mul, one_mul, sub_eq_zero] at hmul
  exact DFunLike.congr_fun hmul x

private theorem product_congruence (p : ℕ) [hp : Fact p.Prime] :
    cyclotomic p ℤ ∣ (∏ i ∈ range (p-1), (1 - X ^ (i+1))) - (p : ℤ[X]) := by
  obtain _ | n := p
  · exact (hp.out.ne_zero rfl).elim
  have hr := Complex.isPrimitiveRoot_exp (n+1) (by omega)
  rw [cyclotomic_eq_minpoly hr (by omega)]
  apply minpoly.isIntegrallyClosed_dvd (hr.isIntegral (by omega))
  rw [map_sub, map_prod, aeval_natCast, Nat.add_sub_cancel]
  simp only [map_sub, map_one, map_pow, aeval_X]
  rw [hr.prod_one_sub_pow_eq_order, Nat.cast_add, Nat.cast_one, sub_self]

omit hp in
theorem quotient_killed (h : s ^ p = 1) (hf : ∀ x, s x = x → x = 0) :
    ∀ x : M ⧸ Difference s, p • x = 0 := by
  intro x
  obtain ⟨y, rfl⟩ := (Difference s).mkQ_surjective x
  have ht (i : ℕ) : (Difference s).mkQ ((s ^ i) y) = (Difference s).mkQ y := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨u, hu⟩ := one_sub_dvd_one_sub_pow s i
    exact ⟨-(u y), by rw [map_neg, ← mul_apply_eq_comp, ← hu]; simp⟩
  have hz := DFunLike.congr_fun (norm_zero s h hf) y
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at hz
  have he := congrArg (Difference s).mkQ hz
  simpa only [map_sum, ht, sum_const, card_range, map_zero] using he

private theorem det_dvd (i : ℕ) :
    (LinearMap.det (1-s)).natAbs ∣ (LinearMap.det (1-s^i)).natAbs := by
  obtain ⟨u,hu⟩ := one_sub_dvd_one_sub_pow s i
  rw [hu, map_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

variable [Module.Free ℤ M] [Module.Finite ℤ M]

theorem index_power (h : s ^ p = 1) (hf : ∀ x, s x = x → x = 0) :
    Nat.card (M ⧸ Difference s) ^ (p-1) = p ^ finrank ℤ M := by
  have hi : Function.Injective ⇑(1-s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hf x (sub_eq_zero.mp hx).symm
  have hc : Nat.card (M ⧸ Difference s) = (LinearMap.det (1-s)).natAbs :=
    (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (1-s) hi)).symm
  have hd (i : ℕ) (hi : i ∈ range (p-1)) :
      (LinearMap.det (1-s^(i+1))).natAbs = (LinearMap.det (1-s)).natAbs := by
    have hcop : (i+1).Coprime p := by
      rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by simp at hi; omega)
    obtain ⟨k,hk⟩ := exists_pow_eq_self_of_coprime
      (hcop.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h))
    apply Nat.dvd_antisymm _ (det_dvd s _)
    simpa only [hk] using det_dvd (s^(i+1)) k
  have he : aeval s (cyclotomic p ℤ) = 0 := by
    simp only [cyclotomic_prime, map_sum, map_pow, aeval_X, norm_zero s h hf]
  have eq : aeval s (∏ i ∈ range (p-1), (1 - X ^ (i+1) : ℤ[X])) = (p : Module.End ℤ M) := by
    obtain ⟨u,hu⟩ := product_congruence p
    have hu' := congrArg (aeval s) hu
    rw [map_sub, aeval_natCast, map_mul, he, zero_mul, sub_eq_zero] at hu'
    exact hu'
  have detProd (t : Finset ℕ) (ht : t ⊆ range (p-1)) :
      (LinearMap.det (aeval s (∏ i ∈ t, (1 - X ^ (i+1) : ℤ[X])))).natAbs =
        (LinearMap.det (1-s)).natAbs ^ t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [insert_subset_iff] at ht
      rw [prod_insert ha, map_mul, map_sub, map_one, map_pow, aeval_X, map_mul,
        Int.natAbs_mul, hd _ ht.1, ih ht.2, card_insert_of_notMem ha, pow_succ']
  have hd' := detProd _ (Finset.Subset.refl _)
  rw [eq, card_range] at hd'
  have hn : (p : Module.End ℤ M) = (p : ℤ) • (1 : Module.End ℤ M) := by simp
  rw [hc, ← hd', hn, LinearMap.det_smul, map_one, mul_one, Int.natAbs_pow, Int.natAbs_natCast]

private theorem basisEquiv (p : ℕ) [Fact p.Prime] (Q : Type) [AddCommGroup Q]
    [Module (ZMod p) Q] [Module.Finite (ZMod p) Q] :
    Nonempty (Q ≃+ (Fin (finrank (ZMod p) Q) → ZMod p)) :=
  ⟨(Module.finBasis (ZMod p) Q).equivFun.toAddEquiv⟩

theorem quotient_structure (h : s ^ p = 1) (hf : ∀ x, s x = x → x = 0) :
    ∃ r : ℕ, finrank ℤ M = r * (p-1) ∧
      Nonempty ((M ⧸ Difference s) ≃+ (Fin r → ZMod p)) := by
  let Q := M ⧸ Difference s
  have hc := index_power s h hf
  have hp' := hp.out.one_lt
  have : Finite Q := Nat.finite_of_card_ne_zero (by
    change Nat.card (M ⧸ Difference s) ≠ 0
    intro he
    rw [he, zero_pow (by omega)] at hc
    exact (pow_ne_zero _ hp.out.ne_zero) hc.symm)
  let inst : Module (ZMod p) Q := AddCommGroup.zmodModule (quotient_killed s h hf)
  have fin : Module.Finite (ZMod p) Q := Module.Finite.of_finite
  refine ⟨finrank (ZMod p) Q, ?_, @basisEquiv p hp Q _ inst fin⟩
  apply Nat.pow_right_injective hp.out.two_le
  change p ^ finrank ℤ M = p ^ (finrank (ZMod p) Q * (p-1))
  have hc' := @Module.natCard_eq_pow_finrank (ZMod p) Q _ _ inst fin
  rw [Nat.card_zmod] at hc'
  rw [← hc, pow_mul, ← hc']

end TauTrack.Corners.InertTwists.Capitulation
