module

public import TauTrack.Unramified.FiniteField
public import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Additive Hilbert 90 on the graded pieces of an unramified extension

For a finite unramified Galois extension `L / K` of nonarchimedean local fields with Frobenius
`σ` and degree `n`, an element `x` of `𝓂[L] ^ k` whose trace `∑ i < n, σ^i x` lies in
`𝓂[L] ^ (k + 1)` is congruent modulo `𝓂[L] ^ (k + 1)` to `σ y - y` for some `y ∈ 𝓂[L] ^ k`.

A uniformiser of `K` is a uniformiser of `L` fixed by `σ`, so that the statement reduces to the
residue field, where `σ` is the `q`-power map with `q` the cardinality of the residue field of
`K`, and the residue field of `L` has `q ^ n` elements
(`TauTrack.Unramified.exists_pow_sub_eq_of_sum_pow_eq_zero`).

## Main results

* `TauTrack.Unramified.residue_frobeniusAlgEquiv_pow_smul`: `σ^i` is the `q ^ i`-power map on the
  residue field.
* `TauTrack.Unramified.exists_frobenius_smul_sub_mem`: the statement above.
-/

@[expose] public section

namespace TauTrack.Unramified

open ValuativeRel TauCeti IsLocalRing Finset

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L]

/-- The Frobenius of an unramified extension is the `q`-power map on the residue field. -/
theorem residue_frobeniusAlgEquiv_smul (u : 𝒪[L]) :
    residue 𝒪[L] (frobeniusAlgEquiv (K := K) (L := L) • u) = residue 𝒪[L] u ^ Nat.card 𝓀[K] := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  refine (Valuation.mem_maximalIdeal_iff (v := valuation L)).2 ?_
  exact valuation_frobeniusAlgEquiv_sub_pow (K := K) (L := L) u

/-- The `i`-th power of the Frobenius of an unramified extension is the `q ^ i`-power map on the
residue field. -/
theorem residue_frobeniusAlgEquiv_pow_smul (i : ℕ) (u : 𝒪[L]) :
    residue 𝒪[L] ((frobeniusAlgEquiv (K := K) (L := L) ^ i) • u) =
      residue 𝒪[L] u ^ Nat.card 𝓀[K] ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_smul, residue_frobeniusAlgEquiv_smul, ih, pow_succ, pow_mul]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [IsGalois K L] [IsUnramified K L] in
/-- An automorphism of `L / K` fixes the image of an integer of `K`. -/
theorem smul_algebraMap_integer (τ : L ≃ₐ[K] L) (a : 𝒪[K]) :
    τ • algebraMap 𝒪[K] 𝒪[L] a = algebraMap 𝒪[K] 𝒪[L] a := by
  apply Subtype.ext
  rw [AlgEquiv.coe_smul_integerRing]
  exact τ.commutes (a : K)

/-- **Additive Hilbert 90 on the graded pieces of an unramified extension.** For the Frobenius
`σ` of a finite unramified Galois extension `L / K` of degree `n`, an element `x ∈ 𝓂[L] ^ k`
with `∑ i < n, σ^i x ∈ 𝓂[L] ^ (k + 1)` is congruent to `σ y - y` modulo `𝓂[L] ^ (k + 1)` for some
`y ∈ 𝓂[L] ^ k`. -/
theorem exists_frobenius_smul_sub_mem (k : ℕ) {x : 𝒪[L]} (hx : x ∈ 𝓂[L] ^ k)
    (htr : ∑ i ∈ range (Module.finrank K L), (frobeniusAlgEquiv (K := K) (L := L) ^ i) • x ∈
      𝓂[L] ^ (k + 1)) :
    ∃ y ∈ 𝓂[L] ^ k, x - (frobeniusAlgEquiv (K := K) (L := L) • y - y) ∈ 𝓂[L] ^ (k + 1) := by
  set σ := frobeniusAlgEquiv (K := K) (L := L) with hσ
  set q := Nat.card 𝓀[K] with hq
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  set ϖL : 𝒪[L] := algebraMap 𝒪[K] 𝒪[L] ϖ with hϖL
  have hϖLirr : Irreducible ϖL := IsUnramified.irreducible_algebraMap (K := K) (L := L) hϖ
  have hm : 𝓂[L] = Ideal.span {ϖL} := hϖLirr.maximalIdeal_eq
  have hϖL0 : ϖL ≠ 0 := hϖLirr.ne_zero
  have hfix : ∀ τ : L ≃ₐ[K] L, τ • ϖL = ϖL := fun τ => smul_algebraMap_integer τ ϖ
  rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
  obtain ⟨u, rfl⟩ := hx
  -- the trace of `u` vanishes in the residue field
  have htr' : ∑ i ∈ range (Module.finrank K L), (σ ^ i) • u ∈ 𝓂[L] := by
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at htr
    obtain ⟨c, hc⟩ := htr
    have h1 : ∑ i ∈ range (Module.finrank K L), (σ ^ i) • (u * ϖL ^ k) =
        (∑ i ∈ range (Module.finrank K L), (σ ^ i) • u) * ϖL ^ k := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_mul', smul_pow', hfix]
    rw [h1, pow_succ, ← mul_assoc, mul_right_comm] at hc
    have h2 := mul_right_cancel₀ (pow_ne_zero k hϖL0) hc
    rw [hm, Ideal.mem_span_singleton']
    exact ⟨c, h2⟩
  have hres : ∑ i ∈ range (Module.finrank K L), residue 𝒪[L] u ^ q ^ i = 0 := by
    have h := (residue_eq_zero_iff _).2 htr'
    rw [map_sum] at h
    rw [← h]
    exact sum_congr rfl fun i _ => (residue_frobeniusAlgEquiv_pow_smul i u).symm
  -- additivity of the `q`-power map on the residue field
  have hadd : ∀ a b : 𝓀[L], (a + b) ^ q = a ^ q + b ^ q := by
    intro a b
    obtain ⟨a, rfl⟩ := residue_surjective a
    obtain ⟨b, rfl⟩ := residue_surjective b
    rw [← map_add, ← residue_frobeniusAlgEquiv_smul, ← residue_frobeniusAlgEquiv_smul,
      ← residue_frobeniusAlgEquiv_smul, smul_add, map_add]
  have hcard : Nat.card 𝓀[L] = q ^ Module.finrank K L := by
    rw [← IsUnramified.inertiaDegree_eq_finrank (K := K) (L := L), inertiaDegree_def]
    exact Module.natCard_eq_pow_finrank
  obtain ⟨v, hv⟩ := exists_pow_sub_eq_of_sum_pow_eq_zero q (Module.finrank K L) hadd hcard hres
  obtain ⟨v, rfl⟩ := residue_surjective v
  refine ⟨v * ϖL ^ k, ?_, ?_⟩
  · rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨v, rfl⟩
  · have h3 : u - (σ • v - v) ∈ 𝓂[L] := by
      rw [← residue_eq_zero_iff, map_sub, map_sub, residue_frobeniusAlgEquiv_smul, hv, sub_self]
    rw [hm, Ideal.mem_span_singleton'] at h3
    obtain ⟨c, hc⟩ := h3
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    refine ⟨c, ?_⟩
    rw [smul_mul', smul_pow', hfix, pow_succ, ← mul_assoc, mul_right_comm, hc]
    ring

end TauTrack.Unramified
