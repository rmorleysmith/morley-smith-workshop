/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.IntegralClosure

/-!
# Odd-order class group criterion for `Cl(K)[2] = ⊥`

For cubic 2-division fields of odd class number (e.g. `h = 3` at `307a1`, `307c1`, `307d1`,
all with discriminant `−1228` and Minkowski bound `< 10`), computing the exact class number is
unnecessary for 2-descent: the 2-Selmer bound `card_selmerGroupA` depends only on
`Nat.card (powMonoidHom 2 : ClassGroup B →* ClassGroup B).ker = 1`.

* `classGroup_pow_eq_one_of_isPrincipal_pow_of_norm_le_of_isPrime`: if every prime ideal `𝔭`
  of `𝓞 K` with `absNorm 𝔭 ≤ M K` has `𝔭^k` principal, then `C^k = 1` for every `C ∈ Cl(K)`.
* `card_ker_powMonoidHom_two_eq_one_of_odd_pow_eq_one`: if `Odd k` and `∀ c : G, c ^ k = 1`,
  then `Nat.card (powMonoidHom 2 : G →* G).ker = 1`.
* `card_ker_powMonoidHom_two_integralClosure_eq_one`: transfers the `C^k = 1` criterion from
  `𝓞 L` to `integralClosure (𝓞 K) L` (`WeierstrassCurve.Affine.ringOfIntegersFactor`),
  yielding `Nat.card (powMonoidHom 2 : ClassGroup B →* ClassGroup B).ker = 1` directly.
-/

open NumberField Ideal
open scoped NumberField nonZeroDivisors

namespace TauTrack.PrimeLevel

/-- If `I : Ideal R` is principal, then `Ideal.map e I` is principal for any ring equivalence `e`. -/
private theorem isPrincipal_map_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} (hI : Submodule.IsPrincipal I) :
    Submodule.IsPrincipal (Ideal.map e.toRingHom I) := by
  obtain ⟨a, ha⟩ := hI
  refine ⟨⟨e a, ?_⟩⟩
  rw [ha, Ideal.map_span, Set.image_singleton]
  rfl

private theorem isPrincipal_multiset_prod {R : Type*} [CommRing R] (s : Multiset (Ideal R))
    (hs : ∀ J ∈ s, Submodule.IsPrincipal J) : Submodule.IsPrincipal s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    exact ⟨⟨1, by simp [Ideal.one_eq_top]⟩⟩
  | cons a s ih =>
    rw [Multiset.prod_cons]
    obtain ⟨x, hx⟩ := hs a (Multiset.mem_cons_self a s)
    obtain ⟨y, hy⟩ := ih fun J hJ ↦ hs J (Multiset.mem_cons_of_mem hJ)
    exact ⟨⟨x * y, by rw [hx, hy, Ideal.span_singleton_mul_span_singleton]⟩⟩

/-- If every prime ideal `I` of `𝓞 K` with `absNorm I` below the Minkowski bound has principal
`k`-th power `I ^ k`, then `C ^ k = 1` for every class `C : ClassGroup (𝓞 K)`. -/
theorem classGroup_pow_eq_one_of_isPrincipal_pow_of_norm_le_of_isPrime
    {K : Type*} [Field K] [NumberField K] (k : ℕ)
    (h : ∀ ⦃I : (Ideal (𝓞 K))⁰⦄, (I : Ideal (𝓞 K)).IsPrime →
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
        (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
            Real.sqrt |(NumberField.discr K : ℝ)|) →
      Submodule.IsPrincipal ((I : Ideal (𝓞 K)) ^ k))
    (C : ClassGroup (𝓞 K)) : C ^ k = 1 := by
  obtain ⟨I, rfl, hI⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  rw [← map_pow, ClassGroup.mk0_eq_one_iff]
  have hfac : (I : Ideal (𝓞 K)) =
      (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).prod :=
    (Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)).symm
  have hpow : ((I ^ k : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      ((UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).map (· ^ k)).prod := by
    change (I : Ideal (𝓞 K)) ^ k = _
    conv_lhs => rw [hfac]
    rw [Multiset.prod_map_pow, Multiset.map_id']
  rw [hpow]
  refine isPrincipal_multiset_prod _ fun L hL ↦ ?_
  obtain ⟨J, hJ, rfl⟩ := Multiset.mem_map.mp hL
  by_cases hJ0 : J = 0
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [pow_zero]
      exact ⟨⟨1, by simp [Ideal.one_eq_top]⟩⟩
    · rw [hJ0, zero_pow hk]
      exact ⟨⟨0, by simp⟩⟩
  · let J' : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩
    have hJprime : (J' : Ideal (𝓞 K)).IsPrime :=
      ((Ideal.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hJ).1
    have hJle : (Ideal.absNorm (J' : Ideal (𝓞 K)) : ℝ) ≤
        (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
            Real.sqrt |(NumberField.discr K : ℝ)|) := by
      refine (Nat.cast_le.mpr <| Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) <|
        Ideal.absNorm_dvd_absNorm_of_le <| Ideal.le_of_dvd <|
          UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hJ).trans hI
    exact h hJprime hJle

/-- In any commutative group where every element satisfies `c ^ k = 1` for odd `k`,
the 2-torsion subgroup `(powMonoidHom 2).ker` is trivial (`Nat.card = 1`). -/
theorem card_ker_powMonoidHom_two_eq_one_of_odd_pow_eq_one {G : Type*} [CommGroup G]
    {k : ℕ} (hk : Odd k) (hpow : ∀ c : G, c ^ k = 1) :
    Nat.card (powMonoidHom (α := G) 2).ker = 1 := by
  have hbot : (powMonoidHom (α := G) 2).ker = ⊥ := by
    ext c
    simp only [MonoidHom.mem_ker, powMonoidHom_apply, Subgroup.mem_bot]
    refine ⟨fun hc2 ↦ ?_, fun h ↦ by simp [h]⟩
    obtain ⟨m, rfl⟩ := hk
    have h1 := hpow c
    rw [pow_add, pow_mul, hc2, one_pow, one_mul, pow_one] at h1
    exact h1
  rw [hbot]
  exact Nat.card_unique

/-- Transfers `∀ C : ClassGroup (𝓞 L), C ^ k = 1` to `integralClosure (𝓞 K) L`
(`WeierstrassCurve.Affine.ringOfIntegersFactor`), yielding trivial 2-torsion
`Nat.card (powMonoidHom 2).ker = 1` whenever `Odd k`. -/
theorem card_ker_powMonoidHom_two_integralClosure_eq_one (K L : Type*) [Field K] [Field L]
    [Algebra K L] [NumberField K] [NumberField L] {k : ℕ} (hk : Odd k)
    (hpow : ∀ C : ClassGroup (𝓞 L), C ^ k = 1) :
    Nat.card (powMonoidHom (α := ClassGroup (integralClosure (𝓞 K) L)) 2).ker = 1 := by
  have : IsDedekindDomain (integralClosure (𝓞 K) L) :=
    IsIntegralClosure.isDedekindDomain (𝓞 K) K L (integralClosure (𝓞 K) L)
  refine card_ker_powMonoidHom_two_eq_one_of_odd_pow_eq_one hk fun C ↦ ?_
  let e : integralClosure (𝓞 K) L ≃+* 𝓞 L :=
    (IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)).toRingEquiv
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  rw [← map_pow, ClassGroup.mk0_eq_one_iff]
  have hI0 : (I : Ideal (integralClosure (𝓞 K) L)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ e.symm_apply_apply x
  have heI0 : Ideal.map e.toRingHom (I : Ideal (integralClosure (𝓞 K) L)) ≠ 0 := by
    intro h0
    apply hI0
    have hback := congrArg (Ideal.map e.symm.toRingHom) h0
    rw [Ideal.map_map, hid, Ideal.map_id, Ideal.zero_eq_bot, Ideal.map_bot] at hback
    exact hback
  let I' : (Ideal (𝓞 L))⁰ := ⟨Ideal.map e.toRingHom (I : Ideal _), mem_nonZeroDivisors_of_ne_zero heI0⟩
  have hpr' : Submodule.IsPrincipal ((I' : Ideal (𝓞 L)) ^ k) := by
    have h1 := hpow (ClassGroup.mk0 I')
    rw [← map_pow, ClassGroup.mk0_eq_one_iff] at h1
    exact h1
  have hmap_pow : Ideal.map e.symm.toRingHom ((I' : Ideal (𝓞 L)) ^ k) =
      ((I ^ k : (Ideal (integralClosure (𝓞 K) L))⁰) : Ideal _) := by
    change Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom (I : Ideal _) ^ k) = (I : Ideal _) ^ k
    rw [← Ideal.map_pow, Ideal.map_map, hid, Ideal.map_id]
  rw [← hmap_pow]
  exact isPrincipal_map_of_ringEquiv e.symm hpr'

end TauTrack.PrimeLevel
