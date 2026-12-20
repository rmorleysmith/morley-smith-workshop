/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RootFrobenius
public import TauTrack.HeegnerBridge.SystemConj

/-!
# The level ideal acts on the twisting root

The ideal defining the Fricke translate has norm N. Its Artin symbol
is arithmetic Frobenius, so Euler's criterion and reciprocity determine
its action on √(−q). Taking the inverse in the other CM convention
does not change this quadratic character.
-/

@[expose] public section

open NumberField IsDedekindDomain Polynomial
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Kolyvagin TauTrack.HeegnerBridge

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {K : Type} [Field K] [NumberField K] {N q : ℕ} [hN : Fact N.Prime] [hq : Fact q.Prime]

theorem artin_cls'_neg (hK : Module.finrank ℚ K = 2) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f) (h4 : q % 4 = 3) (h2 : N ≠ 2)
    (hi : ¬ IsSquare (N : ZMod q)) {α : SeparableClosure K} (ha : α ∈ ringClassFieldOf K f)
    (hs : α^2 = -(q : SeparableClosure K)) :
    ringClassArtinEquiv (intAddMulOrder K f) (H.cls' hK f hNf)
      (⟨α, ha⟩ : ringClassFieldOf K f) = -(⟨α, ha⟩ : ringClassFieldOf K f) := by
  let L := ringClassFieldOf K f
  let x : L := ⟨α, ha⟩
  have hx : x ^ 2 = -(q : L) := by
    apply L.val.injective
    rw [map_pow, map_neg, map_natCast]
    exact hs
  let y : 𝓞 L := ⟨x, ⟨X ^ 2 + C (q : ℤ), Polynomial.monic_X_pow_add_C (q : ℤ) two_ne_zero,
    by simp [hx]⟩⟩
  have hy : y ^ 2 = -(q : 𝓞 L) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_neg, map_natCast]
    exact hx
  let σ := ringClassArtinEquiv (intAddMulOrder K f) (H.cls' hK f hNf)
  have hp : H.𝔫'.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [H.absNorm_𝔫']; exact hN.out)
  have hn : H.𝔫' ≠ ⊥ := by
    intro he
    have := H.absNorm_𝔫'
    rw [he, Ideal.absNorm_bot] at this
    exact hN.out.ne_zero this.symm
  obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (H.𝔫'.primesOver (𝓞 L)))
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver H.𝔫' := hQ.2
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hn Q
  have hM : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQne inferInstance
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have : Q.LiesOver (H.primeTo' hK f hNf : Ideal (𝓞 K)) := hQ.2
  have hσ : IsArithFrobAt (𝓞 K) σ Q :=
    isArithFrobAt_ringClassArtinEquiv_picClass _ (H.primeTo' hK f hNf) Q
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = N := by
    rw [(Q.over_def H.𝔫').symm, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, H.absNorm_𝔫']
  have : CharP (𝓞 L ⧸ Q) N := (CharP.charP_iff_prime_eq_zero hN.out).mpr (by
    change Ideal.Quotient.mk Q (N : 𝓞 L) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← map_natCast (algebraMap (𝓞 K) (𝓞 L)),
      ← Ideal.mem_comap, ← Ideal.under, ← Q.over_def H.𝔫']
    simpa only [H.absNorm_𝔫'] using Ideal.absNorm_mem H.𝔫')
  let z := Ideal.Quotient.mk Q y
  have hz : z ^ 2 = -(q : 𝓞 L ⧸ Q) := by
    rw [← map_pow, hy, map_neg, map_natCast]
  have hfrob : Ideal.Quotient.mk Q (σ • y) = -z := by
    have hpow := root_pow_neg_prime h4 h2 hz
    rw [(legendreSym.eq_neg_one_iff' q).mpr hi, Int.cast_neg, Int.cast_one, neg_one_mul] at hpow
    have hmem := hσ y
    rw [hcard, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow] at hmem
    exact hmem.trans hpow
  have hpm : σ x = x ∨ σ x = -x := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hx, map_neg, map_natCast])
  rcases hpm with h | h
  · have hfix : σ • y = y := by
      apply RingOfIntegers.coe_injective
      rw [NumberField.algebraMap_smul_eq_apply]
      exact h
    rw [hfix] at hfrob
    have h2z : (2 : 𝓞 L ⧸ Q) * z = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hfrob
    have hn2 : (2 : 𝓞 L ⧸ Q) ≠ 0 := by
      norm_cast
      exact fun h => h2 ((Nat.prime_dvd_prime_iff_eq hN.out Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff (𝓞 L ⧸ Q) N 2).mp h))
    have hz0 := (mul_eq_zero.mp h2z).resolve_left hn2
    rw [hz0, zero_pow two_ne_zero, eq_comm, neg_eq_zero] at hz
    have hNq := (Nat.prime_dvd_prime_iff_eq hN.out hq.out).mp
      ((CharP.cast_eq_zero_iff (𝓞 L ⧸ Q) N q).mp hz)
    exact (hi (by rw [hNq, ZMod.natCast_self]; exact IsSquare.zero)).elim
  · exact h

theorem artin_star_cls'_neg [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (H : HeegnerPrime K N) (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f) (h4 : q % 4 = 3) (h2 : N ≠ 2)
    (hi : ¬ IsSquare (N : ZMod q)) {α : SeparableClosure K} (ha : α ∈ ringClassFieldOf K f)
    (hs : α^2 = -(q : SeparableClosure K)) :
    ringClassArtinEquiv (intAddMulOrder K f) (starPreimage hK ψ f (H.cls' hK f hNf))
      (⟨α, ha⟩ : ringClassFieldOf K f) = -(⟨α, ha⟩ : ringClassFieldOf K f) := by
  have h := artin_cls'_neg hK H f hNf h4 h2 hi ha hs
  unfold starPreimage
  split
  · exact h
  · rw [map_inv]
    apply (ringClassArtinEquiv (intAddMulOrder K f) (H.cls' hK f hNf)).injective
    rw [map_neg, h, neg_neg]
    exact AlgEquiv.apply_symm_apply _ _

end TauTrack.Corners.InertTwists
