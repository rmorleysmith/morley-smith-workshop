/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.System

/-!
# The product of the two level primes

Distinct CM classes force distinct ideals. Both have norm N, so their
product divides (N) with equal norm.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField
open scoped NumberField

noncomputable section

namespace TauTrack.Corners.InertTwists


theorem level_product {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {N : ℕ} [Fact N.Prime] (H : HeegnerPrime K N) {f : ℕ} [NeZero f] {hNf : ¬ N ∣ f}
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) :
    H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)} := by
  have hN := (Fact.out : N.Prime)
  have he : H.𝔫 ≠ H.𝔫' := by
    intro he
    apply hnd
    unfold HeegnerPrime.cls HeegnerPrime.cls'
    exact congrArg (intAddMulOrder K f).picClass (Subtype.ext he)
  have hm (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = N) : I.IsMaximal := by
    have hp := Ideal.isPrime_of_irreducible_absNorm (I := I)
      (by rw [hI]; exact hN)
    exact hp.isMaximal (by rw [Ne, ← Ideal.absNorm_eq_zero_iff, hI]; exact hN.ne_zero)
  have : H.𝔫.IsMaximal := hm _ H.absNorm_𝔫
  have : H.𝔫'.IsMaximal := hm _ H.absNorm_𝔫'
  have hd : H.𝔫 * H.𝔫' ∣ Ideal.span {(N : 𝓞 K)} := by
    rw [Ideal.dvd_iff_le, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal he)]
    exact le_inf (by simpa only [H.absNorm_𝔫] using Ideal.span_singleton_absNorm_le H.𝔫)
      (by simpa only [H.absNorm_𝔫'] using Ideal.span_singleton_absNorm_le H.𝔫')
  obtain ⟨I,hI⟩ := hd
  have hn := Ideal.absNorm_span_natCast (S := 𝓞 K) N
  rw [hI, map_mul, map_mul, H.absNorm_𝔫, H.absNorm_𝔫', RingOfIntegers.rank, hK, sq] at hn
  have h1 : Ideal.absNorm I = 1 :=
    mul_left_cancel₀ (mul_ne_zero hN.ne_zero hN.ne_zero) (hn.trans (mul_one _).symm)
  rw [hI, Ideal.absNorm_eq_one_iff.mp h1, Ideal.mul_top]

end TauTrack.Corners.InertTwists
