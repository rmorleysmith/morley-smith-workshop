/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FamilyFactors

/-!
# Strong BSD as a family of finite Selmer calculations

The test uses a single depth for each odd prime, including primes away
from the predicted order. No global bound on the support is assumed.
-/

@[expose] public section

open TauTrack.BSDBridge WeierstrassCurve TauCeti TauTrack.Corners.ShaAmplitude

namespace TauTrack.Corners.InertTwists

def predicted (A : ℤ) : ℕ := (A / 2).natAbs ^ 2

theorem predicted_valuation (A : ℤ) (ℓ : ℕ) :
    (predicted A).factorization ℓ = 2 * (A / 2).natAbs.factorization ℓ := by
  rw [predicted, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

structure FamilyData (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) : Prop
    extends PrimeTwistBSD W A, ArithmeticFactors W where
  mod_four : A % 4 = 2

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}

theorem FamilyData.odd (h : FamilyData W A) : Odd (predicted A) := by
  have ha := h.mod_four
  exact (show Odd (A / 2).natAbs by rw [Nat.odd_iff]; omega).pow

theorem FamilyData.strong_iff_card (h : FamilyData W A) :
    FormalConjectures.StrongBSD W.toAffine ↔ Nat.card W.sha = predicted A := by
  have ha := h.mod_four
  have he : ((predicted A : ℕ) : ℝ) = (A : ℝ)^2 / 4 := by
    have ht : (A : ℝ) = 2 * ((A / 2 : ℤ) : ℝ) := by
      exact_mod_cast (show A = 2 * (A / 2) by omega)
    unfold predicted
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    linear_combination -((A : ℝ) + 2 * ((A / 2 : ℤ) : ℝ)) / 4 * ht
  rw [h.strong_iff, h.quotient, ← he, Nat.cast_inj]

theorem FamilyData.upper (h : FamilyData W A)
    (hb : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      selmerSize W (testOrder (predicted A) ℓ) ∣ ℓ ^ (predicted A).factorization ℓ) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A :=
  sha_bound h.points h.sha_two h.odd hb

theorem FamilyData.strong_iff_selmer (h : FamilyData W A) :
    FormalConjectures.StrongBSD W.toAffine ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
        selmerSize W (testOrder (predicted A) ℓ) = ℓ ^ (predicted A).factorization ℓ :=
  h.strong_iff_card.trans (sha_card_iff_selmer h.points h.sha_two h.odd)

/-- Once the upper bounds are supplied, lower bounds are needed only at
the finitely many prime divisors of the half-amplitude. -/
theorem FamilyData.strong_iff_lower (h : FamilyData W A)
    (hb : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      selmerSize W (testOrder (predicted A) ℓ) ∣ ℓ ^ (predicted A).factorization ℓ) :
    FormalConjectures.StrongBSD W.toAffine ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (A / 2).natAbs →
        ℓ ^ (predicted A).factorization ℓ ∣ selmerSize W (testOrder (predicted A) ℓ) := by
  rw [h.strong_iff_selmer]
  refine ⟨fun he ℓ hp h2 _ ↦ (he ℓ hp h2).symm.dvd, ?_⟩
  intro hl ℓ hp h2
  apply Nat.dvd_antisymm (hb ℓ hp h2)
  by_cases hd : ℓ ∣ (A / 2).natAbs
  · exact hl ℓ hp h2 hd
  rw [predicted_valuation, Nat.factorization_eq_zero_of_not_dvd hd, mul_zero, pow_zero]
  exact one_dvd _

variable {q : ℕ} [hq : Fact q.Prime] {t n : ℤ}

section At17

open TauTrack.BSDLadder.Level17 TauTrack.Corners.ShaAmplitude.Level17

theorem odd_twist17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    FamilyData (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E17Q ht
  exact ⟨prime_twist17 h4 hi h, arithmetic17 h4 hi h,
    amp17_mod_four h4 hi⟩

end At17

section At73

open TauTrack.Level73 TauTrack.Corners.ShaAmplitude.Level73

theorem odd_twist73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    FamilyData (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E73Q ht
  exact ⟨prime_twist73 h4 hi h,
    arithmetic_ns (k := -1) (p := 73) (by decide) (by decide) h4 (by simpa using hi) h,
    amp73_mod_four h4 hi⟩

end At73

section At89

open TauTrack.Level89 TauTrack.Corners.ShaAmplitude.Level89

theorem odd_twist89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    FamilyData (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E89Q ht
  exact ⟨prime_twist89 h4 hi h,
    arithmetic_ns (k := 1) (p := 89) (by decide) (by decide) h4 (by simpa using hi) h,
    amp89_mod_four h4 hi⟩

end At89

section At113

open TauTrack.Level113 TauTrack.Corners.ShaAmplitude.Level113

theorem odd_twist113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    FamilyData (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E113Q ht
  exact ⟨prime_twist113 h4 hi h,
    arithmetic_ns (k := -2) (p := 113) (by decide) (by decide) h4 (by simpa using hi) h,
    amp113_mod_four h4 hi⟩

end At113

end TauTrack.Corners.InertTwists
