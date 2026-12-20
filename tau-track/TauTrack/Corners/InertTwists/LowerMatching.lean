/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SingletonInput

/-!
# The lower divisibility and a finite sufficient criterion for strong BSD

At primes of the half-amplitude use one strict primitive singleton.
Elsewhere ordinary bottom nondivision suffices. Only primes of the
initial nonzero trace coordinate need to be considered in this second step.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge

def FirstDerivatives (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (A : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ∣ (A/2).natAbs →
    SingletonInput N q E W p ((A/2).natAbs.factorization p)

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

theorem FirstDerivatives.lower (S : FirstDerivatives N q E W A) (h : LocalFamily q W A) :
    predicted A ∣ selmerSize W (A/2).natAbs := by
  have hn : (A/2).natAbs ≠ 0 := by have := h.mod_four; omega
  have ho : Odd (A/2).natAbs := by rw [Nat.odd_iff]; have := h.mod_four; omega
  have : NeZero (A/2).natAbs := ⟨hn⟩
  have hf := W.finite_selmerGroup_place (A/2).natAbs (placeEmb (K := ℚ))
  have hs : selmerSize W (A/2).natAbs ≠ 0 := Nat.card_pos.ne'
  rw [← Nat.factorization_prime_le_iff_dvd (show predicted A ≠ 0 from pow_ne_zero 2 hn) hs]
  intro p hp
  rw [predicted_valuation]
  by_cases hd : p ∣ (A/2).natAbs
  · have h2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
    let : Fact p.Prime := ⟨hp⟩
    have hl := (S p h2 hd).lower h
    apply (hp.pow_dvd_iff_le_factorization hs).mp
    refine hl.trans ?_
    rw [selmerSize_eq h.points ((hp.odd_of_ne_two h2).pow), selmerSize_eq h.points ho]
    apply AddSubgroup.card_dvd_of_le
    intro x hx
    rw [AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_of_nsmul_eq_zero hx).trans (Nat.ordProj_dvd _ p))
  rw [Nat.factorization_eq_zero_of_not_dvd hd, mul_zero]
  exact Nat.zero_le _

theorem TraceResult.strong_of_singletons (H : TraceResult N q E W A)
    (S : FirstDerivatives N q E W A) {z : ℤ} (hz : z ∈ traceLattice N q E W) (hn : z ≠ 0)
    (hex : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ z.natAbs → ¬ p ∣ (A/2).natAbs →
      TraceWitness N q E W p) :
    2*(A/2) ∈ traceLattice N q E W ∧ FormalConjectures.StrongBSD W.toAffine ∧
      ∀ d : SiegelMetaplecticBSDDatum W, d.MatchesTateBSD := by
  have hr : 2*(A/2) ∈ traceLattice N q E W := by
    rw [← H.two_suffices, H.finite_trace_test hz hn]
    intro p hp h2 hd
    by_cases ht : p ∣ (A/2).natAbs
    · let : Fact p.Prime := ⟨hp⟩
      exact (S p h2 ht).trace
    rw [testOrder, Nat.factorization_eq_zero_of_not_dvd ht, zero_add, pow_one] at hd ⊢
    exact hex p hp h2 hd ht
  have hbsd := (H.gross_level hr).2.2.mpr (S.lower H.toLocalFamily)
  exact ⟨hr,hbsd,fun d => (matches_iff_strong d).mpr hbsd⟩

end TauTrack.Corners.InertTwists
