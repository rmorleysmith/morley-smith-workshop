/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LinearSelmer
public import TauTrack.Corners.InertTwists.LocalWitness

/-!
# Sharp primary comparisons from local nondivision

Once a witness exists at depth m+1 the entire rational p-primary
component is visible at depth m. Equality in the order bound
transports paired factors from the quadratic structure theorem.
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

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge

theorem TraceWitness.primary_layer (hw : TraceWitness N q E W (p^(m+1)))
    (h : LocalFamily q W A) (h2 : p ≠ 2) (hn : m ≤ n) :
    AddSubgroup.torsionBy W.sha (p^n : ℕ) = AddCommGroup.primaryComponent W.sha p := by
  ext x
  rw [AddSubgroup.torsionBy.nsmul_iff, AddCommGroup.mem_primaryComponent]
  refine ⟨fun hx => ⟨n,hx⟩, ?_⟩
  rintro ⟨r,hr⟩
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero (hw.kill_primary h h2 x hr)).trans (pow_dvd_pow _ hn))

theorem TraceWitness.sharp_primary (hw : TraceWitness N q E W (p^(m+1)))
    (h : LocalFamily q W A) (h2 : p ≠ 2)
    (hl : p^(2*m) ∣ selmerSize W (p^m)) :
    PairedLayer p (AddCommGroup.primaryComponent W.sha p) := by
  have he : selmerSize W (p^(m+1)) = selmerSize W (p^m) := by
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),
        selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),
        hw.primary_layer h h2 (Nat.le_succ m), hw.primary_layer h h2 le_rfl]
  obtain ⟨d,hd,hc,-⟩ := hw.structure_bound h h2 (le_refl (m+1))
  have hs : selmerSize W (p^(m+1)) = p^(2*m) :=
    Nat.dvd_antisymm (hc.trans (pow_dvd_pow _ (Nat.mul_le_mul_left _ hd))) (he.symm ▸ hl)
  obtain ⟨r,e,⟨f⟩⟩ := hw.sharp_layer h h2 le_rfl hs
  rw [← hw.primary_layer h h2 (Nat.le_succ m)]
  exact ⟨r,e,⟨(oddSelmerEquiv h.points ((hp.out.odd_of_ne_two h2).pow)).symm.trans f⟩⟩

theorem LocalFamily.gross_witness (h : LocalFamily q W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) (h2 : p ≠ 2) :
    TraceWitness N q E W (p^((A/2).natAbs.factorization p + 1)) := by
  have ha : (A/2).natAbs ≠ 0 := by have := h.mod_four; omega
  have hn : ¬ p ∣ 2 := fun he => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp he)
  have hw := h.witness_of_coordinate hr (by omega) h2
  rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, Nat.factorization_mul two_ne_zero ha,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, zero_add] at hw
  exact hw

theorem LocalFamily.linear_lower (h : LocalFamily q W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) :
    FormalConjectures.StrongBSD W.toAffine ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (A/2).natAbs →
        p^(2*(A/2).natAbs.factorization p) ∣ selmerSize W (p^(A/2).natAbs.factorization p) := by
  have hr' : (2 : ℤ)^1*(A/2) ∈ traceLattice N q E W := by simpa using hr
  rw [h.strong_iff_lower (h.upper_of_relation hr')]
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun h2 =>
    forall_congr' fun _ => ?_
  let : Fact p.Prime := ⟨hp⟩
  have hw := h.gross_witness hr h2
  rw [testOrder, predicted_valuation, selmerSize_eq h.points ((hp.odd_of_ne_two h2).pow),
      selmerSize_eq h.points ((hp.odd_of_ne_two h2).pow),
      hw.primary_layer h h2 (show (A/2).natAbs.factorization p ≤
        2*(A/2).natAbs.factorization p + 1 by omega), hw.primary_layer h h2 le_rfl]

theorem TraceResult.local_matching (H : TraceResult N q E W A)
    {z : ℤ} (hz : z ∈ traceLattice N q E W) (hn : z ≠ 0)
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hB : B.Finite)
    (hw : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → testOrder (A/2).natAbs p ∣ z.natAbs →
        LocalWitness N q E W p ((A/2).natAbs.factorization p + 1) B)
    (d : SiegelMetaplecticBSDDatum W) :
    d.MatchesTateBSD ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (A/2).natAbs →
        p^(2*(A/2).natAbs.factorization p) ∣ selmerSize W (p^(A/2).natAbs.factorization p) :=
  (matches_iff_strong d).trans (H.linear_lower ((H.local_test hz hn hB).mpr hw))

end TauTrack.Corners.InertTwists
