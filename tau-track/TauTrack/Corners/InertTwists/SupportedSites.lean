/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RelaxSpace

/-!
# Exact contribution of auxiliary primes to the relaxed count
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 ℚ)} {F : Finset (HeightOneSpectrum (𝓞 ℚ))}

local notation "G" => H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)

/-- The other primes each admit a separate global witness. -/
def SupportedSites (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (F : Finset (HeightOneSpectrum (𝓞 ℚ))) : Prop :=
  ∀ r ∈ F, SitePlane W p r ∧ RationalRelaxed W p {r}

theorem SupportedSites.count (sites : SupportedSites W p F)
    (zero : ∀ x ∈ selmerSpace W p, x = 0)
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (sep : Disjoint F S) :
    Nat.card (relaxedSpace W p (F ∪ S)) = Nat.card (relaxedSpace W p S) * p^F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert r F hr ih =>
    obtain ⟨plane,rel⟩ := sites r (Finset.mem_insert_self _ _)
    have dis := Finset.disjoint_insert_left.mp sep
    have fresh : r ∉ F ∪ S := by simp [hr,dis.1]
    rw [Finset.insert_union,plane.insert_count zero rel fresh,
      ih (fun t ht => sites _ (Finset.mem_insert_of_mem ht)) dis.2,
      Finset.card_insert_of_notMem hr,pow_succ,mul_assoc]

theorem empty_count (zero : ∀ x ∈ selmerSpace W p, x = 0) :
    Nat.card (relaxedSpace W p ∅) = 1 := by
  apply (AddSubgroup.eq_bot_iff_card _).mp
  refine le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr (zero _ ?_)) bot_le
  exact mem_selmerSpace_iff.mpr (fun u => hx u (by simp))

theorem SupportedSites.total (sites : SupportedSites W p F)
    (zero : ∀ x ∈ selmerSpace W p, x = 0) :
    Nat.card (relaxedSpace W p F) = p^F.card := by
  simpa [empty_count zero] using sites.count zero (S := ∅) (by simp)

/-- A failed comparison leaves exactly the count with v omitted.
This implication uses no global duality theorem. -/
theorem SupportedSites.no_gain (sites : SupportedSites W p F)
    (zero : ∀ x ∈ selmerSpace W p, x = 0) (hv : v ∉ F)
    (plane : SitePlane W p v) (fail : ¬ SiteDuality W p v) :
    Nat.card (relaxedSpace W p (insert v F)) = p^F.card := by
  have none : ¬ RationalRelaxed W p {v} := by
    rintro h
    rcases plane.residual_iff.mp h with d | ⟨x,hx,ne⟩
    · exact fail d
    exact ne (zero x hx)
  have bot : relaxedSpace W p {v} = ⊥ := by
    refine le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr ?_) bot_le
    by_contra ne
    exact none ⟨x,ne,by rw [← Finset.coe_singleton]; exact hx⟩
  have step := sites.count zero (S := {v}) (by simpa using hv)
  rwa [Finset.union_singleton,bot,AddSubgroup.card_bot,one_mul] at step

/-- Removing a prescribed condition either supplies a full factor of p
or contributes nothing, independently of how many supported sites
were added. -/
theorem SupportedSites.comparison (sites : SupportedSites W p F)
    (zero : ∀ x ∈ selmerSpace W p, x = 0) (hv : v ∉ F) (plane : SitePlane W p v) :
    SiteDuality W p v ↔ p^F.card < Nat.card (relaxedSpace W p (insert v F)) := by
  constructor
  · intro dual
    rw [plane.insert_count zero (plane.residual_iff.mpr (.inl dual)) hv,sites.total zero]
    exact lt_mul_of_one_lt_right (pow_pos hp.out.pos _) hp.out.one_lt
  intro gain
  by_contra fail
  exact gain.ne (sites.no_gain zero hv plane fail).symm

/-- A global class with an arbitrary singular component at v suffices
if its other exceptional places are separately supported. -/
theorem SupportedSites.repair (sites : SupportedSites W p F)
    (hv : v ∉ F) (plane : SitePlane W p v)
    {x : G} (hx : IsSelmerAway W p (insert v F : Finset _) x)
    (sing : siteLoc W p v x ∉ siteKummer W p v) : RationalRelaxed W p {v} := by
  rw [plane.residual_iff]
  by_cases h : ∃ y ∈ selmerSpace W p, y ≠ 0
  · exact .inr h
  push Not at h
  left
  apply (sites.comparison h hv plane).mpr
  rw [singular_count W p hv,plane.full_singular hx sing,sites.total h]
  exact lt_mul_of_one_lt_right (pow_pos hp.out.pos _) hp.out.one_lt

end TauTrack.Corners.InertTwists
