/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FreshComparison
public import TauTrack.Corners.InertTwists.SupportedSites

/-!
# Adding any finite number of comparison primes to a prescribed support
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

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

variable {F S : Finset (HeightOneSpectrum (𝓞 ℚ))}

/-- The admissibility depth can be chosen uniformly for the entire
set. The residual comparisons and the counts are still at level p. -/
theorem TraceResult.supported_sets (H : TraceResult N q E W A) (h2 : p ≠ 2)
    (n b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∃ m ≥ n, ∃ F : Finset (HeightOneSpectrum (𝓞 ℚ)),
      F.card = b ∧ Disjoint F S ∧ SupportedSites W p F ∧
      ∀ r ∈ F, ResidueSource N q E W p m r ∧ SiteDuality W p r := by
  obtain ⟨m,hm,_,_,src,-⟩ := H.fresh_comparison h2 n Set.finite_empty
  have many : Set.Infinite {r | ResidueSource N q E W p m r ∧ SiteDuality W p r} := by
    intro finite
    obtain ⟨r,hr,yes⟩ := src.trace.with_duality H.toLocalFamily h2 finite
    exact hr yes
  obtain ⟨F,hF,hb⟩ := (many.sdiff S.finite_toSet).exists_subset_card_eq b
  refine ⟨m,hm,F,hb,Finset.disjoint_left.mpr (fun _ hr => (hF hr).2),?_,
    fun _ hr => (hF hr).1⟩
  intro r hr
  obtain ⟨res,dual⟩ := (hF hr).1
  exact ⟨res.plane,res.plane.residual_iff.mpr (.inl dual)⟩

/-- Failure to supply a class on S forces exact equality for every
disjoint set of individually witnessed sites. S itself may be arbitrary. -/
theorem SupportedSites.rigid (sites : SupportedSites W p F)
    (sep : Disjoint F S) (none : ¬ RationalRelaxed W p S) :
    Nat.card (relaxedSpace W p (F ∪ S)) = p^F.card := by
  have zero : ∀ x ∈ selmerSpace W p, x = 0 := by
    intro x hx
    by_contra ne
    exact none ⟨x,ne,isSelmerAway_of_mem_selmerSpace _ hx⟩
  have bot : relaxedSpace W p S = ⊥ := by
    refine le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr ?_) bot_le
    by_contra ne
    exact none ⟨x,ne,hx⟩
  rw [sites.count zero sep,bot,AddSubgroup.card_bot,one_mul]

/-- An extra class on the union suffices as soon as its singular
reading at a prescribed site is nonzero. -/
theorem SupportedSites.singular (sites : SupportedSites W p F) (sep : Disjoint F S)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∈ S)
    {x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)}
    (hx : IsSelmerAway W p (F ∪ S : Finset _) x)
    (sing : siteLoc W p v x ∉ siteKummer W p v) : RationalRelaxed W p S := by
  by_contra none
  have zero : ∀ y ∈ selmerSpace W p, y = 0 := by
    intro y hy
    by_contra ne
    exact none ⟨y,ne,isSelmerAway_of_mem_selmerSpace _ hy⟩
  have eq := sites.rigid sep none
  have : Finite (relaxedSpace W p (F ∪ S)) :=
    Nat.finite_of_card_ne_zero (by rw [eq]; exact pow_ne_zero _ hp.out.ne_zero)
  have sub : relaxedSpace W p F ≤ relaxedSpace W p (F ∪ S) :=
    fun _ hy => relaxed_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) hy
  have same := AddSubgroup.eq_of_le_of_card_ge sub (by rw [eq,sites.total zero])
  have hy : x ∈ relaxedSpace W p F := by rw [same]; exact hx
  exact sing ((mem_siteKummer_iff W p v x).mpr
    (hy _ (by simpa using (Finset.disjoint_right.mp sep hv))))

end TauTrack.Corners.InertTwists
