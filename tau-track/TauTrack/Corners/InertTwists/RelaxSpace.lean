/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ResidualDuality

/-!
# Counting global classes when one local condition is removed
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

/-- All global classes satisfying the local point condition off F. -/
def relaxedSpace (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ)
    (F : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    AddSubgroup (H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)) where
  carrier := {x | IsSelmerAway W p F x}
  zero_mem' := fun _ _ => by unfold toPointH1; rw [map_zero,map_zero]
  add_mem' := by
    intro x y hx hy u hu
    have a := hx u hu
    have b := hy u hu
    unfold toPointH1 at a b ⊢
    rw [map_add,map_add,a,b,zero_add]
  neg_mem' := by
    intro x hx u hu
    have a := hx u hu
    unfold toPointH1 at a ⊢
    rw [map_neg,map_neg,a,neg_zero]

omit [W.IsElliptic] hp in
theorem relaxed_mono {S T : Set (HeightOneSpectrum (𝓞 ℚ))} (le : S ⊆ T)
    {x : G} (hx : IsSelmerAway W p S x) : IsSelmerAway W p T x :=
  fun u hu => hx u (fun e => hu (Set.image_mono le e))

def singularMap (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 ℚ)) (F : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    relaxedSpace W p (insert v F) →+ (SiteSpace W p v ⧸ siteKummer W p v) :=
  (QuotientAddGroup.mk' (siteKummer W p v)).comp
    ((siteLoc W p v).comp (relaxedSpace W p (insert v F)).subtype)

omit [W.IsElliptic] hp in
theorem restore_site (hv : v ∉ F) {x : G} (hx : IsSelmerAway W p (insert v F : Finset _) x) :
    IsSelmerAway W p F x ↔ siteLoc W p v x ∈ siteKummer W p v := by
  rw [mem_siteKummer_iff]
  constructor
  · intro h
    exact h _ (by simpa using hv)
  intro h u hu
  by_cases e : u = Sum.inl v
  · exact e.symm ▸ h
  apply hx u
  rintro ⟨w,hw,rfl⟩
  rcases Finset.mem_insert.mp hw with rfl | h
  · exact e rfl
  exact hu ⟨w,h,rfl⟩

theorem singular_count (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hv : v ∉ F) :
    Nat.card (relaxedSpace W p (insert v F)) =
      Nat.card (relaxedSpace W p F) * Nat.card (singularMap W p v F).range := by
  let f := singularMap W p v F
  have test (x : relaxedSpace W p (insert v F)) :
      x ∈ f.ker ↔ x.val ∈ relaxedSpace W p F := by
    rw [AddMonoidHom.mem_ker]
    exact (QuotientAddGroup.eq_zero_iff _).trans (restore_site hv x.property).symm
  let e : f.ker ≃ relaxedSpace W p F :=
    { toFun := fun x => ⟨x.val.val,(test _).mp x.property⟩
      invFun := fun y =>
        let z : relaxedSpace W p (insert v F) :=
          ⟨y.val,relaxed_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _) y.property⟩
        ⟨z,(test _).mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← AddSubgroup.card_ker_mul_card_range f,Nat.card_congr e]

/-- At a plane a nonzero singular reading already fills the quotient. -/
theorem SitePlane.full_singular (plane : SitePlane W p v)
    {x : G} (hx : IsSelmerAway W p (insert v F : Finset _) x)
    (sing : siteLoc W p v x ∉ siteKummer W p v) :
    Nat.card (singularMap W p v F).range = p := by
  let R := (singularMap W p v F).range
  have hd : Nat.card R ∣ p :=
    ⟨R.index,by rw [mul_comm,R.index_mul_card,plane.quotient]⟩
  rcases (Nat.dvd_prime hp.out).mp hd with h | h
  · have mem : singularMap W p v F ⟨x,hx⟩ ∈ R := ⟨_,rfl⟩
    rw [(AddSubgroup.eq_bot_iff_card R).mpr h] at mem
    exact (sing ((QuotientAddGroup.eq_zero_iff _).mp (AddSubgroup.mem_bot.mp mem))).elim
  exact h

/-- A single-site witness works for every larger set of allowed primes. -/
theorem SitePlane.insert_count (plane : SitePlane W p v)
    (zero : ∀ x ∈ selmerSpace W p, x = 0) (rel : RationalRelaxed W p {v})
    (hv : v ∉ F) :
    Nat.card (relaxedSpace W p (insert v F)) = Nat.card (relaxedSpace W p F) * p := by
  obtain ⟨x,ne,hx⟩ := rel
  have sing : siteLoc W p v x ∉ siteKummer W p v := by
    intro mem
    have ha : IsSelmerAway W p ↑(insert v ∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) x := by simpa using hx
    have hall := (restore_site (Finset.notMem_empty v) ha).mpr mem
    exact ne (zero _ (mem_selmerSpace_iff.mpr (fun u => hall u (by simp))))
  have ha : IsSelmerAway W p (insert v F : Finset _) x :=
    relaxed_mono (Set.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hx
  rw [singular_count W p hv,plane.full_singular ha sing]

end TauTrack.Corners.InertTwists
