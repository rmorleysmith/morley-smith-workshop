/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.SupportedSites

/-!
# The product of the relaxed count and the orthogonal count
-/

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

/-- The local orthogonal complement of the global localization image. -/
def siteOrthogonal (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 ℚ)) : AddSubgroup (SiteSpace W p v) :=
  ((sitePairing W p v).compl₂ (relaxedImage W p v).subtype).ker

theorem SitePlane.orthogonal_count (plane : SitePlane W p v) :
    Nat.card (siteOrthogonal W p v) * Nat.card (relaxedImage W p v) = p^2 := by
  have bij : Function.Bijective (sitePairing W p v) :=
    WeierstrassCurve.localTateWeilPairing_bijective _ p _
  have kill : ∀ x : SiteSpace W p v, p • x = 0 :=
    fun x => nsmul_H1_eq_zero (fun y => AddSubgroup.torsionBy.nsmul y) x
  exact ((sitePairing W p v).natCard_ker_compl₂_subtype_mul_natCard_zmod bij kill _).trans
    plane.space

theorem singleton_count (v : HeightOneSpectrum (𝓞 ℚ))
    (zero : ∀ x ∈ selmerSpace W p, x = 0) :
    Nat.card (relaxedSpace W p {v}) = Nat.card (relaxedImage W p v) := by
  let f := (siteLoc W p v).comp (relaxedSpace W p {v}).subtype
  have ker : f.ker = ⊥ := by
    refine le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr (Subtype.ext (zero x.val ?_))) bot_le
    have hz : siteLoc W p v x.val = 0 := hx
    have ha : IsSelmerAway W p ↑(insert v ∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) x.val :=
      x.property
    have hall := (restore_site (Finset.notMem_empty v) ha).mpr
      (by rw [hz]; exact AddSubgroup.zero_mem _)
    exact mem_selmerSpace_iff.mpr (fun u => hall u (by simp))
  have ran : f.range = relaxedImage W p v := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,by rw [← Finset.coe_singleton]; exact x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,show IsSelmerAway W p ↑({v} : Finset _) x by rwa [Finset.coe_singleton]⟩,rfl⟩
  rw [← AddSubgroup.card_ker_mul_card_range f,ker,ran,AddSubgroup.card_bot,one_mul]

/-- No global comparison equality is assumed. After dividing out
the auxiliary factor, the two counts have constant product p². -/
theorem SupportedSites.orthogonal_balance (sites : SupportedSites W p F)
    (zero : ∀ x ∈ selmerSpace W p, x = 0) (hv : v ∉ F) (plane : SitePlane W p v) :
    Nat.card (siteOrthogonal W p v) * Nat.card (relaxedSpace W p (insert v F)) =
      p^(F.card+2) := by
  have step := sites.count zero (S := {v}) (by simpa using hv)
  rw [Finset.union_singleton,singleton_count v zero] at step
  rw [step,← mul_assoc,plane.orthogonal_count,pow_add,mul_comm]

/-- A strict improvement on the trivial bound for the orthogonal
complement is equivalent to the full one-site comparison. -/
theorem SitePlane.orthogonal_test (plane : SitePlane W p v) :
    SiteDuality W p v ↔ Nat.card (siteOrthogonal W p v) < p^2 := by
  have h := plane.orthogonal_count
  constructor
  · intro d
    have eq : relaxedImage W p v = siteOrthogonal W p v := d
    rw [eq,← pow_two] at h
    have id := (Nat.pow_left_injective (by decide : 2 ≠ 0)) h
    rw [id,pow_two]
    exact lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt
  intro lt
  apply plane.duality_iff.mpr
  intro bot
  rw [bot,AddSubgroup.card_bot,mul_one] at h
  exact lt.ne h

end TauTrack.Corners.InertTwists
