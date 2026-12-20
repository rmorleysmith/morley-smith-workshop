/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SitePlane

public import TauCeti.Algebra.Module.ZMod.Annihilator

/-!
# One-place Poitou–Tate comparison as a line in a plane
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

variable {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 k))

/-- The image at v after dropping only the condition at v. -/
def relaxedImage : AddSubgroup (SiteSpace W p v) where
  carrier := {x | ∃ a, IsSelmerAway W p {v} a ∧ siteLoc W p v a = x}
  zero_mem' := ⟨0,fun _ _ => by unfold toPointH1; rw [map_zero,map_zero],map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a+b,fun w hw => ?_,map_add _ _ _⟩
    have ea := ha w hw
    have eb := hb w hw
    unfold toPointH1 at ea eb ⊢
    rw [map_add,map_add,ea,eb,zero_add]
  neg_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨-a,fun w hw => ?_,map_neg _ _⟩
    have h := ha w hw
    unfold toPointH1 at h ⊢
    rw [map_neg,map_neg,h,neg_zero]

/-- The comparison for strict versus relaxed at one prime.
This names the equality, without assuming global duality. -/
def SiteDuality : Prop :=
  relaxedImage W p v = ((sitePairing W p v).compl₂ (relaxedImage W p v).subtype).ker

theorem relaxed_isotropic :
    ∀ x ∈ relaxedImage W p v, ∀ y ∈ relaxedImage W p v, sitePairing W p v x y = 0 := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  have h := sum_localTateWeilPairing_eq_zero_of_isSelmerAway
    (E := W) (p := p) localization {v} (a := a) (b := b)
    (by rwa [Finset.coe_singleton]) (by rwa [Finset.coe_singleton])
  rw [Finset.sum_singleton] at h
  exact h

variable {W p v}

/-- In a plane reciprocity leaves just two possibilities for the
image. Any nonzero localization forces equality with its annihilator. -/
theorem SitePlane.duality_iff (plane : SitePlane W p v) :
    SiteDuality W p v ↔ relaxedImage W p v ≠ ⊥ := by
  have : Finite (SiteSpace W p v) :=
    Nat.finite_of_card_ne_zero (by rw [plane.space]; exact pow_ne_zero _ hp.out.ne_zero)
  have bij : Function.Bijective (sitePairing W p v) :=
    WeierstrassCurve.localTateWeilPairing_bijective _ p _
  have kill : ∀ x : SiteSpace W p v, p • x = 0 :=
    fun x => nsmul_H1_eq_zero (fun y => AddSubgroup.torsionBy.nsmul y) x
  have orth := relaxed_isotropic W p v
  have eq := (sitePairing W p v).eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_zmod
    bij kill (relaxedImage W p v) (relaxedImage W p v)
  unfold SiteDuality
  rw [eq,and_iff_right orth,plane.space]
  constructor
  · intro e h
    rw [h,AddSubgroup.card_bot,one_mul] at e
    exact (one_lt_pow₀ hp.out.one_lt (by decide : 2 ≠ 0)).ne e
  intro ne
  have proper : relaxedImage W p v ≠ ⊤ := by
    intro top
    have le := (sitePairing W p v).natCard_mul_natCard_le_zmod bij kill orth
    rw [top,AddSubgroup.card_top,plane.space] at le
    exact (Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp.out.one_lt (by decide : 2 ≠ 0))
      (pow_pos hp.out.pos 2)).not_ge (by rwa [mul_one])
  rw [card_line plane.space ne proper,pow_two]

theorem SitePlane.duality_of_reading (plane : SitePlane W p v)
    {x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff p)}
    (away : IsSelmerAway W p {v} x) (ne : siteLoc W p v x ≠ 0) : SiteDuality W p v := by
  apply plane.duality_iff.mpr
  intro h
  have mem : siteLoc W p v x ∈ relaxedImage W p v := ⟨x,away,rfl⟩
  exact ne (AddSubgroup.mem_bot.mp (h ▸ mem))

end TauTrack.Corners.InertTwists
