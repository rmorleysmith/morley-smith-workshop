/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SiteAxes
public import TauTrack.Corners.InertTwists.SupportedSites

/-!
# Which axis is realized by global classes?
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

/-- If the ordinary rational Selmer space vanishes, the first axis
meets the global image only at zero. A successful comparison fills
the entire second axis. -/
theorem SitePlane.global_axis (plane : SitePlane W p v) (h2 : p ≠ 2)
    (zero : ∀ x ∈ selmerSpace W p, x = 0) :
    ∃ f : (ZMod p × ZMod p) ≃ₗ[ZMod p] SiteSpace W p v,
      (∀ a b, f (a,b) ∈ siteKummer W p v ↔ b = 0) ∧
      (∀ a b, sitePairing W p v (f (a,b)) (f (a,b)) = 2*a*b) ∧
      (∀ a b, f (a,b) ∈ relaxedImage W p v ↔ a = 0 ∧ (b = 0 ∨ SiteDuality W p v)) := by
  obtain ⟨f,kum,q,null⟩ := plane.axes h2
  have first (a b : ZMod p) (mem : f (a,b) ∈ relaxedImage W p v) : a = 0 := by
    rcases (null a b).mp (relaxed_isotropic W p v _ mem _ mem) with h | h
    · exact h
    obtain ⟨x,hx,eq⟩ := mem
    have ha : IsSelmerAway W p ↑(insert v ∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) x := by
      simpa using hx
    have hall := (restore_site (Finset.notMem_empty v) ha).mpr (by rw [eq]; exact (kum a b).mpr h)
    have hz := zero x (mem_selmerSpace_iff.mpr (fun u => hall u (by simp)))
    rw [hz,map_zero,← map_zero f] at eq
    exact (congrArg Prod.fst (f.injective eq)).symm
  refine ⟨f,kum,q,fun a b => ?_⟩
  constructor
  · intro mem
    refine ⟨first a b mem,or_iff_not_imp_left.mpr (fun ne => plane.duality_iff.mpr ?_)⟩
    intro bot
    rw [bot,AddSubgroup.mem_bot,← map_zero f] at mem
    exact ne (congrArg Prod.snd (f.injective mem))
  rintro ⟨rfl,hb | dual⟩
  · rw [hb,show ((0,0) : ZMod p × ZMod p) = 0 from rfl,map_zero]
    exact AddSubgroup.zero_mem _
  obtain ⟨x,hx,ne⟩ := plane.exists_reading dual
  obtain ⟨⟨c,d⟩,eq⟩ := f.surjective (siteLoc W p v x)
  have mem : f (c,d) ∈ relaxedImage W p v := ⟨x,hx,eq.symm⟩
  have ec := first c d mem
  subst c
  have nd : d ≠ 0 := by
    rintro rfl
    exact ne (eq.symm.trans (map_zero f))
  have sm := (relaxedImage W p v).toZModSubmodule p |>.smul_mem (b/d) mem
  rw [← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,div_mul_cancel₀ _ nd] at sm
  exact sm

end TauTrack.Corners.InertTwists
