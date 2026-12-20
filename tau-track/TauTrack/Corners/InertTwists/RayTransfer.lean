/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TransferGlobal
public import TauTrack.Corners.InertTwists.RayReturn

/-!
# The three-place class descends to a singular rational witness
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

open IntermediateField

variable {F : Type} [Field F] [NumberField F]

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
    {w r s : HeightOneSpectrum (𝓞 F)} {M : Modulus F} {a : Fˣ}

variable {K : Type} [Field K] [NumberField K] {σ : K →ₐ[ℚ] SeparableClosure ℚ}
    {m : ℕ} {i : KolyvaginPlacePow K W p (m+1)}
    {ψ : F →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup F}

local notation "down" => HeightOneSpectrum.under (B := 𝓞 F) (𝓞 ℚ)

/-- Two additional exceptions are harmless at the prescribed prime.
This uses only the point condition at the other lifts, without
assuming that their torsion classes vanish. -/
theorem SupportedRay.descend (ray : SupportedRay W p w M r s a)
    (chart : RayChart σ W i F ψ w g) (h2 : p ≠ 2)
    (y : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p))
    (hy : IsSelmerAway (W⁄F) p ↑({w,r,s} : Finset _) y)
    (sing : siteLoc (W⁄F) p w y ∉ siteKummer (W⁄F) p w) :
    IsSelmerAway W p ↑({i.v,down r,down s} : Finset _) (curveCor ψ W p y) ∧
    siteLoc W p i.v (curveCor ψ W p y) ∉ siteKummer W p i.v := by
  constructor
  · apply curveCor_away ψ W p (hp.out.odd_of_ne_two h2) y hy
    intro u hu
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp [chart.place.1]
  obtain ⟨hw,d,hd⟩ := chart.lift
  apply curveCor_singular ψ W p i.v (sepLocalization σ i.v i.w) w d hd y hy _ sing
  intro u hu eq
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · rfl
  · exact (ray.separate.1 (chart.place.1.trans eq.symm)).elim
  exact (ray.separate.2.1 (chart.place.1.trans eq.symm)).elim

theorem SupportedRay.prescribed (ray : SupportedRay W p w M r s a)
    (chart : RayChart σ W i F ψ w g) (h2 : p ≠ 2) (plane : SitePlane W p i.v)
    (y : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p))
    (hy : IsSelmerAway (W⁄F) p ↑({w,r,s} : Finset _) y)
    (sing : siteLoc (W⁄F) p w y ∉ siteKummer (W⁄F) p w) :
    RationalRelaxed W p {i.v} := by
  obtain ⟨away,ne⟩ := ray.descend chart h2 y hy sing
  have hv : i.v ∉ ({down r,down s} : Finset _) := by
    rw [← chart.place.1]
    simp [ray.separate.1,ray.separate.2.1]
  exact ray.helpers.repair hv plane away ne

end TauTrack.Corners.InertTwists
