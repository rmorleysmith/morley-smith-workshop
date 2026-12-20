/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayConductor
public import TauTrack.Corners.InertTwists.TraceInertia
public import TauTrack.Corners.InertTwists.RelaxedDescent

/-!
# Unramified classes and the point condition over the auxiliary field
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

variable {W : WeierstrassCurve ℚ} {p : ℕ} [hp : Fact p.Prime]

open private good_over_completion from TauTrack.Corners.InertTwists.TraceInertia
open private zero_of_coprime from TauTrack.Corners.InertTwists.FixedSelmer

local notation "down" => HeightOneSpectrum.under (B := 𝓞 F) (𝓞 ℚ)
local notation "H" => H1 (AbsoluteGaloisGroup F) (TorsionCoeff (W⁄F) p)

/-- Good reduction propagates to the auxiliary field even at a place
ramified in that field. -/
theorem ray_good_iff (v : HeightOneSpectrum (𝓞 F)) (hgood : HasGoodReductionAt W (down v))
    (away : down v ≠ rayAt p) (x : H) :
    siteLoc (W⁄F) p v x ∈ siteKummer (W⁄F) p v ↔
    (W⁄F).torsionRes (localization v) p x ∈
      unramifiedH1 (v.adicCompletion F) (((W⁄F)⁄(v.adicCompletion F)).TorsionCoeff p) := by
  obtain ⟨hi,he⟩ := good_over_completion W v hgood
  let := v.finitePadicExtension
  let ℓ := Rat.HeightOneSpectrum.primesEquiv (down v)
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  have hc := charP_residueField (v.adicCompletion F) (ℓ : ℕ)
  have hres := (CharP.cast_eq_zero_iff 𝓀[v.adicCompletion F] (ℓ : ℕ) p).not.mpr
    (away_rayAt away)
  unfold siteKummer siteLoc
  rw [WeierstrassCurve.ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology _ p hres,
    unramifiedTorsionCohomology_eq_unramifiedH1]

theorem ray_relaxed (h2 : p ≠ 2)
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (good : ∀ u ∉ B, HasGoodReductionAt W u)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x : H)
    (kill : ∀ v ∉ S, down v ∈ insert (rayAt p) B → siteLoc (W⁄F) p v x = 0)
    (unr : ∀ v ∉ S, (W⁄F).torsionRes (localization v) p x ∈
      unramifiedH1 (v.adicCompletion F) (((W⁄F)⁄(v.adicCompletion F)).TorsionCoeff p)) :
    IsSelmerAway (W⁄F) p S x := by
  rintro (v|v) hv
  · have h : v ∉ S := fun e => hv ⟨v,e,rfl⟩
    apply (mem_siteKummer_iff _ _ _ x).mp
    by_cases he : down v ∈ insert (rayAt p) B
    · rw [kill v h he]
      exact AddSubgroup.zero_mem _
    rw [Set.mem_insert_iff,not_or] at he
    exact (ray_good_iff v (good _ he.2) he.1 x).mpr (unr _ h)
  have hk : p • x = 0 := nsmul_H1_eq_zero (fun y : (W⁄F).TorsionCoeff p =>
    AddSubgroup.torsionBy.nsmul y) x
  apply zero_of_coprime (Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2))
    (two_nsmul_H1_eq_zero_completion v _)
  unfold toPointH1
  rw [← map_nsmul,← map_nsmul,hk,map_zero,map_zero]

end TauTrack.Corners.InertTwists
