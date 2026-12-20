/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FrobeniusLine

/-!
# The rational local plane and its unramified line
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

abbrev SiteSpace :=
  H1 (AbsoluteGaloisGroup (v.adicCompletion k)) ((W⁄(v.adicCompletion k)).TorsionCoeff p)

def sitePairing : SiteSpace W p v →+ SiteSpace W p v →+ ZMod p :=
  (W⁄(v.adicCompletion k)).localTateWeilPairing p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit

def siteLoc := W.torsionRes (localization v) p

def siteKummer : AddSubgroup (SiteSpace W p v) :=
  (explicitCoeff1 _ _ ((W⁄(v.adicCompletion k)).torsionCoeffIncl p)
    continuous_of_discreteTopology).ker

omit [W.IsElliptic] hp in
theorem mem_siteKummer_iff (x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff p)) :
    siteLoc W p v x ∈ siteKummer W p v ↔
      W.pointRes (placeEmb (Sum.inl v)) (toPointH1 W p x) = 0 := by
  unfold siteKummer siteLoc toPointH1
  rw [AddMonoidHom.mem_ker,← W.pointRes_torsionCoeffIncl,
    W.pointRes_eq_pointRes (localization v) (placeEmb (Sum.inl v))]

/-- The residual local space has order p² and both the Kummer line
and the singular quotient have order p. -/
structure SitePlane : Prop where
  space : Nat.card (SiteSpace W p v) = p^2
  line : Nat.card (siteKummer W p v) = p

theorem SitePlane.quotient {E : WeierstrassCurve k} [E.IsElliptic] {l : ℕ} [Fact l.Prime]
    {w : HeightOneSpectrum (𝓞 k)} (plane : SitePlane E l w) :
    Nat.card (SiteSpace E l w ⧸ siteKummer E l w) = l := by
  have h := (siteKummer E l w).index_mul_card
  rw [plane.line,plane.space,pow_two] at h
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : l.Prime).pos h

theorem site_plane_of_torsion
    [IsIntegral 𝒪[v.adicCompletion k] (W⁄(v.adicCompletion k))]
    [(integralModel 𝒪[v.adicCompletion k] (W⁄(v.adicCompletion k))).IsElliptic]
    (away : ¬ (Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ)) : ℕ) ∣ p)
    (count : Nat.card (AddSubgroup.torsionBy (W⁄(v.adicCompletion k)).toAffine.Point p) = p) :
    SitePlane W p v := by
  let := v.finitePadicExtension
  let ℓ := Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ))
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  have hc := charP_residueField (v.adicCompletion k) (ℓ : ℕ)
  have hres := (CharP.cast_eq_zero_iff 𝓀[v.adicCompletion k] (ℓ : ℕ) p).not.mpr away
  constructor
  · exact (natCard_H1_torsionCoeff_of_not_dvd _ (ℓ : ℕ) away
      (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit).trans (by rw [count])
  unfold siteKummer
  rw [WeierstrassCurve.ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology _ p hres,
    WeierstrassCurve.natCard_unramifiedTorsionCohomology,count]

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ} [E.IsElliptic] {m : ℕ}

theorem rational_site_plane (i : KolyvaginPlacePow K E p (m+1))
    (hi : HasGoodReductionAt E i.v) : SitePlane E p i.v := by
  obtain ⟨hI,hE⟩ := hi
  apply site_plane_of_torsion E p i.v _ (rational_torsion_line i)
  have ha := i.isKolyvagin.not_dvd
  rwa [← HeightOneSpectrum.under_under (𝓞 ℚ) i.w,
    HeightOneSpectrum.under_eq_iff_liesOver.mpr i.liesOver] at ha

end TauTrack.Corners.InertTwists
