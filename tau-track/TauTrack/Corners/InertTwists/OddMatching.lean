/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OddPeaks
public import TauTrack.Corners.InertTwists.QuadraticTest

/-!
# The odd peak test for strong BSD and Siegel–metaplectic matching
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

/-- An exact trace witness and peak conditions only. -/
inductive OddPeakTest (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (m : ℕ) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)
    (peaks : D.OddPeaks (m := m) hc σ h2 hρ) : OddPeakTest N q E W p m

theorem chain_iff_odd_peaks (h : LocalFamily q W A) (h2 : p ≠ 2) :
    ChainInput N q E W p m ↔ OddPeakTest N q E W p m := by
  rw [chain_iff_quadratic h h2]
  constructor
  · rintro ⟨D,hc,hu,ht,σ,lower,small⟩
    have hdv := D.depth_of_quadratic hc h hu h2 lower
    exact .mk D hc hu ht hdv σ h2 (h.image p h2)
      ((D.odd_peaks_iff hc σ h2 (h.image p h2) h hu ht hdv).mpr ⟨lower,small⟩)
  rintro ⟨D,hc,hu,ht,hdv,σ,h2',hρ,peaks⟩
  obtain ⟨lower,small⟩ := (D.odd_peaks_iff hc σ h2' hρ h hu ht hdv).mp peaks
  exact .mk D hc hu ht σ lower small

theorem LocalFamily.strong_iff_odd_peaks (h : LocalFamily q W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) :
    FormalConjectures.StrongBSD W.toAffine ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ∣ (A/2).natAbs →
        OddPeakTest N q E W p ((A/2).natAbs.factorization p) := by
  rw [h.strong_iff_chains hr]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h2 =>
    forall_congr' fun _ => chain_iff_odd_peaks h h2

theorem LocalFamily.matches_iff_odd_peaks (h : LocalFamily q W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) (d : SiegelMetaplecticBSDDatum W) :
    d.MatchesTateBSD ↔ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ∣ (A/2).natAbs →
      OddPeakTest N q E W p ((A/2).natAbs.factorization p) := by
  rw [matches_iff_strong,h.strong_iff_odd_peaks hr]

end TauTrack.Corners.InertTwists
