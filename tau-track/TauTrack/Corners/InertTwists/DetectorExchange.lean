/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DetectorProbe
public import TauTrack.Corners.InertTwists.ProbeRestriction
public import TauTrack.Corners.InertTwists.ProbeRepair
public import TauTrack.Corners.InertTwists.LiftDescent
public import TauTrack.Corners.InertTwists.ShadowLift

/-!
# Replacing one old prime by a bottom detector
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

/-- If the old primes are silent and every detector of the bottom also
detects the even class fully, at least one replacement preserves its order
or raises it. No ceiling or bound on the singleton peak is needed. -/
theorem ReadySource.detector_exchange (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (ew : Even w.card) (ne : w.Nonempty) {b : ℕ}
    (silent : ∀ t ∈ w, L t.1 (κ ∅) = 0)
    (detect : ∀ r : P, L r.1 (κ ∅) ≠ 0 → ordExp p (L r.1 (κ w)) = b+1) :
    ∃ r ∉ w, L r.1 (κ ∅) ≠ 0 ∧
      ∃ i ∈ w, b+1 ≤ ordExp p (κ (insert r (w.erase i))) := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  obtain ⟨t,tw⟩ := ne
  by_contra! fail
  have make (r : P) (det : L r.1 (κ ∅) ≠ 0) :
      ∃ y, SilentLift σ t ∅ r y ∧ p • L r.1 y = 0 := by
    have hr : r ∉ w := fun hr => det (silent r hr)
    exact shadow_lift T h2 hρ hv tw ew hr (detect r det) (fun j hj =>
      Nat.le_of_lt_succ (fail r hr det j hj))
  obtain ⟨i,j,ij,di,dj,a,away,sing⟩ := D.detector_probe hc σ h2 hρ h hu ht t
  have diff (r : P) (hr : L r.1 (κ ∅) ≠ 0) : t.1.v ≠ r.1.v := by
    intro eq
    have same := unique_lift hK r ((HeightOneSpectrum.under_eq_iff_liesOver.mpr t.1.liesOver).trans eq)
    have tr : t = r := Subtype.ext (KolyvaginPlacePow.w_injective same)
    exact hr (tr ▸ silent t tw)
  obtain ⟨x,fx,ax,kx,nx⟩ := probe_restriction (hK := hK) (σ := σ)
    h2 (good := D.goodAt D.subset_excluded) (diff _ di) (diff _ dj) away sing
  obtain ⟨y,hy,ky⟩ := make _ di
  obtain ⟨z,hz,kz⟩ := make _ dj
  obtain ⟨v,probe⟩ := probe_repair (hK := hK) h2 (good := D.goodAt D.subset_excluded)
    ij fx ax kx nx hy ky hz kz
  apply no_lift_family T h2 hρ D.finite_excluded he probe
  intro r _ det
  obtain ⟨y,hy,-⟩ := make _ det
  exact ⟨y,hy⟩

end TauTrack.Corners.InertTwists
