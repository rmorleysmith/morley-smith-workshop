/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayTransfer
public import TauTrack.Corners.InertTwists.QuadraticCases

/-!
# Every admissible prime gives a residual witness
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


local notation "M₀" => peak (m := m) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

include hc σ h2 in
/-- The target is prescribed before constructing the auxiliary primes.
Repair may supply a nonzero ordinary Selmer class instead. -/
theorem ReadySource.every_site (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (i : P) : RationalRelaxed W p {i.1.v} := by
  obtain ⟨F,hF,w,g,d,chart,make⟩ := D.ray_selmer hc σ h2 h hu ht i
  obtain ⟨M,r,s,a,_,_,ray,_,away,sing⟩ := make ∅ Set.finite_empty
  exact ray.prescribed chart h2 (rational_site_plane p i.1 (D.goodAt D.subset_excluded _ i.2))
    (d.seed a) away (sing w (by simp))

include hc σ h2 in
theorem ReadySource.supported_admissible (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (t : Finset P) :
    SupportedSites W p (t.image fun i => i.1.v) := by
  intro u hu'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu'
  exact ⟨rational_site_plane p i.1 (D.goodAt D.subset_excluded _ i.2),
    D.every_site hc σ h2 h hu ht i⟩

include hc σ h2 in
theorem ReadySource.site_comparison (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (i : P)
    (zero : ∀ x ∈ selmerSpace W p, x = 0) : SiteDuality W p i.1.v := by
  have plane := rational_site_plane p i.1 (D.goodAt D.subset_excluded _ i.2)
  refine (plane.residual_iff.mp (D.every_site hc σ h2 h hu ht i)).resolve_right ?_
  rintro ⟨y,hy,ny⟩
  exact ny (zero y hy)

theorem ReadySource.every_visible (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint)
    {t : Finset P} (ne : t.Nonempty) : VisibleSupport T h2 hρ t := by
  obtain ⟨i,hi⟩ := ne
  have sub : ({i.1.v} : Set _) ⊆ Finset.image (fun j : P => j.1.v) t :=
    Set.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  exact visible_of_residual T h2 hρ sub (D.every_site hc σ h2 h hu ht i)

/-- A nonempty support cannot have the simultaneous pattern of
silent old primes and singular residual children. -/
theorem ReadySource.no_residual_children (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (ne : t.Nonempty) (b : ℕ) : ¬ ResidualChildren T h2 hρ t b := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  exact fun c => invisible_of_children T h2 hρ D.finite_excluded hv he c
    (D.every_visible hc σ h2 hρ h hu ht ne)

end TauTrack.Corners.InertTwists
