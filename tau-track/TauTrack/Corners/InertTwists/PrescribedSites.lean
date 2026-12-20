/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SupportCount
public import TauTrack.Corners.InertTwists.PointLower

/-!
# Testing the quadratic bound at a prescribed derivative support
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


set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

local notation "sites(" w ")" => Finset.image (fun i : P => i.1.v) w

variable {F : Finset (HeightOneSpectrum (𝓞 ℚ))}

/-- The site may be tested in a different quadratic field at another
depth. Alternatively the local comparison itself suffices. -/
theorem ReadySource.quadratic_of_site (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    {i : P} (hi : i ∈ w) (test : SiteDuality W p i.1.v ∨ ∃ b, ResidueSource N q E W p b i.1.v) :
    X₀ = p^(2*m) := by
  have hρ := h.image p h2
  have rel : RationalRelaxed W p {i.1.v} := by
    rcases test with dual | ⟨b,src⟩
    · have plane := rational_site_plane p i.1 (D.goodAt D.subset_excluded _ i.2)
      exact plane.residual_iff.mpr (.inl dual)
    exact src.residual h h2
  have sub : ({i.1.v} : Set _) ⊆ sites(w) :=
    Set.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  exact D.quadratic_of_visible hc σ h2 hρ h hu ht hdv ((full_at T h2 hρ).mpr prim)
    (.inl pair.le) (visible_of_residual T h2 hρ sub rel)

/-- A quadratic shortfall fixes the count at *every* disjoint set of
supported auxiliary primes, even after relaxing both original sites. -/
theorem ReadySource.shortfall_count (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (short : X₀ ≠ p^(2*m)) (helpers : SupportedSites W p F) (sep : Disjoint F sites(w)) :
    Nat.card (relaxedSpace W p (F ∪ sites(w))) = p^F.card :=
  helpers.rigid sep (fun rel => short (D.quadratic_of_residual hc σ h2 h hu ht hdv pair prim rel))

/-- No prescribed single-site witness appears in the hypotheses.
The extra class may have exceptional places anywhere in F. -/
theorem ReadySource.quadratic_of_repair (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (helpers : SupportedSites W p F) (sep : Disjoint F sites(w)) {i : P} (hi : i ∈ w)
    {x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)}
    (hx : IsSelmerAway W p (F ∪ sites(w) : Finset _) x)
    (sing : siteLoc W p i.1.v x ∉ siteKummer W p i.1.v) : X₀ = p^(2*m) :=
  D.quadratic_of_residual hc σ h2 h hu ht hdv pair prim
    (helpers.singular sep (Finset.mem_image.mpr ⟨i,hi,rfl⟩) hx sing)

/-- The cardinal criterion enters the original primewise chain as
soon as the residual negative test holds. -/
theorem ReadySource.chain_of_gain (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (helpers : SupportedSites W p F) (sep : Disjoint F sites(w))
    (gain : p^F.card < Nat.card (relaxedSpace W p (F ∪ sites(w))))
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    ChainInput N q E W p m := by
  apply D.chain_of_visible hc σ h2 (h.image p h2) h hu ht hdv pair prim _ small
  apply visible_of_residual T h2 (h.image p h2) (Set.Subset.refl _)
  by_contra none
  exact gain.ne (helpers.rigid sep none).symm

end TauTrack.Corners.InertTwists
