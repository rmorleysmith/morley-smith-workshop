/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RaySeed
public import TauTrack.Corners.InertTwists.TetraTransfer

/-!
# Returning to the prescribed derivative through the supported pair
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

variable {F : Type} [Field F] [NumberField F]
    {w r s : HeightOneSpectrum (𝓞 F)} {M : Modulus F} {a : Fˣ}
local notation "down" => HeightOneSpectrum.under (B := 𝓞 F) (𝓞 ℚ)

/-- At three the two auxiliary quadratic readings alone can certify
the target. Here x must already be a rational class. -/
theorem SupportedRay.tetra (ray : SupportedRay W 3 w M r s a)
    (plane : SitePlane W 3 (down w))
    {x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 3)}
    (hx : IsSelmerAway W 3 ↑({down w,down r,down s} : Finset _) x)
    (test : (tetraReading W (down r) x = tetraReading W (down s) x ∧
        tetraReading W (down r) x ≠ 0) ∨
      ¬ (tetraReading W (down r) x = 0 ↔ tetraReading W (down s) x = 0)) :
    RationalRelaxed W 3 {down w} :=
  tetraReading_repair plane ray.helpers ray.separate.1 ray.separate.2.1 ray.separate.2.2 hx test

/-- This separates the remaining transfer assertion from the
derivative bound. A rational class with the same three exceptions
and a singular target is sufficient. -/
theorem ReadySource.quadratic_of_ray (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (pair : t.card = 2)
    (prim : ∀ b, p • b ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint t)
    {i : P} (hi : i ∈ t) (ray : SupportedRay W p w M r s a)
    (target : down w = i.1.v) {x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)}
    (hx : IsSelmerAway W p ↑({down w,down r,down s} : Finset _) x)
    (sing : siteLoc W p (down w) x ∉ siteKummer W p (down w)) : X₀ = p^(2*m) := by
  have plane : SitePlane W p (down w) := by
    rw [target]
    exact rational_site_plane p i.1 (D.goodAt D.subset_excluded _ i.2)
  have rel := ray.helpers.repair (by simp [ray.separate.1,ray.separate.2.1]) plane hx sing
  have sub : ({down w} : Set _) ⊆ Finset.image (fun j : P => j.1.v) t :=
    Set.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i,hi,target.symm⟩)
  have hρ := h.image p h2
  exact D.quadratic_of_visible hc σ h2 hρ h hu ht hdv ((full_at T h2 hρ).mpr prim)
    (.inl pair.le) (visible_of_residual T h2 hρ sub rel)

end TauTrack.Corners.InertTwists
