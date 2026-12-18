/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.EveryRise

/-!
# At depth one any primitive derivative suffices
-/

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
local notation "P" => KolyvaginPlacePowAway K W p (1+1) D.excluded
local notation "κ" => ringClassKappa (m := 1) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


local notation "M₀" => peak (m := 1) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(1+1)))


include hρ in
/-- No bound on the support of the derivative, no local test. -/
theorem ReadySource.quadratic_iff_primitive (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint) :
    X₀ = p^2 ↔ ∃ w : Finset P, ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint w := by
  constructor
  · intro eq
    obtain ⟨w,_,prim,_⟩ := (D.quadratic_iff_visible hc σ h2 hρ h hu ht hdv).mp eq
    exact ⟨w,prim⟩
  rintro ⟨w,prim⟩
  have rise : 1 < ordExp p (κ w) := by rw [(full_at T h2 hρ).mpr prim]; decide
  exact Nat.dvd_antisymm (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.2.2.2
    (D.first_square hc σ h2 hρ h hu ht hdv rise)

/-- Replace the support by a pair through any maximizing singleton.
The second prime can be chosen outside any finite set. -/
theorem ReadySource.primitive_repeats (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint)
    {w : Finset P}
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint w)
    {i : P} (mi : MaxThrough T h2 hρ {i}) (avoid : Finset P) :
    ∃ r ∉ insert i avoid, ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint (insert r {i}) := by
  have rise : 1 < ordExp p (κ w) := by rw [(full_at T h2 hρ).mpr prim]; decide
  obtain ⟨r,hr,high⟩ := D.rise_repeats hc σ h2 hρ h hu ht hdv rise mi avoid
  exact ⟨r,hr,(full_at T h2 hρ).mp (le_antisymm (ordExp_le_zmod (N := 1+1) _) high)⟩

end TauTrack.Corners.InertTwists
