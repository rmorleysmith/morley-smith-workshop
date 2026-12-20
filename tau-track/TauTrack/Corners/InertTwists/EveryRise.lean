/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EverySite

/-!
# A rise anywhere repeats through every maximizing singleton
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

/-- The support of the rise may be arbitrarily large. -/
theorem ReadySource.first_square (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {u : Finset P} (rise : 1 < ordExp p (κ u)) : p^2 ∣ X₀ := by
  apply D.quadratic_first_square hc σ h2 hρ h hu ht hdv rise
  intro w _ _ hw _ _
  exact D.every_visible hc σ h2 hρ h hu ht (Finset.card_pos.mp (by omega))

/-- The new prime can avoid any finite list, including the old support. -/
theorem ReadySource.rise_repeats (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {u : Finset P} (rise : 1 < ordExp p (κ u))
    {i : P} (mi : MaxThrough T h2 hρ {i}) (avoid : Finset P) :
    ∃ r ∉ insert i avoid, 1 < ordExp p (κ (insert r {i})) := by
  apply (D.quadratic_iff_pair hc σ h2 hρ h hu ht hdv mi avoid).mp
  intro eq
  have lower := D.first_square hc σ h2 hρ h hu ht hdv rise
  rw [eq] at lower
  exact hp.out.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans lower)

include hc σ h2 in
/-- Full quadratic size from a primitive pair. Neither prime needs
to maximize the singleton order. -/
theorem ReadySource.quadratic_of_primitive_pair (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w) :
    X₀ = p^(2*m) := by
  have hρ := h.image p h2
  exact D.quadratic_of_visible hc σ h2 hρ h hu ht hdv ((full_at T h2 hρ).mpr prim)
    (.inl pair.le) (D.every_visible hc σ h2 hρ h hu ht (Finset.card_pos.mp (by omega)))

/-- At every depth one primitive pair supplies fresh adjacent maxima
at every size, even when the first two peaks differ. -/
theorem ReadySource.adjacent_of_primitive_pair (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    {s : Finset P} (ms : MaxThrough T h2 hρ s) (avoid : Finset P) :
    ∃ r ∉ s ∪ avoid, MaxThrough T h2 hρ (insert r s) := by
  have lower : p^(2*m-1) ∣ X₀ := by
    rw [D.quadratic_of_primitive_pair hc σ h2 h hu ht hdv pair prim]
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  exact (D.quadratic_peaks hc σ h2 hρ h hu ht hdv lower).1 s ms avoid

include hc σ h2 in
theorem ReadySource.chain_of_primitive_pair (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    ChainInput N q E W p m := by
  have hρ := h.image p h2
  exact D.chain_of_visible hc σ h2 hρ h hu ht hdv pair prim
    (D.every_visible hc σ h2 hρ h hu ht (Finset.card_pos.mp (by omega))) small

end TauTrack.Corners.InertTwists
