/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.QuadraticWalk

/-!
# Only the adjacent steps before a given primitive point matter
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
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


local notation "M₀" => peak (m := m) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

local notation "Adj" => AdjacentThrough (m := m) T h2 hρ

/-- Any primitive point fixes the horizon for the adjacent test. -/
theorem ReadySource.quadratic_iff_adjacent (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P}
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w) :
    X₀ = p^(2*m) ↔ Adj w.card := by
  constructor
  · intro eq
    have lower := (D.quadratic_sharp hc σ h2 hρ h hu ht hdv).1.mpr eq
    have all := (D.quadratic_peaks hc σ h2 hρ h hu ht hdv lower).1
    intro s _ ms
    simpa using all s ms ∅
  intro steps
  have peak_full := le_antisymm (peak_ceiling T h2 hρ D.finite_excluded w.card)
    (((full_at T h2 hρ).mpr prim).ge.trans (le_peak T h2 hρ le_rfl))
  have lower := D.quadratic_of_adjacent hc σ h2 hρ h hu ht hdv steps
  rw [peak_full,Nat.add_sub_cancel] at lower
  exact Nat.dvd_antisymm (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.2.2.2 lower

/-- A primitive point plus a shortfall locates an earlier maximizer
whose best extension falls strictly below the next global peak. -/
theorem ReadySource.blocked_before (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P}
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (short : X₀ ≠ p^(2*m)) :
    ∃ s : Finset P, s.card < w.card ∧ MaxThrough T h2 hρ s ∧
      ∀ j ∉ s, ordExp p (κ (insert j s)) < M₀ (s.card+1) := by
  by_contra! extend
  apply short
  apply (D.quadratic_iff_adjacent hc σ h2 hρ h hu ht hdv prim).mpr
  intro s hs ms
  obtain ⟨j,hj,le⟩ := extend s hs ms
  exact ⟨j,hj,fun t ht =>
    (le_peak T h2 hρ (ht.trans (Finset.card_insert_le _ _))).trans le⟩

/-- This input allows rises at either parity. The negative residual
test is imposed separately to pass from K to the rational count. -/
theorem ReadySource.chain_of_adjacent (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P}
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (steps : Adj w.card)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    ChainInput N q E W p m := by
  have count := (D.quadratic_iff_adjacent hc σ h2 hρ h hu ht hdv prim).mpr steps
  exact (chain_iff_quadratic h h2).mpr
    (.mk D hc hu ht σ ((D.quadratic_sharp hc σ h2 hρ h hu ht hdv).1.mpr count) small)

end TauTrack.Corners.InertTwists
