/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EarlyRepeat

/-!
# The first three peaks as a test for a quadratic divisor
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

/-- A failure at the pair peak needs room for the singleton jump
to repeat at the triple peak. In particular it requires m ≥ 3. -/
theorem ReadySource.pair_jump (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (short : ¬ p^(2*(M₀ 2-1)) ∣ X₀) :
    1 < M₀ 1 ∧ M₀ 1 < M₀ 2 ∧ M₀ 3 = M₀ 2 + (M₀ 1-1) ∧ M₀ 2 + (M₀ 1-1) ≤ m+1 := by
  have he := (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
  have low (n : ℕ) : 1 ≤ M₀ n :=
    he.ge.trans (le_peak T h2 hρ (by simp : (∅ : Finset P).card ≤ n))
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero (by have := low 1; omega : M₀ 1 ≠ 0)
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero (by have := low 2; omega : M₀ 2 ≠ 0)
  obtain ⟨w,cw,mw⟩ := exists_level_max (m := m) T h2 hρ D.finite_excluded 2
  have hw := (peak_eq T h2 hρ mw).symm
  rw [cw,eb] at hw
  rw [eb,show b.succ - 1 = b by omega] at short
  have prior (t : Finset P) (ht' : t.card < w.card) : ordExp p (κ t) ≤ d+1 :=
    (le_peak T h2 hρ (by omega : t.card ≤ 1)).trans ed.le
  obtain ⟨pos,lt,eq,-⟩ := D.early_repeat hc σ h2 hρ h hu ht hdv ed
    (by rw [cw]; decide : Even w.card) mw hw prior short
  rw [cw,show 2+1 = (3 : ℕ) by decide] at eq
  have cap := peak_ceiling (m := m) T h2 hρ D.finite_excluded 3
  omega

/-- Only the first three peaks are used. The test includes every
profile at depth at most two. -/
theorem ReadySource.pair_divisor (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (test : m ≤ 2 ∨ M₀ 1 = 1 ∨ M₀ 1 = M₀ 2 ∨ M₀ 3 < M₀ 2 + (M₀ 1-1) ∨
      m+1 < M₀ 2 + (M₀ 1-1)) : p^(2*(M₀ 2-1)) ∣ X₀ := by
  by_contra short
  obtain ⟨pos,lt,eq,cap⟩ := D.pair_jump hc σ h2 hρ h hu ht hdv short
  omega

end TauTrack.Corners.InertTwists
