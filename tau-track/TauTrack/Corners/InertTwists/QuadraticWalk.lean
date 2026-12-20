/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SignedPeak

/-!
# The quadratic size formula and a criterion at arbitrary trace depth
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

attribute [local instance] strict_finite
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
local notation "Adj" => AdjacentThrough (m := m) T h2 hρ

/-- Arbitrary prefix length, including odd endpoints. -/
theorem ReadySource.quadratic_of_adjacent (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (steps : Adj n) : p^(2*(M₀ n-1)) ∣ X₀ := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have lower := adjacent_lower T h2 hρ D.finite_excluded hv he hz ez steps
  rw [hs,pow_add p (m+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)] at lower
  exact lower

/-- From size 2m onward the signed count and the even peak agree
exactly when every earlier maximizing support can take one step.
A single power of p of slack in the lower bound suffices. -/
theorem ReadySource.quadratic_walk (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (hn : m ≤ n) :
    X₀ ∣ p^(2*(M₀ (2*n)-1)) ∧
    (Adj (2*n) ↔ X₀ = p^(2*(M₀ (2*n)-1))) ∧
    (p^(2*(M₀ (2*n)-1)-1) ∣ X₀ ↔ Adj (2*n)) := by
  obtain ⟨hv,he,-,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  rw [signed_size (hK := hK) (σ := σ) (B := D.excluded) h2] at hs
  have upper := pow_dvd_pow p (signed_peak_bound T h2 hρ D.finite_excluded hv he hn)
  rw [hs,pow_add p (m+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)] at upper
  have next : p^(2*(M₀ (2*n)-1)-1) ∣ X₀ → Adj (2*n) := by
    intro le
    have bound := Nat.mul_dvd_mul_left (p^(m+1)) le
    rw [← hs,← pow_add p (m+1),Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at bound
    exact adjacent_of_peak_count T h2 hρ D.finite_excluded hv he hn (by omega)
  have eq (steps : Adj (2*n)) :=
    Nat.dvd_antisymm upper (D.quadratic_of_adjacent hc σ h2 hρ h hu ht hdv steps)
  have weaken (e : X₀ = p^(2*(M₀ (2*n)-1))) : p^(2*(M₀ (2*n)-1)-1) ∣ X₀ := by
    rw [e]
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  exact ⟨upper,⟨eq,next ∘ weaken⟩,next,weaken ∘ eq⟩

/-- The quadratic test is equivalent to the sharp count and to a
finite-depth extension rule with a primitive endpoint. -/
theorem ReadySource.quadratic_sharp (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    (p^(2*m-1) ∣ X₀ ↔ X₀ = p^(2*m)) ∧
    (X₀ = p^(2*m) ↔ Adj (2*m) ∧ M₀ (2*m) = m+1) := by
  have walk := (D.quadratic_walk hc σ h2 hρ h hu ht hdv (le_refl m)).2.1
  have reach (lower : p^(2*m-1) ∣ X₀) : Adj (2*m) ∧ M₀ (2*m) = m+1 := by
    obtain ⟨adj,full,-⟩ := D.quadratic_peaks hc σ h2 hρ h hu ht hdv lower
    refine ⟨fun s _ ms => ?_,full⟩
    simpa using adj s ms ∅
  have count (steps : Adj (2*m) ∧ M₀ (2*m) = m+1) : X₀ = p^(2*m) := by
    simpa only [steps.2,Nat.add_sub_cancel] using walk.mp steps.1
  have weak (e : X₀ = p^(2*m)) : p^(2*m-1) ∣ X₀ := by
    rw [e]
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  exact ⟨⟨count ∘ reach,weak⟩,reach ∘ weak,count⟩

end TauTrack.Corners.InertTwists
