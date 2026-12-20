/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PairOrder

/-!
# Only rises at odd sizes remain after the first pair is flat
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

/-- The endpoint condition and the remaining, genuinely rising, steps.
The empty support already attains the first peak via a singleton. -/
def ReadySource.OddPeaks : Prop :=
  M₀ 2 = M₀ 1 ∧ M₀ (2*m-1) = m+1 ∧
    ∀ s : Finset P, s.Nonempty → Even s.card → s.card < 2*m →
      M₀ s.card < M₀ (s.card+1) → MaxThrough T h2 hρ s →
      ∃ r ∉ s, MaxThrough T h2 hρ (insert r s)

/-- At an exact trace witness this is the entire quadratic test. -/
theorem ReadySource.odd_peaks_iff (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    D.OddPeaks (m := m) hc σ h2 hρ ↔
      p^(2*m-1) ∣ X₀ ∧ ¬ p^2 ∣ Nat.card (negSlice σ W p m 1) := by
  have hB := D.finite_excluded
  have sharp := D.quadratic_sharp hc σ h2 hρ h hu ht hdv
  have line := D.negative_iff_pair_plateau hc σ h2 hρ h hu ht hdv
  have flat_end (flat : M₀ 2 = M₀ 1) : M₀ (2*m) = M₀ (2*m-1) := by
    have le := D.even_gain hc σ h2 hρ h hu ht hdv (even_two_mul m)
    exact le_antisymm (by omega) (peak_mono T h2 hρ hB (Nat.sub_le _ _))
  constructor
  · rintro ⟨flat,top,steps⟩
    refine ⟨sharp.1.mpr (sharp.2.mpr ⟨?_,(flat_end flat).trans top⟩),line.mpr flat⟩
    intro s hs ms
    by_cases jump : M₀ s.card < M₀ (s.card+1)
    · by_cases h0 : s = ∅
      · subst s
        obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ hB
          (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
        exact ⟨i,Finset.notMem_empty _,mi⟩
      have es : Even s.card := by
        by_contra hn
        have ev : Even (s.card+1) := by
          rw [Nat.even_iff] at hn ⊢
          omega
        have le := D.even_gain hc σ h2 hρ h hu ht hdv ev
        rw [Nat.add_sub_cancel] at le
        omega
      exact steps s (Finset.ne_empty_iff_nonempty.mp h0) es hs jump ms
    obtain ⟨r,hr,er⟩ := detect_fresh T h2 hρ hB s ∅
    rw [Finset.union_empty] at hr
    have ge := (peak_eq T h2 hρ ms).le.trans (er.ge.trans (grow_singular T h2 hρ hr).1)
    refine ⟨r,hr,fun t ht => ?_⟩
    exact (le_peak T h2 hρ (ht.trans (Finset.card_insert_le _ _))).trans
      ((le_of_not_gt jump).trans ge)
  rintro ⟨lower,small⟩
  have flat := line.mp small
  obtain ⟨adj,full⟩ := sharp.2.mp (sharp.1.mp lower)
  exact ⟨flat,(flat_end flat).symm.trans full,fun s _ _ hs _ ms => adj s hs ms⟩

end TauTrack.Corners.InertTwists
