/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.UniversalSteps

/-!
# An exact numerical criterion for propagation through any finite height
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀

/-- Difference between the global two-level jump and the next
unused invariant factor. The two-level jump is always at least it. -/
def peakDefect (n : ℕ) : ℕ := M₀ (2*n+2) - (M₀ (2*n) + c₀ (2*n))

local notation "D₀" => peakDefect (m := m) pts h2 hρ

theorem peak_step (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (n : ℕ) :
    M₀ (2*n+2) = M₀ (2*n) + c₀ (2*n) + D₀ n := by
  have h := (factor_bound pts h2 hρ hB hv he n).trans (peak_mono pts h2 hρ hB (Nat.le_succ _))
  exact (Nat.add_sub_of_le h).symm

/-- Quantitative guarantee for every maximizing support. -/
theorem extension_shortfall (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) {n : ℕ}
    {s : Finset P} (hc : s.card = 2*n) (ms : MaxThrough pts h2 hρ s)
    (avoid : Finset P) :
    ∃ r ∉ s ∪ avoid, M₀ (2*n+2) ≤ ordExp p (κ (insert r s)) + D₀ n := by
  have pos : 0 < ordExp p (κ s) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
  obtain ⟨lo,⟨r,hr,er⟩,-⟩ := extension_peak pts h2 hρ hB hv (δ := -1)
    (.inl ⟨by rw [hc]; exact even_two_mul n,rfl⟩) ms pos avoid
  rw [neg_neg] at lo er
  refine ⟨r,hr,?_⟩
  rw [peak_step pts h2 hρ hB hv he n,er,← hc,peak_eq pts h2 hρ ms]
  exact Nat.add_le_add_right (Nat.add_le_add_left lo _) _

/-- The bound is exact on a support reached by a successful prefix. -/
theorem prefix_shortfall (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {n : ℕ} (f : ℕ → Finset P)
    (walk : ∀ j < n, Even (f j).card ∧ MaxThrough pts h2 hρ (f j) ∧
      0 < ordExp p (κ (f j)) ∧ MaxPair pts h2 hρ (f j) (f (j+1))) (start : f 0 = ∅)
    (ms : MaxThrough pts h2 hρ (f n)) (avoid : Finset P) :
    (∃ r ∉ f n ∪ avoid, ordExp p (κ (insert r (f n))) + D₀ n = M₀ (2*n+2)) ∧
    ∀ j ∉ f n, ordExp p (κ (insert j (f n))) + D₀ n ≤ M₀ (2*n+2) := by
  obtain ⟨hc,tail⟩ := prefix_factors pts h2 hρ hB hv f walk start n le_rfl
  have pos : 0 < ordExp p (κ (f n)) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
  obtain ⟨-,⟨r,hr,er⟩,bound⟩ := extension_peak pts h2 hρ hB hv (δ := -1)
    (.inl ⟨by rw [hc]; exact even_two_mul n,rfl⟩) ms pos avoid
  rw [neg_neg] at er bound
  have eh := tail 0
  rw [strict_first] at eh
  change c₀ (2*n) = _ at eh
  have eq := peak_eq pts h2 hρ ms
  rw [hc] at eq
  rw [peak_step pts h2 hρ hB hv he n,eq,eh]
  exact ⟨⟨r,hr,by rw [er]⟩,fun j hj => Nat.add_le_add_right (bound j hj) _⟩

theorem universal_iff_defect (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (N : ℕ) :
    UniversalSteps (m := m) pts h2 hρ N ↔ ∀ n < N, D₀ n = 0 := by
  constructor
  · intro h n hn
    obtain ⟨f,h0,hm,step⟩ := walk_of_universal pts h2 hρ hB (by omega) h ∅
    have eq := prefix_jumps pts h2 hρ hB hv f
      (fun j hj => ⟨(hm j hj.le).2.2.1,(hm j hj.le).2.2.2.1,(hm j hj.le).2.2.2.2,step j hj⟩)
      h0 n hn
    rw [peakDefect,eq,Nat.sub_self]
  intro flat s lt hs ms
  obtain ⟨n,hc⟩ := hs
  rw [← two_mul] at hc
  have pos : 0 < ordExp p (κ s) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
  apply reaches_of_factor pts h2 hρ hB hv (hc.symm ▸ even_two_mul n) ms pos
  rw [hc]
  exact Nat.sub_eq_zero_iff_le.mp (flat n (by omega))

end TauTrack.Corners.InertTwists
