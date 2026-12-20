/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.VisibleSupport

/-!
# The first quadratic square from a rise at any index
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

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- A failed first square forces both the flat singleton profile
and the residual negative line. No comparison with rational Sha. -/
theorem first_shortfall (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅) (short : ¬ p^(m+1+2*1) ∣ Nat.card S) :
    (∀ j : P, ordExp p (κ {j}) ≤ 1) ∧ ¬ p^2 ∣ Nat.card (negSlice σ W p m 1) := by
  obtain ⟨i,mi,d,ei⟩ := peak_singleton pts h2 hρ hB he
  have lt := (shortfall_line pts h2 hρ hB hv he hz ez mi ei short).1
  refine ⟨fun j => (mi {j} (by simp)).trans (by omega),?_⟩
  have det := maximal_detects pts h2 hρ hB hv he mi
  apply (negative_strict_iff pts h2 hρ he det).mpr
  intro x hx
  by_contra nx
  have ex := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) x)).not.mpr nx
  have fs : AtSign ({i} : Finset P) 1 := .inr ⟨by simp,rfl⟩
  have neg := strict_square pts h2 hρ hB hv fs mi (by omega) hx (by omega : 1 ≤ ordExp p x)
  exact short (joint_dvd (hK := hK) h2 hz (trace_full pts h2 hρ hB hv he ez mi)
    (d := 0) (by simp) neg)

/-- Test only inclusion-minimal rising subsets of the supplied
support. Arbitrary working depth and arbitrary support size. -/
theorem quadratic_first_square (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {u : Finset P} (rise : 1 < ordExp p (κ u))
    (vis : ∀ w ⊆ u, Even w.card → 2 ≤ w.card → 1 < ordExp p (κ w) →
      (∀ t ⊂ w, ordExp p (κ t) ≤ 1) → VisibleSupport pts h2 hρ w) :
    p^(m+1+2*1) ∣ Nat.card S := by
  by_contra short
  obtain ⟨flat,small⟩ := first_shortfall pts h2 hρ hB hv he hz ez short
  obtain ⟨w,hw,b,ew,hb,low⟩ := minimal_rise pts h2 hρ rise
  have ev := (support_rise pts h2 hρ hB hv he flat small ew hb low).1
  have hc : 2 ≤ w.card := by
    have hn : w.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero.mp h,he] at ew
      omega
    obtain ⟨n,hn'⟩ := ev
    omega
  exact invisible_of_children pts h2 hρ hB hv he
    (minimal_children pts h2 hρ hB hv he flat small ew hb low) (vis w hw ev hc (by omega) low)

/-- An externally chosen singleton may certify many primes.
At most one prime of the support may remain unchecked. -/
theorem quadratic_of_singletons (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {u : Finset P} (rise : 1 < ordExp p (κ u))
    (test : ∀ i ∈ u, ∀ j ∈ u, i ≠ j →
      ∃ r : P, L i.1 (κ {r}) ≠ 0 ∨ L j.1 (κ {r}) ≠ 0) :
    p^(m+1+2*1) ∣ Nat.card S := by
  apply quadratic_first_square pts h2 hρ hB hv he hz ez rise
  intro w hw _ hc _ _
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨r,hr⟩ := test i (hw hi) j (hw hj) hne
  exact .inr (.inl (hr.elim (fun h => ⟨i,hi,r,h⟩) (fun h => ⟨j,hj,r,h⟩)))

end TauTrack.Corners.InertTwists
