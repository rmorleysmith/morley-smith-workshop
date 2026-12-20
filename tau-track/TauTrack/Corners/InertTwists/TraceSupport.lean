/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentSubsets

/-!
# The divided trace at the primes of an exceptional support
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

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

/-- At every prime in the minimal support the localization of the
Kummer class of every K-point has exponent at most m-b. -/
theorem trace_support (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    (hc : Nat.card W.toAffine.Point = 2)
    (Q : (W⁄K).toAffine.Point)
    {w : Finset P} (hw : ordExp p (κ w) = b+1) (hb : 0 < b)
    (low : ∀ t ⊂ w, ordExp p (κ t) ≤ 1) :
    Even w.card ∧ 2 ≤ w.card ∧ κ w ∈ negSlice σ W p m (m+1) ∧
      ∀ i ∈ w, L i.1 (p^(m-b) • traceClass W p m Q) = 0 := by
  obtain ⟨ew,hz⟩ := support_rise pts h2 hρ hB hv he flat small hw hb low
  obtain ⟨ax,hl⟩ := silent_subsets pts h2 hρ hB hv he flat small hz low w (Finset.Subset.refl w)
  have hx : κ w ∈ negSlice σ W p m (m+1) := ⟨ax,
    pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _,fun _ hg => even_sign pts h2 hρ hg ew⟩
  have hc2 : 2 ≤ w.card := by
    have hn : w.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero.mp h,he] at hw
      omega
    obtain ⟨a,ha⟩ := ew
    omega
  refine ⟨ew,hc2,hx,fun i hi => ?_⟩
  have hq := trace_negative (σ := σ) (m := m) (hK := hK) hc h2 Q
  have hy := (negSlice σ W p m (m+1)).nsmul_mem hq (p^(m-b))
  have hm := ordExp_le_zmod (p := p) (N := m+1) (κ w)
  have ey : p^(b+1) • (p^(m-b) • traceClass W p m Q) = 0 := by
    rw [← mul_smul,← pow_add,show b+1+(m-b) = m+1 by omega]
    exact hq.2.1
  obtain ⟨a,ha⟩ := negative_layer small hx hw hy ey
  rw [ha,map_zsmul,hl _ hi,smul_zero]

end TauTrack.Corners.InertTwists
