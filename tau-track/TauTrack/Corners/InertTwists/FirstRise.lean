/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.KernelMeans

/-!
# A first increase or a negative Selmer obstruction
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


local notation "M" => peak (m := m) pts h2 hρ

/-- A first rise above order p either occurs already at size one or
appears as an even record. In the latter case, a small negative layer
forces every odd derivative on that support to be zero. -/
theorem first_rise (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {u : Finset P} (hu : 1 < ordExp p (κ u))
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    (∃ i : P, 1 < ordExp p (κ {i})) ∨
    ∃ w : Finset P, w.card ≤ u.card ∧ Even w.card ∧ 1 < ordExp p (κ w) ∧
      (∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ 1) ∧
      (∀ t : Finset P, t ⊂ w → Odd t.card → κ t = 0) ∧
      κ w ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) ∧
      ∀ i ∈ w, locAtPow W p (m+1) i.1 (κ w) = 0 := by
  have h : ∃ n, 1 < M n := ⟨u.card,hu.trans_le (le_peak pts h2 hρ le_rfl)⟩
  obtain ⟨w,hc,hm⟩ := exists_level_max pts h2 hρ (m := m) hB (Nat.find h)
  have hl : w.card ≤ u.card := hc.le.trans (Nat.find_min' h (hu.trans_le (le_peak pts h2 hρ le_rfl)))
  have hw := Nat.find_spec h
  rw [← hc,peak_eq pts h2 hρ hm] at hw
  have h0 : M 0 = 1 := by
    have hmax : MaxThrough (m := m) pts h2 hρ ∅ := by
      intro t ht
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
    exact (peak_eq pts h2 hρ hmax).trans he
  have hlt (n : ℕ) (hn : n < w.card) : M n ≤ 1 :=
    le_of_not_gt (Nat.find_min h (hn.trans_eq hc))
  have ha (t : Finset P) (ht : t.card < w.card) : ordExp p (κ t) ≤ 1 :=
    (le_peak pts h2 hρ le_rfl).trans (hlt _ ht)
  rcases Nat.even_or_odd w.card with ew | ow
  · right
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ w) ≠ 0)
    have recw : RecordAt pts h2 hρ w b :=
      ⟨hm,hb,fun t ht => (ha t ht).trans (by omega)⟩
    exact ⟨w,hl,ew,hw,ha,silent_record pts h2 hρ hB hv recw ew (by omega) small⟩
  left
  obtain ⟨n,hn⟩ := ow
  have hle := odd_le_first pts h2 hρ hB hv (by omega) (even_two_mul n)
  have he' := peak_eq pts h2 hρ hm
  rw [hn] at he'
  have hb := hlt (2*n) (by omega)
  obtain ⟨t,ht,htm⟩ := exists_level_max pts h2 hρ (m := m) hB 1
  have et := peak_eq pts h2 hρ htm
  rw [ht] at et
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ht
  exact ⟨i,by omega⟩

end TauTrack.Corners.InertTwists
