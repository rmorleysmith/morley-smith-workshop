/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceSupport
public import TauTrack.Corners.InertTwists.DerivativeCongruence

/-!
# All levels supported on primes killing the divided trace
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
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))
local notation "D" => deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts

/-- The primes can be chosen in any order and any number. Every
derivative on this set is Selmer. On the odd levels it vanishes,
on even levels it lies on the line of the divided trace. -/
theorem silent_tower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    (hc : Nat.card W.toAffine.Point = 2)
    {Q : (W⁄K).toAffine.Point} (hQ : p^m • Q = Y)
    {w : Finset P} (zero : ∀ i ∈ w, L i.1 (traceClass W p m Q) = 0) :
    ∀ t ⊆ w, κ t ∈ S ∧ (Odd t.card → κ t = 0) ∧
      (∃ c : ℤ, κ t = c • traceClass W p m Q) ∧
      ∀ i ∈ w, L i.1 (κ t) = 0 := by
  have hx := trace_negative (σ := σ) (m := m) (hK := hK) hc h2 Q
  have ex : ordExp p (traceClass W p m Q) = m+1 := by
    have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (traceClass W p m Q)
    have hn : p^m • traceClass W p m Q ≠ 0 := by
      rw [trace_bottom pts h2 hρ hQ]
      exact (bottom_residual pts h2 hρ he).2
    exact le_antisymm (ordExp_le_of_pow_nsmul hk)
      (Nat.lt_of_not_ge ((pow_nsmul_eq_zero_iff_ordExp_le hk m).not.mp hn))
  have odd (t : Finset P) (ht : κ t ∈ S) (ot : Odd t.card) : κ t = 0 :=
    fixed_zero_of_flat pts h2 hρ hB hv he flat ht (fun _ hg => odd_fixed pts h2 hρ hg ot)
  have span (t : Finset P) (ht : κ t ∈ S) : ∃ c : ℤ, κ t = c • traceClass W p m Q := by
    rcases Nat.even_or_odd t.card with et | ot
    · have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ t)
      exact negative_layer small hx ex ⟨ht,hk,fun _ hg => even_sign pts h2 hρ hg et⟩ hk
    exact ⟨0,by rw [odd _ ht ot,zero_zsmul]⟩
  have kill (t : Finset P) (ht : κ t ∈ S) (i : P) (hi : i ∈ w) : L i.1 (κ t) = 0 := by
    obtain ⟨c,hc'⟩ := span t ht
    rw [hc',map_zsmul,zero _ hi,smul_zero]
  intro t ht
  have ax := (subset_descent pts h2 hρ hv (fun s _ => kill s) t ht).1
  exact ⟨ax,odd t ax,span t ax,kill t ax⟩

/-- The comparison on points holds in the level group, with the same
coefficient as the comparison in cohomology. -/
theorem trace_congruence {Q : (W⁄K).toAffine.Point} {c : ℤ} {t : Finset P} :
    κ t = c • traceClass W p m Q ↔
      ∃ a, ((D).level t).incl ((D).derivativePoint t) =
        (W⁄K).basePointCoeff (c • Q) + p^(m+1) • ((D).level t).incl a := by
  unfold ringClassKappa traceClass
  dsimp only
  rw [← map_zsmul,derivative_kummer_iff]

end TauTrack.Corners.InertTwists
