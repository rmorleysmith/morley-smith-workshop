/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MaxChain

/-!
# The bottom of a chain and the undoubled trace

A chain witnesses nonvanishing on its own. Conversely a trace of exact
depth m starts at order p in the system modulo p^(m+1).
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

theorem PairChain.nonzero {s : Finset P} (c : PairChain pts h2 hρ s k) : κ s ≠ 0 := by
  cases c with
  | finish _ bound last =>
    have h := (ring_primitive_iff pts h2 hρ s).mpr last
    intro hz
    exact h (by rw [hz, nsmul_zero])
  | step hl hr hk hz =>
    intro he
    rw [he,map_zero] at hz
    simp [ordExp] at hz

theorem chain_trace (c : PairChain (m := m) pts h2 hρ ∅ 0) :
    ∀ Q, p^(m+1) • Q ≠ Y := by
  have he := PairChain.nonzero pts h2 hρ c
  unfold ringClassKappa at he
  dsimp only at he
  exact (HeegnerSystem.kappa_empty_ne_zero_iff _ _ _
    (deepHeegnerSystem_basePointCoeff_yK hK hd h2 (Nat.succ_pos m) pts)).mp he

theorem bottom_order (ht : ∀ Q, p^(m+1) • Q ≠ Y) (hdv : ∃ Q, p^m • Q = Y) :
    ordExp p (κ ∅) = 1 := by
  have hn := (ordExp_eq_zero_iff
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ ∅))).not.mpr
      (bottom_ne pts h2 hρ ht)
  have hk : p^1 • κ ∅ = 0 := by
    unfold ringClassKappa
    dsimp only
    rw [HeegnerSystem.kappa_empty_eq_kummerMap _ _ _
      (deepHeegnerSystem_basePointCoeff_yK hK hd h2 (Nat.succ_pos m) pts),
      ← map_nsmul, WeierstrassCurve.kummerMap_eq_zero_iff]
    obtain ⟨Q,hQ⟩ := hdv
    exact ⟨Q,by rw [pow_one, pow_succ', mul_smul, hQ]⟩
  have := ordExp_le_of_pow_nsmul hk
  omega

end TauTrack.Corners.InertTwists
