/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NegativeTest

/-!
# The negative Selmer bound is equivalent to no gain above one maximal singleton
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

/-- Every maximal singleton detects the trace. Otherwise the singleton
itself would be a fixed Selmer class and force a larger singleton. -/
theorem maximal_detects (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {i : P} (mi : MaxThrough pts h2 hρ {i}) : L i.1 (κ ∅) ≠ 0 := by
  intro hz
  have hpos := he.ge.trans (mi ∅ (by simp))
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hs := subset_descent pts h2 hρ hv (w := {i}) (by
    intro t ht _ j hj
    have hc := Finset.card_lt_card ht
    rw [Finset.card_singleton] at hc
    rw [Finset.card_eq_zero.mp (by omega : t.card = 0),Finset.mem_singleton.mp hj]
    exact hz) {i} (Finset.Subset.refl _)
  obtain ⟨r,hr⟩ := singleton_above_fixed pts h2 hρ hB hv he
    (fun _ hg => singleton_fixed pts h2 hρ hg i) hs.1 hb
  exact hr.not_ge ((mi {r} (by simp)).trans hb.le)

/-- Test any one maximizing singleton, even after finitely many
exceptions. Failure of the negative bound gives a gain outside each list. -/
theorem small_iff_pair_bound (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {i : P} (mi : MaxThrough pts h2 hρ {i}) (avoid : Finset P) :
    (¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) ↔
      ∀ r ∉ insert i avoid, ordExp p (κ (insert r {i})) ≤ ordExp p (κ {i}) := by
  have hi := maximal_detects pts h2 hρ hB hv he mi
  have hpos := he.ge.trans (mi ∅ (by simp))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [negative_strict_iff pts h2 hρ he hi]
  have fs : AtSign ({i} : Finset P) 1 := .inr ⟨by simp,rfl⟩
  simpa only [pow_zero,one_smul,Nat.add_zero,Finset.singleton_union,hk] using
    strict_gain pts h2 hρ hB hv fs hk mi avoid 0

theorem small_of_primitive_singleton (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {i : P} (hi : ordExp p (κ {i}) = m+1) :
    ¬ p^2 ∣ Nat.card (negSlice σ W p m 1) := by
  have mi : MaxThrough pts h2 hρ {i} :=
    fun t _ => (ordExp_le_zmod (p := p) (N := m+1) (κ t)).trans hi.ge
  exact (small_iff_pair_bound pts h2 hρ hB hv he mi ∅).mpr
    (fun _ _ => (ordExp_le_zmod (N := m+1) _).trans hi.ge)

end TauTrack.Corners.InertTwists
