/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MissBudget

/-!
# Separating the compulsory negative contribution to a missed pair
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
local notation "D₀" => peakDefect (m := m) pts h2 hρ
local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
local notation "c₁" => invFactorExp p G₁

open TauCeti.AddCommGroup

theorem negative_factor_bound (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (n : ℕ) :
    M₀ (2*n+1) + c₁ (2*n+1) ≤ M₀ (2*n+2) := by
  obtain ⟨s,hc,ms⟩ := exists_level_max (m := m) pts h2 hρ hB (2*n+1)
  have pos : 0 < ordExp p (κ s) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
  obtain ⟨lo,⟨r,hr,er⟩,-⟩ := extension_peak pts h2 hρ hB hv (δ := 1)
    (.inr ⟨⟨n,hc⟩,rfl⟩) ms pos ∅
  change _ ≤ M₀ (2*n+1+1)
  rw [← hc,peak_eq pts h2 hρ ms]
  exact (Nat.add_le_add_left lo _).trans (er.ge.trans
    (le_peak pts h2 hρ (Finset.card_insert_le _ _)))

/-- Every maximizing odd support must have a strict gain when the
corresponding negative invariant factor is nonzero. -/
theorem negative_le_defect (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (n : ℕ) :
    c₁ (2*n+1) ≤ D₀ n := by
  have hi := negative_factor_bound pts h2 hρ hB hv he n
  have lo := factor_bound pts h2 hρ hB hv he n
  rw [peak_step pts h2 hρ hB hv he n] at hi
  omega

theorem negative_length (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) :
    (invariantFactors G₁).length ≤ 2*m+1 := by
  by_contra! h
  have le : ∑ _n ∈ Finset.range (m+1), (1 : ℕ) ≤ ∑ n ∈ Finset.range (m+1), D₀ n := by
    apply Finset.sum_le_sum
    intro n hn
    have lt := Finset.mem_range.mp hn
    exact (invFactorExp_pos_of_lt (p := p) (N := m+1)
      (fun x : G₁ => strict_kill x) (show 2*n+1 < (invariantFactors G₁).length by omega)).trans
        (negative_le_defect pts h2 hρ hB hv he n)
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_range] at le
  have budget := defect_budget pts h2 hρ hB hv he (Finset.range (m+1))
  omega

/-- The first negative coordinate is unpaired. All other negative
coordinates enter in pairs starting at index one. -/
theorem negative_sum (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) {N : ℕ} (hn : m ≤ N) :
    lenExp p G₁ + (∑ n ∈ Finset.range N, (c₁ (2*n+1) - c₁ (2*n+2))) =
      c₁ 0 + 2 * ∑ n ∈ Finset.range N, c₁ (2*n+1) := by
  let _ : Module (ZMod (p^(m+1))) G₁ := AddCommGroup.zmodModule (fun x => strict_kill x)
  have bound := negative_length pts h2 hρ hB hv he
  rw [← sum_invFactorExp_eq_lenExp (N := m+1)
    (show (invariantFactors G₁).length ≤ 2*N+1 by omega)]
  clear hn
  induction N with
  | zero => simp
  | succ n ih =>
    have le : c₁ (2*n+2) ≤ c₁ (2*n+1) :=
      invFactorExp_antitone (p := p) (N := m+1) (fun x : G₁ => strict_kill x) (Nat.le_succ _)
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ _ n,Finset.sum_range_succ _ n]
    omega

end TauTrack.Corners.InertTwists
