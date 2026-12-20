/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PeakDefect

/-!
# Accounting for every missing step in the global tower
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

open TauCeti.AddCommGroup

theorem peak_start (he : ordExp p (κ ∅) = 1) : M₀ 0 = 1 := by
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  exact (peak_eq pts h2 hρ hm).trans he

theorem peak_ceiling (hB : B.Finite) (n : ℕ) : M₀ n ≤ m+1 := by
  obtain ⟨s,rfl,h⟩ := exists_level_max (m := m) pts h2 hρ hB n
  rw [peak_eq pts h2 hρ h]
  exact ordExp_le_zmod (N := m+1) _

/-- No walk assumed. Each defect uses two units of length, in
addition to any difference within a pair of invariant factors. -/
theorem peak_account (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (N : ℕ) :
    2 * M₀ (2*N) = 2 + (∑ j ∈ Finset.range (2*N), c₀ j) +
      (∑ n ∈ Finset.range N, (c₀ (2*n) - c₀ (2*n+1))) +
      2 * ∑ n ∈ Finset.range N, D₀ n := by
  induction N with
  | zero => simp [peak_start pts h2 hρ he]
  | succ n ih =>
    have le : c₀ (2*n+1) ≤ c₀ (2*n) :=
      invFactorExp_antitone (p := p) (N := m+1) (fun x : G₀ => strict_kill x) (Nat.le_succ _)
    rw [Nat.mul_succ,peak_step pts h2 hρ hB hv he n,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    omega

/-- There are at most 2m nontrivial invariant factors. An extra
one would force m+1 strict gains before the coefficient ceiling. -/
theorem factor_length (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) :
    (invariantFactors G₀).length ≤ 2*m := by
  by_contra! h
  have grow (j : ℕ) (hj : j ≤ m+1) : j+1 ≤ M₀ (2*j) := by
    induction j with
    | zero => rw [Nat.mul_zero, peak_start pts h2 hρ he]
    | succ j ih =>
      have lo := ih (by omega)
      have pos : 1 ≤ c₀ (2*j) := invFactorExp_pos_of_lt
        (p := p) (N := m+1) (fun x : G₀ => strict_kill x) (by omega)
      rw [Nat.mul_succ,peak_step pts h2 hρ hB hv he j]
      omega
  exact (Nat.not_succ_le_self _) ((grow _ le_rfl).trans (peak_ceiling pts h2 hρ hB _))

theorem selmer_account (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) {N : ℕ} (hn : m ≤ N) :
    2 * M₀ (2*N) = 2 + lenExp p G₀ +
      (∑ n ∈ Finset.range N, (c₀ (2*n) - c₀ (2*n+1))) +
      2 * ∑ n ∈ Finset.range N, D₀ n := by
  let _ : Module (ZMod (p^(m+1))) G₀ := AddCommGroup.zmodModule (fun x => strict_kill x)
  have h := peak_account pts h2 hρ hB hv he N
  rwa [sum_invFactorExp_eq_lenExp (N := m+1)
    ((factor_length pts h2 hρ hB hv he).trans (Nat.mul_le_mul_left 2 hn))] at h

end TauTrack.Corners.InertTwists
