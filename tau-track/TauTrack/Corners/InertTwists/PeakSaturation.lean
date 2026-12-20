/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PeakAccount
public import TauTrack.Corners.InertTwists.WalkTerminal

/-!
# When one more Selmer digit would be redundant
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

variable {N : ℕ}

/-- A successful prefix through the working depth determines the
Selmer size. Any further successful steps have zero gain. -/
theorem size_of_universal (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (hn : m ≤ N)
    (rule : UniversalSteps (m := m) pts h2 hρ N) :
    selmerSize W (p^(m+1)) = p^(2*(M₀ (2*N) - 1)) := by
  obtain ⟨f,start,hm,step⟩ := (universal_iff_walk pts h2 hρ hB hv he N ∅).mp rule
  have count := (walk_terminal pts h2 hρ hB hv he f (fun n lt =>
    have hj := lt.trans_le hn
    ⟨(hm n hj.le).2.2.1,(hm n hj.le).2.2.2.1,(hm n hj.le).2.2.2.2,step n hj⟩) start).2
  have em := peak_eq pts h2 hρ (hm m hn).2.2.2.1
  rw [(hm m hn).1] at em
  have tail (j : ℕ) (lo : m ≤ j) (hi : j ≤ N) : M₀ (2*j) = M₀ (2*m) := by
    induction j,lo using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have zero : c₀ (2*j) = 0 := invFactorExp_eq_zero_of_ge
        ((factor_length pts h2 hρ hB hv he).trans (Nat.mul_le_mul_left 2 hj))
      rw [Nat.mul_succ,peak_step pts h2 hρ hB hv he j,zero,
        (universal_iff_defect pts h2 hρ hB hv he N).mp rule j hi,
        Nat.add_zero,ih (by omega)]
  rw [tail N hn le_rfl,em,count]

/-- The two-unit cost of a defect rounds an odd lower bound up. -/
theorem universal_of_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (hn : m ≤ N)
    (lower : p^(2*(M₀ (2*N) - 1) - 1) ∣ selmerSize W (p^(m+1))) :
    UniversalSteps (m := m) pts h2 hρ N := by
  have size := (strict_empty_size (hK := hK) σ W h2 B m).trans
    (natCard_eq_pow_lenExp (p := p) (N := m+1) G₀ (fun x => strict_kill x))
  rw [size,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at lower
  have eq := selmer_account pts h2 hρ hB hv he hn
  apply (universal_iff_defect pts h2 hρ hB hv he N).mpr
  intro n lt
  have le := Finset.single_le_sum (f := D₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr lt)
  omega

theorem universal_iff_size (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (hn : m ≤ N) :
    UniversalSteps (m := m) pts h2 hρ N ↔ selmerSize W (p^(m+1)) = p^(2*(M₀ (2*N) - 1)) := by
  refine ⟨size_of_universal pts h2 hρ hB hv he hn,fun h =>
    universal_of_lower pts h2 hρ hB hv he hn ?_⟩
  rw [h]
  exact pow_dvd_pow _ (Nat.sub_le _ _)

end TauTrack.Corners.InertTwists
