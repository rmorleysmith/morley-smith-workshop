/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SignedSize
public import TauTrack.Corners.InertTwists.PairCriterion

/-!
# When the first two sizes decide every subsequent pair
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

/-- Together the signed lower bounds imply primitivity, even when
the negative part excludes a walk by pairs. -/
theorem full_of_joint (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : 2*m + c₁ 0 ≤ lenExp p G₀ + lenExp p G₁ + 1) :
    M₀ (2*m) = m+1 := by
  have sum := negative_sum pts h2 hρ hB hv he (le_refl m)
  have eq := selmer_account pts h2 hρ hB hv he (le_refl m)
  have le : ∑ j ∈ Finset.range m, c₁ (2*j+1) ≤ ∑ j ∈ Finset.range m, D₀ j :=
    Finset.sum_le_sum (fun j _ => negative_le_defect pts h2 hρ hB hv he j)
  have hi := peak_ceiling (m := m) pts h2 hρ hB (2*m)
  omega

theorem first_pair_decides (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : 2*m + c₁ 0 ≤ lenExp p G₀ + lenExp p G₁ + 1) :
    ((∀ N, UniversalSteps (m := m) pts h2 hρ N) ↔ M₀ 2 = M₀ 1) ∧
    (M₀ 2 = M₀ 1 ↔ ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) := by
  have eq : M₀ 2 = M₀ 1 + c₁ 1 := (joint_steps pts h2 hρ hB hv he lower 0).2
  refine ⟨(universal_iff_negative pts h2 hρ hB hv he lower).trans (by omega),?_⟩
  obtain ⟨s,hc,ms⟩ := exists_level_max (m := m) pts h2 hρ hB 1
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
  have e := peak_eq pts h2 hρ ms
  rw [hc] at e
  rw [small_iff_pair_bound pts h2 hρ hB hv he ms ∅]
  constructor
  · intro flat r _
    exact (le_peak pts h2 hρ (s := insert r {i}) (n := 2)
      ((Finset.card_insert_le _ _).trans (by omega))).trans (flat.trans e).le
  intro h
  obtain ⟨r,hr,hm⟩ := adjacent_of_joint pts h2 hρ hB hv he lower ms ∅
  have hrs : r ∉ ({i} : Finset P) := fun a => hr (Finset.mem_union_left _ a)
  have er := peak_eq pts h2 hρ hm
  rw [Finset.card_insert_of_notMem hrs,hc] at er
  exact le_antisymm ((er.le.trans (h r hrs)).trans e.ge)
    (peak_mono pts h2 hρ hB (by decide : 1 ≤ 2))

end TauTrack.Corners.InertTwists
