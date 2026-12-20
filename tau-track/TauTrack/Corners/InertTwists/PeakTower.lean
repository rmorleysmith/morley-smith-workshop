/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MissBudget
public import TauTrack.Corners.InertTwists.WalkChain

/-!
# Universal attainment and a primitive chain from a lower bound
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

/-- No upper input or exchange hypothesis. An odd lower bound
forces universal extension at every size and primitivity by size 2m. -/
theorem tower_of_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : p^(2*m-1) ∣ selmerSize W (p^(m+1))) :
    (∀ N, UniversalSteps (m := m) pts h2 hρ N) ∧ M₀ (2*m) = m+1 := by
  have all (N : ℕ) : UniversalSteps (m := m) pts h2 hρ N := by
    let j := max N m
    have h : UniversalSteps (m := m) pts h2 hρ j := by
      apply universal_of_lower pts h2 hρ hB hv he (le_max_right _ _)
      have le := peak_ceiling (m := m) pts h2 hρ hB (2*j)
      exact (pow_dvd_pow p (by omega : 2*(M₀ (2*j)-1)-1 ≤ 2*m-1)).trans lower
    exact fun s lt => h s (lt.trans_le (Nat.mul_le_mul_left 2 (le_max_left _ _)))
  rw [size_of_universal pts h2 hρ hB hv he le_rfl (all m),
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at lower
  have lo := peak_mono (m := m) pts h2 hρ hB (Nat.zero_le (2*m))
  rw [peak_start pts h2 hρ he] at lo
  have hi := peak_ceiling (m := m) pts h2 hρ hB (2*m)
  exact ⟨all,by omega⟩

/-- Adapt the recursion in MaxWalk to universal extension. -/
theorem walk_of_tower (hB : B.Finite) (avoid : Finset P)
    (rule : ∀ N, UniversalSteps (m := m) pts h2 hρ N)
    (h0 : 0 < ordExp p (κ ∅)) :
    ∃ f : ℕ → Finset P, f 0 = ∅ ∧ ∀ n,
      (f n).card = 2*n ∧ EvenMaximum pts h2 hρ avoid (f n) ∧
      MaxPair pts h2 hρ (f n) (f (n+1)) := by
  let V := {s : Finset P // EvenMaximum pts h2 hρ avoid s}
  have hs : ∀ a : V, ∃ b : V, MaxPair pts h2 hρ a.val b.val := by
    intro a
    obtain ⟨b,hb,he⟩ := complete_reach pts h2 hρ hB a.property
      (rule (a.val.card+1) a.val (by omega) a.property.2.1 a.property.2.2.1 avoid)
    exact ⟨⟨b,hb⟩,he⟩
  choose step hstep using hs
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  let start : V := ⟨∅,by simp [EvenMaximum,hm,h0]⟩
  let f : ℕ → V := fun n => Nat.rec start (fun _ a => step a) n
  refine ⟨fun n => (f n).val,rfl,fun n => ⟨?_,(f n).property,hstep (f n)⟩⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨ℓ,r,⟨hl,-⟩,hr,hv',-⟩ := hstep (f n)
    change (step (f n)).val.card = _
    rw [hv',Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hl,ih]
    omega

theorem chain_of_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : p^(2*m-1) ∣ selmerSize W (p^(m+1))) :
    PairChain (m := m) pts h2 hρ ∅ 0 := by
  obtain ⟨rule,full⟩ := tower_of_lower pts h2 hρ hB hv he lower
  obtain ⟨f,hf,hw⟩ := walk_of_tower pts h2 hρ hB ∅ rule (by omega)
  have hu := peak_eq pts h2 hρ (hw m).2.1.2.2.1
  rw [(hw m).1,full] at hu
  rw [← hf] at he ⊢
  exact walk_to_chain pts h2 hρ hu.symm f hw 0 he

end TauTrack.Corners.InertTwists
