/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.WalkPrimary

/-!
# Uniform entropy of the signed strict kernels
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

/-- At either parity, every nonzero strict group admits two fresh
local measurements of the full exponent, with a common fiber size. -/
theorem strict_information (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s)
    {x : UpperH K W p m} (hx : StrictAt σ s (-δ) x) (nx : x ≠ 0) (avoid : Finset P) :
    ∃ d > 0, (∀ y, StrictAt σ s (-δ) y → p^d • y = 0) ∧
      (∃ y, StrictAt σ s (-δ) y ∧ ordExp p y = d) ∧
      ∃ i ∉ s ∪ avoid, ∃ r ∉ insert i (s ∪ avoid),
        ordExp p (κ (insert i s)) = k+1+d ∧ ordExp p (κ (insert r s)) = k+1+d ∧
        uniformEntropy (strictGroup σ s (-δ)) = 2 * (d : ℝ) * Real.log p +
          uniformEntropy (strictGroup σ (insert r (insert i s)) (-δ)) := by
  obtain ⟨b,⟨z,hz,ez⟩,kill⟩ := strict_top hx nx
  obtain ⟨i,hi,r,hr,oi,orr,-,e,-⟩ := strict_split pts h2 hρ hB hv fs es ms hz ez kill avoid
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact ⟨b+1,Nat.succ_pos _,kill,⟨z,hz,ez⟩,i,hi,r,hr,oi,orr,uniformEntropy_of_split_readings e⟩

/-- The log count telescopes along the actual localization kernels.
No probability law on prime choices is used. -/
theorem walk_information (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (f : ℕ → Finset P)
    (walk : ∀ n < m, Even (f n).card ∧ MaxThrough pts h2 hρ (f n) ∧
      0 < ordExp p (κ (f n)) ∧ MaxPair pts h2 hρ (f n) (f (n+1))) (n : ℕ) (hn : n ≤ m) :
    uniformEntropy (strictGroup σ (f 0) 1) =
      2 * ((ordExp p (κ (f n)) - ordExp p (κ (f 0)) : ℕ) : ℝ) * Real.log p +
        uniformEntropy (strictGroup σ (f n) 1) := by
  obtain ⟨-,eq,-⟩ := walk_count pts h2 hρ hB hv f walk n hn
  have pos : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hj : (Nat.card (strictGroup σ (f n) 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [uniformEntropy_eq_log_card,uniformEntropy_eq_log_card,eq,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ pos) hj,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]

end TauTrack.Corners.InertTwists
