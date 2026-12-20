/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormOrbit
public import TauTrack.Corners.InertTwists.ArithmeticConductor

/-!
# Periods of the first higher coefficient measure the strict kernel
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


local notation "H₀" => deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts

/-- Return after n inverse generator steps in the point group modulo
the working modulus. -/
def normReturns (s : Finset P) (i : P) (n : ℕ) : Prop :=
  normPoint H₀ s (s.card+1) - (((H₀).σ s i)⁻¹ ^ n) • normPoint H₀ s (s.card+1) ∈
    nsmulRange (p^(m+1))

theorem ring_norm_period {s : Finset P} {i : P} (hi : i ∈ s) (n : ℕ) :
    normReturns pts h2 s i n ↔ p^(ordExp p (κ s)) ∣ n := by
  unfold normReturns ringClassKappa
  exact normPoint_period H₀ s (by have := hp.out.two_le; omega) hi _ _ n

theorem norm_period_power {s : Finset P} {i : P} (hi : i ∈ s) (a : ℕ) :
    normReturns pts h2 s i (p^a) ↔ ordExp p (κ s) ≤ a := by
  rw [ring_norm_period pts h2 hρ hi,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]

include hρ in
/-- On a nonempty support the period is maximal precisely for a
primitive point. It suffices to test one direction at p^m. -/
theorem norm_period_primitive {s : Finset P} {i : P} (hi : i ∈ s) :
    ¬ normReturns pts h2 s i (p^m) ↔ ∀ a, p • a ≠ (H₀).derivativePoint s := by
  rw [norm_period_power pts h2 hρ hi,← full_at pts h2 hρ]
  have := ordExp_le_zmod (p := p) (N := m+1) (κ s)
  omega

/-- The extra iterations needed by all children of a maximizer
measure the exponent of the strict group of opposite sign. -/
theorem strict_period_test (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s) (avoid : Finset P) (d : ℕ) :
    (∀ x, StrictAt σ s (-δ) x → p^d • x = 0) ↔
      ∀ r ∉ s ∪ avoid, normReturns pts h2 (insert r s) r (p^(k+1+d)) := by
  rw [strict_gain pts h2 hρ hB hv fs es ms avoid d]
  exact forall_congr' fun r => forall_congr' fun _ =>
    (norm_period_power pts h2 hρ (Finset.mem_insert_self r s) _).symm

end TauTrack.Corners.InertTwists
