/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormDepth
public import TauTrack.Corners.InertTwists.StrictGain
public import TauTrack.Corners.InertTwists.JumpLower

/-!
# Reading a strict localization kernel from the norm coefficients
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

/-- The leading coefficient vanishes modulo p^d exactly up to the
complement of the derivative order exponent. -/
theorem ring_norm_depth (s : Finset P) (hl : d ≤ m+1) :
    normPoint H₀ s s.card ∈ nsmulRange (p^d) ↔ ordExp p (κ s) ≤ m+1-d := by
  unfold ringClassKappa
  exact normPoint_order_iff H₀ _ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    (torsion_over_K_eq_zero hK h2 hρ) s hl

/-- Reading one degree later by a difference in any direction
has precisely the same depth at every layer. -/
theorem ring_norm_difference (s : Finset P) {i : P} (hi : i ∈ s) (hl : d ≤ m+1) :
    normPoint H₀ s (s.card+1) - ((H₀).σ s i)⁻¹ • normPoint H₀ s (s.card+1) ∈
      nsmulRange (p^d) ↔ ordExp p (κ s) ≤ m+1-d := by
  rw [range_lower hl (normPoint_difference H₀ s hp.out (by have := hp.out.two_le; omega) hi),
    ← ring_norm_depth pts h2 hρ s hl,range_lower hl (normPoint_leading H₀ s)]

/-- A bound on the exponent of the opposite strict group is equivalent
to simultaneous vanishing at the indicated depth across all fresh
children. Any finite exclusion is allowed. -/
theorem strict_norm_test (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s) (avoid : Finset P) (d : ℕ) :
    (∀ x, StrictAt σ s (-δ) x → p^d • x = 0) ↔
      ∀ r ∉ s ∪ avoid, normPoint H₀ (insert r s) (insert r s).card ∈
        nsmulRange (p^(m+1-(k+1+d))) := by
  rw [strict_gain pts h2 hρ hB hv fs es ms avoid d]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  rw [ring_norm_depth pts h2 hρ _ (Nat.sub_le _ _)]
  have := ordExp_le_zmod (p := p) (N := m+1) (κ (insert r s))
  omega

/-- One observed nonvanishing at depth d bounds the actual kernel
at an even maximum. -/
theorem norm_kernel_divisor (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (ms : MaxThrough pts h2 hρ s)
    (es : ordExp p (κ s) = k+1) {i : P} (hi : i ∉ s)
    (hl : d ≤ m+1)
    (nz : normPoint H₀ (insert i s) (insert i s).card ∉ nsmulRange (p^d)) :
    p^(2*(m+1-d-k)) ∣ kernelSize σ s := by
  rw [ring_norm_depth pts h2 hρ _ hl] at nz
  exact (pow_dvd_pow p (by omega : 2*(m+1-d-k) ≤ 2*(ordExp p (κ (insert i s))-(k+1)))).trans
    (jump_lower pts h2 hρ hB hv hs ms es hi)

end TauTrack.Corners.InertTwists
