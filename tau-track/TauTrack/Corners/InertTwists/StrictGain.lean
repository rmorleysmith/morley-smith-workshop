/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictRise

/-!
# The exact exponent of the opposite strict Selmer group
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

/-- A maximizing parent supplies a strict class for each child. -/
theorem child_strict
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s) {r : P} (hr : r ∉ s) :
    StrictAt σ s (-δ) (p^(k+1) • κ (insert r s)) := by
  have bd := bounded_through pts h2 hρ ms es (t := insert r s)
    (Finset.card_insert_le _ _)
  refine ⟨branch_selmer good (ring_away pts h2 hρ hv _) bd,fun _ hg => ?_,fun i hi => ?_⟩
  · rw [map_nsmul,signed_derivative pts h2 hρ hg (fs.insert hr),smul_comm]
  rw [map_nsmul,bd i (Finset.mem_insert_of_mem hi)]

/-- At either parity, an exponent bound on the opposite strict group
is equivalent to the gain bound on every extension outside a finite set.
The set may even contain the primes where the maximum was first seen. -/
theorem strict_gain (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s) (avoid : Finset P) (d : ℕ) :
    (∀ x, StrictAt σ s (-δ) x → p^d • x = 0) ↔
      ∀ r ∉ s ∪ avoid, ordExp p (κ (insert r s)) ≤ k+1+d := by
  constructor
  · intro kill r hr
    have hs : r ∉ s := fun h => hr (Finset.mem_union_left _ h)
    have hx := kill _ (child_strict pts h2 hρ hv fs es ms hs)
    rw [← mul_smul,← pow_add,Nat.add_comm d (k+1)] at hx
    exact ordExp_le_of_pow_nsmul hx
  intro bound x hx
  rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)]
  by_contra! h
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  obtain ⟨r,hr,-,-,hy⟩ := strict_rise pts h2 hρ hB hv fs es hx hb avoid
  exact (Nat.not_le_of_lt h) (by rw [hb]; exact Nat.le_of_add_le_add_left (hy.trans (bound _ hr)))

end TauTrack.Corners.InertTwists
