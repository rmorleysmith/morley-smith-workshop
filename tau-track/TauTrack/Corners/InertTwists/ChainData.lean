/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EvenGrowth

/-!
# Finite chains of paired derivative steps

The order budget k starts at zero and ends at m. The tests refer only
to the derivative classes, their points and localizations.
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

variable {b k : ℕ}

set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1000000

inductive PairChain : Finset P → ℕ → Prop where
  | finish {k : ℕ} (s : Finset P) (bound : ordExp p (κ s) ≤ k+1)
      (last : ∀ a, p • a ≠
        (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint s) :
      PairChain s k
  | step {s : Finset P} {ℓ r : P} {k b : ℕ} (hl : ℓ ∉ s) (hr : r ∉ insert ℓ s)
      (hk : k ≤ b)
      (hz : ordExp p (locAtPow W p (m+1) r.1 (κ s)) = k+1)
      (ho : ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = b+1)
      (ox : ordExp p (κ (insert ℓ s)) ≤ b+1) (oy : ordExp p (κ (insert r s)) ≤ b+1)
      (hx : BoundedAt k (insert ℓ s) (κ (insert ℓ s)))
      (hy : BoundedAt k (insert r s) (κ (insert r s)))
      (tail : PairChain (insert r (insert ℓ s)) b) :
      PairChain s k

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
theorem next_even {s : Finset P} (hs : Even s.card) {ℓ r : P} (hl : ℓ ∉ s)
    (hr : r ∉ insert ℓ s) : Even (insert r (insert ℓ s)).card := by
  rw [Finset.card_insert_of_notMem hr, Finset.card_insert_of_notMem hl]
  rw [Nat.even_iff] at hs ⊢
  omega


theorem full_at {s : Finset P} :
    ordExp p (κ s) = m+1 ↔ ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint s := by
  rw [← ring_primitive_iff pts h2 hρ, ne_eq,
    pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ s))]
  have := ordExp_le_zmod (p := p) (N := m+1) (κ s)
  omega

end TauTrack.Corners.InertTwists
