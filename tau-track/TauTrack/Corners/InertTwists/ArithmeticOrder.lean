/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.ArithmeticConductor

/-!
# The loss from the arithmetic derivative on supports of prime power size
-/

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
local notation "emb" => kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p)
  (B₁ := B) (Nat.succ_pos m)
local notation "ℓ" => fun i : P => kolyvaginPrime K W p B (emb i)
local notation "c₀" => fun s : Finset P => kolyvaginConductor (s.map emb)


/-- The conductor derivative measures the class multiplied by the
support size. At size p the scalar loses exactly one layer of any
nonzero class, in contrast to the next coefficient's period. -/
theorem conductor_derivative_order (s : Finset P) (hs : s.card = p^d) :
    ordExp p (arithmeticDerivative (c₀ s) • κ s) = ordExp p (κ s) - d := by
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  rw [conductor_derivative_conj pts h2 hρ hg,hs,ordExp_nsmul_pow
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
  rcases Nat.even_or_odd s.card with ev | od
  · rw [signed_derivative pts h2 hρ hg (show AtSign s (-1) from .inl ⟨ev,rfl⟩),
      neg_one_zsmul,ordExp_neg]
  rw [signed_derivative pts h2 hρ hg (show AtSign s 1 from .inr ⟨od,rfl⟩),one_smul]

end TauTrack.Corners.InertTwists
