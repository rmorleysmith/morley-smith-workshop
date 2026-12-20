/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ArithmeticResidue
public import TauTrack.Corners.InertTwists.NormKernel

/-!
# The arithmetic derivative on actual deep Kolyvagin conductors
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

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

local notation "emb" => kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p)
  (B₁ := B) (Nat.succ_pos m)
local notation "ℓ" => fun i : P => kolyvaginPrime K W p B (emb i)
local notation "c₀" => fun s : Finset P => kolyvaginConductor (s.map emb)

include pts h2 in
theorem conductor_inverse (i : P) : ((ℓ i : ℕ) : ZMod (p^(m+1)))⁻¹ = -1 :=
  (auxiliary_inverse (show p^(m+1) ∣ ℓ i + 1 from (H₀).p_dvd_m i)).2

include pts h2 in
theorem conductor_residue (s : Finset P) :
    Ω (c₀ s) = s.card ∧ ((c₀ s : ℕ) : ZMod (p^(m+1))) = (-1)^s.card ∧
    (arithmeticDerivative (c₀ s) : ZMod (p^(m+1))) =
      -(s.card : ZMod (p^(m+1))) * (-1)^s.card := by
  have e : c₀ s = ∏ i ∈ s, ℓ i := by
    change conductorOf _ _ = _
    rw [conductorOf,Finset.prod_map]
  rw [e]
  exact auxiliary_product s ℓ (fun _ _ => kolyvaginPrime_prime _) (fun i _ => (H₀).p_dvd_m i)

/-- With source sign −1, the arithmetic derivative acts on the
descended class as the support size times conjugation. The factor
cannot in general be cancelled. -/
theorem conductor_derivative_conj {g : AbsoluteGaloisGroup ℚ}
    (hg : g ∉ σ.fieldRange.fixingSubgroup) (s : Finset P) :
    arithmeticDerivative (c₀ s) • κ s =
      s.card • galoisConj ℚ K σ W (p^(m+1)) g (κ s) := by
  have conj : galoisConj ℚ K σ W (p^(m+1)) g (κ s) =
      ((-1 : ℤ) * (-1)^s.card) • κ s := by
    unfold ringClassKappa
    exact (deepHeegnerConj hK hd h2 (Nat.succ_pos m) hρ pts hg).galoisConj_kappa _ _ s
  rw [conj,← Nat.cast_smul_eq_nsmul (R := ZMod (p^(m+1))),
    (conductor_residue pts h2 s).2.2,← Int.cast_smul_eq_zsmul (R := ZMod (p^(m+1))),
    ← Nat.cast_smul_eq_nsmul (R := ZMod (p^(m+1))) s.card,← mul_smul,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,← mul_assoc,mul_neg_one]

end TauTrack.Corners.InertTwists
