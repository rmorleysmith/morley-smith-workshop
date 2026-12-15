/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.SystemDenom
import TauTrack.HeegnerDenom.BasePoint37b
import TauTrack.BSDLadder.EichlerShimura37b
import TauTrack.GrossZagier.GrossProjections
import TauTrack.HeegnerBridge.Instances.GenusOneBridge
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector

/-!
# The Heegner point system of `37b1` over `Kneg7 = ℚ(√−7)`

Instantiates the general denominator Heegner-system theorem (`ringClassHeegnerPointsOfDenomBase`,
`SystemDenom.lean`) for the elliptic curve `E37bQ = 37b1 : y² + y = x³ + x² − 23x − 50` over
`Kneg7 = ℚ(√−7)` with Fricke sign `−1` and a **finite** excluded-prime set `badPrimes37b`:

* `heckeT_cusp37b_prime`: for every prime `ℓ ≠ 37`,
  `heckeTCuspNat 2 ℓ (res cusp37b) = ((qExpansion 1 cusp37b).coeff ℓ) • res cusp37b`, deduced from
  `EichlerShimura37b.ab_prime_mul` and `ab_prime_mul_prime_mul` via
  `heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul`.
* `hecke37b`: the Eichler–Shimura Hecke relation on `bridge37b.param` at every rational place
  `v ∉ badPrimes37bBase`.
* `denomBaseOne37b`: `DenomBaseOne denom37b fricke37b frickeBezout37b Kneg7 finrank_Kneg7`,
  constructed automatically via `DenomBaseOne.ofEtaUnit`.
* `badPrimes37b`, `finite_badPrimes37b`, `hasGoodReductionAt_E37bQ_of_not_mem`: finite bad-prime
  set and good reduction outside `badPrimes37b`.
* **`ringClassHeegnerPoints37b`**: `RingClassHeegnerPoints finrank_Kneg7 hdiscr_Kneg7 σ₀ E37bQ p
  badPrimes37b hasGoodReductionAt_E37bQ_of_not_mem (-1) yK37b` with no hypotheses.
-/

open UpperHalfPlane hiding I
open Complex WeierstrassCurve IsDedekindDomain ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2
open TauTrack.S52 TauTrack.BSDLadder.EichlerShimura37b TauTrack.Bridge37b TauTrack.Manin.LevelN
open TauTrack.Heegner.Level37 TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin
open scoped MatrixGroups NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

attribute [local instance] TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

private theorem fact_prime_thirtySeven_sys : Fact (Nat.Prime 37) := ⟨by norm_num⟩
attribute [local instance] fact_prime_thirtySeven_sys

/-! ## Hecke eigenform relation for `cusp37b` and Eichler–Shimura on `bridge37b.param` -/

private theorem res_cusp37b_mem_charSpace :
    res cusp37b ∈ cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
  restrict_mem_cuspFormCharSpace_one cusp37b

/-- **`T_ℓ (res cusp37b) = a_ℓ(cusp37b) • res cusp37b`** for every prime `ℓ ≠ 37`. -/
theorem heckeT_cusp37b_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓ37 : ℓ ≠ 37) :
    heckeTCuspNat (N := 37) 2 ℓ (res cusp37b) =
      ((qExpansion 1 cusp37b).coeff ℓ) • res cusp37b := by
  have hcop : Nat.Coprime ℓ 37 := (Nat.coprime_primes hℓ (by norm_num)).mpr hℓ37
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul (N := 37) (k := 2)
    (χ := (1 : (ZMod 37)ˣ →* ℂˣ)) hℓ hcop res_cusp37b_mem_charSpace]
  intro m
  have hres : ∀ n : ℕ, (qExpansion 1 (res cusp37b)).coeff n = ab n := fun _ ↦ rfl
  have hc : (qExpansion 1 cusp37b).coeff ℓ = ab ℓ := rfl
  simp only [hres, hc, MonoidHom.one_apply, Units.val_one, one_mul]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left k hℓ.pos]
    simpa using ab_prime_mul_prime_mul hℓ hℓ37 k
  · rw [sub_zero]
    exact ab_prime_mul hℓ hd

/-- Base bad-prime set `{37}` of `E37bQ`. -/
def badPrimes37bBase : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 37}

theorem finite_badPrimes37bBase : badPrimes37bBase.Finite := by
  have hsub : badPrimes37bBase =
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹' {37} :=
    rfl
  rw [hsub]
  refine Set.Finite.preimage ?_ (Set.finite_singleton 37)
  exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn

theorem hasGoodReductionAt_E37bQ_of_not_mem_base (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes37bBase) : HasGoodReductionAt E37bQ v := by
  refine hasGoodReductionAt_of_not_dvd curve37b1 v ?_
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hq37 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 37 := fun h ↦ hv h
  exact not_dvd_Δ_curve37b1 hq hq37

open scoped Classical in
/-- **Eichler–Shimura Hecke relation on `bridge37b.param`** at every good rational place
`v ∉ badPrimes37bBase`. -/
theorem hecke37b (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes37bBase) (τ : ℍ) :
    ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        bridge37b.param
          (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
      frobeniusTraceAt E37bQ v (hasGoodReductionAt_E37bQ_of_not_mem_base v hv) •
        bridge37b.param τ := by
  set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓ37 : ℓ ≠ 37 := fun h ↦ hv h
  have hndvd : ¬ ℓ ∣ 37 := fun hd ↦ hℓ37 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp hd)
  have hT : heckeTCuspNat (N := 37) 2 ℓ (res bridge37b.f) =
      ((frobeniusTraceAt E37bQ v (hasGoodReductionAt_E37bQ_of_not_mem_base v hv) : ℂ)) •
        res bridge37b.f := by
    have htr : ((frobeniusTraceAt E37bQ v (hasGoodReductionAt_E37bQ_of_not_mem_base v hv) : ℂ)) =
        (qExpansion 1 cusp37b).coeff ℓ := by
      rw [frobeniusTraceAt_baseChange_eq curve37b1 v (hasGoodReductionAt_E37bQ_of_not_mem_base v hv)]
      exact traces37b ℓ
    rw [htr]
    exact heckeT_cusp37b_prime hℓ hℓ37
  exact PeriodBridge.sum_param_primitiveReps_of_heckeT bridge37b hℓ hndvd _ hT τ

/-! ## `DenomBaseOne` and `RingClassHeegnerPoints` for `37b1` over `Kneg7` -/

theorem t0_37b_ne_zero : t0_37b ≠ 0 := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp [t0_37b] at hre

/-- **Class-number-one denominator base data for `37b1` over `Kneg7 = ℚ(√−7)`**. -/
def denomBaseOne37b :
    DenomBaseOne denom37b fricke37b frickeBezout37b Kneg7 finrank_Kneg7 :=
  DenomBaseOne.ofEtaUnit finrank_Kneg7 hdiscr_Kneg7 hCl_Kneg7
    H37Neg7 H37Neg7_mul H37Neg7_ne ιKneg7_37 tauQ37 yK37b
    mapPointKToC_yK37b hlat_top_37 hlat_bot_37 hconj_tauQ37
    t0_37b ιKneg7_37_t0 t0_37b_ne_zero d37b_tauQ37_ne_zero d37b_fricke_tauQ37_ne_zero

/-- The **finite** set of excluded rational primes for `ringClassHeegnerPoints37b`. -/
def badPrimes37b : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  denomBadPrimes badPrimes37bBase 37 Kneg7 frickeBezout37b

theorem finite_badPrimes37b : badPrimes37b.Finite :=
  finite_denomBadPrimes finite_badPrimes37bBase 37 Kneg7 frickeBezout37b

theorem hasGoodReductionAt_E37bQ_of_not_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes37b) : HasGoodReductionAt E37bQ v :=
  hasGoodReductionAt_E37bQ_of_not_mem_base v fun h ↦ hv (Or.inl (Or.inl h))

open scoped Classical in
/-- **The unconditional Heegner point system of `37b1` over `Kneg7 = ℚ(√−7)`**, with finite
excluded-prime set `badPrimes37b`, Fricke sign `−1`, and base point `yK37b`. -/
def ringClassHeegnerPoints37b (σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg7 hdiscr_Kneg7 σ₀ E37bQ p badPrimes37b
      hasGoodReductionAt_E37bQ_of_not_mem (-1) yK37b :=
  ringClassHeegnerPointsOfDenomBase frickeBezout37b finrank_Kneg7 denomBaseOne37b
    badPrimes37bBase σ₀ hasGoodReductionAt_E37bQ_of_not_mem_base
    (fun q τ ↦ hecke37b q.1.v (fun h ↦ q.2 (Or.inl (Or.inl h))) τ)

end TauTrack.HeegnerDenom
