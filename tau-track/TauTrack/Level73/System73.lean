/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.SystemDenom
public import TauTrack.Level73.BasePoint73
public import TauTrack.Level73.Modularity73

/-!
# The Heegner point system of `73a1` over `Kneg2 = ℚ(√−2)`

Instantiates the general denominator Heegner-system theorem (`ringClassHeegnerPointsOfDenomBase`,
`SystemDenom.lean`) for the elliptic curve `E73Q = 73a1 : y² + xy = x³ − x² + 4x − 3` over
`Kneg2 = ℚ(√−2)` with Fricke sign `−1` and a **finite** excluded-prime set `badPrimes73`:

* `heckeT_cusp73_prime`: for every prime `ℓ`,
  `heckeTCuspNat 2 ℓ (res cusp73) = ((qExpansion 1 cusp73).coeff ℓ) • res cusp73`, from
  `newform73.heckeTCuspNat_eq_qExpansion_coeff_smul`.
* `hecke73`: the Eichler–Shimura Hecke relation on `bridge73.param` at every rational place
  `v ∉ badPrimes73Base`.
* `denomBaseOne73`: `DenomBaseOne denom73 fricke73 frickeBezout73 Kneg2 finrank_Kneg2`,
  constructed automatically via `DenomBaseOne.ofEtaUnitPoly`.
* `badPrimes73`, `finite_badPrimes73`, `hasGoodReductionAt_E73Q_of_not_mem`: finite bad-prime
  set and good reduction outside `badPrimes73`.
* **`ringClassHeegnerPoints73`**: `RingClassHeegnerPoints finrank_Kneg2 hdiscr_Kneg2 σ₀ E73Q p
  badPrimes73 hasGoodReductionAt_E73Q_of_not_mem (-1) yK73` with no hypotheses.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve IsDedekindDomain ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom TauTrack.Kolyvagin
open TauTrack.PeriodBridge TauTrack.Manin.LevelN
open scoped MatrixGroups NumberField

noncomputable section

namespace TauTrack.Level73

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

private theorem fact_prime_73_sys : Fact (Nat.Prime 73) := ⟨prime_73⟩
attribute [local instance] fact_prime_73_sys

/-! ## Hecke eigenform relation for `cusp73` and Eichler–Shimura on `bridge73.param` -/

/-- **`T_ℓ (res cusp73) = a_ℓ(cusp73) • res cusp73`** for every prime `ℓ`. -/
theorem heckeT_cusp73_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 73) 2 ℓ (res cusp73) =
      ((qExpansion 1 cusp73).coeff ℓ) • res cusp73 := by
  have hres : newform73.toCuspForm = res cusp73 := by
    ext τ
    exact congrFun coe_newform73 τ
  have hT := newform73.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp73)).coeff ℓ = (qExpansion 1 cusp73).coeff ℓ := rfl
  rwa [hcoe] at hT

/-- Base bad-prime set `{73}` of `E73Q`. -/
def badPrimes73Base : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 73}

theorem finite_badPrimes73Base : badPrimes73Base.Finite := by
  have hsub : badPrimes73Base =
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹' {73} :=
    rfl
  rw [hsub]
  refine Set.Finite.preimage ?_ (Set.finite_singleton 73)
  exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn

theorem hasGoodReductionAt_E73Q_of_not_mem_base (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes73Base) : HasGoodReductionAt E73Q v := by
  refine hasGoodReductionAt_of_not_dvd curve73a1 v ?_
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hq73 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 73 := fun h ↦ hv h
  exact not_dvd_Δ_curve73a1 hq hq73

open scoped Classical in
/-- **Eichler–Shimura Hecke relation on `bridge73.param`** at every good rational place
`v ∉ badPrimes73Base`. -/
theorem hecke73 (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes73Base) (τ : ℍ) :
    ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        bridge73.param
          (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
      frobeniusTraceAt E73Q v (hasGoodReductionAt_E73Q_of_not_mem_base v hv) •
        bridge73.param τ := by
  set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓ73 : ℓ ≠ 73 := fun h ↦ hv h
  have hndvd : ¬ ℓ ∣ 73 := fun hd ↦ hℓ73 ((Nat.prime_dvd_prime_iff_eq hℓ prime_73).mp hd)
  have hT : heckeTCuspNat (N := 73) 2 ℓ (res bridge73.f) =
      ((frobeniusTraceAt E73Q v (hasGoodReductionAt_E73Q_of_not_mem_base v hv) : ℂ)) •
        res bridge73.f := by
    have htr : ((frobeniusTraceAt E73Q v (hasGoodReductionAt_E73Q_of_not_mem_base v hv) : ℂ)) =
        (qExpansion 1 cusp73).coeff ℓ := by
      rw [frobeniusTraceAt_baseChange_eq curve73a1 v (hasGoodReductionAt_E73Q_of_not_mem_base v hv)]
      exact traces73 ℓ
    rw [htr]
    exact heckeT_cusp73_prime hℓ
  exact PeriodBridge.sum_param_primitiveReps_of_heckeT bridge73 hℓ hndvd _ hT τ

/-! ## `DenomBaseOne` and `RingClassHeegnerPoints` for `73a1` over `Kneg2` -/

/-- **Class-number-one denominator base data for `73a1` over `Kneg2 = ℚ(√−2)`**, assembled via
`DenomBaseOne.ofEtaUnitPoly`. -/
def denomBaseOne73 :
    DenomBaseOne denom73 fricke73 frickeBezout73 Kneg2 finrank_Kneg2 :=
  DenomBaseOne.ofEtaUnitPoly finrank_Kneg2 hdiscr_Kneg2 hCl_Kneg2
    H73Neg2 H73Neg2_mul H73Neg2_ne ιKneg2 tau73Neg2 yK73
    mapPointKToC_yK73 hlat_top_73 hlat_bot_73 hconj_tau73Neg2
    t0_73 ιKneg2_t0_73 t0_73_ne_zero d73_tau73Neg2_ne_zero d73_fricke_tau73Neg2_ne_zero

/-- The **finite** set of excluded rational primes for `ringClassHeegnerPoints73`. -/
def badPrimes73 : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  denomBadPrimes badPrimes73Base 73 Kneg2 frickeBezout73

theorem finite_badPrimes73 : badPrimes73.Finite :=
  finite_denomBadPrimes finite_badPrimes73Base 73 Kneg2 frickeBezout73

theorem hasGoodReductionAt_E73Q_of_not_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes73) : HasGoodReductionAt E73Q v :=
  hasGoodReductionAt_E73Q_of_not_mem_base v fun h ↦ hv (Or.inl (Or.inl h))

open scoped Classical in
/-- **The unconditional Heegner point system of `73a1` over `Kneg2 = ℚ(√−2)`**, with finite
excluded-prime set `badPrimes73`, Fricke sign `−1`, and base point `yK73`. -/
def ringClassHeegnerPoints73 (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg2 hdiscr_Kneg2 σ₀ E73Q p badPrimes73
      hasGoodReductionAt_E73Q_of_not_mem (-1) yK73 :=
  ringClassHeegnerPointsOfDenomBase frickeBezout73 finrank_Kneg2 denomBaseOne73
    badPrimes73Base σ₀ hasGoodReductionAt_E73Q_of_not_mem_base
    (fun q τ ↦ hecke73 q.1.v (fun h ↦ q.2 (Or.inl (Or.inl h))) τ)

end TauTrack.Level73
