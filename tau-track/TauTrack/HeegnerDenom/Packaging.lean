/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.SystemDenom
public import TauTrack.PeriodBridge.CentralValue
public import TauTrack.BSDBridge.StrongBSDTamagawa

/-!
# Packaging theorem: Strong BSD at prime level from a two-chart denominator bridge

This module packages the denominator-chart Heegner construction (`HeegnerDenom/SystemDenom.lean`),
the central-value period formula (`PeriodBridge/CentralValue.lean`), and the prime-level Kolyvagin
assembly (`BSDBridge/StrongBSDTamagawa.lean`) into a single reusable theorem for elliptic curves
of prime conductor `N > 2`:

* `strongBSD_of_prime_level_denom_of_L_eq`: sign-agnostic form (`|Δ| = N^m`, either sign of `Δ`),
  taking `L(f, 1) = Ω / m` directly alongside the certified curve invariants, denominator bridge
  `DenomBridge N E`, Fricke relation `fr`, `FrickeBezout` certificate, `DenomBaseOne` data,
  Hecke/modularity identities at good primes, small-prime `Ш[p] = 0` (`p ∣ 2m`), and `(h5)`
  saturation over `K`.
* **`strongBSD_of_prime_level_denom`**: the headline packaging theorem for `Δ = -N^m` with `m`
  prime (`73a1`, `89b1`, `113a1`, ...). Takes **`fr.T₀ ≠ 0`** (finite data from the Fricke
  relation: `T₀ = exp_W(L(f, 1)) ≠ O`, without assuming any Eisenstein congruence), deduces
  `addOrderOf fr.T₀ = m` from `#E(ℚ)_tors = m`, derives `L(f, 1) = Ω / m` from a coarse real
  upper bound `m · L(f, 1) < r · Ω` (`FrickeRelation.L_one_eq_minimalRealPeriod_div_of_lt`), builds
  the `RingClassHeegnerPoints` system with finite excluded set automatically from `DenomBaseOne`
  and the Hecke eigenform relation, and concludes `rank E(ℚ) = 0`, `Ш(E/ℚ) = ⊥`,
  `E.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E.toAffine`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve IsDedekindDomain ModularForm NumberField
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin TauTrack.PeriodBridge
open TauTrack.BSDBridge TauTrack.Manin.LevelN
open scoped MatrixGroups NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

private theorem not_dvd_Δ_of_natAbs_eq_prime_pow {W : WeierstrassCurve ℤ} {N m p : ℕ}
    (hN : N.Prime) (hp : p.Prime) (hΔ : W.Δ.natAbs = N ^ m) (hpN : p ≠ N) :
    ¬ (p : ℤ) ∣ W.Δ := by
  intro hdvd
  have hnat : p ∣ W.Δ.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rw [hΔ] at hnat
  exact hpN ((Nat.prime_dvd_prime_iff_eq hp hN).mp (hp.dvd_of_dvd_pow hnat))

private theorem addOrderOf_eq_prime_of_card_torsion {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {m : ℕ} (hm : m.Prime)
    (htors : Nat.card (AddCommGroup.torsion E.toAffine.Point) = m)
    {T : E.toAffine.Point} (hfin : IsOfFinAddOrder T) (hTne : T ≠ 0) :
    addOrderOf T = m := by
  have hmem : T ∈ AddCommGroup.torsion E.toAffine.Point := (AddCommGroup.mem_torsion _).mpr hfin
  have hdvd : addOrderOf T ∣ m := by
    rw [← htors]
    have h := addOrderOf_dvd_natCard (⟨T, hmem⟩ : AddCommGroup.torsion E.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe] at h
  have hne1 : addOrderOf T ≠ 1 := fun h1 ↦ hTne (by simpa [h1] using addOrderOf_nsmul_eq_zero T)
  exact (hm.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

/-- **Sign-agnostic packaging theorem for prime-level curves with a two-chart denominator bridge**:
internally assembles the bad-prime set, Eichler–Shimura Hecke relation, `RingClassHeegnerPoints`
system, and analytic continuation, and concludes `rank E(ℚ) = 0`, `Ш(E/ℚ) = ⊥`,
`E.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E.toAffine`. -/
theorem strongBSD_of_prime_level_denom_of_L_eq
    (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    {N m : ℕ} [hN : Fact N.Prime] [NeZero N]
    (hN2 : N ≠ 2) (hm0 : 0 < m)
    (hΔ : W.Δ.natAbs = N ^ m) (hcop : IsCoprime W.c₄ W.Δ)
    (ha2 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3)
    (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    (htam : (W.baseChange ℚ).tamagawaProduct (R := ℤ) = m)
    (htors : Nat.card (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) = m)
    (D : DenomBridge N (W.baseChange ℚ))
    (fr : D.base.FrickeRelation (-1))
    (bez : D.FrickeBezout fr)
    (hhecke : ∀ {ℓ : ℕ} [NeZero ℓ], ℓ.Prime → ℓ ≠ N →
      heckeTCuspNat (N := N) 2 ℓ (res D.base.f) =
        ((qExpansion 1 D.base.f).coeff ℓ) • res D.base.f)
    (htraces : ∀ {ℓ : ℕ} [Fact ℓ.Prime], ℓ ≠ N →
      ((W.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℂ) =
        (qExpansion 1 D.base.f).coeff ℓ)
    (hL_eq : ModularForm.L two_pos D.base.f 1 =
      (((W.baseChange ℚ).minimalRealPeriod / (m : ℝ) : ℝ) : ℂ))
    (hsha_small : ∀ {p : ℕ}, p.Prime → p ∣ 2 * m →
      AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (base : DenomBaseOne D fr bez K hK)
    (h5 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ∀ Q : ((W.baseChange ℚ).baseChange K).toAffine.Point, p • Q ≠ base.yK) :
    Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      (W.baseChange ℚ).sha = ⊥ ∧
      (W.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (W.baseChange ℚ).toAffine := by
  classical
  -- Step 1: Base bad-prime set `{N}` and good reduction outside `{N}`.
  let B₀ : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = N}
  have hB₀_fin : B₀.Finite := by
    change ((fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹' {N}).Finite
    refine Set.Finite.preimage ?_ (Set.finite_singleton N)
    exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn
  have hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt (W.baseChange ℚ) v := by
    intro v hv
    refine hasGoodReductionAt_of_not_dvd W v ?_
    exact not_dvd_Δ_of_natAbs_eq_prime_pow hN.out (Rat.HeightOneSpectrum.primesEquiv v).2 hΔ
      (fun h ↦ hv h)
  -- Step 2: Eichler–Shimura Hecke relation on `D.base.param` at every `v ∉ B₀`.
  have hHecke : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ B₀) (τ : ℍ),
      ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
          D.base.param
            (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
              A • τ) =
        frobeniusTraceAt (W.baseChange ℚ) v (hgood₀ v hv) • D.base.param τ := by
    intro v hv τ
    set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hℓN : ℓ ≠ N := fun h ↦ hv h
    have hndvd : ¬ ℓ ∣ N := fun hd ↦ hℓN ((Nat.prime_dvd_prime_iff_eq hℓ hN.out).mp hd)
    have hT : heckeTCuspNat (N := N) 2 ℓ (res D.base.f) =
        ((frobeniusTraceAt (W.baseChange ℚ) v (hgood₀ v hv) : ℂ)) • res D.base.f := by
      have htr : ((frobeniusTraceAt (W.baseChange ℚ) v (hgood₀ v hv) : ℂ)) =
          (qExpansion 1 D.base.f).coeff ℓ := by
        rw [frobeniusTraceAt_baseChange_eq W v (hgood₀ v hv)]
        exact htraces hℓN
      rw [htr]
      exact hhecke hℓ hℓN
    exact PeriodBridge.sum_param_primitiveReps_of_heckeT D.base hℓ hndvd _ hT τ
  -- Step 3: Finite bad-prime set `B₁` and `RingClassHeegnerPoints` from `DenomBaseOne`.
  let B₁ : Set (HeightOneSpectrum (𝓞 ℚ)) := denomBadPrimes B₀ N K bez
  have hB₁_fin : B₁.Finite := finite_denomBadPrimes hB₀_fin N K bez
  have hgood₁ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt (W.baseChange ℚ) v :=
    fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))
  let pts : ∀ (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime],
      RingClassHeegnerPoints hK base.hdiscr σ₀ (W.baseChange ℚ) p B₁ hgood₁ (-1) base.yK :=
    fun σ₀ p _ ↦ ringClassHeegnerPointsOfDenomBase bez hK base B₀ σ₀ hgood₀
      (fun q τ ↦ hHecke q.1.v (fun h ↦ q.2 (Or.inl (Or.inl h))) τ)
  -- Step 4: Assemble Strong BSD via `strongBSD_of_prime_level_heegner_tamagawa`.
  exact BSDBridge.strongBSD_of_prime_level_heegner_tamagawa W (N := N) (m := m)
    hN2 hm0 hΔ hcop ha2 x₀ y₀ α heq hdy hdx hα_dvd htam htors
    D.base.exists_isContinuationOn_univ
    (fun F U hF h₁ ↦ by rw [D.base.eqOn_L hF h₁, hL_eq])
    hsha_small hK base.hdiscr hB₁_fin pts h5

/-- **Packaging theorem for prime-level curves with `Δ = -N^m` (`m` prime) and `T₀ ≠ O`**:
takes the certified curve invariants, denominator bridge `D`, Fricke relation `fr` with
**`fr.T₀ ≠ 0`** (finite data from the Fricke relation, with no Eisenstein-congruence hypothesis),
`FrickeBezout` certificate, `DenomBaseOne` data, Hecke/modularity identities, a coarse upper bound
`m · L(f, 1) < r · Ω`, small-prime `Ш[p] = 0`, and `(h5)` saturation over `K`. Deduces
`addOrderOf fr.T₀ = m`, `L(f, 1) = Ω / m`, and concludes `rank E(ℚ) = 0`, `Ш(E/ℚ) = ⊥`,
`E.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E.toAffine`. -/
theorem strongBSD_of_prime_level_denom
    (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    {N m r : ℕ} [hN : Fact N.Prime] [NeZero N]
    (hN2 : N ≠ 2) (hm : m.Prime)
    (hΔ_neg : W.Δ < 0) (hΔ : W.Δ.natAbs = N ^ m) (hcop : IsCoprime W.c₄ W.Δ)
    (ha2 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3)
    (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    (htam : (W.baseChange ℚ).tamagawaProduct (R := ℤ) = m)
    (htors : Nat.card (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) = m)
    (D : DenomBridge N (W.baseChange ℚ))
    (fr : D.base.FrickeRelation (-1))
    (hT₀ : fr.T₀ ≠ 0)
    (bez : D.FrickeBezout fr)
    (hhecke : ∀ {ℓ : ℕ} [NeZero ℓ], ℓ.Prime → ℓ ≠ N →
      heckeTCuspNat (N := N) 2 ℓ (res D.base.f) =
        ((qExpansion 1 D.base.f).coeff ℓ) • res D.base.f)
    (htraces : ∀ {ℓ : ℕ} [Fact ℓ.Prime], ℓ ≠ N →
      ((W.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℂ) =
        (qExpansion 1 D.base.f).coeff ℓ)
    (hL_pos : 0 < (ModularForm.L two_pos D.base.f 1).re)
    (hr : ∀ k : ℕ, 1 < k → Nat.Coprime k m → r ≤ k)
    (hL_lt : (m : ℝ) * (ModularForm.L two_pos D.base.f 1).re <
      r * (W.baseChange ℚ).minimalRealPeriod)
    (hsha_small : ∀ {p : ℕ}, p.Prime → p ∣ 2 * m →
      AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (base : DenomBaseOne D fr bez K hK)
    (h5 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ∀ Q : ((W.baseChange ℚ).baseChange K).toAffine.Point, p • Q ≠ base.yK) :
    Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      (W.baseChange ℚ).sha = ⊥ ∧
      (W.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (W.baseChange ℚ).toAffine := by
  have hmin : (W.baseChange ℚ).IsGlobalMinimal ℤ :=
    WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) W hcop.symm
  have hΔQ : (W.baseChange ℚ).Δ < 0 := by
    have h : (W.baseChange ℚ).Δ = (W.Δ : ℚ) := by
      change (W.map (algebraMap ℤ ℚ)).Δ = _
      rw [map_Δ, eq_intCast]
    rw [h]
    exact Int.cast_lt_zero.mpr hΔ_neg
  have hord : addOrderOf fr.T₀ = m :=
    addOrderOf_eq_prime_of_card_torsion hm htors fr.isOfFinAddOrder_T₀ hT₀
  have hL_eq : ModularForm.L two_pos D.base.f 1 =
      (((W.baseChange ℚ).minimalRealPeriod / (m : ℝ) : ℝ) : ℂ) :=
    fr.L_one_eq_minimalRealPeriod_div_of_lt hmin hΔQ hL_pos hord hr hL_lt
  exact strongBSD_of_prime_level_denom_of_L_eq W hN2 hm.pos hΔ hcop ha2
    x₀ y₀ α heq hdy hdx hα_dvd htam htors D fr bez hhecke htraces hL_eq
    hsha_small hK base h5

end TauTrack.HeegnerDenom
