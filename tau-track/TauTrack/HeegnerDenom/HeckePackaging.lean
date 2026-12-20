/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.SystemDenom
public import TauTrack.HeegnerDenom.SystemHecke
public import TauTrack.PeriodBridge.CentralValue
public import TauTrack.BSDBridge.StrongBSDTamagawa

/-!
# Unified prime-level Strong BSD packaging from Fricke or Hecke chart separation

Generalises `HeegnerDenom/Packaging.lean` to cover **both** Fricke-separated (`T₀ ≠ O`) and
Hecke-separated (`T₀ = O` or `T₀ ≠ O`) prime-level elliptic curves in a single theorem:

* `ChartSeparation D fr hK p`: a witness that at the prime `p`, the pole fibre of `D` is separated
  either by the Fricke involution `w_N` (`FrickeBezout` + `DenomBaseOne` + `(h5)`) or by a Hecke
  operator `T_ℓ` (`HeckeBezout ℓ` + `HeckeBaseOne` + `(a_ℓ : ZMod p) ≠ 0` + `(h5)`). Different
  primes `p` may use different separating operators (e.g. two coprime Hecke operators `T_{ℓ₁}`,
  `T_{ℓ₂}`).
* `strongBSD_of_prime_level_chart_separation`: for any prime-level curve `W/ℤ` with `|Δ| = N^m`,
  `IsCoprime c₄ Δ`, split multiplicative node `(x₀, y₀, α)`, `∏ c_v = #E(ℚ)_tors = m`,
  `L(f, 1) = Ω / m`, `Ш[p] = 0` for `p ∣ 2m`, `a₂ ≢ 3 (mod p)` for `p ∤ 2m`, and a
  `ChartSeparation` witness at every prime `p ∤ 2m`: proves `rank E(ℚ) = 0`, `Ш(E/ℚ) = ⊥`,
  `E.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E.toAffine`.
* `strongBSD_of_prime_level_hecke_trivial_torsion`: specialisation to `Δ = -N` (`m = 1`),
  `fr.T₀ = 0`, `#E(ℚ)_tors = 1`, `∏ c_v = 1`, `0 < L(f, 1).re < 2 Ω`, `Ш[2] = 0`, and a single
  Hecke chart `hb : D.HeckeBezout ℓ` whose eigenvalue `a_ℓ` is non-zero mod every odd prime `p`
  (covering both `109a1` with `a₂ = 1` and `67a1` with `a₂ = 2`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve IsDedekindDomain ModularForm NumberField
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin TauTrack.PeriodBridge
open TauTrack.BSDBridge TauTrack.Manin.LevelN TauTrack.GenusOneBSD
open scoped MatrixGroups NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

/-- **Per-prime pole-separation witness** for a `DenomBridge N W` with `fr : D.base.FrickeRelation (-1)`:
either a Fricke–Bézout chart (`w_N`) or a Hecke–Bézout chart (`T_ℓ` with `p ∤ a_ℓ`), together with
a class-number-one CM base point over `K` satisfying `(h5)` at `p`. -/
inductive ChartSeparation {N : ℕ} [Fact N.Prime] [NeZero N]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) (fr : D.base.FrickeRelation (-1))
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) : Prop where
  | fricke (bez : D.FrickeBezout fr) (base : DenomBaseOne D fr bez K hK)
      (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ base.yK)
  | hecke {ℓ : ℕ} [NeZero ℓ] (hb : D.HeckeBezout ℓ) (base : HeckeBaseOne D fr K hK)
      (ha : (hb.a_ℓ : ZMod p) ≠ 0)
      (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ base.yK)

private theorem not_dvd_Δ_of_natAbs_eq_prime_pow' {W : WeierstrassCurve ℤ} {N m p : ℕ}
    (hN : N.Prime) (hp : p.Prime) (hΔ : W.Δ.natAbs = N ^ m) (hpN : p ≠ N) :
    ¬ (p : ℤ) ∣ W.Δ := by
  intro hdvd
  have hnat : p ∣ W.Δ.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rw [hΔ] at hnat
  exact hpN ((Nat.prime_dvd_prime_iff_eq hp hN).mp (hp.dvd_of_dvd_pow hnat))

/-- **Unified prime-level Strong BSD packaging theorem**: from certified curve invariants,
`L(f, 1) = Ω / m`, `Ш[p] = 0` for `p ∣ 2m`, and a separating Fricke (`w_N`) or Hecke (`T_ℓ`)
chart witness at every prime `p ∤ 2m`, proves `rank E(ℚ) = 0`, `Ш(E/ℚ) = ⊥`,
`E.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E.toAffine`. -/
theorem strongBSD_of_prime_level_chart_separation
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
    (hsep : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m → ChartSeparation D fr hK p) :
    Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      (W.baseChange ℚ).sha = ⊥ ∧
      (W.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (W.baseChange ℚ).toAffine := by
  classical
  -- Step 1: Base bad-prime set `B₀ = {N}` and good reduction outside `{N}`.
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
    exact not_dvd_Δ_of_natAbs_eq_prime_pow' hN.out (Rat.HeightOneSpectrum.primesEquiv v).2 hΔ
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
  -- Step 3: Per-prime Kolyvagin from whichever separating chart is provided at `p ∤ 2m`.
  let σ₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have hkol : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * m →
      Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
        AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ := by
    intro p hp hp_small
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h ↦ hp_small (h ▸ dvd_mul_right 2 m)
    have hpm : ¬ p ∣ m := fun hd ↦ hp_small (dvd_mul_of_dvd_right hd 2)
    rcases hsep hp hp_small with ⟨bez, base, h5⟩ | ⟨hb, base, ha, h5⟩
    · exact kolyvagin_of_prime_power_disc W hN2 hΔ hcop x₀ y₀ α heq hdy hdx hα_dvd hp2 hpm
        (ha2 hp hp_small) hK base.hdiscr σ₀ (finite_denomBadPrimes hB₀_fin N K bez)
        (ringClassHeegnerPointsOfDenomBase bez hK base B₀ σ₀ hgood₀
          fun q τ ↦ hHecke q.1.v (fun h ↦ q.2 (Or.inl (Or.inl h))) τ)
        h5
    · exact kolyvagin_of_prime_power_disc W hN2 hΔ hcop x₀ y₀ α heq hdy hdx hα_dvd hp2 hpm
        (ha2 hp hp_small) hK base.hdiscr σ₀ (finite_heckeBadPrimes hB₀_fin N _ K hb base)
        (ringClassHeegnerPointsOfHeckeBase hb hK base B₀ σ₀ hgood₀
          fun q τ ↦ hHecke q.1.v
            (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) τ).toRingClassHeegnerPoints
        (nsmul_ne_zsmul_of_zmod_ne_zero ha h5)
  -- Step 4: Rank 0, `Ш = ⊥`, `BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD`.
  obtain ⟨p₀, hp₀_ge, hp₀⟩ := Nat.exists_infinite_primes (2 * m + 1)
  have hrank : Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 :=
    (hkol p₀ hp₀ fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega).1
  have hsha_all : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ :=
    fun p hp ↦ if hp_small : p ∣ 2 * m then hsha_small hp hp_small else (hkol p hp hp_small).2
  have hsha_bot : (W.baseChange ℚ).sha = ⊥ :=
    TauTrack.Index11.eq_bot_of_torsionBy_prime_eq_bot
      (TauTrack.Unramified.isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) (W.baseChange ℚ).PointCoeff)
      (W.baseChange ℚ).sha hsha_all
  have : Finite (W.baseChange ℚ).sha := by
    rw [hsha_bot]; infer_instance
  have hcard : Nat.card (W.baseChange ℚ).sha = 1 := by
    rw [hsha_bot]; exact AddSubgroup.card_bot
  have hcont := D.base.exists_isContinuationOn_univ
  have hval : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F U → (1 : ℂ) ∈ U →
      F 1 = (((W.baseChange ℚ).minimalRealPeriod / (m : ℝ) : ℝ) : ℂ) :=
    fun F U hF h₁ ↦ by rw [D.base.eqOn_L hF h₁, hL_eq]
  have hBSD : (W.baseChange ℚ).BirchSwinnertonDyer :=
    (birchSwinnertonDyer_iff_of_rank_zero (W.baseChange ℚ) hm0 hrank htors htam hcont hval).mpr
      (fun _ ↦ hcard)
  exact ⟨hrank, hsha_bot, hBSD,
    TauTrack.BSDBridge.strongBSD_of_birchSwinnertonDyer (W.baseChange ℚ) hBSD hcont⟩

/-- **Specialisation to `Δ = -N` (`m = 1`, trivial torsion, `T₀ = O`) with a single Hecke chart**:
covers `109a1` (`a₂ = 1`) and `67a1` (`a₂ = 2`) directly, deriving `L(f, 1) = Ω` from
`0 < L(f, 1).re < 2 Ω` via `FrickeRelation.L_one_eq_minimalRealPeriod_div_of_lt` with
`addOrderOf 0 = 1`. -/
theorem strongBSD_of_prime_level_hecke_trivial_torsion
    (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    {N ℓ : ℕ} [hN : Fact N.Prime] [NeZero N] [NeZero ℓ]
    (hN2 : N ≠ 2)
    (hΔ_eq : W.Δ = -(N : ℤ)) (hcop : IsCoprime W.c₄ W.Δ)
    (ha2 : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3)
    (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    (htam : (W.baseChange ℚ).tamagawaProduct (R := ℤ) = 1)
    (htors : Nat.card (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) = 1)
    (D : DenomBridge N (W.baseChange ℚ))
    (fr : D.base.FrickeRelation (-1))
    (hT₀ : fr.T₀ = 0)
    (hb : D.HeckeBezout ℓ)
    (ha_odd : ∀ {p : ℕ}, p.Prime → p ≠ 2 → (hb.a_ℓ : ZMod p) ≠ 0)
    (hhecke : ∀ {q : ℕ} [NeZero q], q.Prime → q ≠ N →
      heckeTCuspNat (N := N) 2 q (res D.base.f) =
        ((qExpansion 1 D.base.f).coeff q) • res D.base.f)
    (htraces : ∀ {q : ℕ} [Fact q.Prime], q ≠ N →
      ((W.map (Int.castRingHom (ZMod q))).frobeniusTrace : ℂ) =
        (qExpansion 1 D.base.f).coeff q)
    (hL_pos : 0 < (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : (ModularForm.L two_pos D.base.f 1).re < 2 * (W.baseChange ℚ).minimalRealPeriod)
    (hsha2 : AddSubgroup.torsionBy (W.baseChange ℚ).sha 2 = ⊥)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (base : HeckeBaseOne D fr K hK)
    (h5 : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      ∀ Q : ((W.baseChange ℚ).baseChange K).toAffine.Point, p • Q ≠ base.yK) :
    Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      (W.baseChange ℚ).sha = ⊥ ∧
      (W.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (W.baseChange ℚ).toAffine := by
  have hmin : (W.baseChange ℚ).IsGlobalMinimal ℤ :=
    WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) W hcop.symm
  have hΔ_neg : W.Δ < 0 := by rw [hΔ_eq]; linarith [hN.out.pos]
  have hΔ_abs : W.Δ.natAbs = N ^ 1 := by rw [hΔ_eq, Int.natAbs_neg, Int.natAbs_natCast, pow_one]
  have hΔQ : (W.baseChange ℚ).Δ < 0 := by
    have h : (W.baseChange ℚ).Δ = (W.Δ : ℚ) := by
      change (W.map (algebraMap ℤ ℚ)).Δ = _
      rw [map_Δ, eq_intCast]
    rw [h]
    exact Int.cast_lt_zero.mpr hΔ_neg
  have hord : addOrderOf fr.T₀ = 1 := by rw [hT₀, addOrderOf_zero]
  have hL_eq : ModularForm.L two_pos D.base.f 1 =
      (((W.baseChange ℚ).minimalRealPeriod / ((1 : ℕ) : ℝ) : ℝ) : ℂ) :=
    fr.L_one_eq_minimalRealPeriod_div_of_lt hmin hΔQ hL_pos hord (r := 2)
      (fun k hk _ ↦ by omega) (by simpa using hL_lt)
  refine strongBSD_of_prime_level_chart_separation W (N := N) (m := 1) hN2 one_pos hΔ_abs hcop
    (fun hp hndvd ↦ ha2 hp fun h ↦ hndvd (by simp [h]))
    x₀ y₀ α heq hdy hdx hα_dvd htam htors D fr hhecke htraces hL_eq
    (fun {p} hp hdvd ↦ ?_) hK (fun {p} hp hndvd ↦ ?_)
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using hdvd)
    subst hp2
    exact hsha2
  · have hp2 : p ≠ 2 := fun h ↦ hndvd (by simp [h])
    exact ChartSeparation.hecke hb base (ha_odd hp hp2) (h5 hp hp2)

end TauTrack.HeegnerDenom
