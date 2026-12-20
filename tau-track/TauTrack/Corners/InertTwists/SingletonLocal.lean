/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedSelmer

/-!
# Local conditions and two-term reciprocity for singleton derivatives

Adapt the good reduction calculation of KolyvaginDeep/Main. At the
distinguished prime we need both directions of the Kummer condition.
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

open IsLocalRing ValuativeRel

private theorem isIntegral_valExt_main {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] : IsIntegral 𝒪[M] (E⁄M) :=
  isIntegral_valuationSubring_baseChange E

private theorem isElliptic_integralModel_valExt_main {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_main E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

private theorem isElliptic_integralModel_eq_main {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) :
    (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] {m n : ℕ}

omit [W.IsElliptic] in
theorem condition_iff_unramified (ℓ : KolyvaginPlacePow K W p n)
    (hg : HasGoodReductionAt W ℓ.v)
    (c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n))) :
    (W⁄K).pointRes (placeEmb (Sum.inl ℓ.w)) (toPointH1 (W⁄K) (p^n) c) = 0 ↔
      locAtPow W p n ℓ c ∈ unramifiedAtPow W p n ℓ := by
  let kv := ℓ.v.adicCompletion ℚ
  let Kw := ℓ.w.adicCompletion K
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ ℓ.v
  let _ : IsIntegral 𝒪[kv] (ratAdicBaseChange W ℓ.v) := hg.choose
  have : (integralModel 𝒪[kv] (ratAdicBaseChange W ℓ.v)).IsElliptic :=
    hg.choose_spec
  have hW : (ratAdicBaseChange W ℓ.v)⁄Kw = (W⁄K)⁄Kw :=
    baseChange_square (k := kv) (F₀ := K) (F := Kw) W
  have : IsIntegral 𝒪[Kw] ((ratAdicBaseChange W ℓ.v)⁄Kw) :=
    isIntegral_valExt_main (ratAdicBaseChange W ℓ.v)
  have : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
  have : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_eq_main hW
      (isElliptic_integralModel_valExt_main (ratAdicBaseChange W ℓ.v))
  have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension ℓ.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.isKolyvagin.not_dvd
  have hpM_res : ((p ^ n : ℕ) : 𝓀[Kw]) ≠ 0 := by push_cast; exact pow_ne_zero n hp_res
  rw [(W⁄K).pointRes_eq_pointRes (placeEmb (Sum.inl ℓ.w)) (localization ℓ.w),
    toPointH1, (W⁄K).pointRes_torsionCoeffIncl, unramifiedAtPow, mem_unramified,
    ← WeierstrassCurve.ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology ((W⁄K)⁄Kw)
      (p^n) hpM_res, AddMonoidHom.mem_ker]
  rfl

omit [W.IsElliptic] in
theorem singleton_selmer (ℓ : KolyvaginPlacePow K W p n)
    (hg : HasGoodReductionAt W ℓ.v)
    {c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n))}
    (ha : IsSelmerAway (W⁄K) (p^n) {ℓ.w} c)
    (hl : p • locAtPow W p n ℓ c ∈ unramifiedAtPow W p n ℓ) :
    p • c ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^n) := by
  rw [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff]
  intro v
  by_cases hv : v = Sum.inl ℓ.w
  · subst v
    apply (condition_iff_unramified ℓ hg (p • c)).mpr
    rwa [map_nsmul]
  have hz := ha v (by simpa using hv)
  unfold toPointH1 at hz
  rw [map_nsmul, map_nsmul, hz, nsmul_zero]

private theorem pairing_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p M N : ℕ} [hp : Fact p.Prime] (ℓ : KolyvaginPlacePow K W p N)
    (c κ' : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))) :
    localPairingAtPow W p M ℓ (locAtPow W p M ℓ c) (locAtPow W p M ℓ κ') =
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).localTateWeilPairing (p ^ M)
        (Nat.cast_ne_zero.2 (pow_ne_zero M hp.out.ne_zero)).isUnit
        ((W⁄K).torsionRes (localization ℓ.w) (p ^ M) κ')
        ((W⁄K).torsionRes (localization ℓ.w) (p ^ M) c) :=
  rfl

set_option maxRecDepth 3500 in
set_option maxHeartbeats 900000 in
theorem singleton_reciprocity {ℓ r : KolyvaginPlacePow K W p n}
    (hne : ℓ.w ≠ r.w)
    {x y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n))}
    (hx : IsSelmerAway (W⁄K) (p^n) {ℓ.w} x)
    (hy : IsSelmerAway (W⁄K) (p^n) {r.w} y) :
    localPairingAtPow W p n ℓ (locAtPow W p n ℓ x) (locAtPow W p n ℓ y) +
      localPairingAtPow W p n r (locAtPow W p n r x) (locAtPow W p n r y) = 0 := by
  have he := sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway (E := W⁄K)
    (pow_ne_zero n hp.out.ne_zero) (fun v => localization v) {ℓ.w,r.w} (a := y) (b := x)
    (fun v hv => hy v fun h => hv (Set.image_mono (by simp) h))
    (fun v hv => hx v fun h => hv (Set.image_mono (by simp) h))
  rw [Finset.sum_pair hne] at he
  rw [pairing_eq, pairing_eq]
  exact he

end TauTrack.Corners.InertTwists
