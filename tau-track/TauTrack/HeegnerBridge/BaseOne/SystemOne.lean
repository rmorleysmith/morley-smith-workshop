/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.BaseOne.FrobCongOne
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# Level-free class-number-one Heegner system (`RingClassHeegnerPoints`)

This module assembles a complete `TauTrack.Kolyvagin.RingClassHeegnerPoints` system from ANY
modular bridge `B : ModularBridge N W` at ANY prime level `N`, ANY Fricke relation
`F : B.FrickeRelation ε`, ANY Eichler–Shimura Hecke relation `hHecke`, and ANY class-number-one
base datum `base : HeegnerBaseOne B F K hK`, WITHOUT requiring `H.cls 1 ≠ H.cls' 1`.

## Construction

* `baseSystemPoint`: branches on `s.Nonempty`:
  - `s.Nonempty`: `B.point` at conductor `kolyvaginConductor s` (which is non-degenerate by
    `cls_ne_cls'_of_nonempty` once `baseOneSmallPrimes N K ⊆ B₁`);
  - `s = ∅`: `mapPointKToBaseChange W K (ringClassFieldOf K 1) base.yK`.
* `(S5)` (`trace_y_empty_baseSystemPoint`): `base.hCl` makes `AbelianGal K K[1]` a subsingleton,
  so `∑ γ, γ • y_∅ = y_∅`, matching `(W⁄K).basePointCoeff base.yK` via `mapPointCoeffToC_injective`.
* `(S2)` (`trace_baseSystemPoint`): uses `Transport.sum_pow_smul_point` when `(s.erase q).Nonempty`,
  and `sum_hecke_one_eq_sum_heegnerTau` + `hHecke` when `s = {q}`.
* `(S3)` (`frob_cong_baseSystemPoint_of_away`): dispatches to `frob_cong_nonempty_of_away` and
  `frob_cong_singleton_of_away` from `FrobCongOne.lean`.
* `(S4)` (`conj_baseSystemPoint`): uses the Fricke + conjugation argument of `SystemConj.lean` at
  nonempty `s`, and `base.hconj_τ₁` directly at `s = ∅`.

## Main constructors

* `ringClassHeegnerPointsOfBaseAway`: explicit denominator bound `M : ℤ` (`M ≠ 0`) with
  `IsGamma0Fn N (AwayInt M)` witnesses for `B.x` and `B.y`.
* `baseOneBadPrimes`, `finite_baseOneBadPrimes`: finite enlarged bad-prime set adding the prime
  divisors of `bridgeDenomInt B` and `baseOneSmallPrimes N K` to a base set `B₀`.
* `ringClassHeegnerPointsOfBase`: fully automatic constructor with NO `AwayInt` hypothesis.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open IsDedekindDomain
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open scoped MatrixGroups Manifold NumberField

noncomputable section

namespace TauTrack.HeegnerBridge.BaseOne

section SystemOne

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
  (ψ : SeparableClosure K →+* ℂ)

/-! ## (S1) The system points `y_s` -/

open scoped Classical in
/-- **(S1)** Heegner point `y_s ∈ W(K[f_s])` for class-number-one base data: `B.point` at
nonempty `s` (using non-degeneracy from `baseOneSmallPrimes N K ⊆ B₁`), and `base.yK` embedded
into `K[1]` at `s = ∅`. -/
def baseSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  if hs : s.Nonempty then
    B.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty hK base hB₁_small hs) 1
  else
    mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK

open scoped Classical in
theorem baseSystemPoint_of_nonempty {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    baseSystemPoint B F hK base ψ hB₁_small s =
      B.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
        (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty hK base hB₁_small hs) 1 := by
  simp only [baseSystemPoint, hs, ↓reduceDIte]

open scoped Classical in
theorem baseSystemPoint_of_not_nonempty {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : ¬ s.Nonempty) :
    baseSystemPoint B F hK base ψ hB₁_small s =
      mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK := by
  simp only [baseSystemPoint, hs, ↓reduceDIte]

/-! ## (S5) Base-level trace relation at `s = ∅` -/

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem natCard_abelianGal_one_of_eq (n : ℕ) [NeZero n] (hn : n = 1)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1) :
    Nat.card (AbelianGal K (ringClassFieldOf K n)) = 1 := by
  subst hn
  rw [Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv, hCl]

open scoped Classical in
/-- **(S5)** Base-level trace relation: when `h(K) = 1`, `AbelianGal K K[1]` is trivial, so
`∑ γ, γ • y_∅ = y_∅ = basePointCoeff base.yK`. -/
theorem trace_y_empty_baseSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁) :
    letI : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) := Fintype.ofFinite _
    (W⁄K).basePointCoeff base.yK =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K
        (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K
          (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁)))),
          γ • baseSystemPoint B F hK base ψ hB₁_small (∅ : Finset (KolyvaginPlaceAway K W p B₁))) := by
  let s0 : Finset (KolyvaginPlaceAway K W p B₁) := ∅
  have hcond1 : kolyvaginConductor s0 = 1 := by simp [s0, kolyvaginConductor, conductorOf]
  have hcard1 : Nat.card (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) = 1 :=
    natCard_abelianGal_one_of_eq (K := K) (kolyvaginConductor s0) hcond1 base.hCl
  have hsub : Subsingleton (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    (Nat.card_eq_one_iff_unique.mp hcard1).1
  let _ : Finite (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) := Fintype.ofFinite _
  have hsum : (∑ γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0)),
      γ • baseSystemPoint B F hK base ψ hB₁_small s0) =
      baseSystemPoint B F hK base ψ hB₁_small s0 := by
    rw [Fintype.sum_subsingleton _ (1 : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))),
      one_smul]
  rw [hsum, baseSystemPoint_of_not_nonempty B F hK base ψ hB₁_small (by simp [s0])]
  apply mapPointCoeffToC_injective W K ψ
  rw [mapPointCoeffToC_basePointCoeff, mapPointCoeffToC_incl, mapPointKToBaseChange,
    mapPointToC_mapAlong]
  have hcomp : (ψ.comp (ringClassFieldOf K (kolyvaginConductor s0)).val.toRingHom).comp
      (algebraMap K (ringClassFieldOf K (kolyvaginConductor s0))) =
      ψ.comp (algebraMap K (SeparableClosure K)) := by
    ext x
    change ψ ((ringClassFieldOf K (kolyvaginConductor s0)).val
      (algebraMap K (ringClassFieldOf K (kolyvaginConductor s0)) x)) =
      ψ (algebraMap K (SeparableClosure K) x)
    rw [AlgHom.commutes]
  rw [hcomp]

/-! ## (S2) Norm / trace relation -/

/-- Conductor-1 norm relation along a generator `σ` of `Gal(K[q]/K)` of order `q + 1`. -/
private theorem sum_pow_smul_point_one (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    (q f_s : ℕ) [NeZero f_s] [Fact q.Prime] (hf_eq : f_s = q)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNfs : ¬ N ∣ f_s)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs) (a : ℤ)
    (hHecke : ∑ A ∈ primitiveReps (q : ℤ),
      B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • base.τ₁) =
        a • B.pointC base.τ₁)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • B.point hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1) =
      a • B.pointC base.τ₁ := by
  classical
  subst hf_eq
  let O := intAddMulOrder K f_s
  let g : Pic O := (ringClassArtinEquiv O).symm σ.val
  have hσ_eq : σ = AbelianGal.mk (ringClassArtinEquiv O g) := by
    apply AbelianGal.ext
    exact ((ringClassArtinEquiv O).apply_symm_apply σ.val).symm
  have hord_g : orderOf g = f_s + 1 := by
    have h1 : orderOf g = orderOf σ.val := (ringClassArtinEquiv O).symm.orderOf_eq σ.val
    have h2 : orderOf σ.val = orderOf σ := by
      have : σ.val = AbelianGal.mulEquiv K (ringClassFieldOf K f_s) σ := rfl
      rw [this, (AbelianGal.mulEquiv K (ringClassFieldOf K f_s)).orderOf_eq]
    rw [h1, h2, hord]
  let g' : Pic O := if cmSign K hK ψ f_s then g else g⁻¹
  have hord_g' : orderOf g' = f_s + 1 := by
    by_cases hs : cmSign K hK ψ f_s
    · simpa [g', hs] using hord_g
    · simpa [g', hs, orderOf_inv] using hord_g
  have hterm : ∀ i : ℕ,
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • B.point hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1) =
      B.pointC (heegnerTau hK ψ base.H f_s hNfs (g' ^ (i + 1))) := fun i ↦ by
    have hpow : σ ^ (i + 1) = AbelianGal.mk (ringClassArtinEquiv O (g ^ (i + 1))) := by
      apply AbelianGal.ext
      rw [hσ_eq]
      change (AbelianGal.mulEquiv K (ringClassFieldOf K f_s)
        ((AbelianGal.mk (ringClassArtinEquiv O g)) ^ (i + 1))) = _
      rw [map_pow, map_pow]; rfl
    have hstar : RatExpr.star hK ψ f_s (g ^ (i + 1)) 1 = g' ^ (i + 1) := by
      by_cases hs : cmSign K hK ψ f_s
      · simp [RatExpr.star, g', hs]
      · simp [RatExpr.star, g', hs, inv_pow]
    rw [hpow, artin_smul_point' B hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s, hstar]
    exact mapPointToC_point B hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s _
      (heegnerTau_spec hK ψ base.H f_s hNfs _)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  let _ : Fintype (Pic (intAddMulOrder K f_s)) := Fintype.ofFinite _
  have hinj : Set.InjOn (fun i : ℕ ↦ g' ^ (i + 1)) (Finset.range (f_s + 1)) := by
    intro i hi j hj hij
    have hpow_eq : g' ^ i = g' ^ j := by
      have h := hij
      simp only [pow_succ] at h
      exact mul_right_cancel h
    have hi' : i < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hi
    have hj' : j < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hj
    exact pow_injOn_Iio_orderOf hi' hj' hpow_eq
  have himg : (Finset.range (f_s + 1)).image (fun i : ℕ ↦ g' ^ (i + 1)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← Nat.card_eq_fintype_card,
      natCard_pic_of_inert_baseOne hK base hinert]
  have hsum_univ :
      ∑ i ∈ Finset.range (f_s + 1), B.pointC (heegnerTau hK ψ base.H f_s hNfs (g' ^ (i + 1))) =
      ∑ c' : Pic (intAddMulOrder K f_s), B.pointC (heegnerTau hK ψ base.H f_s hNfs c') := by
    rw [← himg]
    exact (Finset.sum_image (f := fun c' : Pic (intAddMulOrder K f_s) ↦
      B.pointC (heegnerTau hK ψ base.H f_s hNfs c'))
      (fun i hi j hj h ↦ hinj hi hj h)).symm
  rw [hsum_univ, ← hHecke]
  exact (sum_hecke_one_eq_sum_heegnerTau hK base ψ hψ hinert hNfs B.pointC
    (fun c' τ τ' hτ hτ' ↦ B.pointC_eq hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s c' hτ hτ')).symm

open scoped Classical in
/-- **(S2)** Norm / trace relation `Tr_{K[s]/K[s \ q]}(y_s) = a_q • y_{s \ q}` for
`baseSystemPoint`, covering both `s = {q}` and `(s.erase q).Nonempty`. -/
theorem trace_baseSystemPoint (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) :
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _
        (liftedNorm ℤ
          (ringClassGen hK base.hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
            (fun ℓ => ℓ.1.w) (kolyvaginPlace_asIdeal_eq hK) s q)
          (kolyvaginPrime K W p B₁ q + 1))
        (baseSystemPoint B F hK base ψ hB₁_small s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (baseSystemPoint B F hK base ψ hB₁_small (s.erase q)) := by
  have hs_ne : s.Nonempty := ⟨q, hq⟩
  have hℓ : (kolyvaginPrime K W p B₁ q).Prime := kolyvaginPrime_prime q
  have : Fact (kolyvaginPrime K W p B₁ q).Prime := ⟨hℓ⟩
  have : NeZero (kolyvaginPrime K W p B₁ q) := ⟨hℓ.ne_zero⟩
  have hinert : (Ideal.span {((kolyvaginPrime K W p B₁ q : ℕ) : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  let σ := ringClassGen hK base.hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
    (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s q
  have hmem := ringClassGen_mem_ker_erase hK base.hdiscr kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s hq
  have hord := orderOf_ringClassGen hK base.hdiscr kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s hq
  apply mapPointCoeffToC_injective W K ψ
  rw [mapPointCoeffToC_incl, map_zsmul, mapPointCoeffToC_incl,
    baseSystemPoint_of_nonempty B F hK base ψ hB₁_small hs_ne,
    liftedNorm, map_sum, LinearMap.sum_apply, map_sum]
  have hstep : ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
      mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (groupRingAct _ _ (MonoidAlgebra.of ℤ _ (σ ^ (i + 1)))
          (B.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
            (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty hK base hB₁_small hs_ne) 1)) =
      ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
        mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
          (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
          ((σ ^ (i + 1)) • B.point hK ψ base.H (kolyvaginConductor s)
            (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
            (cls_ne_cls'_of_nonempty hK base hB₁_small hs_ne) 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [groupRingAct_of]
  rw [hstep]
  by_cases hne : (s.erase q).Nonempty
  · rw [baseSystemPoint_of_nonempty B F hK base ψ hB₁_small hne]
    have hndvd : ¬ kolyvaginPrime K W p B₁ q ∣ kolyvaginConductor (s.erase q) :=
      not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
    have hf_eq : kolyvaginConductor s =
        kolyvaginConductor (s.erase q) * kolyvaginPrime K W p B₁ q := by
      have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
      exact hmul.symm.trans (mul_comm _ _)
    have hrhs : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor (s.erase q))).val.toRingHom)
        (B.point hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty hK base hB₁_small hne) 1) =
        B.pointC (heegnerTau hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1) :=
      mapPointToC_point B hK ψ base.H (kolyvaginConductor (s.erase q)) _ _ _ 1
        (heegnerTau_spec hK ψ base.H (kolyvaginConductor (s.erase q)) _ 1)
    rw [hrhs]
    exact sum_pow_smul_point B hK ψ base.H (kolyvaginConductor (s.erase q))
      (kolyvaginPrime K W p B₁ q) (kolyvaginConductor s) hf_eq hndvd hinert
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (Or.inr base.hdiscr)
      (cls_ne_cls'_of_nonempty hK base hB₁_small hne)
      (cls_ne_cls'_of_nonempty hK base hB₁_small hs_ne)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q) σ hmem hord
  · rw [baseSystemPoint_of_not_nonempty B F hK base ψ hB₁_small hne, mapPointKToBaseChange,
      mapPointToC_mapAlong]
    have hcomp : (ψ.comp (ringClassFieldOf K (kolyvaginConductor (s.erase q))).val.toRingHom).comp
        (algebraMap K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))) = base.ιK := by
      ext x
      change ψ ((ringClassFieldOf K (kolyvaginConductor (s.erase q))).val
        (algebraMap K (ringClassFieldOf K (kolyvaginConductor (s.erase q))) x)) = base.ιK x
      rw [AlgHom.commutes]
      exact congrArg (fun f : K →+* ℂ ↦ f x) hψ
    rw [hcomp, base.hyK_C]
    have hs_eq : s = {q} := by
      rw [← Finset.insert_erase hq, Finset.not_nonempty_iff_eq_empty.mp hne]; rfl
    have hfs_eq : kolyvaginConductor s = kolyvaginPrime K W p B₁ q := by
      rw [hs_eq]; simp [kolyvaginConductor, conductorOf]
    exact sum_pow_smul_point_one B F hK base ψ hψ (kolyvaginPrime K W p B₁ q)
      (kolyvaginConductor s) hfs_eq hinert (not_dvd_kolyvaginConductor hK base.H s)
      (cls_ne_cls'_of_nonempty hK base hB₁_small hs_ne)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q base.τ₁) σ hord

/-! ## (S3) Frobenius congruence for `baseSystemPoint` -/

open scoped Classical in
/-- **(S3)** Eichler–Shimura Frobenius congruence for `baseSystemPoint` at every good Kolyvagin
place `q ∈ s`, with explicit denominator bound `M`. -/
theorem frob_cong_baseSystemPoint_of_away (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • baseSystemPoint B F hK base ψ hB₁_small s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            baseSystemPoint B F hK base ψ hB₁_small (s.erase q)) := by
  rw [baseSystemPoint_of_nonempty B F hK base ψ hB₁_small ⟨q, hq⟩]
  by_cases hne : (s.erase q).Nonempty
  · rw [baseSystemPoint_of_nonempty B F hK base ψ hB₁_small hne]
    exact frob_cong_nonempty_of_away B F hK base ψ hM hxM hyM hB₁_small hB₁_M hgood s q hq hne γ
  · rw [baseSystemPoint_of_not_nonempty B F hK base ψ hB₁_small hne]
    exact frob_cong_singleton_of_away B F hK base ψ hψ hM hxM hyM hB₁_small hB₁_M hgood s q hq
      hne γ

/-! ## (S4) Complex conjugation relation for `baseSystemPoint` -/

open scoped Classical in
/-- The Galois translate `σ'_s ∈ Gal(K[f_s]/K)` of (S4) for `baseSystemPoint`:
`conjSigma` at nonempty `s`, and `1` at `s = ∅`. -/
def baseConjSigma {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)) :=
  if s.Nonempty then conjSigma hK ψ base.H s else 1

open scoped Classical in
/-- **(S4)** Complex conjugation relation for `baseSystemPoint` at every `s`. -/
theorem conj_baseSystemPoint {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ}
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
          (baseSystemPoint B F hK base ψ hB₁_small s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • baseConjSigma B F hK base ψ s • baseSystemPoint B F hK base ψ hB₁_small s +
          conjTorsion F.T₀ s) := by
  by_cases hs : s.Nonempty
  · rw [baseSystemPoint_of_nonempty B F hK base ψ hB₁_small hs]
    have hσ_def : baseConjSigma B F hK base ψ s = conjSigma hK ψ base.H s := by
      simp only [baseConjSigma, hs, ↓reduceIte]
    rw [hσ_def]
    have hNf := not_dvd_kolyvaginConductor hK base.H s
    have hnd := cls_ne_cls'_of_nonempty hK base hB₁_small hs
    have hτs := heegnerTau_spec hK ψ base.H (kolyvaginConductor s) hNf 1
    have h1 := isHeegnerPoint_J_smul hK base.H (kolyvaginConductor s) hτc hτK base.hmul hNf
      (conj_jPic_one_eq hK ψ s) hτs
    have hmul' : base.H.swap.𝔫 * base.H.swap.𝔫' = Ideal.span {(N : 𝓞 K)} := by
      rw [← base.hmul, mul_comm]; rfl
    have h2 := isHeegnerPoint_fricke hK ψ base.H.swap (kolyvaginConductor s) hmul' hNf _ h1
    have h2' : IsHeegnerPoint hK ψ base.H (kolyvaginConductor s) hNf
        (base.H.cls' hK (kolyvaginConductor s) hNf * conjClass hK ψ s)
        (fricke N (UpperHalfPlane.J • heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1)) := h2
    have hL : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (B.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1) =
        B.pointC (heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1) :=
      mapPointToC_point B hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd 1 hτs
    have hσ : conjSigma hK ψ base.H s •
          B.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1 =
        B.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd
          (base.H.cls' hK (kolyvaginConductor s) hNf * conjClass hK ψ s) := by
      rw [conjSigma, artin_smul_point' B hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd,
        star_starPreimage]
    have hR : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjSigma hK ψ base.H s •
          B.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1) =
        B.pointC (fricke N (UpperHalfPlane.J •
          heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1)) := by
      rw [hσ]
      exact mapPointToC_point B hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd _ h2'
    have hT : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjTorsion F.T₀ s) = ratPointC W F.T₀ :=
      mapPointToC_ratPointAt W K _ _ F.T₀
    apply mapPointCoeffToC_injective W K ψ
    rw [mapPointCoeffToC_conjPoint W hτc, mapPointCoeffToC_incl, mapPointCoeffToC_incl, hL,
      ← B.pointC_J_smul, map_add, map_zsmul, hR, hT]
    exact F.pointC_eq _
  · rw [baseSystemPoint_of_not_nonempty B F hK base ψ hB₁_small hs]
    have hσ_def : baseConjSigma B F hK base ψ s = 1 := by
      simp only [baseConjSigma, hs, ↓reduceIte]
    rw [hσ_def, one_smul]
    have hcomp : (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom).comp
        (algebraMap K (ringClassFieldOf K (kolyvaginConductor s))) = base.ιK := by
      ext x
      change ψ ((ringClassFieldOf K (kolyvaginConductor s)).val
        (algebraMap K (ringClassFieldOf K (kolyvaginConductor s)) x)) = base.ιK x
      rw [AlgHom.commutes]
      exact congrArg (fun f : K →+* ℂ ↦ f x) hψ
    have hpt : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK) =
        B.pointC base.τ₁ := by
      rw [mapPointKToBaseChange, mapPointToC_mapAlong, hcomp, base.hyK_C]
    have hT : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjTorsion F.T₀ s) = ratPointC W F.T₀ :=
      mapPointToC_ratPointAt W K _ _ F.T₀
    apply mapPointCoeffToC_injective W K ψ
    rw [mapPointCoeffToC_conjPoint W hτc, mapPointCoeffToC_incl, mapPointCoeffToC_incl,
      map_add, map_zsmul, hpt, hT]
    exact base.hconj_τ₁

end SystemOne

/-! ## Headline constructors: `ringClassHeegnerPointsOfBaseAway` and `ringClassHeegnerPointsOfBase` -/

section Constructors

/-- Enlarge a base bad-prime set `B₀` by the prime divisors of `bridgeDenomInt B` AND
`baseOneSmallPrimes N K`. -/
def baseOneBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ) [Fact N.Prime] [NeZero N]
    (K : Type) [Field K] [NumberField K] {W : WeierstrassCurve ℚ} (B : ModularBridge N W) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  bridgeBadPrimes B B₀ ∪ baseOneSmallPrimes N K

theorem subset_baseOneBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ) [Fact N.Prime]
    [NeZero N] (K : Type) [Field K] [NumberField K] {W : WeierstrassCurve ℚ}
    (B : ModularBridge N W) :
    B₀ ⊆ baseOneBadPrimes B₀ N K B :=
  (subset_bridgeBadPrimes B B₀).trans Set.subset_union_left

theorem smallPrimes_subset_baseOneBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ)
    [Fact N.Prime] [NeZero N] (K : Type) [Field K] [NumberField K] {W : WeierstrassCurve ℚ}
    (B : ModularBridge N W) :
    baseOneSmallPrimes N K ⊆ baseOneBadPrimes B₀ N K B :=
  Set.subset_union_right

theorem not_dvd_bridgeDenomInt_of_not_mem_baseOneBadPrimes
    (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ) [Fact N.Prime] [NeZero N]
    (K : Type) [Field K] [NumberField K] {W : WeierstrassCurve ℚ} (B : ModularBridge N W)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ baseOneBadPrimes B₀ N K B) :
    ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bridgeDenomInt B) :=
  not_dvd_bridgeDenomInt_of_not_mem B B₀ fun h ↦ hv (Or.inl h)

/-- `baseOneBadPrimes B₀ N K B` is finite whenever `B₀` is finite. -/
theorem finite_baseOneBadPrimes {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite)
    (N : ℕ) [Fact N.Prime] [NeZero N] (K : Type) [Field K] [NumberField K]
    {W : WeierstrassCurve ℚ} (B : ModularBridge N W) :
    (baseOneBadPrimes B₀ N K B).Finite :=
  (finite_bridgeBadPrimes B hB₀).union (finite_baseOneSmallPrimes N K)

open scoped Classical in
/-- **Full level-free class-number-one `RingClassHeegnerPoints` constructor with explicit
denominator bound `M`**: discharges `(S1)`–`(S5)` from `B : ModularBridge N W`,
`F : B.FrickeRelation ε`, `base : HeegnerBaseOne B F K hK`, Eichler–Shimura `hHecke`, and
`IsGamma0Fn N (AwayInt M)` witnesses for `B.x` and `B.y`, with NO `hnd1` hypothesis. -/
def ringClassHeegnerPointsOfBaseAway
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ) :
    RingClassHeegnerPoints hK base.hdiscr σ₀ W p B₁ hgood ε base.yK :=
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  { y := fun s _ ↦ baseSystemPoint B F hK base ψ hB₁_small s
    trace_y_empty := trace_y_empty_baseSystemPoint B F hK base ψ hB₁_small
    trace := fun s _ q hq ↦ trace_baseSystemPoint B F hK base ψ hψ hB₁_small hgood hHecke s q hq
    frob_cong := fun s _ q hq γ ↦
      frob_cong_baseSystemPoint_of_away B F hK base ψ hψ hM hxM hyM hB₁_small hB₁_M hgood s q hq γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s _ ↦ baseConjSigma B F hK base ψ s
    t := fun s _ ↦ conjTorsion F.T₀ s
    isOfFinAddOrder_t := fun s _ ↦ isOfFinAddOrder_conjTorsion F.isOfFinAddOrder_T₀ s
    conj_y := fun s _ ↦
      conj_baseSystemPoint B F hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hB₁_small s }

open scoped Classical in
/-- **Automatic level-free class-number-one `RingClassHeegnerPoints` constructor**: extracts
`M = bridgeDenomInt B` via `BoundedDenom.lean`, enlarges `B₀` to `baseOneBadPrimes B₀ N K B`,
and discharges `(S1)`–`(S5)` with NO `AwayInt` hypothesis and NO `hnd1` hypothesis. -/
def ringClassHeegnerPointsOfBase
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (baseOneBadPrimes B₀ N K B)) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p (baseOneBadPrimes B₀ N K B) q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦ q.2 (Or.inl (Or.inl h))) • B.pointC τ) :
    RingClassHeegnerPoints hK base.hdiscr σ₀ W p (baseOneBadPrimes B₀ N K B)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) ε base.yK :=
  ringClassHeegnerPointsOfBaseAway B F hK base
    (bridgeDenomInt_ne_zero B) (bridge_isGamma0Fn_away_x B) (bridge_isGamma0Fn_away_y B)
    (smallPrimes_subset_baseOneBadPrimes B₀ N K B)
    (fun _ hv ↦ not_dvd_bridgeDenomInt_of_not_mem_baseOneBadPrimes B₀ N K B hv)
    σ₀ (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) hHecke

end Constructors

end TauTrack.HeegnerBridge.BaseOne
