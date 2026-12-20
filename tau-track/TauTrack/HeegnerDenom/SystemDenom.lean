/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.FrobCongDenom
public import TauTrack.HeegnerBridge.Congruence.BoundedDenom
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# General `RingClassHeegnerPoints` system for modular parametrisations with denominators

This module assembles a complete `TauTrack.Kolyvagin.RingClassHeegnerPoints` system with a
**FINITE** bad-prime set `B₁` from ANY `DenomBridge N W` at ANY prime level `N`, ANY
`FrickeRelation ε`, ANY `FrickeBezout` certificate (`ofEtaUnit` or `ofPolyJLinear`), ANY
class-number-one base datum `DenomBaseOne`, and ANY Eichler–Shimura Hecke relation `hHecke`
(which `PeriodBridge.sum_param_primitiveReps_of_heckeT` supplies from `T_ℓ f = a_ℓ f`).

## Main definitions and theorems

* `denomSystemPoint`: `bez.point` at nonempty `s`, and `mapPointKToBaseChange W K K[1] base.yK`
  at `s = ∅`.
* `trace_y_empty_denomSystemPoint` `(S5)`, `trace_denomSystemPoint` `(S2)`,
  `frob_cong_denomSystemPoint_of_away` `(S3)`, `conj_denomSystemPoint` `(S4)`.
* `denomTotalInt`, `denomBadPrimes`, `finite_denomBadPrimes`: single nonzero integer bounding
  the denominators of all eight functions `(d, A, C, d∘w_N, A∘w_N, C∘w_N, u, v)` together with
  `bez.m.num`, `bez.m.den`, and the coordinate denominators of `fr.T₀`; adding its prime divisors
  and `baseOneSmallPrimes N K` keeps `B₁` finite.
* `ringClassHeegnerPointsOfDenomBaseAway`: explicit `AwayWitness bez M` constructor.
* `ringClassHeegnerPointsOfDenomBase`: fully automatic constructor with NO `AwayInt` hypothesis
  and a finite bad-prime set `B₁`, ready to feed directly into `Kolyvagin` and
  `BSDBridge.strongBSD_of_prime_level_heegner_tamagawa` / `Bridge37b.strongBSD_curve37b1_of_heegner`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open IsDedekindDomain
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerBridge.BaseOne
open scoped MatrixGroups Manifold NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

section SystemDenom

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
  (ψ : SeparableClosure K →+* ℂ)

/-! ## (S1) The system points `y_s` -/

open scoped Classical in
/-- **(S1)** Heegner point `y_s ∈ W(K[f_s])` for a `DenomBridge` with `FrickeBezout`:
`bez.point` at nonempty `s` and `base.yK` embedded into `K[1]` at `s = ∅`. -/
def denomSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  if hs : s.Nonempty then
    bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hs) 1
  else
    mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK

open scoped Classical in
theorem denomSystemPoint_of_nonempty {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    denomSystemPoint bez hK base ψ hB₁_small s =
      bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
        (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hs) 1 := by
  simp only [denomSystemPoint, hs, ↓reduceDIte]

open scoped Classical in
theorem denomSystemPoint_of_not_nonempty {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : ¬ s.Nonempty) :
    denomSystemPoint bez hK base ψ hB₁_small s =
      mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK := by
  simp only [denomSystemPoint, hs, ↓reduceDIte]

/-! ## (S5) Base-level trace relation at `s = ∅` -/

private theorem natCard_abelianGal_one_of_eq' {K : Type} [Field K] [NumberField K]
    (n : ℕ) [NeZero n] (hn : n = 1) (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1) :
    Nat.card (AbelianGal K (ringClassFieldOf K n)) = 1 := by
  subst hn
  rw [Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv, hCl]

open scoped Classical in
/-- **(S5)** Base-level trace relation: when `h(K) = 1`, `AbelianGal K K[1]` is trivial, so
`∑ γ, γ • y_∅ = y_∅ = basePointCoeff base.yK`. -/
theorem trace_y_empty_denomSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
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
          γ • denomSystemPoint bez hK base ψ hB₁_small
            (∅ : Finset (KolyvaginPlaceAway K W p B₁))) := by
  let s0 : Finset (KolyvaginPlaceAway K W p B₁) := ∅
  have hcond1 : kolyvaginConductor s0 = 1 := by simp [s0, kolyvaginConductor, conductorOf]
  have hcard1 : Nat.card (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) = 1 :=
    natCard_abelianGal_one_of_eq' (K := K) (kolyvaginConductor s0) hcond1 base.hCl
  have hsub : Subsingleton (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    (Nat.card_eq_one_iff_unique.mp hcard1).1
  let _ : Finite (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) := Fintype.ofFinite _
  have hsum : (∑ γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0)),
      γ • denomSystemPoint bez hK base ψ hB₁_small s0) =
      denomSystemPoint bez hK base ψ hB₁_small s0 := by
    rw [Fintype.sum_subsingleton _ (1 : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))),
      one_smul]
  rw [hsum, denomSystemPoint_of_not_nonempty bez hK base ψ hB₁_small (by simp [s0])]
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

/-- Norm relation along a generator `σ` of `Gal(K[fq]/K[f])` for `bez.point`. -/
private theorem sum_pow_smul_denom_point (f q f_s : ℕ) [NeZero f] [NeZero f_s] [Fact q.Prime]
    (hf_eq : f_s = f * q) (hqf : ¬ q ∣ f) (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (hNf : ¬ N ∣ f) (hNfs : ¬ N ∣ f_s)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hunit_s : f_s ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs) (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ),
      D.base.param (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
        a • D.base.param τ)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hmem : σ ∈ (abelianGalProj (ringClassFieldOf_le hK (hf_eq ▸ dvd_mul_right f q))).ker)
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • bez.point hK ψ base.H f_s hNfs hunit_s hnd_s 1) =
      a • D.base.param (heegnerTau hK ψ base.H f hNf 1) := by
  classical
  subst hf_eq
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  let O := intAddMulOrder K (f * q)
  have hcard_ker := natCard_ker_mapPic_of_inert hK f hqf hinert hunit
  let g : Pic O := (ringClassArtinEquiv O).symm σ.val
  have hσ_eq : σ = AbelianGal.mk (ringClassArtinEquiv O g) := by
    apply AbelianGal.ext; exact ((ringClassArtinEquiv O).apply_symm_apply σ.val).symm
  have hg_ker : (conductorOrderHom hK f q).mapPic g = 1 := by
    apply (ringClassArtinEquiv (intAddMulOrder K f)).injective
    rw [map_one, ← restrictNormalHom_ringClassArtinEquiv hK f q g]
    have h1 : (IntermediateField.inclusion
        (ringClassFieldOf_le hK (dvd_mul_right f q))).restrictNormalHom σ.val = 1 :=
      congrArg AbelianGal.val ((MonoidHom.mem_ker).mp hmem)
    dsimp only [g, O]
    rw [MulEquiv.apply_symm_apply]
    exact h1
  have hord_g : orderOf g = q + 1 := by
    have h1 : orderOf g = orderOf σ.val := (ringClassArtinEquiv O).symm.orderOf_eq σ.val
    have h2 : orderOf σ.val = orderOf σ := by
      have : σ.val = AbelianGal.mulEquiv K (ringClassFieldOf K (f * q)) σ := rfl
      rw [this, (AbelianGal.mulEquiv K (ringClassFieldOf K (f * q))).orderOf_eq]
    rw [h1, h2, hord]
  let g' : Pic O := if cmSign K hK ψ (f * q) then g else g⁻¹
  have hg'_ker : (conductorOrderHom hK f q).mapPic g' = 1 := by
    by_cases hs : cmSign K hK ψ (f * q)
    · simpa [g', hs] using hg_ker
    · simp [g', hs, hg_ker]
  have hord_g' : orderOf g' = q + 1 := by
    by_cases hs : cmSign K hK ψ (f * q)
    · simpa [g', hs] using hord_g
    · simpa [g', hs, orderOf_inv] using hord_g
  have hterm : ∀ i : ℕ,
      mapPointToC W K (ringClassFieldOf K (f * q))
        (ψ.comp (ringClassFieldOf K (f * q)).val.toRingHom)
        ((σ ^ (i + 1)) • bez.point hK ψ base.H (f * q) hNfs hunit_s hnd_s 1) =
      D.base.param (heegnerTau hK ψ base.H (f * q) hNfs (g' ^ (i + 1))) := fun i ↦ by
    have hpow : σ ^ (i + 1) = AbelianGal.mk (ringClassArtinEquiv O (g ^ (i + 1))) := by
      apply AbelianGal.ext
      rw [hσ_eq]
      change (AbelianGal.mulEquiv K (ringClassFieldOf K (f * q))
        ((AbelianGal.mk (ringClassArtinEquiv O g)) ^ (i + 1))) = _
      rw [map_pow, map_pow]; rfl
    have hstar : RatExpr.star hK ψ (f * q) (g ^ (i + 1)) 1 = g' ^ (i + 1) := by
      by_cases hs : cmSign K hK ψ (f * q)
      · simp [RatExpr.star, g', hs]
      · simp [RatExpr.star, g', hs, inv_pow]
    rw [hpow, bez.artin_smul_point hK ψ base.H (f * q) hNfs hunit_s hnd_s, hstar]
    exact bez.mapPointToC_point hK ψ base.H (f * q) hNfs hunit_s hnd_s _
      (heegnerTau_spec hK ψ base.H (f * q) hNfs _)
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have : Fintype (Pic (intAddMulOrder K (f * q))) := Fintype.ofFinite _
  rw [← bez.sum_param_fibre hK ψ base.H f hqf hinert hNf hNfs hunit hnd hnd_s a hHecke 1]
  have hinj : Set.InjOn (fun i : ℕ => g' ^ (i + 1)) (Finset.range (q + 1)) := by
    intro i hi j hj hij
    have hpow_eq : g' ^ i = g' ^ j := by
      have h := hij; simp only [pow_succ] at h; exact mul_right_cancel h
    have hi' : i < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hi
    have hj' : j < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hj
    exact pow_injOn_Iio_orderOf hi' hj' hpow_eq
  have himg : (Finset.range (q + 1)).image (fun i : ℕ => g' ^ (i + 1)) =
      Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = 1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c' hc'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_pow, hg'_ker, one_pow]
    · rw [card_fibre_mapPic, hcard_ker, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, Finset.sum_image hinj]

/-- Conductor-1 norm relation along a generator `σ` of `Gal(K[q]/K)` of order `q + 1`. -/
private theorem sum_pow_smul_denom_point_one
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    (q f_s : ℕ) [NeZero f_s] [Fact q.Prime] (hf_eq : f_s = q)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNfs : ¬ N ∣ f_s)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs) (a : ℤ)
    (hHecke : ∑ A ∈ primitiveReps (q : ℤ),
      D.base.param (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • base.τ₁) =
        a • D.base.param base.τ₁)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • bez.point hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1) =
      a • D.base.param base.τ₁ := by
  classical
  subst hf_eq
  let O := intAddMulOrder K f_s
  let g : Pic O := (ringClassArtinEquiv O).symm σ.val
  have hσ_eq : σ = AbelianGal.mk (ringClassArtinEquiv O g) := by
    apply AbelianGal.ext; exact ((ringClassArtinEquiv O).apply_symm_apply σ.val).symm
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
        ((σ ^ (i + 1)) • bez.point hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1) =
      D.base.param (heegnerTau hK ψ base.H f_s hNfs (g' ^ (i + 1))) := fun i ↦ by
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
    rw [hpow, bez.artin_smul_point hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s, hstar]
    exact bez.mapPointToC_point hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s _
      (heegnerTau_spec hK ψ base.H f_s hNfs _)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  let _ : Fintype (Pic (intAddMulOrder K f_s)) := Fintype.ofFinite _
  have hinj : Set.InjOn (fun i : ℕ ↦ g' ^ (i + 1)) (Finset.range (f_s + 1)) := by
    intro i hi j hj hij
    have hpow_eq : g' ^ i = g' ^ j := by
      have h := hij; simp only [pow_succ] at h; exact mul_right_cancel h
    have hi' : i < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hi
    have hj' : j < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hj
    exact pow_injOn_Iio_orderOf hi' hj' hpow_eq
  have himg : (Finset.range (f_s + 1)).image (fun i : ℕ ↦ g' ^ (i + 1)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← Nat.card_eq_fintype_card,
      natCard_pic_of_inert_denom hK base hinert]
  have hsum_univ :
      ∑ i ∈ Finset.range (f_s + 1), D.base.param (heegnerTau hK ψ base.H f_s hNfs (g' ^ (i + 1))) =
      ∑ c' : Pic (intAddMulOrder K f_s), D.base.param (heegnerTau hK ψ base.H f_s hNfs c') := by
    rw [← himg]
    exact (Finset.sum_image (f := fun c' : Pic (intAddMulOrder K f_s) ↦
      D.base.param (heegnerTau hK ψ base.H f_s hNfs c'))
      (fun i hi j hj h ↦ hinj hi hj h)).symm
  rw [hsum_univ, ← hHecke]
  exact (sum_hecke_one_eq_sum_heegnerTau_denom hK base ψ hψ hinert hNfs D.base.param
    (fun c' τ τ' hτ hτ' ↦ bez.param_eq hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s c' hτ hτ')).symm

open scoped Classical in
/-- **(S2)** Norm / trace relation `Tr_{K[s]/K[s \ q]}(y_s) = a_q • y_{s \ q}` for
`denomSystemPoint`, covering both `s = {q}` and `(s.erase q).Nonempty`. -/
theorem trace_denomSystemPoint (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • D.base.param τ)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) :
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _
        (liftedNorm ℤ
          (ringClassGen hK base.hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
            (fun ℓ => ℓ.1.w) (kolyvaginPlace_asIdeal_eq hK) s q)
          (kolyvaginPrime K W p B₁ q + 1))
        (denomSystemPoint bez hK base ψ hB₁_small s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (denomSystemPoint bez hK base ψ hB₁_small (s.erase q)) := by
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
    denomSystemPoint_of_nonempty bez hK base ψ hB₁_small hs_ne,
    liftedNorm, map_sum, LinearMap.sum_apply, map_sum]
  have hstep : ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
      mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (groupRingAct _ _ (MonoidAlgebra.of ℤ _ (σ ^ (i + 1)))
          (bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
            (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hs_ne) 1)) =
      ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
        mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
          (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
          ((σ ^ (i + 1)) • bez.point hK ψ base.H (kolyvaginConductor s)
            (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
            (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hs_ne) 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [groupRingAct_of]
  rw [hstep]
  by_cases hne : (s.erase q).Nonempty
  · rw [denomSystemPoint_of_nonempty bez hK base ψ hB₁_small hne]
    have hndvd : ¬ kolyvaginPrime K W p B₁ q ∣ kolyvaginConductor (s.erase q) :=
      not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
    have hf_eq : kolyvaginConductor s =
        kolyvaginConductor (s.erase q) * kolyvaginPrime K W p B₁ q := by
      have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
      exact hmul.symm.trans (mul_comm _ _)
    have hrhs : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor (s.erase q))).val.toRingHom)
        (bez.point hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne) 1) =
        D.base.param (heegnerTau hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1) :=
      bez.mapPointToC_point hK ψ base.H (kolyvaginConductor (s.erase q)) _ _ _ 1
        (heegnerTau_spec hK ψ base.H (kolyvaginConductor (s.erase q)) _ 1)
    rw [hrhs]
    exact sum_pow_smul_denom_point bez hK base ψ (kolyvaginConductor (s.erase q))
      (kolyvaginPrime K W p B₁ q) (kolyvaginConductor s) hf_eq hndvd hinert
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (Or.inr base.hdiscr)
      (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne)
      (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hs_ne)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q) σ hmem hord
  · rw [denomSystemPoint_of_not_nonempty bez hK base ψ hB₁_small hne, mapPointKToBaseChange,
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
    exact sum_pow_smul_denom_point_one bez hK base ψ hψ (kolyvaginPrime K W p B₁ q)
      (kolyvaginConductor s) hfs_eq hinert (not_dvd_kolyvaginConductor hK base.H s)
      (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hs_ne)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q base.τ₁) σ hord

/-! ## (S3) Frobenius congruence for `denomSystemPoint` -/

open scoped Classical in
/-- **(S3)** Eichler–Shimura Frobenius congruence for `denomSystemPoint` at every good Kolyvagin
place `q ∈ s` outside a finite bad-prime set `B₁`. -/
theorem frob_cong_denomSystemPoint_of_away
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bez.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (bez.m.den : ℤ)))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • denomSystemPoint bez hK base ψ hB₁_small s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            denomSystemPoint bez hK base ψ hB₁_small (s.erase q)) := by
  rw [denomSystemPoint_of_nonempty bez hK base ψ hB₁_small ⟨q, hq⟩]
  by_cases hne : (s.erase q).Nonempty
  · rw [denomSystemPoint_of_nonempty bez hK base ψ hB₁_small hne]
    exact frob_cong_denom_nonempty bez hK base ψ hW hB₁_small hB₁_M hB₁_m hB₁_T hgood s q hq hne γ
  · rw [denomSystemPoint_of_not_nonempty bez hK base ψ hB₁_small hne]
    exact frob_cong_denom_singleton bez hK base ψ hψ hW hB₁_small hB₁_M hB₁_m hB₁_T hgood s q hq
      hne γ

/-! ## (S4) Complex conjugation relation for `denomSystemPoint` -/

open scoped Classical in
/-- The Galois translate `σ'_s ∈ Gal(K[f_s]/K)` of `(S4)` for `denomSystemPoint`. -/
def denomConjSigma {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)) :=
  if s.Nonempty then conjSigma hK ψ base.H s else 1

open scoped Classical in
/-- **(S4)** Complex conjugation relation for `denomSystemPoint` at every `s`. -/
theorem conj_denomSystemPoint {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ}
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
          (denomSystemPoint bez hK base ψ hB₁_small s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • denomConjSigma bez hK base ψ s • denomSystemPoint bez hK base ψ hB₁_small s +
          conjTorsion fr.T₀ s) := by
  by_cases hs : s.Nonempty
  · rw [denomSystemPoint_of_nonempty bez hK base ψ hB₁_small hs]
    have hσ_def : denomConjSigma bez hK base ψ s = conjSigma hK ψ base.H s := by
      simp only [denomConjSigma, hs, ↓reduceIte]
    rw [hσ_def]
    have hNf := not_dvd_kolyvaginConductor hK base.H s
    have hnd := cls_ne_cls'_of_nonempty_denom hK base hB₁_small hs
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
        (bez.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1) =
        D.base.param (heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1) :=
      bez.mapPointToC_point hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd 1 hτs
    have hσ : conjSigma hK ψ base.H s •
          bez.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1 =
        bez.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd
          (base.H.cls' hK (kolyvaginConductor s) hNf * conjClass hK ψ s) := by
      rw [conjSigma, bez.artin_smul_point hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd,
        star_starPreimage]
    have hR : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjSigma hK ψ base.H s •
          bez.point hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1) =
        D.base.param (fricke N (UpperHalfPlane.J •
          heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1)) := by
      rw [hσ]
      exact bez.mapPointToC_point hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd _ h2'
    have hT : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjTorsion fr.T₀ s) = ratPointC W fr.T₀ :=
      mapPointToC_ratPointAt W K _ _ fr.T₀
    apply mapPointCoeffToC_injective W K ψ
    rw [mapPointCoeffToC_conjPoint W hτc, mapPointCoeffToC_incl, mapPointCoeffToC_incl, hL,
      ← bez.param_J_smul, map_add, map_zsmul, hR, hT]
    have hfr := fr.param_fricke (fricke N (UpperHalfPlane.J •
      heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1))
    rw [fricke_fricke] at hfr
    exact hfr
  · rw [denomSystemPoint_of_not_nonempty bez hK base ψ hB₁_small hs]
    have hσ_def : denomConjSigma bez hK base ψ s = 1 := by
      simp only [denomConjSigma, hs, ↓reduceIte]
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
        D.base.param base.τ₁ := by
      rw [mapPointKToBaseChange, mapPointToC_mapAlong, hcomp, base.hyK_C]
    have hT : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjTorsion fr.T₀ s) = ratPointC W fr.T₀ :=
      mapPointToC_ratPointAt W K _ _ fr.T₀
    apply mapPointCoeffToC_injective W K ψ
    rw [mapPointCoeffToC_conjPoint W hτc, mapPointCoeffToC_incl, mapPointCoeffToC_incl,
      map_add, map_zsmul, hpt, hT]
    exact base.hconj_τ₁

end SystemDenom

/-! ## Automatic bounded-denominator extraction and finite bad-prime sets -/

section Constructors

private theorem isGamma0Fn_away_of_dvd {N : ℕ} [NeZero N] {M₁ M₂ : ℤ}
    (h1 : M₁ ≠ 0) (h2 : M₂ ≠ 0) (hdvd : M₁ ∣ M₂) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M₁) G) :
    IsGamma0Fn N (AwayInt M₂) G := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := fun h0 ↦ h2 (by rw [h0, mul_zero])
  refine isGamma0Fn_of_ringHom (AwayInt.mulLeftHom h1 hk) ?_ hG
  ext z
  simp [AwayInt.algebraMap_complex_apply, AwayInt.mulLeftHom_val]

/-- Product of the coordinate denominators of a rational point `T` (or `1` if `T = 0`). -/
def ratPointDenom {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℤ
  | .zero => 1
  | .some x y _ => (x.den : ℤ) * (y.den : ℤ)

theorem ratPointDenom_ne_zero {W : WeierstrassCurve ℚ} (T : W.toAffine.Point) :
    ratPointDenom T ≠ 0 := by
  cases T with
  | zero => exact one_ne_zero
  | some x y _ => exact mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz)

theorem ratPointGoodAt_of_not_dvd_ratPointDenom {W : WeierstrassCurve ℚ} {ℓ : ℕ}
    (T : W.toAffine.Point) (h : ¬ ((ℓ : ℤ) ∣ ratPointDenom T)) :
    RatPointGoodAt W ℓ T := by
  cases T with
  | zero => trivial
  | some x y _ =>
    exact ⟨fun hx ↦ h (dvd_mul_of_dvd_left hx _), fun hy ↦ h (dvd_mul_of_dvd_right hy _)⟩

/-- A single nonzero integer `M` witnessing `AwayWitness bez M` for all eight functions of
`(D, bez)` via `BoundedDenom.exists_awayInt_of_isGamma0Fn_rat`. -/
def denomAwayInt {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr) : ℤ :=
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd.fricke).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA.fricke).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC.fricke).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hu).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hv).choose

theorem denomAwayInt_ne_zero {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (bez : D.FrickeBezout fr) : denomAwayInt bez ≠ 0 := by
  have h1 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose
  have h2 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose
  have h3 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose
  have h4 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd.fricke).choose_spec.choose
  have h5 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA.fricke).choose_spec.choose
  have h6 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC.fricke).choose_spec.choose
  have h7 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hu).choose_spec.choose
  have h8 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hv).choose_spec.choose
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero h1 h2) h3) h4) h5) h6) h7) h8

theorem awayWitness_denomAwayInt {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (bez : D.FrickeBezout fr) : AwayWitness bez (denomAwayInt bez) := by
  have hne := denomAwayInt_ne_zero bez
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd.fricke).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd.fricke).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA.fricke).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA.fricke).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC.fricke).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC.fricke).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hu).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hu).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hv).choose_spec.choose hne
      (by simp only [denomAwayInt]; exact dvd_mul_left _ _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) bez.hv).choose_spec.choose_spec

/-- Combined nonzero integer whose prime divisors cover `denomAwayInt bez`, `bez.m.num`,
`bez.m.den`, and `ratPointDenom fr.T₀`. -/
def denomTotalInt {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr) : ℤ :=
  denomAwayInt bez * bez.m.num * (bez.m.den : ℤ) * ratPointDenom fr.T₀

theorem denomTotalInt_ne_zero {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (bez : D.FrickeBezout fr) : denomTotalInt bez ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (denomAwayInt_ne_zero bez)
    (Rat.num_ne_zero.mpr bez.hm)) (Int.natCast_ne_zero.mpr bez.m.den_nz))
    (ratPointDenom_ne_zero fr.T₀)

/-- Enlarge a base bad-prime set `B₀` by the prime divisors of `denomTotalInt bez` AND
`baseOneSmallPrimes N K`. -/
def denomBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ) [Fact N.Prime] [NeZero N]
    (K : Type) [Field K] [NumberField K] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  (B₀ ∪ {v | (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ denomTotalInt bez)}) ∪
    baseOneSmallPrimes N K

/-- **`denomBadPrimes` is FINITE** whenever `B₀` is finite. -/
theorem finite_denomBadPrimes {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite)
    (N : ℕ) [Fact N.Prime] [NeZero N] (K : Type) [Field K] [NumberField K]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr) :
    (denomBadPrimes B₀ N K bez).Finite := by
  refine (hB₀.union ?_).union (finite_baseOneSmallPrimes N K)
  have hne : denomTotalInt bez ≠ 0 := denomTotalInt_ne_zero bez
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    fun a b hab ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hab)
  have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
      (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ denomTotalInt bez)} ⊆
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
        ((Finset.range ((denomTotalInt bez).natAbs + 1) : Finset ℕ) : Set ℕ) := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ (denomTotalInt bez).natAbs :=
      Int.ofNat_dvd_left.mp hv
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
    omega
  exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Finset.finite_toSet _)).subset hsub

open scoped Classical in
/-- **Explicit `RingClassHeegnerPoints` constructor for `DenomBridge` + `FrickeBezout`**,
given an `AwayWitness bez M` and a bad-prime set `B₁` avoiding `baseOneSmallPrimes N K`, `M`,
`bez.m`, and the denominators of `fr.T₀`. -/
def ringClassHeegnerPointsOfDenomBaseAway
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bez.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (bez.m.den : ℤ)))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • D.base.param τ) :
    RingClassHeegnerPoints hK base.hdiscr σ₀ W p B₁ hgood ε base.yK :=
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  { y := fun s _ ↦ denomSystemPoint bez hK base ψ hB₁_small s
    trace_y_empty := trace_y_empty_denomSystemPoint bez hK base ψ hB₁_small
    trace := fun s _ q hq ↦ trace_denomSystemPoint bez hK base ψ hψ hB₁_small hgood hHecke s q hq
    frob_cong := fun s _ q hq γ ↦
      frob_cong_denomSystemPoint_of_away bez hK base ψ hψ hW hB₁_small hB₁_M hB₁_m hB₁_T hgood s q
        hq γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s _ ↦ denomConjSigma bez hK base ψ s
    t := fun s _ ↦ conjTorsion fr.T₀ s
    isOfFinAddOrder_t := fun s _ ↦ isOfFinAddOrder_conjTorsion fr.isOfFinAddOrder_T₀ s
    conj_y := fun s _ ↦
      conj_denomSystemPoint bez hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hB₁_small s }

open scoped Classical in
/-- **Automatic general `RingClassHeegnerPoints` constructor for `DenomBridge` + `FrickeBezout`**:
discharges `(S1)`–`(S5)` at ANY prime level `N` with a **FINITE** bad-prime set
`B₁ = denomBadPrimes B₀ N K bez`, requiring NO `AwayInt` hypothesis and NO `hnd1` hypothesis. -/
def ringClassHeegnerPointsOfDenomBase
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (denomBadPrimes B₀ N K bez)) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p (denomBadPrimes B₀ N K bez) q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦ q.2 (Or.inl (Or.inl h))) •
            D.base.param τ) :
    RingClassHeegnerPoints hK base.hdiscr σ₀ W p (denomBadPrimes B₀ N K bez)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) ε base.yK :=
  ringClassHeegnerPointsOfDenomBaseAway bez hK base (awayWitness_denomAwayInt bez)
    Set.subset_union_right
    (fun _ hv h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h _) _) _))))
    (fun _ hv ↦ ⟨fun h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h _) _) _))),
      fun h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)))⟩)
    (fun _ hv ↦ ratPointGoodAt_of_not_dvd_ratPointDenom fr.T₀
      fun h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_right h _))))
    σ₀ (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) hHecke

end Constructors

end TauTrack.HeegnerDenom
