/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.SystemHecke

/-!
# Shared Core for Multi-Prime and Higher-Degree Hecke Charts

Extracts the chart-independent backbone of `FrobCongHecke` and `SystemHecke` so that
two-prime Hecke charts (`HeckeTwoChart`, e.g. `T₂ + T₃` for `307d1` and `T₃ + T₅` for `571a1`)
and primitive degree-4 Hecke charts (`HeckeFourChart`, e.g. `T₄^prim` for `557a1`) share one
proof of `(S1)`, `(S2)`, `(S4)`, `(S5)`, singleton `(S3)`, Chart-1 `(S3)`, and the general
neighbour-sum Chart-2 `(S3_k)` step.

## Main declarations

* `dPolyJ`, `dVal_ne_zero_of_nonempty_core`: global characteristic-`0` nonvanishing of `D.dVal`
  from any witness `∃ τ, D.d τ ≠ 0`.
* `coreSystemPoint`, `trace_y_empty_coreSystemPoint` `(S5)`, `trace_coreSystemPoint` `(S2)`,
  `conj_coreSystemPoint` `(S4)`.
* `frob_cong_singleton_core`: `(S3)` for `s = {q}` (`s.erase q = ∅`).
* `frob_cong_nonempty_chart1_core`: Chart-1 `(S3)` when `v(d(τ₀)) = 1`.
* `NbrHeegnerGen`, `frob_cong_nonempty_nbr_sum_core`: Chart-2 `(S3_k)` for ANY finite family
  of Hecke-like upper-half-plane neighbours `τ_i` commuting with `orbitMat q j` modulo `Γ₀(N)`
  whose sum equals `k • D.base.param τ` and whose denominators are local units in `K_w`.
-/

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open IsDedekindDomain IsLocalRing ValuativeRel
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerDenom
open scoped MatrixGroups Manifold NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.PrimeLevel

/-! ## 1. Global nonvanishing and `(S1)`, `(S2)`, `(S4)`, `(S5)` -/

section CoreSystem

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
  (hd_ne : ∃ τ : ℍ, D.d τ ≠ 0)

/-- Nonzero polynomial `P₀ ∈ ℚ[X]` vanishing at `j(τ)` whenever `D.d τ = 0`. -/
def dPolyJ : ℚ[X] :=
  (exists_nonzero_poly_j_of_d_zero_aux D.hd hd_ne).choose

theorem dPolyJ_ne_zero : dPolyJ hd_ne ≠ 0 :=
  (exists_nonzero_poly_j_of_d_zero_aux D.hd hd_ne).choose_spec.1

theorem dPolyJ_zero (τ : ℍ) (hd : D.d τ = 0) :
    Polynomial.aeval (j τ) (dPolyJ hd_ne) = 0 :=
  (exists_nonzero_poly_j_of_d_zero_aux D.hd hd_ne).choose_spec.2 τ hd

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
  (ψ : SeparableClosure K →+* ℂ)

open scoped Classical in
/-- Global characteristic-`0` nonvanishing of `D.dVal` for every nonempty `s` and every class `c`. -/
theorem dVal_ne_zero_of_nonempty_core
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty)
    (c : Pic (intAddMulOrder K (kolyvaginConductor s))) :
    D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) c ≠ 0 := by
  obtain ⟨q, hq⟩ := hs
  have hdeg_le : (dPolyJ hd_ne).natDegree ≤ kolyvaginPrime K W p B₁ q := hB₁_deg q.1.v q.2
  have hpic_ge := kolyvaginPrime_succ_le_natCard_pic hK base hq
  exact dVal_ne_zero_of_pic_gt D (dPolyJ_ne_zero hd_ne) (dPolyJ_zero hd_ne) hK ψ base.H
    (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
    (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) (by omega) c

open scoped Classical in
/-- **(S1)** Heegner point `y_s ∈ W(K[f_s])` using `D.pointChart1` at nonempty `s` and `base.yK` at `∅`. -/
def coreSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  if hs : s.Nonempty then
    D.pointChart1 hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs) 1
      (dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hs 1)
  else
    mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK

open scoped Classical in
theorem coreSystemPoint_of_nonempty {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s =
      D.pointChart1 hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
        (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs) 1
        (dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hs 1) := by
  simp only [coreSystemPoint, hs, ↓reduceDIte]

open scoped Classical in
theorem coreSystemPoint_of_not_nonempty {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : ¬ s.Nonempty) :
    coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s =
      mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK := by
  simp only [coreSystemPoint, hs, ↓reduceDIte]

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem natCard_abelianGal_one_core (n : ℕ) [NeZero n] (hn : n = 1)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1) :
    Nat.card (AbelianGal K (ringClassFieldOf K n)) = 1 := by
  subst hn
  rw [Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv, hCl]

open scoped Classical in
/-- **(S5)** Base-level trace relation at `s = ∅` for `coreSystemPoint`. -/
theorem trace_y_empty_coreSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :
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
          γ • coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg
            (∅ : Finset (KolyvaginPlaceAway K W p B₁))) := by
  let s0 : Finset (KolyvaginPlaceAway K W p B₁) := ∅
  have hcond1 : kolyvaginConductor s0 = 1 := by simp [s0, kolyvaginConductor, conductorOf]
  have hcard1 : Nat.card (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) = 1 :=
    natCard_abelianGal_one_core (K := K) (kolyvaginConductor s0) hcond1 base.hCl
  have hsub : Subsingleton (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    (Nat.card_eq_one_iff_unique.mp hcard1).1
  let _ : Finite (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) := Fintype.ofFinite _
  have hsum : (∑ γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0)),
      γ • coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s0) =
      coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s0 := by
    rw [Fintype.sum_subsingleton _ (1 : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))),
      one_smul]
  rw [hsum, coreSystemPoint_of_not_nonempty hd_ne hK base ψ hB₁_small hB₁_deg (by simp [s0])]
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

private theorem param_eq_of_dVal_ne_zero_core {f : ℕ} [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (c : Pic (intAddMulOrder K f)) (hd : D.dVal hK ψ base.H f hNf c ≠ 0)
    {τ τ' : ℍ} (hτ : IsHeegnerPoint hK ψ base.H f hNf c τ)
    (hτ' : IsHeegnerPoint hK ψ base.H f hNf c τ') :
    D.base.param τ = D.base.param τ' := by
  classical
  rw [← D.mapPointToC_pointChart1 hK ψ base.H f hNf hunit hnd c hd hτ,
    ← D.mapPointToC_pointChart1 hK ψ base.H f hNf hunit hnd c hd hτ']

private theorem artin_smul_pointChart1_eq_core {f : ℕ} [NeZero f]
    [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f) (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf) (g c c' : Pic (intAddMulOrder K f))
    (hstar : RatExpr.star hK ψ f g c = c')
    (hd : D.dVal hK ψ base.H f hNf c ≠ 0) (hd' : D.dVal hK ψ base.H f hNf c' ≠ 0) :
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        D.pointChart1 hK ψ base.H f hNf hunit hnd c hd =
      D.pointChart1 hK ψ base.H f hNf hunit hnd c' hd' := by
  subst hstar
  exact D.artin_smul_pointChart1 hK ψ base.H f hNf hunit hnd g c hd

private theorem sum_pow_smul_core_point (f q f_s : ℕ) [NeZero f] [NeZero f_s] [Fact q.Prime]
    (hf_eq : f_s = f * q) (hqf : ¬ q ∣ f) (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (hNf : ¬ N ∣ f) (hNfs : ¬ N ∣ f_s)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hunit_s : f_s ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs)
    (hd_all : ∀ c : Pic (intAddMulOrder K f_s), D.dVal hK ψ base.H f_s hNfs c ≠ 0)
    (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ),
      D.base.param (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
        a • D.base.param τ)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hmem : σ ∈ (abelianGalProj (ringClassFieldOf_le hK (hf_eq ▸ dvd_mul_right f q))).ker)
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • D.pointChart1 hK ψ base.H f_s hNfs hunit_s hnd_s 1 (hd_all 1)) =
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
        ((σ ^ (i + 1)) • D.pointChart1 hK ψ base.H (f * q) hNfs hunit_s hnd_s 1 (hd_all 1)) =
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
    rw [hpow, artin_smul_pointChart1_eq_core hK base ψ hNfs hunit_s hnd_s (g ^ (i + 1)) 1
      (g' ^ (i + 1)) hstar (hd_all 1) (hd_all (g' ^ (i + 1)))]
    exact D.mapPointToC_pointChart1 hK ψ base.H (f * q) hNfs hunit_s hnd_s (g' ^ (i + 1))
      (hd_all (g' ^ (i + 1))) (heegnerTau_spec hK ψ base.H (f * q) hNfs (g' ^ (i + 1)))
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  let _ : Fintype (Pic (intAddMulOrder K (f * q))) := Fintype.ofFinite _
  have hfibre :
      ∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = 1,
          D.base.param (heegnerTau hK ψ base.H (f * q) hNfs c') =
        a • D.base.param (heegnerTau hK ψ base.H f hNf 1) := by
    rw [← hHecke, sum_hecke_eq_sum_heegnerTau hK ψ base.H f hqf hinert hNf hNfs hunit hnd 1
      (heegnerTau_spec hK ψ base.H f hNf 1) D.base.param]
    intro c' τ τ' hτ hτ'
    exact param_eq_of_dVal_ne_zero_core hK base ψ hNfs hunit_s hnd_s c' (hd_all c') hτ hτ'
  rw [← hfibre]
  have hinj : Set.InjOn (fun i : ℕ ↦ g' ^ (i + 1)) (Finset.range (q + 1)) := by
    intro i hi j hj hij
    have hpow_eq : g' ^ i = g' ^ j := by
      have h := hij; simp only [pow_succ] at h; exact mul_right_cancel h
    have hi' : i < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hi
    have hj' : j < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hj
    exact pow_injOn_Iio_orderOf hi' hj' hpow_eq
  have himg : (Finset.range (q + 1)).image (fun i : ℕ ↦ g' ^ (i + 1)) =
      Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = 1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c' hc'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_pow, hg'_ker, one_pow]
    · rw [card_fibre_mapPic, hcard_ker, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, Finset.sum_image hinj]

private theorem sum_pow_smul_core_point_one
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    (q f_s : ℕ) [NeZero f_s] [Fact q.Prime] (hf_eq : f_s = q)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNfs : ¬ N ∣ f_s)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs)
    (hd_all : ∀ c : Pic (intAddMulOrder K f_s), D.dVal hK ψ base.H f_s hNfs c ≠ 0)
    (a : ℤ)
    (hHecke : ∑ A ∈ primitiveReps (q : ℤ),
      D.base.param (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • base.τ₁) =
        a • D.base.param base.τ₁)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • D.pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1
          (hd_all 1)) =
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
        ((σ ^ (i + 1)) • D.pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1
          (hd_all 1)) =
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
    rw [hpow, artin_smul_pointChart1_eq_core hK base ψ hNfs (Or.inr base.hdiscr) hnd_s (g ^ (i + 1)) 1
      (g' ^ (i + 1)) hstar (hd_all 1) (hd_all (g' ^ (i + 1)))]
    exact D.mapPointToC_pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s (g' ^ (i + 1))
      (hd_all (g' ^ (i + 1))) (heegnerTau_spec hK ψ base.H f_s hNfs (g' ^ (i + 1)))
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
      natCard_pic_of_inert_hecke hK base hinert]
  have hsum_univ :
      ∑ i ∈ Finset.range (f_s + 1), D.base.param (heegnerTau hK ψ base.H f_s hNfs (g' ^ (i + 1))) =
      ∑ c' : Pic (intAddMulOrder K f_s), D.base.param (heegnerTau hK ψ base.H f_s hNfs c') := by
    rw [← himg]
    exact (Finset.sum_image (f := fun c' : Pic (intAddMulOrder K f_s) ↦
      D.base.param (heegnerTau hK ψ base.H f_s hNfs c'))
      (fun i hi j hj h ↦ hinj hi hj h)).symm
  rw [hsum_univ, ← hHecke]
  exact (sum_hecke_one_eq_sum_heegnerTau_hecke hK base ψ hψ hinert hNfs D.base.param
    (fun c' τ τ' hτ hτ' ↦
      param_eq_of_dVal_ne_zero_core hK base ψ hNfs (Or.inr base.hdiscr) hnd_s c' (hd_all c')
        hτ hτ')).symm

open scoped Classical in
/-- **(S2)** Norm / trace relation for `coreSystemPoint`. -/
theorem trace_coreSystemPoint (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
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
        (coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg (s.erase q)) := by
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
    coreSystemPoint_of_nonempty hd_ne hK base ψ hB₁_small hB₁_deg hs_ne,
    liftedNorm, map_sum, LinearMap.sum_apply, map_sum]
  have hstep : ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
      mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (groupRingAct _ _ (MonoidAlgebra.of ℤ _ (σ ^ (i + 1)))
          (D.pointChart1 hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
            (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne) 1
            (dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hs_ne 1))) =
      ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
        mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
          (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
          ((σ ^ (i + 1)) • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
            (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
            (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne) 1
            (dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hs_ne 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [groupRingAct_of]
  rw [hstep]
  by_cases hne : (s.erase q).Nonempty
  · rw [coreSystemPoint_of_nonempty hd_ne hK base ψ hB₁_small hB₁_deg hne]
    have hndvd : ¬ kolyvaginPrime K W p B₁ q ∣ kolyvaginConductor (s.erase q) :=
      not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
    have hf_eq : kolyvaginConductor s =
        kolyvaginConductor (s.erase q) * kolyvaginPrime K W p B₁ q := by
      have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
      exact hmul.symm.trans (mul_comm _ _)
    have hrhs : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor (s.erase q))).val.toRingHom)
        (D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1
          (dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hne 1)) =
        D.base.param (heegnerTau hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1) :=
      D.mapPointToC_pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q)) _ _ _ 1 _
        (heegnerTau_spec hK ψ base.H (kolyvaginConductor (s.erase q)) _ 1)
    rw [hrhs]
    exact sum_pow_smul_core_point hK base ψ (kolyvaginConductor (s.erase q))
      (kolyvaginPrime K W p B₁ q) (kolyvaginConductor s) hf_eq hndvd hinert
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (Or.inr base.hdiscr)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne)
      (fun c ↦ dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hs_ne c)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q) σ hmem hord
  · rw [coreSystemPoint_of_not_nonempty hd_ne hK base ψ hB₁_small hB₁_deg hne, mapPointKToBaseChange,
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
    exact sum_pow_smul_core_point_one hK base ψ hψ (kolyvaginPrime K W p B₁ q)
      (kolyvaginConductor s) hfs_eq hinert (not_dvd_kolyvaginConductor hK base.H s)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne)
      (fun c ↦ dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hs_ne c)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q base.τ₁) σ hord

open scoped Classical in
/-- **(S4)** Complex conjugation relation for `coreSystemPoint`. -/
theorem conj_coreSystemPoint {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ}
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
          (coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • heckeConjSigma hK base ψ s • coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s +
          conjTorsion fr.T₀ s) := by
  by_cases hs : s.Nonempty
  · rw [coreSystemPoint_of_nonempty hd_ne hK base ψ hB₁_small hB₁_deg hs]
    have hσ_def : heckeConjSigma hK base ψ s = conjSigma hK ψ base.H s := by
      simp only [heckeConjSigma, hs, ↓reduceIte]
    rw [hσ_def]
    have hNf := not_dvd_kolyvaginConductor hK base.H s
    have hnd := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs
    have hd_all := fun c ↦ dVal_ne_zero_of_nonempty_core hd_ne hK base ψ hB₁_small hB₁_deg hs c
    have hτs := heegnerTau_spec hK ψ base.H (kolyvaginConductor s) hNf 1
    have hdτ : D.d (heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1) ≠ 0 := by
      rw [← D.psi_dVal hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1 hτs]
      exact (map_ne_zero_iff _ (RatExpr.psiRCF_injective ψ (kolyvaginConductor s))).mpr (hd_all 1)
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
        (D.pointChart1 hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1
          (hd_all 1)) =
        D.base.param (heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1) :=
      D.mapPointToC_pointChart1 hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd 1 (hd_all 1) hτs
    have hR : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjSigma hK ψ base.H s •
          D.pointChart1 hK ψ base.H (kolyvaginConductor s) hNf (Or.inr base.hdiscr) hnd 1
            (hd_all 1)) =
        D.base.param (fricke N (UpperHalfPlane.J •
          heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1)) := by
      rw [conjSigma, artin_smul_pointChart1_eq_core hK base ψ hNf (Or.inr base.hdiscr) hnd _ 1
        (base.H.cls' hK (kolyvaginConductor s) hNf * conjClass hK ψ s)
        (star_starPreimage hK ψ (kolyvaginConductor s) _) (hd_all 1) (hd_all _)]
      exact D.mapPointToC_pointChart1 hK ψ base.H _ hNf (Or.inr base.hdiscr) hnd _ (hd_all _) h2'
    have hT : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (conjTorsion fr.T₀ s) = ratPointC W fr.T₀ :=
      mapPointToC_ratPointAt W K _ _ fr.T₀
    apply mapPointCoeffToC_injective W K ψ
    rw [mapPointCoeffToC_conjPoint W hτc, mapPointCoeffToC_incl, mapPointCoeffToC_incl, hL,
      ← D.param_J_smul_of_d_ne_zero hdτ, map_add, map_zsmul, hR, hT]
    have hfr := fr.param_fricke (fricke N (UpperHalfPlane.J •
      heegnerTau hK ψ base.H (kolyvaginConductor s) hNf 1))
    rw [fricke_fricke] at hfr
    exact hfr
  · rw [coreSystemPoint_of_not_nonempty hd_ne hK base ψ hB₁_small hB₁_deg hs]
    have hσ_def : heckeConjSigma hK base ψ s = 1 := by
      simp only [heckeConjSigma, hs, ↓reduceIte]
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

end CoreSystem

/-! ## 2. Chart-1, singleton, and general neighbour-sum Frobenius congruence helpers -/

section CoreFrob

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
  (ψ : SeparableClosure K →+* ℂ)

omit [W.IsElliptic] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem mapPointToC_map_inclusion_core
    {m m_ext : ℕ} [NeZero m] [NeZero m_ext]
    [DecidableEq (ringClassFieldOf K m)] [DecidableEq (ringClassFieldOf K m_ext)]
    (hle : ringClassFieldOf K m ≤ ringClassFieldOf K m_ext)
    (P : ((W⁄K)⁄(ringClassFieldOf K m)).toAffine.Point) :
    mapPointToC W K (ringClassFieldOf K m_ext)
        (ψ.comp (ringClassFieldOf K m_ext).val.toRingHom)
        (Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle) P) =
      mapPointToC W K (ringClassFieldOf K m)
        (ψ.comp (ringClassFieldOf K m).val.toRingHom) P := by
  cases P with
  | zero => rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero]
  | some x y hxy =>
    rw [Affine.Point.map_some]
    obtain ⟨_, e1⟩ := mapPointToC_some W K (ringClassFieldOf K m_ext)
      (ψ.comp (ringClassFieldOf K m_ext).val.toRingHom)
      (((W⁄K).toAffine.baseChange_nonsingular (IntermediateField.inclusion hle).injective x y).mpr
        hxy)
    obtain ⟨_, e2⟩ := mapPointToC_some W K (ringClassFieldOf K m)
      (ψ.comp (ringClassFieldOf K m).val.toRingHom) hxy
    rw [e1, e2]; rfl

omit [W.IsElliptic] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem smul_map_inclusion_eq_core
    {m m_ext : ℕ} [NeZero m] [NeZero m_ext]
    [DecidableEq (ringClassFieldOf K m)] [DecidableEq (ringClassFieldOf K m_ext)]
    (hle : ringClassFieldOf K m ≤ ringClassFieldOf K m_ext)
    (γ : AbelianGal K (ringClassFieldOf K m_ext))
    (P : ((W⁄K)⁄(ringClassFieldOf K m)).toAffine.Point) :
    γ • Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle) P =
      Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle)
        (abelianGalProj hle γ • P) := by
  cases P with
  | zero => rw [← Affine.Point.zero_def, map_zero, smul_zero, smul_zero, map_zero]
  | some x y hxy =>
    simp only [AbelianGal.smul_def, Affine.Point.map_some, Affine.Point.some.injEq]
    have hcomm : ∀ a : ringClassFieldOf K m,
        γ.val (IntermediateField.inclusion hle a) =
          IntermediateField.inclusion hle ((abelianGalProj hle γ).val a) :=
      fun a ↦ (AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle) γ.val a).symm
    exact ⟨hcomm x, hcomm y⟩

omit [W.IsElliptic] [IsTotallyComplex K] [DecidableEq K] in
private theorem ringClassRedAt_eq_frob_of_div_core
    {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (f_s f : ℕ) [NeZero f_s] [NeZero f]
    (hsplit : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    {P : ((W⁄K)⁄(ringClassFieldOf K f_s)).toAffine.Point}
    {A₁ C₁ d₁ : ringClassFieldOf K f_s} {hns₁ : _}
    (hP : P = .some (A₁ / d₁ ^ 2) (C₁ / d₁ ^ 3) hns₁)
    {Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point}
    {A₀ C₀ d₀ : ringClassFieldOf K f} {hns₀ : _}
    (hQ : Q = .some (A₀ / d₀ ^ 2) (C₀ / d₀ ^ 3) hns₀)
    (n : ℕ) (hn : Nat.card 𝓀[place.v.adicCompletion ℚ] = n) :
    let Kw := place.w.adicCompletion K
    let F := ringClassLocalField K place.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
    ∀ (hx₁ : valuation F (ringClassToLocal K place.w f_s A₁ /
          ringClassToLocal K place.w f_s d₁ ^ 2) ≤ 1)
      (hy₁ : valuation F (ringClassToLocal K place.w f_s C₁ /
          ringClassToLocal K place.w f_s d₁ ^ 3) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit A₀ /
          ringClassSplitToLocal K place.w f hsplit d₀ ^ 2) ≤ 1)
      (hy₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit C₀ /
          ringClassSplitToLocal K place.w f hsplit d₀ ^ 3) ≤ 1),
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s A₁ /
            ringClassToLocal K place.w f_s d₁ ^ 2,
          ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit A₀ /
            ringClassSplitToLocal K place.w f hsplit d₀ ^ 2,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ n →
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s C₁ /
            ringClassToLocal K place.w f_s d₁ ^ 3,
          ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit C₀ /
            ringClassSplitToLocal K place.w f hsplit d₀ ^ 3,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩) ^ n →
      ringClassRedAt W place hgood f_s P =
        ringClassFrobRedAt W place hgood f_s f hsplit Q := by
  intro Kw F hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let ιF := ringClassToLocal K place.w f_s
  let ιKw := ringClassSplitToLocal K place.w f hsplit
  have hmap_x₁ : ιF (A₁ / d₁ ^ 2) = ιF A₁ / ιF d₁ ^ 2 := by rw [map_div₀, map_pow]
  have hmap_y₁ : ιF (C₁ / d₁ ^ 3) = ιF C₁ / ιF d₁ ^ 3 := by rw [map_div₀, map_pow]
  have hmap_x₀ : ιKw (A₀ / d₀ ^ 2) = ιKw A₀ / ιKw d₀ ^ 2 := by rw [map_div₀, map_pow]
  have hmap_y₀ : ιKw (C₀ / d₀ ^ 3) = ιKw C₀ / ιKw d₀ ^ 3 := by rw [map_div₀, map_pow]
  have hx₁' : valuation F (ιF (A₁ / d₁ ^ 2)) ≤ 1 := hmap_x₁.symm ▸ hx₁
  have hy₁' : valuation F (ιF (C₁ / d₁ ^ 3)) ≤ 1 := hmap_y₁.symm ▸ hy₁
  have hx₀' : valuation Kw (ιKw (A₀ / d₀ ^ 2)) ≤ 1 := hmap_x₀.symm ▸ hx₀
  have hy₀' : valuation Kw (ιKw (C₀ / d₀ ^ 3)) ≤ 1 := hmap_y₀.symm ▸ hy₀
  refine ringClassRedAt_eq_ringClassFrobRedAt_of_coords W place hgood f_s f hsplit hP hQ n hn
    hx₁' hy₁' hx₀' hy₀' ?_ ?_
  · have h1 : (⟨ιF (A₁ / d₁ ^ 2), ((valuation F).mem_valuationSubring_iff _).mpr hx₁'⟩ : 𝒪[F]) =
        ⟨ιF A₁ / ιF d₁ ^ 2, ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ := Subtype.ext hmap_x₁
    have h0 : (⟨ιKw (A₀ / d₀ ^ 2), ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀'⟩ : 𝒪[Kw]) =
        ⟨ιKw A₀ / ιKw d₀ ^ 2, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩ := Subtype.ext hmap_x₀
    exact (congrArg (residue 𝒪[F]) h1).trans (hx_eq.trans
      (congrArg (fun z : 𝒪[Kw] ↦ algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] z) ^ n) h0.symm))
  · have h1 : (⟨ιF (C₁ / d₁ ^ 3), ((valuation F).mem_valuationSubring_iff _).mpr hy₁'⟩ : 𝒪[F]) =
        ⟨ιF C₁ / ιF d₁ ^ 3, ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ := Subtype.ext hmap_y₁
    have h0 : (⟨ιKw (C₀ / d₀ ^ 3), ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀'⟩ : 𝒪[Kw]) =
        ⟨ιKw C₀ / ιKw d₀ ^ 3, ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩ := Subtype.ext hmap_y₀
    exact (congrArg (residue 𝒪[F]) h1).trans (hy_eq.trans
      (congrArg (fun z : 𝒪[Kw] ↦ algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] z) ^ n) h0.symm))

private theorem smul_pointChart1_incl_core {m m_ext : ℕ} [NeZero m] [NeZero m_ext]
    [DecidableEq (ringClassFieldOf K m)] [DecidableEq (ringClassFieldOf K m_ext)]
    (hle : ringClassFieldOf K m ≤ ringClassFieldOf K m_ext)
    (hNm : ¬ N ∣ m) (hunit : m ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK m hNm ≠ base.H.cls' hK m hNm)
    (c : Pic (intAddMulOrder K m)) (hd : D.dVal hK ψ base.H m hNm c ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K m_ext)) :
    let incl := IntermediateField.inclusion hle
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K m_ext)).toAffine.Nonsingular
        (γ.val (incl (D.AVal hK ψ base.H m hNm c)) /
          γ.val (incl (D.dVal hK ψ base.H m hNm c)) ^ 2)
        (γ.val (incl (D.CVal hK ψ base.H m hNm c)) /
          γ.val (incl (D.dVal hK ψ base.H m hNm c)) ^ 3),
      γ • Affine.Point.map (W' := (W⁄K).toAffine) incl
          (D.pointChart1 hK ψ base.H m hNm hunit hnd c hd) = .some _ _ hns := by
  intro incl
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_heegner hK ψ base.H m hNm hunit hnd c hd)
  have hns_ext := ((W⁄K).toAffine.baseChange_nonsingular (f := incl) incl.injective _ _).mpr hns0
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns_ext
  have heq : γ • Affine.Point.map (W' := (W⁄K).toAffine) incl
      (D.pointChart1 hK ψ base.H m hNm hunit hnd c hd) =
      .some (γ.val (incl (D.AVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 2)))
        (γ.val (incl (D.CVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 3))) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart1, Affine.Point.map_some]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns_ext) = _
    rw [Affine.Point.map_some]; rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

private theorem smul_pointChart1_self_core {m : ℕ} [NeZero m] [DecidableEq (ringClassFieldOf K m)]
    (hNm : ¬ N ∣ m) (hunit : m ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK m hNm ≠ base.H.cls' hK m hNm)
    (c : Pic (intAddMulOrder K m)) (hd : D.dVal hK ψ base.H m hNm c ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K m)) :
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K m)).toAffine.Nonsingular
        (γ.val (D.AVal hK ψ base.H m hNm c) / γ.val (D.dVal hK ψ base.H m hNm c) ^ 2)
        (γ.val (D.CVal hK ψ base.H m hNm c) / γ.val (D.dVal hK ψ base.H m hNm c) ^ 3),
      γ • D.pointChart1 hK ψ base.H m hNm hunit hnd c hd = .some _ _ hns := by
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_heegner hK ψ base.H m hNm hunit hnd c hd)
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns0
  have heq : γ • D.pointChart1 hK ψ base.H m hNm hunit hnd c hd =
      .some (γ.val (D.AVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 2))
        (γ.val (D.CVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 3)) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart1]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns0) = _
    rw [Affine.Point.map_some]; rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

open scoped Classical in
/-- Chart-1 Frobenius congruence when `v(d(τ₀)) = 1` (works with multiplier `1`). -/
theorem frob_cong_nonempty_chart1_core {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hM : M ≠ 0)
    (hdM : IsGamma0Fn N (AwayInt M) D.d) (hAM : IsGamma0Fn N (AwayInt M) D.A)
    (hCM : IsGamma0Fn N (AwayInt M) D.C)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (hd_f : D.dVal hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hd₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val
          (heegnerValue hK ψ base.H (kolyvaginConductor (s.erase q))
            ((hdM.baseChange ℚ).ratExpr Fact.out)
            (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
              (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) := by
  let q_p := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hqM : ¬ ((q_p : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd_f := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = q_p :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_of_hnd hM hdM hK base.hdiscr ψ base.H s q hq hnd_f hqM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_of_hnd hM hAM hK base.hdiscr ψ base.H s q hq hnd_f hqM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_of_hnd hM hCM hK base.hdiscr ψ base.H s q hq hnd_f hqM γ
  obtain ⟨_, _, hx₁, hx₀, hx_eq⟩ := frob_cong_div_pow q_p 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ := frob_cong_div_pow q_p 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨hns₁, hP⟩ := smul_pointChart1_self_core hK base ψ hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s γ
  obtain ⟨hns₀, hQ⟩ := smul_pointChart1_self_core hK base ψ hNf (Or.inr base.hdiscr) hnd_f 1 hd_f hγ_proj
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP hQ
  exact ringClassRedAt_eq_frob_of_div_core q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ q_p hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

private theorem yK_eq_chart1_some_core :
    ∃ hnsK : (W⁄K).toAffine.Nonsingular (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3),
      base.yK = .some (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3) hnsK := by
  have hd₁_C_ne : D.d base.τ₁ ≠ 0 := by
    rw [← base.hd₀]; exact (map_ne_zero base.ιK).mpr base.hd₀_ne
  have hnsK : (W⁄K).toAffine.Nonsingular (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3) := by
    have hnsC := D.nonsingular_div hd₁_C_ne
    rw [← base.hA₀, ← base.hC₀, ← base.hd₀] at hnsC
    have h1 : (W⁄ℂ).toAffine.Nonsingular (base.ιK (base.A₀ / base.d₀ ^ 2))
        (base.ιK (base.C₀ / base.d₀ ^ 3)) := by
      simpa only [map_div₀, map_pow] using hnsC
    rw [← map_baseChange_K W K base.ιK] at h1
    exact (Affine.map_nonsingular (W⁄K).toAffine base.ιK.injective _ _).mp h1
  refine ⟨hnsK, ?_⟩
  apply mapPointKToC_injective W K base.ιK
  obtain ⟨_, e1⟩ := mapPointKToC_some W K base.ιK hnsK
  obtain ⟨_, e2⟩ := D.param_eq_some base.τ₁ hd₁_C_ne
  rw [base.hyK_C, e1, e2, Affine.Point.some.injEq]
  simp only [map_div₀, map_pow, base.hA₀, base.hC₀, base.hd₀, and_self]

open scoped Classical in
/-- Singleton `(S3)` (`s = {q}`, `s.erase q = ∅`), holding before multiplying by any scalar. -/
theorem frob_cong_singleton_core (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0)
    (hdM : IsGamma0Fn N (AwayInt M) D.d) (hAM : IsGamma0Fn N (AwayInt M) D.A)
    (hCM : IsGamma0Fn N (AwayInt M) D.C)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_d₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.trace ℚ K base.d₀).den : ℤ)) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (Algebra.norm ℚ base.d₀).num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.norm ℚ base.d₀).den : ℤ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
              base.yK) := by
  let q_p := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] q_p := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h; exact h
  have hqM : ¬ ((q_p : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = q_p :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hM hdM base.hd₀ hB₁_small s q hq hempty hqM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hM hAM base.hA₀ hB₁_small s q hq hempty hqM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hM hCM base.hC₀ hB₁_small s q hq hempty hqM γ
  have hd₀_u : valuation Kw
      (ringClassSplitToLocal K q.1.w f hsplit (algebraMap K (ringClassFieldOf K f) base.d₀)) = 1 := by
    have hcomm := (ringClassSplitToLocal K q.1.w f hsplit).commutes base.d₀
    rw [hcomm]
    exact valuation_eq_one_of_not_dvd_trace_norm hK (algebraMap K Kw)
      (hcomm ▸ hd₀) (hB₁_d₀ q.1.v q.2).1 (hB₁_d₀ q.1.v q.2).2.1 (hB₁_d₀ q.1.v q.2).2.2
  obtain ⟨_, _, hx₁, hx₀, hx_eq⟩ := frob_cong_div_pow q_p 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ := frob_cong_div_pow q_p 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨hnsK, hyK_eq⟩ := yK_eq_chart1_some_core hK base
  have hQ_ns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
      (algebraMap K (ringClassFieldOf K f) (base.A₀ / base.d₀ ^ 2))
      (algebraMap K (ringClassFieldOf K f) (base.C₀ / base.d₀ ^ 3)) :=
    (Affine.map_nonsingular (W⁄K).toAffine (algebraMap K (ringClassFieldOf K f)).injective
      _ _).mpr hnsK
  have hQ : hγ_proj • mapPointKToBaseChange W K (ringClassFieldOf K f) base.yK =
      .some (algebraMap K (ringClassFieldOf K f) (base.A₀ / base.d₀ ^ 2))
        (algebraMap K (ringClassFieldOf K f) (base.C₀ / base.d₀ ^ 3)) hQ_ns := by
    rw [AbelianGal.smul_def, mapPointKToBaseChange, hyK_eq, Affine.Point.mapAlong_some]
    change Affine.Point.map (W' := (W⁄K).toAffine) hγ_proj.val.toAlgHom (.some _ _ hQ_ns) = _
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hγ_proj.val.commutes _, hγ_proj.val.commutes _⟩
  obtain ⟨hns₁, hP⟩ := smul_pointChart1_self_core hK base ψ hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s γ
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP
  simp only [map_div₀, map_pow] at hQ
  exact ringClassRedAt_eq_frob_of_div_core q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ q_p hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

/-- A single Heegner neighbour `τ_nbr` of conductor `m ∣ f * F_mult` and class `c ∈ Pic(O_m)`. -/
structure NbrHeegnerGen {N : ℕ} [Fact N.Prime] [NeZero N]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f F_mult : ℕ) [NeZero f] [NeZero F_mult] (τ_nbr : ℍ) where
  m : ℕ
  hm_ne : NeZero m
  hm_dvd : m ∣ f * F_mult
  hNm : ¬ N ∣ m
  hnd : H.cls hK m hNm ≠ H.cls' hK m hNm
  c : Pic (intAddMulOrder K m)
  hτ : IsHeegnerPoint hK ψ H m hNm c τ_nbr

open scoped Classical in
private theorem frob_cong_nbr_step_core {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hM : M ≠ 0)
    (hdM : IsGamma0Fn N (AwayInt M) D.d) (hAM : IsGamma0Fn N (AwayInt M) D.A)
    (hCM : IsGamma0Fn N (AwayInt M) D.C)
    (q : KolyvaginPlaceAway K W p B₁) (hgood : HasGoodReductionAt W q.1.v)
    (m f_bot f_top : ℕ) [NeZero m] [NeZero f_bot] [NeZero f_top]
    (hm_dvd : m ∣ f_bot) (htop_eq : f_top = f_bot * kolyvaginPrime K W p B₁ q)
    (hq_bot : ¬ kolyvaginPrime K W p B₁ q ∣ f_bot)
    (hNm : ¬ N ∣ m) (hNmq : ¬ N ∣ m * kolyvaginPrime K W p B₁ q)
    (hnd_m : base.H.cls hK m hNm ≠ base.H.cls' hK m hNm)
    (hqM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (c₀ : Pic (intAddMulOrder K m))
    (c₁ : Pic (intAddMulOrder K (m * kolyvaginPrime K W p B₁ q)))
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ base.H m hNm c₀ τ₀)
    {B : FixedDetMatrix (Fin 2) ℤ ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ)}
    (hB : B ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ))
    (hτ₁ : IsHeegnerPoint hK ψ base.H (m * kolyvaginPrime K W p B₁ q) hNmq c₁
      (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q)) B • τ₀))
    (hsplit_bot : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K f_bot).fixingSubgroup)
    (γ_top : AbelianGal K (ringClassFieldOf K f_top))
    (hd₀_ne : D.dVal hK ψ base.H m hNm c₀ ≠ 0)
    (hd₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w f_bot hsplit_bot
        ((abelianGalProj (ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot
            (kolyvaginPrime K W p B₁ q))) γ_top).val
          (IntermediateField.inclusion (ringClassFieldOf_le hK hm_dvd)
            (heegnerValue hK ψ base.H m ((hdM.baseChange ℚ).ratExpr Fact.out) hNm c₀)))) = 1) :
    let q_p := kolyvaginPrime K W p B₁ q
    let hle_bt : ringClassFieldOf K f_bot ≤ ringClassFieldOf K f_top :=
      ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot q_p)
    let Q_i : ((W⁄K)⁄(ringClassFieldOf K f_bot)).toAffine.Point :=
      Affine.Point.map (W' := (W⁄K).toAffine)
        (IntermediateField.inclusion (ringClassFieldOf_le hK hm_dvd))
        (D.pointChart1 hK ψ base.H m hNm (Or.inr base.hdiscr) hnd_m c₀ hd₀_ne)
    ∃ P_i : ((W⁄K)⁄(ringClassFieldOf K f_top)).toAffine.Point,
      mapPointToC W K (ringClassFieldOf K f_top)
        (ψ.comp (ringClassFieldOf K f_top).val.toRingHom) P_i =
        D.base.param (toGLReal (natCast_int_ne_zero q_p) B • τ₀) ∧
      ringClassRedAt W q.1 hgood f_top (γ_top • P_i) =
        ringClassFrobRedAt W q.1 hgood f_top f_bot hsplit_bot
          (abelianGalProj hle_bt γ_top • Q_i) := by
  dsimp only
  let q_p := kolyvaginPrime K W p B₁ q
  let hle_bt : ringClassFieldOf K f_bot ≤ ringClassFieldOf K f_top :=
    ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot q_p)
  let γ_bot := abelianGalProj hle_bt γ_top
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_top
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = q_p :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  have hnd_mq : base.H.cls hK (m * q_p) hNmq ≠ base.H.cls' hK (m * q_p) hNmq :=
    cls_ne_cls'_mul hK base.H m hNm hNmq hnd_m
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_at_pair_in_ext hM hdM hK base.hdiscr
    ψ base.H q m f_bot f_top hm_dvd htop_eq hq_bot hNm hNmq hnd_m hqM c₀ c₁ hτ₀ hB hτ₁
    hsplit_bot γ_top
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_at_pair_in_ext hM hAM hK base.hdiscr
    ψ base.H q m f_bot f_top hm_dvd htop_eq hq_bot hNm hNmq hnd_m hqM c₀ c₁ hτ₀ hB hτ₁
    hsplit_bot γ_top
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_at_pair_in_ext hM hCM hK base.hdiscr
    ψ base.H q m f_bot f_top hm_dvd htop_eq hq_bot hNm hNmq hnd_m hqM c₀ c₁ hτ₀ hB hτ₁
    hsplit_bot γ_top
  obtain ⟨_, hd₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow q_p 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow q_p 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  have hd₁_ne : D.dVal hK ψ base.H (m * q_p) hNmq c₁ ≠ 0 := fun h0 ↦ by
    apply hd₁_ne_loc
    have h0' : heegnerValue hK ψ base.H (m * q_p) ((hdM.baseChange ℚ).ratExpr Fact.out) hNmq c₁ = 0 := h0
    change ringClassToLocal K q.1.w f_top
      (γ_top.val (IntermediateField.inclusion _
        (heegnerValue hK ψ base.H (m * q_p) ((hdM.baseChange ℚ).ratExpr Fact.out) hNmq c₁))) = 0
    rw [h0', map_zero, map_zero, map_zero]
  have hle_mq_top : ringClassFieldOf K (m * q_p) ≤ ringClassFieldOf K f_top :=
    ringClassFieldOf_le hK (htop_eq ▸ Nat.mul_dvd_mul_right hm_dvd q_p)
  let P_i : ((W⁄K)⁄(ringClassFieldOf K f_top)).toAffine.Point :=
    Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_mq_top)
      (D.pointChart1 hK ψ base.H (m * q_p) hNmq (Or.inr base.hdiscr) hnd_mq c₁ hd₁_ne)
  refine ⟨P_i, ?_, ?_⟩
  · rw [mapPointToC_map_inclusion_core ψ hle_mq_top,
      D.mapPointToC_pointChart1 hK ψ base.H (m * q_p) hNmq (Or.inr base.hdiscr) hnd_mq c₁
        hd₁_ne hτ₁]
  · obtain ⟨hns₁, hP⟩ := smul_pointChart1_incl_core hK base ψ hle_mq_top hNmq
      (Or.inr base.hdiscr) hnd_mq c₁ hd₁_ne γ_top
    obtain ⟨hns₀, hQ⟩ := smul_pointChart1_incl_core hK base ψ (ringClassFieldOf_le hK hm_dvd) hNm
      (Or.inr base.hdiscr) hnd_m c₀ hd₀_ne γ_bot
    simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP hQ
    exact ringClassRedAt_eq_frob_of_div_core q.1 hgood f_top f_bot hsplit_bot
      hP hQ q_p hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- **Universal Chart-2 neighbour-sum Frobenius congruence `(S3_k)`**:
works for ANY finite index type `ι`, conductor multiplier `F_mult` coprime to `q_p`, family of
upper-half-plane operators `op : ι → ℍ → ℍ` satisfying `∑ i, param (op i τ) = k • param τ` and
commuting with `orbitMat q_p j` modulo `Γ₀(N)` up to a bijection `perm : ι ≃ ι`, provided every
neighbour `op i' τ₀` has `d(op i' τ₀)` a local unit in `K_w`. -/
theorem frob_cong_nonempty_nbr_sum_core {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hM : M ≠ 0)
    (hdM : IsGamma0Fn N (AwayInt M) D.d) (hAM : IsGamma0Fn N (AwayInt M) D.A)
    (hCM : IsGamma0Fn N (AwayInt M) D.C)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    {ι : Type*} [Fintype ι] (F_mult : ℕ) [NeZero F_mult]
    (hq_ndvd_fF : ¬ kolyvaginPrime K W p B₁ q ∣ kolyvaginConductor (s.erase q) * F_mult)
    (hqM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (hd_f : D.dVal hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 ≠ 0)
    (hsplit_F : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈
        (ringClassFieldOf K (kolyvaginConductor (s.erase q) * F_mult)).fixingSubgroup)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (γ_F : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s * F_mult)))
    (hγ_F : abelianGalProj (ringClassFieldOf_le hK (dvd_mul_right (kolyvaginConductor s) F_mult)) γ_F = γ)
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 τ₀)
    (j : Fin (kolyvaginPrime K W p B₁ q + 1))
    (hτ₁ : IsHeegnerPoint hK ψ base.H (kolyvaginConductor s)
      (not_dvd_kolyvaginConductor hK base.H s) 1
      (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q))
        (orbitMat (kolyvaginPrime K W p B₁ q) j) • τ₀))
    (op : ι → ℍ → ℍ) (k : ℤ)
    (hSum : ∀ τ : ℍ, ∑ i : ι, D.base.param (op i τ) = k • D.base.param τ)
    (perm : ι ≃ ι)
    (step : ι → Fin (kolyvaginPrime K W p B₁ q + 1))
    (hComm : ∀ i : ι,
      D.base.param (op i (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q))
        (orbitMat (kolyvaginPrime K W p B₁ q) j) • τ₀)) =
      D.base.param (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q))
        (orbitMat (kolyvaginPrime K W p B₁ q) (step i)) • (op (perm i) τ₀)))
    (nbr : (i' : ι) → NbrHeegnerGen hK ψ base.H (kolyvaginConductor (s.erase q)) F_mult (op i' τ₀))
    (hnbr_u : ∀ i' : ι,
      haveI := (nbr i').hm_ne
      valuation (q.1.w.adicCompletion K)
        (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q) * F_mult) hsplit_F
          ((abelianGalProj
            (ringClassFieldOf_le hK (show kolyvaginConductor (s.erase q) * F_mult ∣
              kolyvaginConductor s * F_mult from
              Nat.mul_dvd_mul_right (conductorOf_dvd_of_subset _ (Finset.erase_subset q s)) F_mult))
            γ_F).val
            (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr i').hm_dvd)
              (heegnerValue hK ψ base.H (nbr i').m ((hdM.baseChange ℚ).ratExpr Fact.out)
                (nbr i').hNm (nbr i').c)))) = 1) :
    k • ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      k • ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
              (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) := by
  let q_p := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hq_p : q_p.Prime := kolyvaginPrime_prime q
  have : Fact q_p.Prime := ⟨hq_p⟩
  have hfs_eq : f_s = f * q_p := by
    have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
    exact hmul.symm.trans (mul_comm _ _)
  have hfsF_eq : f_s * F_mult = (f * F_mult) * q_p := by rw [hfs_eq]; ring
  have hinert : (Ideal.span {(q_p : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  have hnd_f := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hle_fs : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  have hle_s_sF : ringClassFieldOf K f_s ≤ ringClassFieldOf K (f_s * F_mult) :=
    ringClassFieldOf_le hK (dvd_mul_right f_s F_mult)
  have hle_f_fF : ringClassFieldOf K f ≤ ringClassFieldOf K (f * F_mult) :=
    ringClassFieldOf_le hK (dvd_mul_right f F_mult)
  have hle_fF_sF : ringClassFieldOf K (f * F_mult) ≤ ringClassFieldOf K (f_s * F_mult) :=
    ringClassFieldOf_le hK (hfsF_eq ▸ dvd_mul_right (f * F_mult) q_p)
  have hγ₀_eq : abelianGalProj hle_f_fF (abelianGalProj hle_fF_sF γ_F) = abelianGalProj hle_fs γ := by
    rw [abelianGalProj_comp, ← hγ_F, abelianGalProj_comp]
  refine eq_of_ringClassRedAt_ext_eq W q.1 (hgood q.1.v q.2) hle_s_sF hle_f_fF
    (kolyvagin_localGalois_le_erase hK s q) hsplit_F k _ _ ?_
  have hP_smul : Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_s_sF)
      (γ • D.pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s) =
      γ_F • Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_s_sF)
        (D.pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s) := by
    rw [← hγ_F, ← smul_map_inclusion_eq_core hle_s_sF γ_F]
  have hQ_smul : Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_f_fF)
      (abelianGalProj hle_fs γ • D.pointChart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hd_f) =
      abelianGalProj hle_fF_sF γ_F •
        Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_f_fF)
          (D.pointChart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hd_f) := by
    rw [← hγ₀_eq, ← smul_map_inclusion_eq_core hle_f_fF (abelianGalProj hle_fF_sF γ_F)]
  rw [hP_smul, hQ_smul]
  let γ₀_F := abelianGalProj hle_fF_sF γ_F
  have _ : ∀ i', NeZero (nbr i').m := fun i' ↦ (nbr i').hm_ne
  let P_top : ((W⁄K)⁄(ringClassFieldOf K (f_s * F_mult))).toAffine.Point :=
    Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_s_sF)
      (D.pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s)
  let Q_bot : ((W⁄K)⁄(ringClassFieldOf K (f * F_mult))).toAffine.Point :=
    Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_f_fF)
      (D.pointChart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hd_f)
  have hd_nbr_ne : ∀ i' : ι,
      D.dVal hK ψ base.H (nbr i').m (nbr i').hNm (nbr i').c ≠ 0 := fun i' h0 ↦ by
    have hu := hnbr_u i'
    have h0' : heegnerValue hK ψ base.H (nbr i').m ((hdM.baseChange ℚ).ratExpr Fact.out)
        (nbr i').hNm (nbr i').c = 0 := h0
    rw [h0', map_zero, map_zero, map_zero, map_zero] at hu
    exact zero_ne_one hu
  let Q_nbr : ι → ((W⁄K)⁄(ringClassFieldOf K (f * F_mult))).toAffine.Point := fun i' ↦
    Affine.Point.map (W' := (W⁄K).toAffine)
      (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr i').hm_dvd))
      (D.pointChart1 hK ψ base.H (nbr i').m (nbr i').hNm (Or.inr base.hdiscr) (nbr i').hnd
        (nbr i').c (hd_nbr_ne i'))
  let τ₁ := toGLReal (natCast_int_ne_zero q_p) (orbitMat q_p j) • τ₀
  have hpair : ∀ i : ι,
      ∃ P_i : ((W⁄K)⁄(ringClassFieldOf K (f_s * F_mult))).toAffine.Point,
        mapPointToC W K (ringClassFieldOf K (f_s * F_mult))
          (ψ.comp (ringClassFieldOf K (f_s * F_mult)).val.toRingHom) P_i =
          D.base.param (op i τ₁) ∧
        ringClassRedAt W q.1 (hgood q.1.v q.2) (f_s * F_mult) (γ_F • P_i) =
          ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (f_s * F_mult) (f * F_mult) hsplit_F
            (γ₀_F • Q_nbr (perm i)) := by
    intro i
    let i' := perm i
    let j' := step i
    let m := (nbr i').m
    have hqm : ¬ q_p ∣ m := fun hd ↦ hq_ndvd_fF (hd.trans (nbr i').hm_dvd)
    have hNm_q : ¬ N ∣ m * q_p := fun hd ↦ by
      rcases (Fact.out : N.Prime).dvd_mul.mp hd with h1 | h2
      · exact (nbr i').hNm h1
      · exact base.H.not_isPrime_span hK
          (((Nat.prime_dvd_prime_iff_eq Fact.out hq_p).mp h2) ▸ hinert)
    have hB_mem : orbitMat q_p j' ∈ primitiveReps (q_p : ℤ) := by
      rw [primitiveReps_eq_image_orbitMat hq_p]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
    obtain ⟨c₁, _, hc₁⟩ := hecke_orbit_isHeegnerPoint hK ψ base.H m hqm hinert
      (nbr i').hNm hNm_q (Or.inr base.hdiscr) (nbr i').hnd (nbr i').c (nbr i').hτ
      (orbitMat q_p j') (mem_primitiveReps.mp hB_mem).1.1
    obtain ⟨P_i, hPC, hPfrob⟩ := frob_cong_nbr_step_core hK base ψ hM hdM hAM hCM q
      (hgood q.1.v q.2) m (f * F_mult) (f_s * F_mult) (nbr i').hm_dvd hfsF_eq hq_ndvd_fF
      (nbr i').hNm hNm_q (nbr i').hnd hqM (nbr i').c c₁ (nbr i').hτ hB_mem hc₁ hsplit_F γ_F
      (hd_nbr_ne i') (hnbr_u i')
    exact ⟨P_i, hPC.trans (hComm i).symm, hPfrob⟩
  choose P_nbr hP_C hP_frob using hpair
  have hsum_top : ∑ i : ι, P_nbr i = k • P_top := by
    apply mapPointToC_injective W K (ringClassFieldOf K (f_s * F_mult))
      (ψ.comp (ringClassFieldOf K (f_s * F_mult)).val.toRingHom)
    rw [map_sum, map_zsmul, Finset.sum_congr rfl fun i _ ↦ hP_C i,
      mapPointToC_map_inclusion_core ψ hle_s_sF,
      D.mapPointToC_pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s hτ₁,
      hSum τ₁]
  have hsum_bot : ∑ i : ι, Q_nbr (perm i) = k • Q_bot := by
    rw [Fintype.sum_bijective perm perm.bijective (fun i ↦ Q_nbr (perm i)) Q_nbr fun _ ↦ rfl]
    apply mapPointToC_injective W K (ringClassFieldOf K (f * F_mult))
      (ψ.comp (ringClassFieldOf K (f * F_mult)).val.toRingHom)
    rw [map_sum, map_zsmul, mapPointToC_map_inclusion_core ψ hle_f_fF,
      D.mapPointToC_pointChart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hd_f hτ₀,
      ← hSum τ₀]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [mapPointToC_map_inclusion_core ψ (ringClassFieldOf_le hK (nbr i').hm_dvd),
      D.mapPointToC_pointChart1 hK ψ base.H (nbr i').m (nbr i').hNm (Or.inr base.hdiscr)
        (nbr i').hnd (nbr i').c (hd_nbr_ne i') (nbr i').hτ]
  have hsum_frob :
      ∑ i : ι, ringClassRedAt W q.1 (hgood q.1.v q.2) (f_s * F_mult) (γ_F • P_nbr i) =
      ∑ i : ι, ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (f_s * F_mult) (f * F_mult) hsplit_F
        (γ₀_F • Q_nbr (perm i)) :=
    Finset.sum_congr rfl fun i _ ↦ hP_frob i
  rw [← map_sum, ← map_sum, ← Finset.smul_sum, ← Finset.smul_sum, hsum_top, hsum_bot,
    smul_comm γ_F k, smul_comm γ₀_F k, map_zsmul, map_zsmul] at hsum_frob
  exact hsum_frob

/-- Helper: enlarge the denominator integer of an `IsGamma0Fn N (AwayInt M₁)` witness. -/
theorem isGamma0Fn_away_of_dvd_core {N : ℕ} [NeZero N] {M₁ M₂ : ℤ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0)
    (hdvd : M₁ ∣ M₂) {f : ℍ → ℂ} (hf : IsGamma0Fn N (AwayInt M₁) f) :
    IsGamma0Fn N (AwayInt M₂) f := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := fun h0 ↦ hM₂ (by rw [h0, mul_zero])
  refine isGamma0Fn_of_ringHom (AwayInt.mulLeftHom hM₁ hk) ?_ hf
  ext z
  simp [AwayInt.algebraMap_complex_apply, AwayInt.mulLeftHom_val]

end CoreFrob

end TauTrack.PrimeLevel
