/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.SystemDenom
public import TauTrack.HeegnerDenom.BaseOneCoord
public import TauTrack.BSDBridge.StrongBSDTamagawa
public import TauTrack.PeriodBridge.CentralValue
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# Light Fricke–Bézout Heegner systems and Strong BSD packaging from `HeckeBaseOne`

Combines `FrickeBezout` (`SystemDenom.lean`) at conductors `f > 1` (`|s| ≥ 2`) with the
`FrickeBezout`-free conductor-1 Frobenius congruence `heegnerValue_frob_cong_hecke_base_one`
(`BaseOneCoord.lean`) at `s = {q}`:

* Instead of requiring a full `DenomBaseOne` (which demands explicit `K`-rational evaluations of
  `d(w_N τ₁)`, `u(τ₁)`, `v(τ₁)`), **`ringClassHeegnerPointsOfFrickeLight`** takes only
  `bez : D.FrickeBezout fr` and **`base : HeckeBaseOne D fr K hK`** — requiring **only** a
  single nonzero base denominator `d₀ ∈ Kˣ` with `ιK d₀ = D.d τ₁`.
* Away from the finitely many primes dividing `(Tr d₀).den · (N d₀).num · (N d₀).den`, `d₀` is a
  local unit in `K_w`, so Chart 1 handles `s = {q}` directly, while `bez` handles all `|s| ≥ 2`.
* **`strongBSD_of_prime_level_fricke_light`**: prime-level Strong BSD packaging using
  `ringClassHeegnerPointsOfFrickeLight`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open IsDedekindDomain IsLocalRing ValuativeRel ModularForm
open TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.PeriodBridge TauTrack.BSDBridge
open TauTrack.Manin.LevelN TauTrack.GenusOneBSD
open scoped MatrixGroups Manifold NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerDenom

section FrickeLightSystem

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
  (ψ : SeparableClosure K →+* ℂ)

/-! ## (S1) System points `y_s` -/

open scoped Classical in
/-- **(S1)** Heegner point `y_s ∈ W(K[f_s])` for a `DenomBridge` with `FrickeBezout` and light
conductor-1 base `HeckeBaseOne`. -/
def frickeLightSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  if hs : s.Nonempty then
    bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs) 1
  else
    mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK

open scoped Classical in
theorem frickeLightSystemPoint_of_nonempty {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    frickeLightSystemPoint bez hK base ψ hB₁_small s =
      bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
        (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs) 1 := by
  simp only [frickeLightSystemPoint, hs, ↓reduceDIte]

open scoped Classical in
theorem frickeLightSystemPoint_of_not_nonempty {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : ¬ s.Nonempty) :
    frickeLightSystemPoint bez hK base ψ hB₁_small s =
      mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK := by
  simp only [frickeLightSystemPoint, hs, ↓reduceDIte]

/-! ## (S5) Base-level trace relation at `s = ∅` -/

private theorem natCard_abelianGal_one_fl {K : Type} [Field K] [NumberField K]
    (n : ℕ) [NeZero n] (hn : n = 1) (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1) :
    Nat.card (AbelianGal K (ringClassFieldOf K n)) = 1 := by
  subst hn
  rw [Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv, hCl]

open scoped Classical in
theorem trace_y_empty_frickeLightSystemPoint {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁_small : baseOneSmallPrimes N K ⊆ B₁) :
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
          γ • frickeLightSystemPoint bez hK base ψ hB₁_small
            (∅ : Finset (KolyvaginPlaceAway K W p B₁))) := by
  let s0 : Finset (KolyvaginPlaceAway K W p B₁) := ∅
  have hcond1 : kolyvaginConductor s0 = 1 := by simp [s0, kolyvaginConductor, conductorOf]
  have hcard1 : Nat.card (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) = 1 :=
    natCard_abelianGal_one_fl (K := K) (kolyvaginConductor s0) hcond1 base.hCl
  have hsub : Subsingleton (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    (Nat.card_eq_one_iff_unique.mp hcard1).1
  let _ : Finite (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) := Fintype.ofFinite _
  have hsum : (∑ γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0)),
      γ • frickeLightSystemPoint bez hK base ψ hB₁_small s0) =
      frickeLightSystemPoint bez hK base ψ hB₁_small s0 := by
    rw [Fintype.sum_subsingleton _ (1 : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))),
      one_smul]
  rw [hsum, frickeLightSystemPoint_of_not_nonempty bez hK base ψ hB₁_small (by simp [s0])]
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

private theorem sum_pow_smul_fl_point (f q f_s : ℕ) [NeZero f] [NeZero f_s] [Fact q.Prime]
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

private theorem sum_pow_smul_fl_point_one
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
    (fun c' τ τ' hτ hτ' ↦ bez.param_eq hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s c' hτ hτ')).symm

open scoped Classical in
theorem trace_frickeLightSystemPoint (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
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
        (frickeLightSystemPoint bez hK base ψ hB₁_small s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (frickeLightSystemPoint bez hK base ψ hB₁_small (s.erase q)) := by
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
    frickeLightSystemPoint_of_nonempty bez hK base ψ hB₁_small hs_ne,
    liftedNorm, map_sum, LinearMap.sum_apply, map_sum]
  have hstep : ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
      mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (groupRingAct _ _ (MonoidAlgebra.of ℤ _ (σ ^ (i + 1)))
          (bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
            (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne) 1)) =
      ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
        mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
          (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
          ((σ ^ (i + 1)) • bez.point hK ψ base.H (kolyvaginConductor s)
            (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
            (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne) 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [groupRingAct_of]
  rw [hstep]
  by_cases hne : (s.erase q).Nonempty
  · rw [frickeLightSystemPoint_of_nonempty bez hK base ψ hB₁_small hne]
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
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1) =
        D.base.param (heegnerTau hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1) :=
      bez.mapPointToC_point hK ψ base.H (kolyvaginConductor (s.erase q)) _ _ _ 1
        (heegnerTau_spec hK ψ base.H (kolyvaginConductor (s.erase q)) _ 1)
    rw [hrhs]
    exact sum_pow_smul_fl_point bez hK base ψ (kolyvaginConductor (s.erase q))
      (kolyvaginPrime K W p B₁ q) (kolyvaginConductor s) hf_eq hndvd hinert
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (Or.inr base.hdiscr)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q) σ hmem hord
  · rw [frickeLightSystemPoint_of_not_nonempty bez hK base ψ hB₁_small hne, mapPointKToBaseChange,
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
    exact sum_pow_smul_fl_point_one bez hK base ψ hψ (kolyvaginPrime K W p B₁ q)
      (kolyvaginConductor s) hfs_eq hinert (not_dvd_kolyvaginConductor hK base.H s)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q base.τ₁) σ hord

/-! ## (S3) Frobenius congruence: `FrickeBezout` for `|s| ≥ 2` and light `d₀` for `|s| = 1` -/

private theorem smul_pointChart1_fl {f : ℕ} [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f) (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (hd : D.dVal hK ψ base.H f hNf 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K f)) :
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
        (γ.val (D.AVal hK ψ base.H f hNf 1) / γ.val (D.dVal hK ψ base.H f hNf 1) ^ 2)
        (γ.val (D.CVal hK ψ base.H f hNf 1) / γ.val (D.dVal hK ψ base.H f hNf 1) ^ 3),
      γ • D.pointChart1 hK ψ base.H f hNf hunit hnd 1 hd = .some _ _ hns := by
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_heegner hK ψ base.H f hNf hunit hnd 1 hd)
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns0
  have heq : γ • D.pointChart1 hK ψ base.H f hNf hunit hnd 1 hd =
      .some (γ.val (D.AVal hK ψ base.H f hNf 1 / D.dVal hK ψ base.H f hNf 1 ^ 2))
        (γ.val (D.CVal hK ψ base.H f hNf 1 / D.dVal hK ψ base.H f hNf 1 ^ 3)) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart1]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns0) = _
    rw [Affine.Point.map_some]
    rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

private theorem smul_pointChart2Raw_fl {f : ℕ} [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f) (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (hdf : D.dfVal hK ψ base.H f hNf 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K f)) :
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
        (γ.val (D.AfVal hK ψ base.H f hNf 1) / γ.val (D.dfVal hK ψ base.H f hNf 1) ^ 2)
        (γ.val (D.CfVal hK ψ base.H f hNf 1) / γ.val (D.dfVal hK ψ base.H f hNf 1) ^ 3),
      γ • D.pointChart2Raw hK ψ base.H f hNf hunit hnd 1 hdf = .some _ _ hns := by
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_fricke_heegner hK ψ base.H f hNf hunit hnd 1 hdf)
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns0
  have heq : γ • D.pointChart2Raw hK ψ base.H f hNf hunit hnd 1 hdf =
      .some (γ.val (D.AfVal hK ψ base.H f hNf 1 / D.dfVal hK ψ base.H f hNf 1 ^ 2))
        (γ.val (D.CfVal hK ψ base.H f hNf 1 / D.dfVal hK ψ base.H f hNf 1 ^ 3)) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart2Raw]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns0) = _
    rw [Affine.Point.map_some]
    rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

omit [Fact (Nat.Prime N)] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem smul_chart2_point_fl {f : ℕ} [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    (bez : D.FrickeBezout fr)
    (γ : AbelianGal K (ringClassFieldOf K f))
    (Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point) :
    γ • (ε • (Q - ratPointAt W K (ringClassFieldOf K f) fr.T₀)) =
      ε • (γ • Q - ratPointAt W K (ringClassFieldOf K f) fr.T₀) := by
  rcases bez.hε with rfl | rfl
  · rw [one_zsmul, one_zsmul, AbelianGal.smul_def, map_sub, ← AbelianGal.smul_def,
      ← AbelianGal.smul_def, smul_ratPointAt]
  · rw [neg_one_zsmul, neg_one_zsmul, AbelianGal.smul_def, map_neg, map_sub,
      ← AbelianGal.smul_def, ← AbelianGal.smul_def, smul_ratPointAt]

open scoped Classical in
private theorem ringClassRedAt_eq_frob_of_div_fl {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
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

open scoped Classical in
private theorem frob_cong_fl_nonempty_chart1 {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hd₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val
          (heegnerValue hK ψ base.H (kolyvaginConductor (s.erase q))
            ((hW.hd.baseChange ℚ).ratExpr Fact.out)
            (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            bez.point hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q))
              (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  let ιF := ringClassToLocal K q.1.w f_s
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hd hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hA hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hC hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hd₀_ne_loc, hd₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow ℓ 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow ℓ 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  have hd_s_ne : D.dVal hK ψ base.H f_s hNfs 1 ≠ 0 := fun h0 ↦ hd₁_ne_loc <| by
    change ιF (γ.val (D.dVal hK ψ base.H f_s hNfs 1)) = 0; rw [h0, map_zero, map_zero]
  have hd_f_ne : D.dVal hK ψ base.H f hNf 1 ≠ 0 := fun h0 ↦ hd₀_ne_loc <| by
    change ιKw (hγ_proj.val (D.dVal hK ψ base.H f hNf 1)) = 0; rw [h0, map_zero, map_zero]
  rw [bez.point_eq_chart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s_ne,
      bez.point_eq_chart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd 1 hd_f_ne]
  obtain ⟨_, hP⟩ := smul_pointChart1_fl hK base ψ hNfs (Or.inr base.hdiscr) hnd_s hd_s_ne γ
  obtain ⟨_, hQ⟩ := smul_pointChart1_fl hK base ψ hNf (Or.inr base.hdiscr) hnd hd_f_ne hγ_proj
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP hQ
  exact ringClassRedAt_eq_frob_of_div_fl W q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

open scoped Classical in
private theorem frob_cong_fl_nonempty_chart2 {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hdf₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val
          (heegnerValue hK ψ base.H (kolyvaginConductor (s.erase q))
            ((hW.hdf.baseChange ℚ).ratExpr Fact.out)
            (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            bez.point hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q))
              (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  let ιF := ringClassToLocal K q.1.w f_s
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hdf₁, hdf₀, hdf_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hdf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hAf₁, hAf₀, hAf_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hAf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hCf₁, hCf₀, hCf_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hCf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hdf₀_ne_loc, hdf₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow ℓ 2 hAf₁ hAf₀ hAf_eq hdf₁ hdf₀ hdf_eq hdf₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow ℓ 3 hCf₁ hCf₀ hCf_eq hdf₁ hdf₀ hdf_eq hdf₀_u
  have hdf_s_ne : D.dfVal hK ψ base.H f_s hNfs 1 ≠ 0 := fun h0 ↦ hdf₁_ne_loc <| by
    change ιF (γ.val (D.dfVal hK ψ base.H f_s hNfs 1)) = 0; rw [h0, map_zero, map_zero]
  have hdf_f_ne : D.dfVal hK ψ base.H f hNf 1 ≠ 0 := fun h0 ↦ hdf₀_ne_loc <| by
    change ιKw (hγ_proj.val (D.dfVal hK ψ base.H f hNf 1)) = 0; rw [h0, map_zero, map_zero]
  rw [bez.point_eq_chart2 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hdf_s_ne,
      bez.point_eq_chart2 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd 1 hdf_f_ne,
      smul_chart2_point_fl bez γ, smul_chart2_point_fl bez hγ_proj,
      map_zsmul, map_sub, map_zsmul, map_sub]
  congr 1; congr 1
  · obtain ⟨_, hP⟩ := smul_pointChart2Raw_fl hK base ψ hNfs (Or.inr base.hdiscr) hnd_s hdf_s_ne γ
    obtain ⟨_, hQ⟩ := smul_pointChart2Raw_fl hK base ψ hNf (Or.inr base.hdiscr) hnd hdf_f_ne hγ_proj
    simp only [DenomBridge.AfVal, DenomBridge.CfVal, DenomBridge.dfVal] at hP hQ
    exact ringClassRedAt_eq_frob_of_div_fl W q.1 (hgood q.1.v q.2) f_s f hsplit
      hP hQ ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  · exact ringClassRedAt_ratPointAt_eq_frob W q (hgood q.1.v q.2) f_s f hsplit fr.T₀
      (hB₁_T q.1.v q.2)

open scoped Classical in
private theorem frob_cong_fl_nonempty {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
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
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            bez.point hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q))
              (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h; exact h
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  let hγ_proj := abelianGalProj hle γ
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  obtain ⟨_, hd₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hd hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨_, hdf₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hdf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨_, hu₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hu hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨_, hv₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hv hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  have hbez_f :
      heegnerValue hK ψ base.H f ((hW.hu.baseChange ℚ).ratExpr Fact.out) hNf 1 *
        heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1 +
      heegnerValue hK ψ base.H f ((hW.hv.baseChange ℚ).ratExpr Fact.out) hNf 1 *
        heegnerValue hK ψ base.H f ((hW.hdf.baseChange ℚ).ratExpr Fact.out) hNf 1 =
      (bez.m : ringClassFieldOf K f) := by
    apply RatExpr.psiRCF_injective ψ f
    have hτ := heegnerTau_spec hK ψ base.H f hNf 1
    simp only [map_add, map_mul, map_ratCast]
    rw [psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ,
        psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ,
        psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ,
        psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ]
    exact bez.bezout _
  have hbez_Kw :
      ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hu.baseChange ℚ).ratExpr Fact.out) hNf 1)) *
        ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1)) +
      ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hv.baseChange ℚ).ratExpr Fact.out) hNf 1)) *
        ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hdf.baseChange ℚ).ratExpr Fact.out) hNf 1)) =
      (bez.m : Kw) := by
    have h := congrArg (ιKw.toRingHom.comp hγ_proj.val.toRingHom) hbez_f
    simpa [map_add, map_mul, map_ratCast] using h
  have hm_unit : valuation Kw (bez.m : Kw) = 1 :=
    valuation_ratCast_eq_one_of_not_dvd (hB₁_m q.1.v q.2).1 (hB₁_m q.1.v q.2).2
  rcases valuation_eq_one_or_of_bezout hu₀ hd₀ hv₀ hdf₀ hbez_Kw hm_unit with hd₀_u | hdf₀_u
  · exact frob_cong_fl_nonempty_chart1 bez hK base ψ hW hB₁_small hB₁_M hgood s q hq hne γ hd₀_u
  · exact frob_cong_fl_nonempty_chart2 bez hK base ψ hW hB₁_small hB₁_M hB₁_T hgood s q hq hne γ hdf₀_u

private theorem yK_eq_chart1_some_fl :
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
private theorem frob_cong_fl_singleton
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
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
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1) =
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
  let ιF := ringClassToLocal K q.1.w f_s
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = q_p :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hW.hM hW.hd base.hd₀ hB₁_small s q hq hempty hqM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hW.hM hW.hA base.hA₀ hB₁_small s q hq hempty hqM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hW.hM hW.hC base.hC₀ hB₁_small s q hq hempty hqM γ
  have hd₀_u : valuation Kw
      (ringClassSplitToLocal K q.1.w f hsplit (algebraMap K (ringClassFieldOf K f) base.d₀)) = 1 := by
    have hcomm := (ringClassSplitToLocal K q.1.w f hsplit).commutes base.d₀
    rw [hcomm]
    exact valuation_eq_one_of_not_dvd_trace_norm hK (algebraMap K Kw)
      (hcomm ▸ hd₀) (hB₁_d₀ q.1.v q.2).1 (hB₁_d₀ q.1.v q.2).2.1 (hB₁_d₀ q.1.v q.2).2.2
  obtain ⟨_, hd₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow q_p 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow q_p 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  have hd_s_ne : D.dVal hK ψ base.H f_s hNfs 1 ≠ 0 := fun h0 ↦ hd₁_ne_loc <| by
    change ιF (γ.val (D.dVal hK ψ base.H f_s hNfs 1)) = 0; rw [h0, map_zero, map_zero]
  rw [bez.point_eq_chart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s_ne]
  obtain ⟨hnsK, hyK_eq⟩ := yK_eq_chart1_some_fl hK base
  have hQ_ns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
      (algebraMap K (ringClassFieldOf K f) (base.A₀ / base.d₀ ^ 2))
      (algebraMap K (ringClassFieldOf K f) (base.C₀ / base.d₀ ^ 3)) :=
    (Affine.map_nonsingular (W⁄K).toAffine (algebraMap K (ringClassFieldOf K f)).injective _ _).mpr hnsK
  have hQ_ns' : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
      (algebraMap K (ringClassFieldOf K f) base.A₀ /
          algebraMap K (ringClassFieldOf K f) base.d₀ ^ 2)
      (algebraMap K (ringClassFieldOf K f) base.C₀ /
          algebraMap K (ringClassFieldOf K f) base.d₀ ^ 3) := by
    rwa [← map_pow, ← map_div₀, ← map_pow, ← map_div₀]
  have hQ : hγ_proj • mapPointKToBaseChange W K (ringClassFieldOf K f) base.yK =
      .some (algebraMap K (ringClassFieldOf K f) base.A₀ /
          algebraMap K (ringClassFieldOf K f) base.d₀ ^ 2)
        (algebraMap K (ringClassFieldOf K f) base.C₀ /
          algebraMap K (ringClassFieldOf K f) base.d₀ ^ 3) hQ_ns' := by
    rw [AbelianGal.smul_def, mapPointKToBaseChange, hyK_eq, Affine.Point.mapAlong_some]
    change Affine.Point.map (W' := (W⁄K).toAffine) hγ_proj.val.toAlgHom (.some _ _ hQ_ns) = _
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    constructor
    · rw [AlgHom.commutes, map_div₀, map_pow]
    · rw [AlgHom.commutes, map_div₀, map_pow]
  obtain ⟨_, hP⟩ := smul_pointChart1_fl hK base ψ hNfs (Or.inr base.hdiscr) hnd_s hd_s_ne γ
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP
  exact ringClassRedAt_eq_frob_of_div_fl W q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ q_p hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

open scoped Classical in
theorem frob_cong_frickeLightSystemPoint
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
    (hB₁_d₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.trace ℚ K base.d₀).den : ℤ)) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (Algebra.norm ℚ base.d₀).num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.norm ℚ base.d₀).den : ℤ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • frickeLightSystemPoint bez hK base ψ hB₁_small s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            frickeLightSystemPoint bez hK base ψ hB₁_small (s.erase q)) := by
  rw [frickeLightSystemPoint_of_nonempty bez hK base ψ hB₁_small ⟨q, hq⟩]
  by_cases hne : (s.erase q).Nonempty
  · rw [frickeLightSystemPoint_of_nonempty bez hK base ψ hB₁_small hne]
    exact frob_cong_fl_nonempty bez hK base ψ hW hB₁_small hB₁_M hB₁_m hB₁_T hgood s q hq hne γ
  · rw [frickeLightSystemPoint_of_not_nonempty bez hK base ψ hB₁_small hne]
    exact frob_cong_fl_singleton bez hK base ψ hψ hW hB₁_small hB₁_M hB₁_d₀ hgood s q hq hne γ

/-! ## (S4) Complex conjugation relation -/

open scoped Classical in
def frickeLightConjSigma {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)) :=
  if s.Nonempty then conjSigma hK ψ base.H s else 1

open scoped Classical in
theorem conj_frickeLightSystemPoint {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ}
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
          (frickeLightSystemPoint bez hK base ψ hB₁_small s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • frickeLightConjSigma hK base ψ s • frickeLightSystemPoint bez hK base ψ hB₁_small s +
          conjTorsion fr.T₀ s) := by
  by_cases hs : s.Nonempty
  · rw [frickeLightSystemPoint_of_nonempty bez hK base ψ hB₁_small hs]
    have hσ_def : frickeLightConjSigma hK base ψ s = conjSigma hK ψ base.H s := by
      simp only [frickeLightConjSigma, hs, ↓reduceIte]
    rw [hσ_def]
    have hNf := not_dvd_kolyvaginConductor hK base.H s
    have hnd := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs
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
  · rw [frickeLightSystemPoint_of_not_nonempty bez hK base ψ hB₁_small hs]
    have hσ_def : frickeLightConjSigma hK base ψ s = 1 := by
      simp only [frickeLightConjSigma, hs, ↓reduceIte]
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

end FrickeLightSystem

/-! ## Finite bad-prime set, `ringClassHeegnerPointsOfFrickeLight`, and Strong BSD packaging -/

section Packaging

/-- Nonzero integer combining `(Tr base.d₀).den`, `(N base.d₀).num`, and `(N base.d₀).den`. -/
def baseD0Int {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} (base : HeckeBaseOne D fr K hK) : ℤ :=
  ((Algebra.trace ℚ K base.d₀).den : ℤ) * (Algebra.norm ℚ base.d₀).num *
    ((Algebra.norm ℚ base.d₀).den : ℤ)

theorem baseD0Int_ne_zero {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} (base : HeckeBaseOne D fr K hK) :
    baseD0Int base ≠ 0 := by
  have hnorm_ne : Algebra.norm ℚ base.d₀ ≠ 0 :=
    (Algebra.norm_eq_zero_iff_of_basis (Module.finBasis ℚ K)).not.mpr base.hd₀_ne
  exact mul_ne_zero
    (mul_ne_zero (Int.natCast_ne_zero.mpr (Algebra.trace ℚ K base.d₀).den_nz)
      (Rat.num_ne_zero.mpr hnorm_ne))
    (Int.natCast_ne_zero.mpr (Algebra.norm ℚ base.d₀).den_nz)

/-- Finite bad-prime set for `ringClassHeegnerPointsOfFrickeLight`: `denomBadPrimes` enlarged by
the prime divisors of `baseD0Int base`. -/
def frickeLightBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ) [Fact N.Prime] [NeZero N]
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (bez : D.FrickeBezout fr) (base : HeckeBaseOne D fr K hK) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  denomBadPrimes B₀ N K bez ∪
    {v | (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ baseD0Int base)}

theorem finite_frickeLightBadPrimes {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite)
    (N : ℕ) [Fact N.Prime] [NeZero N] (K : Type) [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] {hK : Module.finrank ℚ K = 2}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr) (base : HeckeBaseOne D fr K hK) :
    (frickeLightBadPrimes B₀ N K bez base).Finite := by
  refine (finite_denomBadPrimes hB₀ N K bez).union ?_
  have hne := baseD0Int_ne_zero base
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    fun a b hab ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hab)
  have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
      (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ baseD0Int base)} ⊆
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
        ((Finset.range ((baseD0Int base).natAbs + 1) : Finset ℕ) : Set ℕ) := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ (baseD0Int base).natAbs :=
      Int.ofNat_dvd_left.mp hv
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
    omega
  exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Finset.finite_toSet _)).subset hsub

open scoped Classical in
/-- **Automatic light Fricke–Bézout `RingClassHeegnerPoints` constructor**: takes only
`bez : D.FrickeBezout fr` and `base : HeckeBaseOne D fr K hK` (requiring only `d₀ ∈ Kˣ`, with NO
`df₀, u₀, v₀` evaluations at `τ₁`) and produces a complete `RingClassHeegnerPoints` system with a
**FINITE** bad-prime set `frickeLightBadPrimes B₀ N K bez base`. -/
def ringClassHeegnerPointsOfFrickeLight
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (frickeLightBadPrimes B₀ N K bez base)) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p (frickeLightBadPrimes B₀ N K bez base) q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦ q.2 (Or.inl (Or.inl (Or.inl h)))) •
            D.base.param τ) :
    RingClassHeegnerPoints hK base.hdiscr σ₀ W p (frickeLightBadPrimes B₀ N K bez base)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl h)))) ε base.yK :=
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  have hsmall : baseOneSmallPrimes N K ⊆ frickeLightBadPrimes B₀ N K bez base :=
    Set.Subset.trans Set.subset_union_right Set.subset_union_left
  { y := fun s _ ↦ frickeLightSystemPoint bez hK base ψ hsmall s
    trace_y_empty := trace_y_empty_frickeLightSystemPoint bez hK base ψ hsmall
    trace := fun s _ q hq ↦ trace_frickeLightSystemPoint bez hK base ψ hψ hsmall
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl h)))) hHecke s q hq
    frob_cong := fun s _ q hq γ ↦
      frob_cong_frickeLightSystemPoint bez hK base ψ hψ (awayWitness_denomAwayInt bez) hsmall
        (fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left h _) _) _)))))
        (fun _ hv ↦ ⟨fun h ↦ hv (Or.inl (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right h _) _) _)))),
          fun h ↦ hv (Or.inl (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))))⟩)
        (fun _ hv ↦ ratPointGoodAt_of_not_dvd_ratPointDenom fr.T₀
          fun h ↦ hv (Or.inl (Or.inl (Or.inr (dvd_mul_of_dvd_right h _)))))
        (fun _ hv ↦ ⟨fun h ↦ hv (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)),
          fun h ↦ hv (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)),
          fun h ↦ hv (Or.inr (dvd_mul_of_dvd_right h _))⟩)
        (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl h)))) s q hq γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s _ ↦ frickeLightConjSigma hK base ψ s
    t := fun s _ ↦ conjTorsion fr.T₀ s
    isOfFinAddOrder_t := fun s _ ↦ isOfFinAddOrder_conjTorsion fr.isOfFinAddOrder_T₀ s
    conj_y := fun s _ ↦
      conj_frickeLightSystemPoint bez hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hsmall s }

private theorem not_dvd_Δ_of_natAbs_eq_prime_pow_fl {W : WeierstrassCurve ℤ} {N m p : ℕ}
    (hN : N.Prime) (hp : p.Prime) (hΔ : W.Δ.natAbs = N ^ m) (hpN : p ≠ N) :
    ¬ (p : ℤ) ∣ W.Δ := by
  intro hdvd
  have hnat : p ∣ W.Δ.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rw [hΔ] at hnat
  exact hpN ((Nat.prime_dvd_prime_iff_eq hp hN).mp (hp.dvd_of_dvd_pow hnat))

/-- **Prime-level Strong BSD packaging via light Fricke–Bézout**: identical to
`strongBSD_of_prime_level_denom` (`Packaging.lean`), except that the conductor-1 base input is
`HeckeBaseOne` (requiring only `d₀ ∈ Kˣ` with no `df₀, u₀, v₀` evaluations). -/
theorem strongBSD_of_prime_level_fricke_light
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
    (base : HeckeBaseOne D fr K hK)
    (h5 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ∀ Q : ((W.baseChange ℚ).baseChange K).toAffine.Point, p • Q ≠ base.yK) :
    Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      (W.baseChange ℚ).sha = ⊥ ∧
      (W.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (W.baseChange ℚ).toAffine := by
  classical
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
    exact not_dvd_Δ_of_natAbs_eq_prime_pow_fl hN.out (Rat.HeightOneSpectrum.primesEquiv v).2 hΔ
      (fun h ↦ hv h)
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
  let σ₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have hkol : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * m →
      Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
        AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ := by
    intro p hp hp_small
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h ↦ hp_small (h ▸ dvd_mul_right 2 m)
    have hpm : ¬ p ∣ m := fun hd ↦ hp_small (dvd_mul_of_dvd_right hd 2)
    exact kolyvagin_of_prime_power_disc W hN2 hΔ hcop x₀ y₀ α heq hdy hdx hα_dvd hp2 hpm
      (ha2 hp hp_small) hK base.hdiscr σ₀ (finite_frickeLightBadPrimes hB₀_fin N K bez base)
      (ringClassHeegnerPointsOfFrickeLight bez hK base B₀ σ₀ hgood₀
        fun q τ ↦ hHecke q.1.v (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl h)))) τ)
      (h5 hp hp_small)
  obtain ⟨p₀, hp₀_ge, hp₀⟩ := Nat.exists_infinite_primes (2 * m + 1)
  have hrank : Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 :=
    (hkol p₀ hp₀ fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).1
  have hsha_all : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ :=
    fun p hp ↦ if hp_small : p ∣ 2 * m then hsha_small hp hp_small else (hkol p hp hp_small).2
  have hsha_bot : (W.baseChange ℚ).sha = ⊥ :=
    TauTrack.Index11.eq_bot_of_torsionBy_prime_eq_bot
      (TauTrack.Unramified.isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) (W.baseChange ℚ).PointCoeff)
      (W.baseChange ℚ).sha hsha_all
  have : Finite (W.baseChange ℚ).sha := by rw [hsha_bot]; infer_instance
  have hcard : Nat.card (W.baseChange ℚ).sha = 1 := by rw [hsha_bot]; exact AddSubgroup.card_bot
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

end Packaging

end TauTrack.HeegnerDenom
