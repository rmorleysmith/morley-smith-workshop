/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.FrobCongHecke
public import TauTrack.HeegnerDenom.HeckeNonvanishing
public import TauTrack.HeegnerBridge.Congruence.BoundedDenom
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# General `RingClassHeegnerPointsMul` system in a Hecke chart

Assembles a complete `TauTrack.Kolyvagin.RingClassHeegnerPointsMul` system (with Frobenius
congruence `(S3_{a_ℓ})` and a **FINITE** bad-prime set `B₁`) from ANY `DenomBridge N W` at ANY
prime level `N`, ANY `FrickeRelation ε`, ANY `HeckeBezout ℓ` certificate, ANY class-number-one
base datum `HeckeBaseOne`, and ANY Eichler–Shimura Hecke relation `hHecke` (supplied by
`PeriodBridge.sum_param_primitiveReps_of_heckeT` from `T_q f = a_q f`).

## Main definitions and theorems

* `heckePolyJ`, `dVal_ne_zero_of_nonempty_hecke`: global characteristic-`0` nonvanishing of
  `D.dVal` at every class `c ∈ Pic(O_{f_s})` for every nonempty `s`, using `HeckeNonvanishing`.
* `heckeSystemPoint`: `D.pointChart1` at nonempty `s` and `base.yK` at `s = ∅`.
* `trace_y_empty_heckeSystemPoint` `(S5)`, `trace_heckeSystemPoint` `(S2)`,
  `frob_cong_heckeSystemPoint_of_away` `(S3_{a_ℓ})`, `conj_heckeSystemPoint` `(S4)`.
* `heckeAwayInt`, `heckeTotalInt`, `heckeBadPrimes`, `finite_heckeBadPrimes`: automatic finite
  bad-prime set bounding the denominators of `(d, A, C, u, v)`, `hb.m`, `Tr(base.d₀)`, `N(base.d₀)`,
  `ℓ`, `(heckePolyJ hb).natDegree`, `baseOneSmallPrimes N K`, and `baseOneSmallPrimes (N * ℓ) K`.
* **`ringClassHeegnerPointsOfHeckeBaseAway`**: explicit `HeckeAwayWitness hb M` constructor.
* **`ringClassHeegnerPointsOfHeckeBase`**: fully automatic constructor with NO `AwayInt`
  hypothesis and a finite bad-prime set `B₁`, returning
  `RingClassHeegnerPointsMul ... ε hb.a_ℓ base.yK`.
* **`exists_ringClassHeegnerPointsMul_of_two_hecke`**: two-prime coprime cover (`IsCoprime a_{ℓ₁}
  a_{ℓ₂}`), supplying a `RingClassHeegnerPointsMul` with `(k : ZMod p) ≠ 0` for EVERY prime `p`.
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

/-! ## Global nonvanishing of `D.dVal` at all nonempty Kolyvagin conductors -/

section Nonvanishing

variable {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)

/-- Canonical nonzero polynomial `P₀ ∈ ℚ[X]` vanishing at `j(τ)` whenever `D.d τ = 0`. -/
def heckePolyJ : ℚ[X] :=
  (exists_nonzero_poly_j_of_d_zero hb).choose

theorem heckePolyJ_ne_zero : heckePolyJ hb ≠ 0 :=
  (exists_nonzero_poly_j_of_d_zero hb).choose_spec.1

theorem heckePolyJ_zero (τ : ℍ) (hd : D.d τ = 0) :
    Polynomial.aeval (j τ) (heckePolyJ hb) = 0 :=
  (exists_nonzero_poly_j_of_d_zero hb).choose_spec.2 τ hd

open scoped Classical in
/-- For any nonempty `s` and `q ∈ s`, `kolyvaginPrime q + 1 ≤ Nat.card (Pic (O_{f_s}))`. -/
theorem kolyvaginPrime_succ_le_natCard_pic
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {s : Finset (KolyvaginPlaceAway K W p B₁)} {q : KolyvaginPlaceAway K W p B₁} (hq : q ∈ s) :
    kolyvaginPrime K W p B₁ q + 1 ≤
      Nat.card (Pic (intAddMulOrder K (kolyvaginConductor s))) := by
  let q_p := kolyvaginPrime K W p B₁ q
  have hq_p : q_p.Prime := kolyvaginPrime_prime q
  have : Fact q_p.Prime := ⟨hq_p⟩
  have : NeZero q_p := ⟨hq_p.ne_zero⟩
  have hinert : (Ideal.span {(q_p : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  by_cases hne : (s.erase q).Nonempty
  · let f := kolyvaginConductor (s.erase q)
    have hqf : ¬ q_p ∣ f :=
      not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
    have hfs_eq : kolyvaginConductor s = f * q_p := by
      have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
      exact hmul.symm.trans (mul_comm _ _)
    have hker := natCard_ker_mapPic_of_inert hK f hqf hinert (Or.inr base.hdiscr)
    have hle : Nat.card ((conductorOrderHom hK f q_p).mapPic.ker) ≤
        Nat.card (Pic (intAddMulOrder K (f * q_p))) := by
      let _ : Fintype (Pic (intAddMulOrder K (f * q_p))) := Fintype.ofFinite _
      let _ : Fintype ((conductorOrderHom hK f q_p).mapPic.ker) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [hker] at hle
    have hcard : Nat.card (Pic (intAddMulOrder K (kolyvaginConductor s))) =
        Nat.card (Pic (intAddMulOrder K (f * q_p))) := by
      have aux : ∀ (m n : ℕ) [NeZero m] [NeZero n], m = n →
          Nat.card (Pic (intAddMulOrder K m)) = Nat.card (Pic (intAddMulOrder K n)) := by
        rintro m _ _ _ rfl; rfl
      exact aux _ _ hfs_eq
    rw [hcard]
    exact hle
  · have hs_eq : s = {q} := by
      rw [← Finset.insert_erase hq, Finset.not_nonempty_iff_eq_empty.mp hne]; rfl
    have hfs_eq : kolyvaginConductor s = q_p := by
      rw [hs_eq]; simp [kolyvaginConductor, conductorOf, q_p]
    have hpic := natCard_pic_of_inert_hecke hK base hinert
    have hcard : Nat.card (Pic (intAddMulOrder K (kolyvaginConductor s))) =
        Nat.card (Pic (intAddMulOrder K q_p)) := by
      have aux : ∀ (m n : ℕ) [NeZero m] [NeZero n], m = n →
          Nat.card (Pic (intAddMulOrder K m)) = Nat.card (Pic (intAddMulOrder K n)) := by
        rintro m _ _ _ rfl; rfl
      exact aux _ _ hfs_eq
    rw [hcard, hpic]

open scoped Classical in
/-- **Global characteristic-`0` nonvanishing of `D.dVal`** for EVERY nonempty `s` and EVERY class
`c ∈ Pic(O_{f_s})`, once `B₁` contains all primes `< (heckePolyJ hb).natDegree` and
`baseOneSmallPrimes N K`. -/
theorem dVal_ne_zero_of_nonempty_hecke
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    (ψ : SeparableClosure K →+* ℂ)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty)
    (c : Pic (intAddMulOrder K (kolyvaginConductor s))) :
    D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) c ≠ 0 := by
  obtain ⟨q, hq⟩ := hs
  have hdeg_le : (heckePolyJ hb).natDegree ≤ kolyvaginPrime K W p B₁ q := hB₁_deg q.1.v q.2
  have hpic_ge := kolyvaginPrime_succ_le_natCard_pic hK base hq
  exact dVal_ne_zero_of_pic_gt D (heckePolyJ_ne_zero hb) (heckePolyJ_zero hb) hK ψ base.H
    (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
    (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) (by omega) c

end Nonvanishing

/-! ## `(S1)`–`(S5)` for `heckeSystemPoint` -/

section SystemHecke

variable {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
  (ψ : SeparableClosure K →+* ℂ)

open scoped Classical in
/-- **(S1)** Heegner point `y_s ∈ W(K[f_s])` in a Hecke chart: `D.pointChart1` at nonempty `s`
and `base.yK` embedded into `K[1]` at `s = ∅`. -/
def heckeSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  if hs : s.Nonempty then
    D.pointChart1 hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs) 1
      (dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hs 1)
  else
    mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK

open scoped Classical in
theorem heckeSystemPoint_of_nonempty {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s =
      D.pointChart1 hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
        (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs) 1
        (dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hs 1) := by
  simp only [heckeSystemPoint, hs, ↓reduceDIte]

open scoped Classical in
theorem heckeSystemPoint_of_not_nonempty {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : ¬ s.Nonempty) :
    heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s =
      mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor s)) base.yK := by
  simp only [heckeSystemPoint, hs, ↓reduceDIte]

/-! ### `(S5)` Base-level trace relation at `s = ∅` -/

private theorem natCard_abelianGal_one_hecke {K : Type} [Field K] [NumberField K]
    (n : ℕ) [NeZero n] (hn : n = 1) (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1) :
    Nat.card (AbelianGal K (ringClassFieldOf K n)) = 1 := by
  subst hn
  rw [Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv, hCl]

open scoped Classical in
/-- **(S5)** Base-level trace relation at `s = ∅` for `heckeSystemPoint`. -/
theorem trace_y_empty_heckeSystemPoint {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :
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
          γ • heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg
            (∅ : Finset (KolyvaginPlaceAway K W p B₁))) := by
  let s0 : Finset (KolyvaginPlaceAway K W p B₁) := ∅
  have hcond1 : kolyvaginConductor s0 = 1 := by simp [s0, kolyvaginConductor, conductorOf]
  have hcard1 : Nat.card (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) = 1 :=
    natCard_abelianGal_one_hecke (K := K) (kolyvaginConductor s0) hcond1 base.hCl
  have hsub : Subsingleton (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    (Nat.card_eq_one_iff_unique.mp hcard1).1
  let _ : Finite (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) := Fintype.ofFinite _
  have hsum : (∑ γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0)),
      γ • heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s0) =
      heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s0 := by
    rw [Fintype.sum_subsingleton _ (1 : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))),
      one_smul]
  rw [hsum, heckeSystemPoint_of_not_nonempty hb hK base ψ hB₁_small hB₁_deg (by simp [s0])]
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

/-! ### `(S2)` Norm / trace relation -/

private theorem param_eq_of_dVal_ne_zero {f : ℕ} [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (c : Pic (intAddMulOrder K f)) (hd : D.dVal hK ψ base.H f hNf c ≠ 0)
    {τ τ' : ℍ} (hτ : IsHeegnerPoint hK ψ base.H f hNf c τ)
    (hτ' : IsHeegnerPoint hK ψ base.H f hNf c τ') :
    D.base.param τ = D.base.param τ' := by
  classical
  rw [← D.mapPointToC_pointChart1 hK ψ base.H f hNf hunit hnd c hd hτ,
    ← D.mapPointToC_pointChart1 hK ψ base.H f hNf hunit hnd c hd hτ']

private theorem artin_smul_pointChart1_eq {f : ℕ} [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f) (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf) (g c c' : Pic (intAddMulOrder K f))
    (hstar : RatExpr.star hK ψ f g c = c')
    (hd : D.dVal hK ψ base.H f hNf c ≠ 0) (hd' : D.dVal hK ψ base.H f hNf c' ≠ 0) :
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        D.pointChart1 hK ψ base.H f hNf hunit hnd c hd =
      D.pointChart1 hK ψ base.H f hNf hunit hnd c' hd' := by
  subst hstar
  exact D.artin_smul_pointChart1 hK ψ base.H f hNf hunit hnd g c hd

private theorem sum_pow_smul_hecke_point (f q f_s : ℕ) [NeZero f] [NeZero f_s] [Fact q.Prime]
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
    rw [hpow, artin_smul_pointChart1_eq hK base ψ hNfs hunit_s hnd_s (g ^ (i + 1)) 1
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
    exact param_eq_of_dVal_ne_zero hK base ψ hNfs hunit_s hnd_s c' (hd_all c') hτ hτ'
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

private theorem sum_pow_smul_hecke_point_one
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
    rw [hpow, artin_smul_pointChart1_eq hK base ψ hNfs (Or.inr base.hdiscr) hnd_s (g ^ (i + 1)) 1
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
      param_eq_of_dVal_ne_zero hK base ψ hNfs (Or.inr base.hdiscr) hnd_s c' (hd_all c')
        hτ hτ')).symm

open scoped Classical in
/-- **(S2)** Norm / trace relation `Tr_{K[s]/K[s \ q]}(y_s) = a_q • y_{s \ q}` for
`heckeSystemPoint`, covering both `s = {q}` and `(s.erase q).Nonempty`. -/
theorem trace_heckeSystemPoint (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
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
        (heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg (s.erase q)) := by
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
    heckeSystemPoint_of_nonempty hb hK base ψ hB₁_small hB₁_deg hs_ne,
    liftedNorm, map_sum, LinearMap.sum_apply, map_sum]
  have hstep : ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
      mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (groupRingAct _ _ (MonoidAlgebra.of ℤ _ (σ ^ (i + 1)))
          (D.pointChart1 hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
            (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne) 1
            (dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hs_ne 1))) =
      ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
        mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
          (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
          ((σ ^ (i + 1)) • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
            (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
            (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne) 1
            (dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hs_ne 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [groupRingAct_of]
  rw [hstep]
  by_cases hne : (s.erase q).Nonempty
  · rw [heckeSystemPoint_of_nonempty hb hK base ψ hB₁_small hB₁_deg hne]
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
          (dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hne 1)) =
        D.base.param (heegnerTau hK ψ base.H (kolyvaginConductor (s.erase q))
          (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1) :=
      D.mapPointToC_pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q)) _ _ _ 1 _
        (heegnerTau_spec hK ψ base.H (kolyvaginConductor (s.erase q)) _ 1)
    rw [hrhs]
    exact sum_pow_smul_hecke_point hK base ψ (kolyvaginConductor (s.erase q))
      (kolyvaginPrime K W p B₁ q) (kolyvaginConductor s) hf_eq hndvd hinert
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (not_dvd_kolyvaginConductor hK base.H s)
      (Or.inr base.hdiscr) (Or.inr base.hdiscr)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne)
      (fun c ↦ dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hs_ne c)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q) σ hmem hord
  · rw [heckeSystemPoint_of_not_nonempty hb hK base ψ hB₁_small hB₁_deg hne, mapPointKToBaseChange,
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
    exact sum_pow_smul_hecke_point_one hK base ψ hψ (kolyvaginPrime K W p B₁ q)
      (kolyvaginConductor s) hfs_eq hinert (not_dvd_kolyvaginConductor hK base.H s)
      (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs_ne)
      (fun c ↦ dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hs_ne c)
      (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q base.τ₁) σ hord

/-! ### `(S3_{a_ℓ})` Frobenius congruence with multiplier `a_ℓ` -/

open scoped Classical in
/-- **(S3_{a_ℓ})** Eichler–Shimura Frobenius congruence after multiplication by `hb.a_ℓ` for
`heckeSystemPoint` at every good Kolyvagin place `q ∈ s` outside a finite bad-prime set `B₁`. -/
theorem frob_cong_heckeSystemPoint_of_away
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : HeckeAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_small_ℓ : baseOneSmallPrimes (N * ℓ) K ⊆ B₁)
    (hB₁_ℓ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ hb.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (hb.m.den : ℤ)))
    (hB₁_d₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.trace ℚ K base.d₀).den : ℤ)) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (Algebra.norm ℚ base.d₀).num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.norm ℚ base.d₀).den : ℤ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    hb.a_ℓ • ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s) =
      hb.a_ℓ • ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg (s.erase q)) := by
  rw [heckeSystemPoint_of_nonempty hb hK base ψ hB₁_small hB₁_deg ⟨q, hq⟩]
  by_cases hne : (s.erase q).Nonempty
  · rw [heckeSystemPoint_of_nonempty hb hK base ψ hB₁_small hB₁_deg hne]
    exact frob_cong_hecke_nonempty hb hK base ψ hW hB₁_small hB₁_small_ℓ hB₁_ℓ hB₁_M hB₁_m
      hgood s q hq hne _ _ γ
  · rw [heckeSystemPoint_of_not_nonempty hb hK base ψ hB₁_small hB₁_deg hne]
    exact frob_cong_hecke_singleton hb hK base ψ hψ hW hB₁_small hB₁_M hB₁_d₀ hgood s q hq hne _ γ

/-! ### `(S4)` Complex conjugation relation -/

open scoped Classical in
/-- The Galois translate `σ'_s ∈ Gal(K[f_s]/K)` of `(S4)` for `heckeSystemPoint`. -/
def heckeConjSigma {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)) :=
  if s.Nonempty then conjSigma hK ψ base.H s else 1

open scoped Classical in
/-- **(S4)** Complex conjugation relation for `heckeSystemPoint` at every `s`. -/
theorem conj_heckeSystemPoint {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ}
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
          (heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • heckeConjSigma hK base ψ s • heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s +
          conjTorsion fr.T₀ s) := by
  by_cases hs : s.Nonempty
  · rw [heckeSystemPoint_of_nonempty hb hK base ψ hB₁_small hB₁_deg hs]
    have hσ_def : heckeConjSigma hK base ψ s = conjSigma hK ψ base.H s := by
      simp only [heckeConjSigma, hs, ↓reduceIte]
    rw [hσ_def]
    have hNf := not_dvd_kolyvaginConductor hK base.H s
    have hnd := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hs
    have hd_all := fun c ↦ dVal_ne_zero_of_nonempty_hecke hb hK base ψ hB₁_small hB₁_deg hs c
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
      rw [conjSigma, artin_smul_pointChart1_eq hK base ψ hNf (Or.inr base.hdiscr) hnd _ 1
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
  · rw [heckeSystemPoint_of_not_nonempty hb hK base ψ hB₁_small hB₁_deg hs]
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

end SystemHecke

/-! ## Automatic bounded-denominator extraction, finite bad-prime sets, and constructors -/

section Constructors

private theorem isGamma0Fn_away_of_dvd_hecke {N : ℕ} [NeZero N] {M₁ M₂ : ℤ}
    (h1 : M₁ ≠ 0) (h2 : M₂ ≠ 0) (hdvd : M₁ ∣ M₂) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M₁) G) :
    IsGamma0Fn N (AwayInt M₂) G := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := fun h0 ↦ h2 (by rw [h0, mul_zero])
  refine isGamma0Fn_of_ringHom (AwayInt.mulLeftHom h1 hk) ?_ hG
  ext z
  simp [AwayInt.algebraMap_complex_apply, AwayInt.mulLeftHom_val]

/-- A single nonzero integer `M` witnessing `HeckeAwayWitness hb M` for all five functions
`(d, A, C, u, v)` via `BoundedDenom.exists_awayInt_of_isGamma0Fn_rat`. -/
def heckeAwayInt {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} (hb : D.HeckeBezout ℓ) : ℤ :=
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose *
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv).choose

theorem heckeAwayInt_ne_zero {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} (hb : D.HeckeBezout ℓ) : heckeAwayInt hb ≠ 0 := by
  have h1 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose
  have h2 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose
  have h3 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose
  have h4 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose_spec.choose
  have h5 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv).choose_spec.choose
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5

theorem heckeAwayWitness_heckeAwayInt {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} (hb : D.HeckeBezout ℓ) :
    HeckeAwayWitness hb (heckeAwayInt hb) := by
  have hne := heckeAwayInt_ne_zero hb
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
  · exact isGamma0Fn_away_of_dvd_hecke
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose hne
      (by simp only [heckeAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_hecke
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose hne
      (by simp only [heckeAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_hecke
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose hne
      (by simp only [heckeAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_hecke
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose_spec.choose hne
      (by simp only [heckeAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_hecke
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv).choose_spec.choose hne
      (by simp only [heckeAwayInt]; exact dvd_mul_left _ _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv).choose_spec.choose_spec

/-- Combined nonzero integer whose prime divisors cover `heckeAwayInt hb`, `hb.m.num`,
`hb.m.den`, `(Tr base.d₀).den`, `(N base.d₀).num`, and `(N base.d₀).den`. -/
def heckeTotalInt {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hb : D.HeckeBezout ℓ) {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] {hK : Module.finrank ℚ K = 2}
    (base : HeckeBaseOne D fr K hK) : ℤ :=
  heckeAwayInt hb * hb.m.num * (hb.m.den : ℤ) *
    ((Algebra.trace ℚ K base.d₀).den : ℤ) *
    (Algebra.norm ℚ base.d₀).num *
    ((Algebra.norm ℚ base.d₀).den : ℤ)

theorem heckeTotalInt_ne_zero {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} (base : HeckeBaseOne D fr K hK) :
    heckeTotalInt hb base ≠ 0 := by
  have hnorm_ne : Algebra.norm ℚ base.d₀ ≠ 0 := by
    intro h0
    exact base.hd₀_ne (Algebra.norm_eq_zero_iff.mp h0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (heckeAwayInt_ne_zero hb) (Rat.num_ne_zero.mpr hb.hm))
    (Int.natCast_ne_zero.mpr hb.m.den_nz))
    (Int.natCast_ne_zero.mpr (Algebra.trace ℚ K base.d₀).den_nz))
    (Rat.num_ne_zero.mpr hnorm_ne))
    (Int.natCast_ne_zero.mpr (Algebra.norm ℚ base.d₀).den_nz)

/-- Enlarge a base bad-prime set `B₀` by the prime divisors of `heckeTotalInt hb base`, `ℓ`,
primes `< (heckePolyJ hb).natDegree`, `baseOneSmallPrimes N K`, and `baseOneSmallPrimes (N * ℓ) K`. -/
def heckeBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N ℓ : ℕ) [Fact N.Prime] [NeZero N]
    [NeZero ℓ] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [DecidableEq K] {hK : Module.finrank ℚ K = 2} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hb : D.HeckeBezout ℓ) (base : HeckeBaseOne D fr K hK) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  ((((B₀ ∪ {v | (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ heckeTotalInt hb base)}) ∪
      {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = ℓ}) ∪
    {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) < (heckePolyJ hb).natDegree}) ∪
    baseOneSmallPrimes N K) ∪
  baseOneSmallPrimes (N * ℓ) K

/-- **`heckeBadPrimes` is FINITE** whenever `B₀` is finite. -/
theorem finite_heckeBadPrimes {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite)
    (N ℓ : ℕ) [Fact N.Prime] [NeZero N] [NeZero ℓ] (K : Type) [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] {hK : Module.finrank ℚ K = 2}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ) (base : HeckeBaseOne D fr K hK) :
    (heckeBadPrimes B₀ N ℓ K hb base).Finite := by
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    fun a b hab ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hab)
  refine ((((hB₀.union ?_).union ?_).union ?_).union
    (finite_baseOneSmallPrimes N K)).union (finite_baseOneSmallPrimes (N * ℓ) K)
  · have hne : heckeTotalInt hb base ≠ 0 := heckeTotalInt_ne_zero hb base
    have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
        (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ heckeTotalInt hb base)} ⊆
        (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
          ((Finset.range ((heckeTotalInt hb base).natAbs + 1) : Finset ℕ) : Set ℕ) := by
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
      have hdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ (heckeTotalInt hb base).natAbs :=
        Int.ofNat_dvd_left.mp hv
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
      omega
    exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Finset.finite_toSet _)).subset hsub
  · exact Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Set.finite_singleton ℓ)
  · have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
        (Rat.HeightOneSpectrum.primesEquiv v : ℕ) < (heckePolyJ hb).natDegree} ⊆
        (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
          ((Finset.range (heckePolyJ hb).natDegree : Finset ℕ) : Set ℕ) := by
      intro v hv
      simpa [Set.mem_preimage, Finset.mem_coe, Finset.mem_range] using hv
    exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Finset.finite_toSet _)).subset hsub

open scoped Classical in
/-- **Explicit `RingClassHeegnerPointsMul` constructor for a Hecke chart `hb : D.HeckeBezout ℓ`**,
given a `HeckeAwayWitness hb M` and a bad-prime set `B₁` avoiding `baseOneSmallPrimes N K`,
`baseOneSmallPrimes (N * ℓ) K`, `ℓ`, primes `< (heckePolyJ hb).natDegree`, `M`, `hb.m`,
and `Tr/N(base.d₀)`. -/
def ringClassHeegnerPointsOfHeckeBaseAway
    {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : HeckeAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_small_ℓ : baseOneSmallPrimes (N * ℓ) K ⊆ B₁)
    (hB₁_ℓ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ hb.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (hb.m.den : ℤ)))
    (hB₁_d₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.trace ℚ K base.d₀).den : ℤ)) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (Algebra.norm ℚ base.d₀).num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.norm ℚ base.d₀).den : ℤ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • D.base.param τ) :
    RingClassHeegnerPointsMul hK base.hdiscr σ₀ W p B₁ hgood ε hb.a_ℓ base.yK :=
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  { y := fun s _ ↦ heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s
    trace_y_empty := trace_y_empty_heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg
    trace := fun s _ q hq ↦
      trace_heckeSystemPoint hb hK base ψ hψ hB₁_small hB₁_deg hgood hHecke s q hq
    frob_cong_mul := fun s _ q hq γ ↦
      frob_cong_heckeSystemPoint_of_away hb hK base ψ hψ hW hB₁_small hB₁_small_ℓ hB₁_ℓ
        hB₁_deg hB₁_M hB₁_m hB₁_d₀ hgood s q hq γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s _ ↦ heckeConjSigma hK base ψ s
    t := fun s _ ↦ conjTorsion fr.T₀ s
    isOfFinAddOrder_t := fun s _ ↦ isOfFinAddOrder_conjTorsion fr.isOfFinAddOrder_T₀ s
    conj_y := fun s _ ↦
      conj_heckeSystemPoint hb hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hB₁_small hB₁_deg s }

open scoped Classical in
/-- **Automatic general `RingClassHeegnerPointsMul` constructor for a Hecke chart**:
discharges `(S1)`, `(S2)`, `(S3_{a_ℓ})`, `(S4)`, `(S5)` at ANY prime level `N` with a **FINITE**
bad-prime set `B₁ = heckeBadPrimes B₀ N ℓ K hb base`, requiring NO `AwayInt` hypothesis and NO
`FrickeBezout` hypothesis (`T₀ = O` allowed!). -/
def ringClassHeegnerPointsOfHeckeBase
    {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (heckeBadPrimes B₀ N ℓ K hb base)) (τ : ℍ),
      ∑ A ∈ primitiveReps
          ((kolyvaginPrime K W p (heckeBadPrimes B₀ N ℓ K hb base) q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦
              q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) •
            D.base.param τ) :
    RingClassHeegnerPointsMul hK base.hdiscr σ₀ W p (heckeBadPrimes B₀ N ℓ K hb base)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      ε hb.a_ℓ base.yK :=
  ringClassHeegnerPointsOfHeckeBaseAway hb hK base (heckeAwayWitness_heckeAwayInt hb)
    (fun _ hv ↦ Or.inl (Or.inr hv))
    Set.subset_union_right
    (fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    (fun _ hv ↦ not_lt.mp fun h ↦ hv (Or.inl (Or.inl (Or.inr h))))
    (fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _)))))))
    (fun _ hv ↦
      ⟨fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right h _) _) _) _))))))⟩)
    (fun _ hv ↦
      ⟨fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (dvd_mul_of_dvd_right h _))))))⟩)
    σ₀ (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) hHecke

open scoped Classical in
/-- **Two-prime coprime Hecke cover**: given two Hecke–Bézout certificates `hb₁ : D.HeckeBezout ℓ₁`
and `hb₂ : D.HeckeBezout ℓ₂` whose Hecke eigenvalues are coprime (`IsCoprime hb₁.a_ℓ hb₂.a_ℓ`),
for EVERY prime `p` at least one of the two charts has `(k : ZMod p) ≠ 0`, yielding a
`RingClassHeegnerPointsMul` with a finite bad-prime set and non-divisible multiplier `k`. -/
theorem exists_ringClassHeegnerPointsMul_of_two_hecke
    {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hb₁ : D.HeckeBezout ℓ₁) (hb₂ : D.HeckeBezout ℓ₂) (hcop : IsCoprime hb₁.a_ℓ hb₂.a_ℓ)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [hp : Fact p.Prime] {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke₀ : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ B₀) (τ : ℍ),
      ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
          A • τ) =
          frobeniusTraceAt W v (hgood₀ v hv) • D.base.param τ) :
    ∃ (B₁ : Set (HeightOneSpectrum (𝓞 ℚ))) (_ : B₁.Finite)
      (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v) (k : ℤ),
      (k : ZMod p) ≠ 0 ∧
        Nonempty (RingClassHeegnerPointsMul hK base.hdiscr σ₀ W p B₁ hgood ε k base.yK) := by
  by_cases h1 : (hb₁.a_ℓ : ZMod p) ≠ 0
  · refine ⟨heckeBadPrimes B₀ N ℓ₁ K hb₁ base, finite_heckeBadPrimes hB₀ N ℓ₁ K hb₁ base,
      fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      hb₁.a_ℓ, h1, ⟨ringClassHeegnerPointsOfHeckeBase hb₁ hK base B₀ σ₀ hgood₀
        fun q τ ↦ hHecke₀ q.1.v (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) τ⟩⟩
  · push Not at h1
    have h2 : (hb₂.a_ℓ : ZMod p) ≠ 0 := by
      intro h2'
      obtain ⟨u, v, huv⟩ := hcop
      have h0 : (1 : ZMod p) = 0 := by
        have hc := congrArg (Int.cast : ℤ → ZMod p) huv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_one, h1, h2', mul_zero, add_zero] at hc
        exact hc.symm
      have : NeZero p := ⟨hp.out.ne_zero⟩
      exact one_ne_zero h0
    refine ⟨heckeBadPrimes B₀ N ℓ₂ K hb₂ base, finite_heckeBadPrimes hB₀ N ℓ₂ K hb₂ base,
      fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      hb₂.a_ℓ, h2, ⟨ringClassHeegnerPointsOfHeckeBase hb₂ hK base B₀ σ₀ hgood₀
        fun q τ ↦ hHecke₀ q.1.v (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) τ⟩⟩

end Constructors

end TauTrack.HeegnerDenom
