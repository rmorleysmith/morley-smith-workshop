/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RelativeTrace

public import TauTrack.HeegnerDenom.HeegnerValues

/-!
# One CM evaluation for the two kinds of prime-level parametrisation

The branch with denominators uses the two Fricke charts, even at the
smallest conductor. Adapt the orbit proof of HeegnerDenom.SystemDenom
to a split prime with distinct ideal classes instead of a DenomBaseOne.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold

open TauTrack.HeegnerDenom

inductive CMChart (N : ℕ) [Fact N.Prime] [NeZero N] (W : WeierstrassCurve ℚ) [W.IsElliptic]
  | regular (B : ModularBridge N W)
  | fricke {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)

namespace CMChart

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (B : CMChart N W)
  {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)

def pointC : ℍ → (W⁄ℂ).toAffine.Point :=
  match B with
  | .regular b => b.pointC
  | .fricke (D := D) _ => D.base.param

def point (f : ℕ) [NeZero f] [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point :=
  match B with
  | .regular b => b.point hK ψ H f hNf hunit hnd c
  | .fricke bez => bez.point hK ψ H f hNf hunit hnd c

theorem map_complex (f : ℕ) [NeZero f] [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    mapPointToC W K (ringClassFieldOf K f) (ψ.comp (ringClassFieldOf K f).val.toRingHom)
      (B.point hK ψ H f hNf hunit hnd c) = B.pointC τ := by
  cases B with
  | regular b => exact mapPointToC_point b hK ψ H f hNf hunit hnd c hτ
  | fricke bez => exact bez.mapPointToC_point hK ψ H f hNf hunit hnd c hτ

theorem artin (f : ℕ) [NeZero f] [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (g c : Pic (intAddMulOrder K f)) :
    AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g) •
      B.point hK ψ H f hNf hunit hnd c =
      B.point hK ψ H f hNf hunit hnd (RatExpr.star hK ψ f g c) := by
  cases B with
  | regular b => exact artin_smul_point' b hK ψ H f hNf hunit hnd g c
  | fricke bez => exact bez.artin_smul_point hK ψ H f hNf hunit hnd g c

theorem sum_powers (f q f_s : ℕ) [NeZero f] [NeZero f_s] [Fact q.Prime]
    (hf_eq : f_s = f * q) (hqf : ¬ q ∣ f) (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (hNf : ¬ N ∣ f) (hNfs : ¬ N ∣ f_s)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hunit_s : f_s ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf)
    (hnd_s : H.cls hK f_s hNfs ≠ H.cls' hK f_s hNfs) (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ),
      B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
        a • B.pointC τ)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hmem : σ ∈ (abelianGalProj (ringClassFieldOf_le hK (hf_eq ▸ dvd_mul_right f q))).ker)
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • B.point hK ψ H f_s hNfs hunit_s hnd_s 1) =
      a • B.pointC (heegnerTau hK ψ H f hNf 1) := by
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
        ((σ ^ (i + 1)) • B.point hK ψ H (f * q) hNfs hunit_s hnd_s 1) =
      B.pointC (heegnerTau hK ψ H (f * q) hNfs (g' ^ (i + 1))) := fun i ↦ by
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
    rw [hpow]
    rw [B.artin hK ψ H (f*q) hNfs hunit_s hnd_s, hstar]
    exact B.map_complex hK ψ H (f*q) hNfs hunit_s hnd_s _ (heegnerTau_spec hK ψ H _ hNfs _)
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have : Fintype (Pic (intAddMulOrder K (f * q))) := Fintype.ofFinite _
  have hfibre : (∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = 1,
      B.pointC (heegnerTau hK ψ H (f*q) hNfs c')) = a • B.pointC (heegnerTau hK ψ H f hNf 1) := by
    cases B with
    | regular b => exact b.sum_pointC_fibre hK ψ H f hqf hinert hNf hNfs hunit hnd a hHecke 1
    | fricke bez =>
      exact bez.sum_param_fibre hK ψ H f hqf hinert hNf hNfs hunit hnd hnd_s a hHecke 1
  rw [← hfibre]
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

end CMChart

end TauTrack.Corners.InertTwists
