/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TracePrimes

/-!
# A uniform torsion test over auxiliary fields

At the twisting prime use inertia as in HodgeRho/InertiaTwistThree.
The root of −q is ramified and the prime-to-q torsion of the original
curve is unramified by good reduction. Residual surjectivity at q
excludes q-torsion over every quadratic extension.
-/

@[expose] public section

open WeierstrassCurve TauCeti IsDedekindDomain NumberField ValuativeRel IsLocalRing
open TauTrack.Corners.BSD99 TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical IntermediateField AdicCompletionExtension
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {q : ℕ} [hq : Fact q.Prime] {A : ℤ} {K : Type} [Field K] [NumberField K]

private theorem nonsquare_uniformizer {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} (hi : Irreducible (r : 𝒪[F]))
    {x : F} (hx : x^2 = -(r : F)) : False := by
  have hintx : _root_.IsIntegral 𝒪[F] (x^2) := by
    rw [hx]
    exact (isIntegral_natCast (R := 𝒪[F]) r).neg
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hintx
  have he : (r : 𝒪[F]) = -u*u := by
    apply IsFractionRing.injective 𝒪[F] F
    rw [map_natCast, map_mul, map_neg, hu, neg_mul, ← sq, hx, neg_neg]
  have hunit : IsUnit u := (hi.isUnit_or_isUnit he).elim (fun h => by simpa using h.neg) id
  exact hi.not_isUnit (he.symm ▸ hunit.neg.mul hunit)

private theorem inertia_moves_root {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} (hu : Irreducible (r : 𝒪[F]))
    {z : SeparableClosure F} (hz : z^2 = -(r : SeparableClosure F)) :
    ∃ g ∈ separableClosureInertiaSubgroup F, g z ≠ z := by
  by_contra! h
  let L := F⟮z⟯
  have hint : _root_.IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hint
  let := algebraicExtensionValuativeRel F L
  let := algebraicExtensionNormedFieldTopology F L
  have := finiteExtension_isNonarchimedeanLocalField F L
  have := algebraicExtension_valuativeExtension F L
  have hle : separableClosureInertiaSubgroup F ≤ L.fixingSubgroup := by
    refine (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).1
      (IntermediateField.adjoin_simple_le_iff.2 ((IntermediateField.mem_fixedField_iff _ _).2 h))
  have := (separableClosureInertiaSubgroup_le_fixingSubgroup_iff L).mp hle
  have hi := TauCeti.IsUnramified.irreducible_algebraMap (K := F) (L := L) hu
  rw [map_natCast] at hi
  let x : L := IntermediateField.AdjoinSimple.gen F z
  have hx : x^2 = -(r : L) := by apply Subtype.ext; simpa [x] using hz
  exact nonsquare_uniformizer hi hx

private theorem good_over_completion (E : WeierstrassCurve ℚ) (w : HeightOneSpectrum (𝓞 K))
    (h : HasGoodReductionAt E (w.under (𝓞 ℚ))) :
    ∃ _ : IsIntegral 𝒪[w.adicCompletion K] ((E⁄K)⁄(w.adicCompletion K)),
      (integralModel 𝒪[w.adicCompletion K] ((E⁄K)⁄(w.adicCompletion K))).IsElliptic := by
  let v := w.under (𝓞 ℚ)
  let kv := v.adicCompletion ℚ
  let Kw := w.adicCompletion K
  let : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have hW : (ratAdicBaseChange E v)⁄Kw = (E⁄K)⁄Kw :=
    baseChange_square (k := kv) (F₀ := K) (F := Kw) E
  rw [← hW]
  obtain ⟨hi,he⟩ := h
  let V := ratAdicBaseChange E v
  let : IsIntegral 𝒪[Kw] (V⁄Kw) := isIntegral_valuationSubring_baseChange V
  refine ⟨this, ?_⟩
  have hm : integralModel 𝒪[Kw] (V⁄Kw) = (integralModel 𝒪[kv] V).map (algebraMap 𝒪[kv] 𝒪[Kw]) :=
    integralModel_baseChange (R := 𝒪[kv]) (S := 𝒪[Kw])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation Kw) x) V
  rw [hm]
  infer_instance

namespace ReadySource

variable [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2}
    {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {N : ℕ} [Fact N.Prime] [NeZero N]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    (D : ReadySource hK hd N q E W)

/-- One element of inertia moves the twist root and fixes all
prime-to-q torsion on the original curve. -/
theorem exists_inertia (hu : ¬ (q : ℤ) ∣ NumberField.discr K) :
    ∃ g : AbsoluteGaloisGroup K, g D.α ≠ D.α ∧
      ∀ {m : ℕ}, ¬ q ∣ m → ∀ P : (E⁄K).PointCoeff, m • P = 0 → g • P = P := by
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K)
    (Rat.HeightOneSpectrum.primesEquiv.symm ⟨q,hq.out⟩)
  have hv : (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) : ℕ) = q := by
    rw [hw]
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨q,hq.out⟩)
  let F := w.adicCompletion K
  have hchar : CharP 𝓀[F] q := by
    let r := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))
    let _ := w.finitePadicExtension
    have : Fact (r : ℕ).Prime := ⟨r.2⟩
    rw [← hv]
    exact charP_residueField F (r : ℕ)
  have hirr := irreducible_natCast_adicCompletion_of_not_dvd_discr hu w
    (CharP.cast_eq_zero 𝓀[F] q)
  let τ : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  have hz : (τ D.α)^2 = -(q : SeparableClosure F) := by
    rw [← map_pow, D.sq, map_neg, map_natCast]
  obtain ⟨g,hg,hne⟩ := inertia_moves_root hirr hz
  refine ⟨absoluteGaloisGroupMap τ g, fun he => hne ?_, ?_⟩
  · rw [← absoluteGaloisGroupMap_commutes, he]
  intro m hm P hp
  have hgood := D.good (w.under (𝓞 ℚ)) (by rw [hv]; exact fun he => D.hNq (he ▸ dvd_refl _))
  obtain ⟨_, _⟩ := good_over_completion E w hgood
  have hm' : (m : 𝓀[F]) ≠ 0 := mt (CharP.cast_eq_zero_iff 𝓀[F] q m).mp hm
  let Q : (E⁄K).TorsionCoeff m := ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hp⟩
  exact congrArg Subtype.val (absoluteGaloisGroupMap_smul_eq_self (E⁄K) τ
    (smul_torsionCoeff_eq_self_of_mem_inertia ((E⁄K)⁄F) hm' hg) Q)

include D in
/-- Torsion on the twist over the auxiliary field has exponent dividing two. -/
theorem torsion_twice (h : LocalFamily q W A) (hq2 : q ≠ 2)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (P : (W⁄K).toAffine.Point)
    (hp : IsOfFinAddOrder P) : 2 • P = 0 := by
  have hm : ¬ q ∣ addOrderOf P := by
    intro hqP
    have he : (addOrderOf P / q) • P = 0 := by
      apply torsion_over_K_eq_zero hK hq2 (h.image q hq2)
      rw [← mul_smul, Nat.mul_div_cancel' hqP, addOrderOf_nsmul_eq_zero]
    have hdv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    exact (Nat.not_le.mpr (Nat.div_lt_self hp.addOrderOf_pos hq.out.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hp.addOrderOf_pos hqP) hq.out.pos) hdv)
  obtain ⟨g,hg,hfix⟩ := D.exists_inertia hu
  let T := D.d.e.symm ((W⁄K).basePointCoeff P)
  have he : addOrderOf P • T = 0 := by
    unfold T
    rw [← map_nsmul, ← map_nsmul, addOrderOf_nsmul_eq_zero,
      map_zero, map_zero]
  have hneg := D.d.action g T
  rw [hfix hm T he, ite_eq_right hg, show T = D.d.e.symm ((W⁄K).basePointCoeff P) from rfl,
    AddEquiv.apply_symm_apply, smul_basePointCoeff] at hneg
  apply (W⁄K).basePointCoeff_injective
  rw [map_nsmul, map_zero, two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp hneg

end ReadySource

end TauTrack.Corners.InertTwists
