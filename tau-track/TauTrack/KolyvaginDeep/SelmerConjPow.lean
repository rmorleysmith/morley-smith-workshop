/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.KolyvaginDeep.KolyvaginPlacePow
public import TauTrack.LocalTamagawa.DescentVanishing
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import all Mathlib.CategoryTheory.Conj
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import all TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
import all TauCeti.CategoryTheory.Exact.Equivalence
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.LocalField.Unramified.Existence
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.Supernatural
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.Cohomology.Parabolic
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.DescentClass
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.Kolyvagin.UnramifiedEvaluation
import all TauTrack.KolyvaginDeep.KolyvaginPlacePow
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeMuLocal

/-!
# Local vanishing and Galois-conjugation invariance of `Sel_{p^M}(E/K)`

Provides the two local-global support pillars needed by `TauTrack.KolyvaginDeep.Main`:

* `GoodOrVanishingAtPow`: single-prime local condition at a finite place `w` of `K` (good
  reduction, or `w ∤ p` and `E(K_w)[p] = 0`, or split multiplicative reduction with `p ∤ c_w`, or
  `∀ N, DescentClassesVanishAt W (p ^ N) w`), discharging `DescentClassesVanishAt W (p ^ N) w`
  for every `N`.
* `galoisConj_mem_selmerGroup` / `galoisConj_mem_selmerSpacePow`: `galoisConj τ` preserves
  `Sel_m(E/K)` for every `m : ℕ` and `τ ∈ G_ℚ`, proved uniformly at all finite places via
  `HeightOneSpectrum.adicCompletionCongr` and `separableClosureRingEquiv`.
* `torsionRes_sepEquiv_injective_pow`, `torsionRes_sepEquiv_mem_selmerGroup_pow`,
  `galoisConj_kummerMap_eq_map_pow`: `p^n`-level descent helpers between `ℚ` and `K`.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields IsDedekindDomain IsLocalRing NumberField ValuativeRel
  TauTrack.Kolyvagin TauTrack.LocalTamagawa TauTrack.Unramified
open scoped AdicCompletionExtension NumberField Classical

namespace TauTrack.KolyvaginDeep

/-! ### General `p^N`-torsion helper -/

/-- If an additive group has no `p`-torsion, it has no `p ^ N`-torsion for every `N`. -/
theorem nsmul_pow_eq_zero_of_nsmul_eq_zero {A : Type*} [AddCommGroup A] {p : ℕ}
    (htors : ∀ a : A, p • a = 0 → a = 0) : ∀ (N : ℕ) (a : A), p ^ N • a = 0 → a = 0
  | 0, a, ha => by simpa using ha
  | N + 1, a, ha => by
    rw [pow_succ, mul_nsmul] at ha
    exact nsmul_pow_eq_zero_of_nsmul_eq_zero htors N a (htors _ ha)

/-! ### Section 1: Local descent-class vanishing at all prime powers `p ^ N` -/

section LocalVanishingPow

variable {K : Type} [Field K] [NumberField K]

/-- Trivial local `p`-torsion away from `p` kills every `H¹(K, E[p^N])` class in `H¹(K_v, E)`. -/
theorem pointRes_toPointH1_pow_eq_zero_of_localTorsion_eq_zero (E : WeierstrassCurve K)
    [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime] (N : ℕ) (v : HeightOneSpectrum (𝓞 K))
    [DecidableEq (v.adicCompletion K)] (hp_res : (p : 𝓀[v.adicCompletion K]) ≠ 0)
    (htors : ∀ P : (E⁄(v.adicCompletion K)).toAffine.Point, p • P = 0 → P = 0)
    (c : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff (p ^ N))) :
    E.pointRes (placeEmb (Sum.inl v)) (toPointH1 E (p ^ N) c) = 0 := by
  let _ := v.finitePadicExtension
  set ℓ := Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ))
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hchar : CharP 𝓀[v.adicCompletion K] (ℓ : ℕ) :=
    charP_residueField (v.adicCompletion K) (ℓ : ℕ)
  have hℓp : ¬ (ℓ : ℕ) ∣ p :=
    (CharP.cast_eq_zero_iff 𝓀[v.adicCompletion K] (ℓ : ℕ) p).not.mp hp_res
  have hℓpN : ¬ (ℓ : ℕ) ∣ p ^ N := fun h ↦ hℓp (ℓ.2.dvd_of_dvd_pow h)
  have hpNL : IsUnit ((p ^ N : ℕ) : v.adicCompletion K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
  have htorsN : ∀ P : (E⁄(v.adicCompletion K)).toAffine.Point, p ^ N • P = 0 → P = 0 :=
    nsmul_pow_eq_zero_of_nsmul_eq_zero htors N
  have := subsingleton_H1_torsionCoeff_of_eq_zero (E⁄(v.adicCompletion K)) (ℓ : ℕ) hℓpN hpNL htorsN
  rw [toPointH1, E.pointRes_torsionCoeffIncl,
    Subsingleton.elim (E.torsionRes (placeEmb (Sum.inl v)) (p ^ N) c) 0, map_zero]

/-- Local descent-class vanishing at `p ^ N` from `w ∤ p` and `E(K_w)[p] = 0`. -/
theorem descentClassesVanishAt_pow_of_localTorsion (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (N : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hp_res : (p : 𝓀[w.adicCompletion K]) ≠ 0)
    (htors : ∀ [DecidableEq (w.adicCompletion K)]
      (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point), p • Q = 0 → Q = 0) :
    DescentClassesVanishAt W (p ^ N) w := by
  intro f _ _ P D
  have hpNK : IsUnit ((p ^ N : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
  obtain ⟨R, hR⟩ := exists_nsmul_eq_of_isUnit hpNK P
  have h := pointRes_toPointH1_pow_eq_zero_of_localTorsion_eq_zero (W⁄K) N w hp_res htors
    (D.descentClass hR)
  rw [toPointH1, D.explicitCoeff1_descentClass, map_neg, neg_eq_zero,
    (W⁄K).pointRes_eq_pointRes (placeEmb (Sum.inl w)) (localization w)] at h
  exact h

/-- Unramified cocycles killed by `p ^ N` at split multiplicative reduction are coboundaries
whenever `p ∤ v(Δ_min)`. -/
theorem isCoboundary₁_of_unramified_of_splitMultiplicative_pow
    {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (E : WeierstrassCurve L) [E.IsElliptic] [E.HasSplitMultiplicativeReduction 𝒪[L]]
    (h2 : (2 : L) ≠ 0) {p : ℕ} (hp : p.Prime) (N : ℕ)
    (hpv : ¬ p ∣ E.localMinimalDiscriminantValuation 𝒪[L])
    {c : AbsoluteGaloisGroup L → E.PointCoeff} (hc : groupCohomology.IsCocycle₁ c)
    (hcont : Continuous c) (N' : Subgroup (AbsoluteGaloisGroup L)) [N'.Normal]
    (hN'open : IsOpen (N' : Set (AbsoluteGaloisGroup L)))
    (hI : separableClosureInertiaSubgroup L ≤ N') (hcN : ∀ g ∈ N', c g = 0)
    (hcp : groupCohomology.IsCoboundary₁ (p ^ N • c)) :
    groupCohomology.IsCoboundary₁ c := by
  refine isCoboundary₁_of_unramified_of_norm E (p ^ N) (fun f _ ↦ ?_) hc hcont N' hN'open hI hcN hcp
  intro _ _ _ _ _
  have h2M : (2 : unramifiedExtension L (SeparableClosure L) f) ≠ 0 := by
    intro h'
    apply h2
    have := congrArg (algebraMap (unramifiedExtension L (SeparableClosure L) f)
      (SeparableClosure L)) h'
    rw [map_ofNat, map_zero] at this
    exact (map_eq_zero_iff (algebraMap L (SeparableClosure L))
      (algebraMap L (SeparableClosure L)).injective).1 (by rw [map_ofNat]; exact this)
  exact ⟨_, (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpv)).pow_right N,
    exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitMultiplicative (K := L)
      (L := unramifiedExtension L (SeparableClosure L) f) h2M E⟩

/-- Local descent-class vanishing at `p ^ N` at a place of split multiplicative reduction with
`p ∤ c_w`. -/
theorem descentClassesVanishAt_pow_of_splitMultiplicative_of_tamagawa
    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (N : ℕ)
    (w : HeightOneSpectrum (𝓞 K)) [((W⁄K)⁄(w.adicCompletion K)).IsElliptic]
    [((W⁄K)⁄(w.adicCompletion K)).HasSplitMultiplicativeReduction 𝒪[w.adicCompletion K]]
    (hpc : ¬ p ∣ (W⁄K).tamagawaNumberAt w) :
    DescentClassesVanishAt W (p ^ N) w := by
  rw [tamagawaNumberAt_eq_localMinimalDiscriminantValuation] at hpc
  intro f _ hf P D
  have h2 : (2 : w.adicCompletion K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (w.adicCompletion K)) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  rw [DescentDatum.classQ, (W⁄K).pointRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply,
    explicitMap1_mk]
  have key : ∀ z : Z1 (AbsoluteGaloisGroup (w.adicCompletion K)) ((W⁄K)⁄(w.adicCompletion K)).PointCoeff,
      (∀ g, (z : AbsoluteGaloisGroup (w.adicCompletion K) →
          ((W⁄K)⁄(w.adicCompletion K)).PointCoeff) g =
        (W⁄K).pointCoeffBaseChange (localization w)
          (D.Q (absoluteGaloisGroupMap (localization w) g))) →
      (z : H1 (AbsoluteGaloisGroup (w.adicCompletion K))
        ((W⁄K)⁄(w.adicCompletion K)).PointCoeff) = 0 := by
    intro z hz
    refine H1pi_eq_zero_iff.2 (mem_B1_iff.2 ?_)
    obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 z.property
    let N' : Subgroup (AbsoluteGaloisGroup (w.adicCompletion K)) :=
      (ringClassFieldOf K f).fixingSubgroup.comap
        (absoluteGaloisGroupMap (localization w) :
          AbsoluteGaloisGroup (w.adicCompletion K) →* AbsoluteGaloisGroup K)
    have : N'.Normal := D.normal.comap _
    refine isCoboundary₁_of_unramified_of_splitMultiplicative_pow ((W⁄K)⁄(w.adicCompletion K))
      h2 hp N hpc hcoc hcont N'
      (D.isOpen.preimage (absoluteGaloisGroupMap (localization w)).continuous)
      (fun g hg ↦ inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg)
      (fun g hg ↦ by
        have hg' : absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K f).fixingSubgroup := hg
        rw [hz, D.Q_eq_zero_of_mem hg', map_zero])
      ⟨(W⁄K).pointCoeffBaseChange (localization w) P, fun g ↦ ?_⟩
    change _ = p ^ N • (z : AbsoluteGaloisGroup (w.adicCompletion K) →
      ((W⁄K)⁄(w.adicCompletion K)).PointCoeff) g
    rw [hz, ← map_nsmul, D.nsmul_Q, map_sub, (W⁄K).pointCoeffBaseChange_smul]
  exact key _ fun _ ↦ rfl

/-- **Single-prime local condition for depth-`n` Kolyvagin**: at a finite place `w` of `K`, either
`W⁄K` has good reduction, or `w ∤ p` and `E(K_w)[p] = 0`, or `W⁄K` has split multiplicative
reduction with `p ∤ c_w`, or `DescentClassesVanishAt W (p ^ N) w` holds for every `N`. -/
def GoodOrVanishingAtPow (W : WeierstrassCurve ℚ) (p : ℕ) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
  ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
    ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
      p • Q = 0 → Q = 0) ∨
  (∃ (_ : ((W⁄K)⁄(w.adicCompletion K)).HasSplitMultiplicativeReduction 𝒪[w.adicCompletion K]),
      ¬ p ∣ (W⁄K).tamagawaNumberAt w) ∨
  (∀ N : ℕ, DescentClassesVanishAt W (p ^ N) w)

/-- `GoodOrVanishingAtPow` discharges `DescentClassesVanishAt W (p ^ N) w` for every `N`. -/
theorem descentClassesVanishAt_pow_of_goodOrVanishingAtPow (hK : Module.finrank ℚ K = 2)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 K)) (h : GoodOrVanishingAtPow W p w) (N : ℕ) :
    DescentClassesVanishAt W (p ^ N) w := by
  rcases h with ⟨_, _⟩ | ⟨hne, htors⟩ | ⟨_, hpc⟩ | hv
  · exact descentClassesVanishAt_of_good hK W (p ^ N) w
  · exact descentClassesVanishAt_pow_of_localTorsion W N w hne htors
  · exact descentClassesVanishAt_pow_of_splitMultiplicative_of_tamagawa hK W hp.out N w hpc
  · exact hv N

end LocalVanishingPow

/-! ### Section 2: `galoisConj τ` preserves `Sel_m(E/K)` and restriction from `ℚ` -/

section SelmerConjugation

/-- Any continuous `1`-cocycle on a subsingleton group is trivial in `H¹`. -/
private theorem eq_zero_of_subsingleton_group {G M : Type*} [Group G] [TopologicalSpace G]
    [Subsingleton G] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (y : H1 G M) : y = 0 := by
  induction y using QuotientAddGroup.induction_on with
  | H z' =>
    change H1pi _ _ z' = 0
    rw [← map_zero (H1pi _ _)]
    congr 1
    refine Subtype.ext (funext fun g ↦ ?_)
    rw [Subsingleton.elim g 1]
    have h1 := (mem_Z1_iff.mp z'.2).2 1 1
    rw [mul_one, one_smul] at h1
    have h0 : z'.1 1 = 0 := add_right_cancel (by rw [zero_add]; exact h1.symm)
    exact h0

/-- **Complex conjugation preserves `Sel_m(E/K)`** for every `m : ℕ` and every `τ ∈ G_ℚ`:
at finite places `w`, the automorphism `σ ∈ Gal(K/ℚ)` transports `w` to `w' = σ⁻¹(w)`, giving a
continuous completion isomorphism `σ̂ : K_{w'} ≃+* K_w` (`HeightOneSpectrum.adicCompletionCongr`)
and a separable-closure isomorphism `σ̃ : K_wˢ ≃+* K_{w'}ˢ` (`separableClosureRingEquiv`) that
carries a local coboundary at `w'` directly to a local coboundary at `w`. -/
theorem galoisConj_mem_selmerGroup {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (m : ℕ) (τ : AbsoluteGaloisGroup ℚ)
    {c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff m)}
    (hc : c ∈ (W⁄K).selmerGroup (placeEmb (K := K)) m) :
    galoisConj ℚ K σ₀ W m τ c ∈ (W⁄K).selmerGroup (placeEmb (K := K)) m := by
  rw [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff] at hc ⊢
  intro v
  rcases v with w | w
  · -- Finite place `w`: pull back along `σ ∈ Gal(K/ℚ)` to `w' = (eO.symm) w`.
    let e₀ : K ≃ₐ[ℚ] σ₀.fieldRange := AlgEquiv.ofInjectiveField σ₀
    let σ : K ≃ₐ[ℚ] K := e₀.trans ((AlgEquiv.restrictNormal τ σ₀.fieldRange).trans e₀.symm)
    have hσ_emb : ∀ x : K, σ₀ (σ x) = τ (σ₀ x) := fun x ↦ by
      change (e₀ (σ x) : SeparableClosure ℚ) = τ (e₀ x)
      simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
      exact AlgEquiv.restrictNormal_commutes τ σ₀.fieldRange (e₀ x)
    let eO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
    have hfrac : (IsFractionRing.ringEquivOfRingEquiv eO : K ≃+* K) = σ.toRingEquiv := by
      apply RingEquiv.toRingHom_injective
      apply IsFractionRing.ringHom_ext (A := 𝓞 K)
      intro r
      rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.coe_toRingHom, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      rfl
    let w' : HeightOneSpectrum (𝓞 K) := (HeightOneSpectrum.equivOfRingEquiv eO).symm w
    have hval : ∀ x : K, w.valuation K (σ.toRingEquiv x) = w'.valuation K x := fun x ↦ by
      have hw : HeightOneSpectrum.equivOfRingEquiv eO w' = w :=
        (HeightOneSpectrum.equivOfRingEquiv eO).apply_symm_apply w
      have h1 := HeightOneSpectrum.valuation_equivOfRingEquiv (K := K) (K' := K) eO w' x
      rw [hw, hfrac] at h1
      exact h1
    let Kw := w.adicCompletion K
    let Kw' := w'.adicCompletion K
    let σhat : Kw' ≃+* Kw := HeightOneSpectrum.adicCompletionCongr w' w σ.toRingEquiv hval
    -- Lift `σhat` to a ring isomorphism `σtilde : Kwˢ ≃+* Kw'ˢ` extending `σhat.symm`.
    let _ : Algebra Kw' Kw := σhat.toRingHom.toAlgebra
    let σhat_inv : Kw →ₐ[Kw'] SeparableClosure Kw' :=
      { toRingHom := (algebraMap Kw' (SeparableClosure Kw')).comp σhat.symm.toRingHom
        commutes' := fun x ↦ by
          change algebraMap Kw' (SeparableClosure Kw') (σhat.symm (σhat x)) = _
          rw [σhat.symm_apply_apply] }
    let σtilde : SeparableClosure Kw ≃+* SeparableClosure Kw' :=
      separableClosureRingEquiv Kw' Kw σhat_inv
    have hσtilde_alg : ∀ y : Kw,
        σtilde (algebraMap Kw (SeparableClosure Kw) y) =
          algebraMap Kw' (SeparableClosure Kw') (σhat.symm y) := fun y ↦
      separableClosureRingEquiv_algebraMap Kw' Kw σhat_inv y
    have hσtilde_symm_alg : ∀ z : Kw',
        σtilde.symm (algebraMap Kw' (SeparableClosure Kw') z) =
          algebraMap Kw (SeparableClosure Kw) (σhat z) := fun z ↦ by
      apply σtilde.injective
      rw [RingEquiv.apply_symm_apply, hσtilde_alg, σhat.symm_apply_apply]
    -- Automorphism `θ = sepEquiv ∘ τ ∘ sepEquiv.symm` of `Kˢ`, extending `σ` on `K`.
    let θ : SeparableClosure K ≃+* SeparableClosure K :=
      (sepEquiv ℚ K σ₀).toRingEquiv.symm.trans
        (τ.toRingEquiv.trans (sepEquiv ℚ K σ₀).toRingEquiv)
    have hsep_K : ∀ x : K, (sepEquiv ℚ K σ₀) (σ₀ x) = algebraMap K (SeparableClosure K) x :=
      fun x ↦ by
        simp [sepEquiv, separableClosureAlgEquiv_apply,
          separableClosureRingEquiv_symm_apply_eq_algebraMap]
    have hθ_alg : ∀ x : K,
        θ (algebraMap K (SeparableClosure K) x) = algebraMap K (SeparableClosure K) (σ x) := by
      intro x
      change (sepEquiv ℚ K σ₀) (τ ((sepEquiv ℚ K σ₀).symm (algebraMap K (SeparableClosure K) x))) = _
      have hsym : (sepEquiv ℚ K σ₀).symm (algebraMap K (SeparableClosure K) x) = σ₀ x := by
        rw [← hsep_K x, AlgEquiv.symm_apply_apply]
      rw [hsym, ← hσ_emb x, hsep_K (σ x)]
    -- `K`-algebra embedding `ψ = σtilde ∘ localization w ∘ θ : Kˢ →ₐ[K] Kw'ˢ`.
    let ψ : SeparableClosure K →ₐ[K] SeparableClosure Kw' :=
      { toRingHom := σtilde.toRingHom.comp ((localization w).toRingHom.comp θ.toRingHom)
        commutes' := fun x ↦ by
          change σtilde (localization w (θ (algebraMap K (SeparableClosure K) x))) =
            algebraMap K (SeparableClosure Kw') x
          rw [hθ_alg x, (localization w).commutes (σ x),
            IsScalarTower.algebraMap_apply K Kw (SeparableClosure Kw), hσtilde_alg]
          have hσx : algebraMap K Kw (σ x) = σhat (algebraMap K Kw' x) :=
            (HeightOneSpectrum.adicCompletionCongr_algebraMap hval x).symm
          rw [hσx, σhat.symm_apply_apply,
            ← IsScalarTower.algebraMap_apply K Kw' (SeparableClosure Kw')] }
    -- Transport `E(Kw'ˢ) →+ E(Kwˢ)` along `σtilde.symm` as a `ℚ`-algebra homomorphism.
    let σtilde_alg : SeparableClosure Kw' →ₐ[ℚ] SeparableClosure Kw :=
      { toRingHom := σtilde.symm.toRingHom
        commutes' := fun q ↦ map_ratCast σtilde.symm.toRingHom q }
    have hW1 : ((W⁄K)⁄Kw')⁄(SeparableClosure Kw') = W⁄(SeparableClosure Kw') := by
      change ((W.map (algebraMap ℚ K)).map (algebraMap K Kw')).map
        (algebraMap Kw' (SeparableClosure Kw')) = W.map (algebraMap ℚ (SeparableClosure Kw'))
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1; exact Subsingleton.elim _ _
    have hW2 : W⁄(SeparableClosure Kw) = ((W⁄K)⁄Kw)⁄(SeparableClosure Kw) := by
      change W.map (algebraMap ℚ (SeparableClosure Kw)) =
        ((W.map (algebraMap ℚ K)).map (algebraMap K Kw)).map (algebraMap Kw (SeparableClosure Kw))
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1; exact Subsingleton.elim _ _
    let Φ_aff : (((W⁄K)⁄Kw')⁄(SeparableClosure Kw')).toAffine.Point →+
        (((W⁄K)⁄Kw)⁄(SeparableClosure Kw)).toAffine.Point :=
      ((AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure Kw) ↦ V.toAffine.Point)
          hW2).toAddMonoidHom.comp
        (Affine.Point.map (W' := W.toAffine) σtilde_alg)).comp
      (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure Kw') ↦ V.toAffine.Point)
        hW1).toAddMonoidHom
    let Φ : ((W⁄K)⁄Kw').PointCoeff →+ ((W⁄K)⁄Kw).PointCoeff :=
      ((W⁄K)⁄Kw).pointCoeffEquiv.toAddMonoidHom.comp
        (Φ_aff.comp ((W⁄K)⁄Kw').pointCoeffEquiv.symm.toAddMonoidHom)
    have hns_map : ∀ {x y : SeparableClosure Kw'},
        (((W⁄K)⁄Kw')⁄(SeparableClosure Kw')).toAffine.Nonsingular x y →
        (((W⁄K)⁄Kw)⁄(SeparableClosure Kw)).toAffine.Nonsingular (σtilde.symm x) (σtilde.symm y) := by
      intro x y hxy
      have h1 : (W⁄(SeparableClosure Kw')).toAffine.Nonsingular x y := hW1 ▸ hxy
      have hWmap : (W⁄(SeparableClosure Kw')).map σtilde.symm.toRingHom =
          ((W⁄K)⁄Kw)⁄(SeparableClosure Kw) := by
        rw [← hW2]
        change (W.map (algebraMap ℚ (SeparableClosure Kw'))).map σtilde.symm.toRingHom =
          W.map (algebraMap ℚ (SeparableClosure Kw))
        rw [WeierstrassCurve.map_map]; congr 1; exact Subsingleton.elim _ _
      have h2 := (Affine.map_nonsingular (W⁄(SeparableClosure Kw')).toAffine
        (f := σtilde.symm.toRingHom) σtilde.symm.injective x y).mpr h1
      exact hWmap ▸ h2
    have hΦ_some : ∀ (x y : SeparableClosure Kw')
        (hxy : (((W⁄K)⁄Kw')⁄(SeparableClosure Kw')).toAffine.Nonsingular x y),
        Φ (((W⁄K)⁄Kw').pointCoeffEquiv (Affine.Point.some x y hxy)) =
          ((W⁄K)⁄Kw).pointCoeffEquiv (Affine.Point.some (σtilde.symm x) (σtilde.symm y)
            (hns_map hxy)) :=
      fun x y hxy ↦ by
        dsimp only [Φ, Φ_aff, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        rw [AddEquiv.symm_apply_apply, AddEquiv.cast_apply, AddEquiv.cast_apply,
          Affine.Point.cast_some hW1, Affine.Point.map_some, Affine.Point.cast_some hW2]
        rfl
    have hΦ_conj : ∀ Q : (W⁄K).PointCoeff,
        Φ ((W⁄K).pointCoeffBaseChange ψ Q) =
          (W⁄K).pointCoeffBaseChange (localization w) (conjPoint ℚ K σ₀ W τ Q) := by
      intro Q
      obtain ⟨Q₀, rfl⟩ := (pointEquiv ℚ K σ₀ W).surjective Q
      obtain ⟨P₀, rfl⟩ := W.pointCoeffEquiv.surjective Q₀
      rcases P₀ with _ | ⟨x, y, hxy⟩
      · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
      · rw [conjCoeff_apply, AddEquiv.symm_apply_apply, smul_pointCoeffEquiv, Affine.Point.map_some]
        change Φ ((W⁄K).pointCoeffBaseChange ψ
            (W.pointCoeffBaseChange (sepEquiv ℚ K σ₀).toAlgHom
              (W.pointCoeffEquiv (Affine.Point.some x y hxy)))) =
          (W⁄K).pointCoeffBaseChange (localization w)
            (W.pointCoeffBaseChange (sepEquiv ℚ K σ₀).toAlgHom
              (W.pointCoeffEquiv (Affine.Point.some (τ.toAlgHom x) (τ.toAlgHom y) _)))
        rw [pointCoeffBaseChange_pointCoeffEquiv_some, pointCoeffBaseChange_pointCoeffEquiv_some,
          pointCoeffBaseChange_pointCoeffEquiv_some, pointCoeffBaseChange_pointCoeffEquiv_some,
          hΦ_some]
        congr 1
        have hxy_eq : ∀ u : SeparableClosure ℚ,
            σtilde.symm (ψ ((sepEquiv ℚ K σ₀).toAlgHom u)) =
              localization w ((sepEquiv ℚ K σ₀).toAlgHom (τ.toAlgHom u)) :=
          fun u ↦ by
            change σtilde.symm (σtilde (localization w (sepEquiv ℚ K σ₀ (τ
              ((sepEquiv ℚ K σ₀).symm (sepEquiv ℚ K σ₀ u)))))) = _
            rw [RingEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
            rfl
        simp only [hxy_eq]
    -- Unwrap `c` as a 1-cocycle `z` and transport the coboundary at `w'` along `Φ`.
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hcw' : (W⁄K).pointRes ψ (toPointH1 (W⁄K) m
        (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff m))) = 0 := by
      rw [(W⁄K).pointRes_eq_pointRes ψ (placeEmb (Sum.inl w'))]
      exact hc (Sum.inl w')
    rw [toPointH1, (W⁄K).pointRes_torsionCoeffIncl, WeierstrassCurve.torsionRes_eq_explicitMap1,
      explicitMap1_mk, explicitCoeff1_mk, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hcw'
    obtain ⟨P', hP'⟩ := hcw'
    rw [(W⁄K).pointRes_eq_pointRes (placeEmb (Sum.inl w)) (localization w),
      (W⁄K).pointRes_torsionCoeffIncl, galoisConj, conj1, explicitMap1_mk,
      WeierstrassCurve.torsionRes_eq_explicitMap1, explicitMap1_mk, explicitCoeff1_mk,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨Φ P', ?_⟩
    ext h
    -- Conjugate `h ∈ G_{Kw}` by `σtilde` to get `h' ∈ G_{Kw'}`.
    let h' : AbsoluteGaloisGroup Kw' :=
      AlgEquiv.ofRingEquiv (R := Kw')
        (f := σtilde.symm.trans (h.toRingEquiv.trans σtilde)) fun x ↦ by
          change σtilde (h (σtilde.symm (algebraMap Kw' (SeparableClosure Kw') x))) = _
          rw [hσtilde_symm_alg x, h.commutes (σhat x), hσtilde_alg, σhat.symm_apply_apply]
    have hΦ_smul : Φ (h' • P') = h • Φ P' := by
      obtain ⟨Q', rfl⟩ := ((W⁄K)⁄Kw').pointCoeffEquiv.surjective P'
      rcases Q' with _ | ⟨x, y, hxy⟩
      · rw [← Affine.Point.zero_def, map_zero, smul_zero, map_zero, smul_zero]
      · rw [smul_pointCoeffEquiv, Affine.Point.map_some, hΦ_some, hΦ_some,
          smul_pointCoeffEquiv, Affine.Point.map_some]
        congr 1
        have hstep : ∀ u : SeparableClosure Kw', σtilde.symm (h'.toAlgHom u) = h.toAlgHom (σtilde.symm u) :=
          fun u ↦ by
            change σtilde.symm (σtilde (h (σtilde.symm u))) = h (σtilde.symm u)
            rw [RingEquiv.symm_apply_apply]
        simp only [hstep]
    have hψ_gal : absoluteGaloisGroupMap ψ h' =
        conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀) τ
          (absoluteGaloisGroupMap (localization w) h) := by
      apply AlgEquiv.ext fun u ↦ ψ.injective ?_
      change ψ (absoluteGaloisGroupMap ψ h' u) =
        ψ (conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀) τ
          (absoluteGaloisGroupMap (localization w) h) u)
      rw [absoluteGaloisGroupMap_commutes ψ h' u]
      have h1 : ψ (conjAut σ₀.fieldRange.fixingSubgroup
          (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀) τ
          (absoluteGaloisGroupMap (localization w) h) u) =
          σtilde (localization w (absoluteGaloisGroupMap (localization w) h (θ u))) := by
        change σtilde (localization w (θ (conjAut _ _ τ
          (absoluteGaloisGroupMap (localization w) h) u))) = _
        congr 2
        set g := absoluteGaloisGroupMap (localization w) h
        set g' := conjAut σ₀.fieldRange.fixingSubgroup
          (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀) τ g
        have heq : (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g' : AbsoluteGaloisGroup ℚ) =
            τ⁻¹ * (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g : AbsoluteGaloisGroup ℚ) * τ :=
          coe_conjAut _ _ τ g
        have hcomm : ∀ (a : AbsoluteGaloisGroup K) (y : SeparableClosure K),
            (sepEquiv ℚ K σ₀).symm (a y) =
              (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ a : AbsoluteGaloisGroup ℚ)
                ((sepEquiv ℚ K σ₀).symm y) := fun a y ↦ by
          apply (sepEquiv ℚ K σ₀).injective
          rw [AlgEquiv.apply_symm_apply, ← absoluteGaloisGroupMap_sepEquiv ℚ K σ₀ a]
          have hc := absoluteGaloisGroupMap_commutes (sepEquiv ℚ K σ₀).toAlgHom a
            ((sepEquiv ℚ K σ₀).symm y)
          change (sepEquiv ℚ K σ₀) (((absoluteGaloisGroupMap (sepEquiv ℚ K σ₀).toAlgHom) a)
            ((sepEquiv ℚ K σ₀).symm y)) = a ((sepEquiv ℚ K σ₀) ((sepEquiv ℚ K σ₀).symm y)) at hc
          rw [AlgEquiv.apply_symm_apply] at hc
          exact hc.symm
        change (sepEquiv ℚ K σ₀) (τ ((sepEquiv ℚ K σ₀).symm (g' u))) =
          g ((sepEquiv ℚ K σ₀) (τ ((sepEquiv ℚ K σ₀).symm u)))
        rw [hcomm g' u, heq]
        have hcancel : τ ((τ⁻¹ * (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g :
            AbsoluteGaloisGroup ℚ) * τ) ((sepEquiv ℚ K σ₀).symm u)) =
            (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g : AbsoluteGaloisGroup ℚ)
              (τ ((sepEquiv ℚ K σ₀).symm u)) := by
          change (τ * (τ⁻¹ * (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g :
            AbsoluteGaloisGroup ℚ) * τ)) ((sepEquiv ℚ K σ₀).symm u) =
            ((absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g : AbsoluteGaloisGroup ℚ) * τ)
              ((sepEquiv ℚ K σ₀).symm u)
          congr 1; group
        rw [hcancel, ← absoluteGaloisGroupMap_sepEquiv ℚ K σ₀ g]
        exact absoluteGaloisGroupMap_commutes (sepEquiv ℚ K σ₀).toAlgHom g _
      rw [h1, absoluteGaloisGroupMap_commutes (localization w) h (θ u)]
      change σtilde (h (σtilde.symm (σtilde (localization w (θ u))))) = _
      rw [RingEquiv.symm_apply_apply]
    have hP'_h := congrFun hP' h'
    have hΦ_eq := congrArg Φ hP'_h
    rw [d0_apply, map_sub, hΦ_smul] at hΦ_eq
    rw [d0_apply, hΦ_eq]
    change Φ ((W⁄K).pointCoeffBaseChange ψ
        (((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff m) (absoluteGaloisGroupMap ψ h')).1)) =
      (W⁄K).pointCoeffBaseChange (localization w)
        ((conjCoeff (torsionEquiv ℚ K σ₀ W m) τ
          ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff m)
            (conjAut _ _ τ (absoluteGaloisGroupMap (localization w) h)))).1)
    rw [hΦ_conj, hψ_gal, coe_conjCoeff_torsionEquiv]
  · have : Subsingleton (AbsoluteGaloisGroup w.Completion) :=
      subsingleton_absoluteGaloisGroup_of_isComplex w (IsTotallyComplex.isComplex w)
    exact eq_zero_of_subsingleton_group _

/-- `globalConjPow τ` preserves the `p^M`-Selmer submodule `selmerSpacePow W p M`. -/
theorem galoisConj_mem_selmerSpacePow {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (p : ℕ) [Fact p.Prime] (M : ℕ) (τ : AbsoluteGaloisGroup ℚ)
    {c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))}
    (hc : c ∈ selmerSpacePow W p M) :
    globalConjPow σ₀ W p M τ c ∈ selmerSpacePow W p M :=
  (AddSubgroup.mem_toZModSubmodule (p ^ M)).mpr
    (galoisConj_mem_selmerGroup σ₀ W (p ^ M) τ ((AddSubgroup.mem_toZModSubmodule (p ^ M)).mp hc))

private noncomputable def transport1Pow {G H M M' : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (N : Subgroup G) (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m) :
    H1 N M →+ H1 H M' :=
  explicitMap1 N M H M' (e : H →ₜ* N) c.toAddMonoidHom continuous_of_discreteTopology hc

private theorem transport1Pow_injective {G H M M' : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (N : Subgroup G) (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m) :
    Function.Injective (transport1Pow N e c hc) := by
  have hinv_smul : ∀ (n : N) (m : M'), c.symm.toAddMonoidHom (e.symm n • m) =
      n • c.symm.toAddMonoidHom m := fun n m ↦ by
    apply c.injective
    have h1 := hc (e.symm n) (c.symm m)
    rw [e.apply_symm_apply, c.apply_symm_apply] at h1
    simpa [AddEquiv.toAddMonoidHom_eq_coe] using h1.symm
  let trInv : H1 H M' →+ H1 N M :=
    explicitMap1 H M' N M (e.symm : N →ₜ* H) c.symm.toAddMonoidHom
      continuous_of_discreteTopology hinv_smul
  refine Function.LeftInverse.injective (g := trInv) fun x ↦ ?_
  change (trInv.comp (transport1Pow N e c hc)) x = x
  have hcomp := explicitMap1_comp N M H M' (e : H →ₜ* N) c.toAddMonoidHom
    continuous_of_discreteTopology hc N M (e.symm : N →ₜ* H) c.symm.toAddMonoidHom
    continuous_of_discreteTopology hinv_smul
  unfold transport1Pow
  rw [← hcomp]
  refine (DFunLike.congr_fun (explicitMap1_congr_of_eq N M N M
    ((e : H →ₜ* N).comp (e.symm : N →ₜ* H)) (ContinuousMonoidHom.id N)
    (c.symm.toAddMonoidHom.comp c.toAddMonoidHom) (AddMonoidHom.id M)
    (hq := continuous_id) (hψ := fun _ _ ↦ rfl)
    (ContinuousMonoidHom.ext fun n ↦ e.apply_symm_apply n)
    (AddMonoidHom.ext fun m ↦ c.symm_apply_apply m)) x).trans ?_
  rw [explicitMap1_id N M, AddMonoidHom.id_apply]

private theorem explicitMap1_eq_transport1Pow_comp_explicitRes1 {G H M M' : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (N : Subgroup G) (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m)
    (φ : H →ₜ* G) (f : M →+ M') (hf : Continuous f)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hφe : ∀ h, φ h = (e h : G)) (hfc : ∀ m, f m = c m) :
    explicitMap1 G M H M' φ f hf hφ =
      (transport1Pow N e c hc).comp (explicitRes1 G M N) := by
  have hcomp := explicitMap1_comp G M N M (ContinuousMonoidHom.subgroupSubtype N)
    (AddMonoidHom.id M) continuous_id (fun _ _ ↦ rfl) H M' (e : H →ₜ* N)
    c.toAddMonoidHom continuous_of_discreteTopology hc
  rw [explicitRes1_eq_explicitMap1]
  unfold transport1Pow
  rw [← hcomp]
  exact explicitMap1_congr_of_eq G M H M' _ _ _ _
    (ContinuousMonoidHom.ext hφe) (AddMonoidHom.ext hfc)

/-- **Injectivity of `H¹(ℚ, E[p^n]) → H¹(K, E[p^n])`** for a quadratic extension `K/ℚ` and odd
prime `p`. -/
theorem torsionRes_sepEquiv_injective_pow {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    Function.Injective (W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n)) := by
  have hidx : σ₀.fieldRange.fixingSubgroup.index = 2 := index_fixingSubgroup_fieldRange σ₀ hK
  have : σ₀.fieldRange.fixingSubgroup.FiniteIndex := ⟨by omega⟩
  have hcop : σ₀.fieldRange.fixingSubgroup.index.Coprime (p ^ n) := by
    rw [hidx]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm).pow_right n
  have hres_inj := explicitRes1_injective_of_coprime (G := AbsoluteGaloisGroup ℚ)
    (M := W.TorsionCoeff (p ^ n)) σ₀.fieldRange.fixingSubgroup
    (isOpen_fixingSubgroup_fieldRange ℚ K σ₀) (fun y ↦ AddSubgroup.torsionBy.nsmul y) hcop
  have hfact : W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) =
      (transport1Pow σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀)
        (torsionEquiv ℚ K σ₀ W (p ^ n)) (torsionEquiv_smul ℚ K σ₀ W (p ^ n))).comp
        (explicitRes1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff (p ^ n))
          σ₀.fieldRange.fixingSubgroup) :=
    explicitMap1_eq_transport1Pow_comp_explicitRes1 σ₀.fieldRange.fixingSubgroup
      (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀) (torsionEquiv ℚ K σ₀ W (p ^ n))
      (torsionEquiv_smul ℚ K σ₀ W (p ^ n)) _ _ _ _
      (absoluteGaloisGroupMap_sepEquiv ℚ K σ₀) (fun _ ↦ rfl)
  rw [hfact]
  exact (transport1Pow_injective _ _ _ _).comp hres_inj

/-- **Restriction maps `Sel_m(W/k)` into `Sel_m((W⁄K)/K)`** for any totally complex extension `K/k`
(polymorphic in `k` to avoid the `DivisionRing.toRatAlgebra` diamond). -/
theorem torsionRes_sepEquiv_mem_selmerGroup_pow {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [IsTotallyComplex K]
    (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic] (m : ℕ)
    {x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff m)}
    (hx : x ∈ W.selmerGroup (placeEmb (K := k)) m) :
    W.torsionRes (sepEquiv k K σ₀).toAlgHom m x ∈ (W⁄K).selmerGroup (placeEmb (K := K)) m := by
  rw [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff] at hx ⊢
  intro w
  rw [← W.pointRes_torsionCoeffIncl]
  rcases w with w | w
  · let v := w.under (𝓞 k)
    have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp rfl
    let ρ : SeparableClosure (v.adicCompletion k) →ₐ[v.adicCompletion k]
        SeparableClosure (w.adicCompletion K) := IsSepClosed.lift
    let τ'' : SeparableClosure k →ₐ[k] SeparableClosure (w.adicCompletion K) := IsSepClosed.lift
    rw [W.pointRes_pointRes_eq_zero_iff (sepEquiv k K σ₀).toAlgHom (placeEmb (Sum.inl w)) τ'',
      ← W.pointRes_pointRes_eq_zero_iff (placeEmb (Sum.inl v)) ρ τ'', hx (Sum.inl v), map_zero]
  · have : Subsingleton (AbsoluteGaloisGroup w.Completion) :=
      subsingleton_absoluteGaloisGroup_of_isComplex w (IsTotallyComplex.isComplex w)
    exact eq_zero_of_subsingleton_group _

/-- `galoisConj τ` on an `m`-Kummer class over `K/ℚ` equals the Kummer class of `Point.map σ P`. -/
theorem galoisConj_kummerMap_eq_map_pow {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidableEq K] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hmK : IsUnit (m : K)) (τ : AbsoluteGaloisGroup ℚ) (P : (W⁄K).toAffine.Point) :
    let e₀ : K ≃ₐ[ℚ] σ₀.fieldRange := AlgEquiv.ofInjectiveField σ₀
    let σ : K ≃ₐ[ℚ] K := e₀.trans ((AlgEquiv.restrictNormal τ σ₀.fieldRange).trans e₀.symm)
    galoisConj ℚ K σ₀ W m τ ((W⁄K).kummerMap m hmK P) =
      (W⁄K).kummerMap m hmK (Affine.Point.map σ.toAlgHom P) := by
  intro e₀ σ
  have hσ_emb : ∀ x : K, σ₀ (σ x) = τ (σ₀ x) := fun x ↦ by
    change (e₀ (σ x) : SeparableClosure ℚ) = τ (e₀ x)
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    exact AlgEquiv.restrictNormal_commutes τ σ₀.fieldRange (e₀ x)
  have hconj_base : conjPoint ℚ K σ₀ W τ ((W⁄K).basePointCoeff P) =
      (W⁄K).basePointCoeff (Affine.Point.map σ.toAlgHom P) := by
    have h1 : ∀ z : K, (sepEquiv ℚ K σ₀) (σ₀ z) = algebraMap K (SeparableClosure K) z := fun z ↦ by
      simp [sepEquiv, separableClosureAlgEquiv_apply,
        separableClosureRingEquiv_symm_apply_eq_algebraMap]
    have hpull : ∀ R : (W⁄K).toAffine.Point,
        pointEquiv ℚ K σ₀ W (W.pointCoeffEquiv (Affine.Point.map (W' := W.toAffine) σ₀ R)) =
          (W⁄K).basePointCoeff R := by
      intro R
      rcases R with _ | ⟨x, y, hxy⟩
      · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
      · change W.pointCoeffBaseChange (sepEquiv ℚ K σ₀).toAlgHom
            (W.pointCoeffEquiv (Affine.Point.map (W' := W.toAffine) σ₀ (.some x y hxy))) = _
        rw [Affine.Point.map_some, pointCoeffBaseChange_pointCoeffEquiv_some, basePointCoeff_some]
        congr 1
        simp only [AlgEquiv.coe_toAlgHom, h1]
    have hsymm : (pointEquiv ℚ K σ₀ W).symm ((W⁄K).basePointCoeff P) =
        W.pointCoeffEquiv (Affine.Point.map (W' := W.toAffine) σ₀ P) :=
      (pointEquiv ℚ K σ₀ W).injective (by rw [AddEquiv.apply_symm_apply, hpull P])
    have hcomp_hom : τ.toAlgHom.comp σ₀ = σ₀.comp σ.toAlgHom :=
      AlgHom.ext fun x ↦ (hσ_emb x).symm
    rw [conjCoeff_apply, hsymm, smul_pointCoeffEquiv, Affine.Point.map_map, hcomp_hom,
      ← Affine.Point.map_map, hpull]
  obtain ⟨R, hR⟩ := exists_nsmul_eq_of_isUnit hmK ((W⁄K).basePointCoeff P)
  have hR' : m • conjPoint ℚ K σ₀ W τ R =
      (W⁄K).basePointCoeff (Affine.Point.map σ.toAlgHom P) := by
    rw [← map_nsmul, hR, hconj_base]
  rw [(W⁄K).kummerMap_eq_H1pi hmK hR, (W⁄K).kummerMap_eq_H1pi hmK hR',
    galoisConj, conj1, H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk]
  congr 1
  refine Subtype.ext (funext fun h ↦ Subtype.ext ?_)
  change (conjCoeff (torsionEquiv ℚ K σ₀ W m) τ
      ((W⁄K).kummerCocycle hR (conjGal ℚ K σ₀ τ h)) : (W⁄K).PointCoeff) =
    h • conjPoint ℚ K σ₀ W τ R - conjPoint ℚ K σ₀ W τ R
  rw [coe_conjCoeff_torsionEquiv, coe_kummerCocycle, map_sub, conjPoint_smul]

end SelmerConjugation

end TauTrack.KolyvaginDeep
