module

public import TauTrack.Szpiro.SelmerDual11
public import TauTrack.S56.Sha27ThreeStrictZero
import all Mathlib.Algebra.Group.TypeTags.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Global.Places.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauTrack.BSDLadder.Velu11
import all TauTrack.S56.Sha27ThreeStrict
import all TauTrack.S56.Sha27ThreeStrictChar
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import TauCeti.FieldTheory.FunctionField.Consequences.PointSeparation
import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.ChangeOfUniformizer
import TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Power
import TauCeti.RingTheory.DedekindDomain.Overring

/-!
# The `φ`-Selmer group of 11a3 strict at `{5, 11}` vanishes

**Theorem.** Let `φ : E₃ → E₁` be Vélu's 5-isogeny `11a3 → 11a1` and `Sel_φ,S` its Selmer group
made strict at `S = {5, 11}` (TauCeti's `SelmerStructure.strictAt`): the classes of `Sel_φ` whose
restrictions to `ℚ₅` and `ℚ₁₁` vanish. Then `Sel_φ,S = 0` (`strictSelmer_eq_bot`).

## The argument

* `G_ℚ` acts trivially on `E₃(ℚˢ)[φ] = ⟨(0, 0)⟩ ≅ ℤ/5` (`KernelPoint.smul_kerCoeff_phi11`), so
  `H¹(ℚ, E₃[φ]) = Hom_cont(G_ℚ, ℤ/5)` (TauCeti `H1EquivOfSmulEqSelf`); likewise over every
  completion, since `E₃(ℚˢ)[φ] → E₃(ℚ_vˢ)[φ]` is bijective (`kerCoeffBaseChange_phi11_bijective`).
* For `c ∈ Sel_φ,S`, the character `χ_c` kills the inertia group of every prime `v`: at `v ∉ S`
  because `E₃` (`Δ = −11`) has good reduction and `5 ∉ v`, so the local condition is unramified
  (TauCeti `localKummerCondition_le_unramifiedKerCohomology`, Silverman X.4); at `v ∈ S` because
  the restriction is `0`.
* A character of `G_ℚ` unramified at every prime is trivial (Minkowski; S56
  `eq_one_of_forall_inertia`). So `χ_c = 1` and `c = 0`.

## Classical links

* This is the step "a cyclic quintic field unramified everywhere is `ℚ`" of the classical
  `5`-isogeny descent, with Minkowski's discriminant bound as the input.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.Szpiro.SelmerDual

open TauTrack.S52 TauTrack.BSDLadder.Velu11 TauTrack.Szpiro.Places TauTrack.Szpiro.LocalCondition
open TauTrack.Szpiro.Reduction TauTrack.Szpiro.KernelPoint TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a2 curve11a3)

attribute [-instance] DivisionRing.toRatAlgebra

/-! ## The kernel of `φ` over an extension -/

/-- **The base change `E₃(ℚˢ)[φ] → E₃(Lˢ)[φ]` is bijective** for every field `L ⊇ ℚ`. -/
theorem kerCoeffBaseChange_phi11_bijective (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    Function.Bijective (phi11.kerCoeffBaseChange τ) := by
  have := charZero_of_algebra (L := L)
  have hinj : Function.Injective (phi11.kerCoeffBaseChange τ) := fun x y h ↦ by
    apply Subtype.ext
    have := congrArg Subtype.val h
    rw [coe_kerCoeffBaseChange, coe_kerCoeffBaseChange] at this
    exact S56.Sha27Three.pointCoeffBaseChange_injective _ τ this
  have hdL : (phi11.baseChange L).degree = 5 := degree_baseChange_phi11 L
  have h2 := ((phi11.baseChange L).isSeparable_dual_and_self_iff.2
    (by rw [hdL]; norm_num)).2
  have : Finite (Hom.ofIsogeny (phi11.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [Isogeny.natCard_kerCoeff_eq_degree, hdL]; norm_num)
  refine hinj.bijective_of_nat_card_le ?_
  rw [natCard_kerCoeff_phi11, Isogeny.natCard_kerCoeff_eq_degree, hdL]

/-- **`G_L` acts trivially on `E₃(Lˢ)[φ]`**: its points are base changes of rational ones. -/
theorem smul_kerCoeff_baseChange_phi11 (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) (g : AbsoluteGaloisGroup L)
    (P : (Hom.ofIsogeny (phi11.baseChange L)).KerCoeff) : g • P = P := by
  obtain ⟨Q, rfl⟩ := (kerCoeffBaseChange_phi11_bijective L τ).2 P
  rw [← phi11.kerCoeffBaseChange_smul τ, smul_kerCoeff_phi11]

/-! ## The strict Selmer group -/

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Sel_φ,{5,11}`**: the `φ`-Selmer group of 11a3 strict at the places 5 and 11. -/
noncomputable abbrev strictSelmer :
    AddSubgroup (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11).KerCoeff) :=
  ((phi11.selmerStructure τ).strictAt (Sum.inl '' S511)).selmerGroup

variable {τ}

/-- **A class of `Sel_φ,{5,11}` restricts to an unramified class at every prime `v`.** -/
theorem kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11).KerCoeff} (hc : c ∈ strictSelmer τ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    phi11.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
      (phi11.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  rw [SelmerStructure.mem_selmerGroup_strictAt_iff] at hc
  by_cases hv : v ∈ S511
  · have h := hc.2 (.inl v) ⟨v, hv, rfl⟩
    rw [Isogeny.selmerStructure_localization] at h
    rw [h]
    exact zero_mem _
  · simp only [S511, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    let _ := isIntegral_adicCompletion curve11a3 v
    have := isElliptic_integralModel_E3 hv.2
    have hloc := (phi11.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc.1
      (.inl v)
    exact (phi11.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
      (degree_baseChange_phi11_ne_zero_residueField hv.1) hloc

/-- **`c ↦ χ_c`**: a class of `H¹(ℚ, E₃[φ])` as a continuous homomorphism `G_ℚ → E₃[φ]`. -/
noncomputable abbrev strictChar :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11).KerCoeff ≃+
      Additive (ContinuousMonoidHom (AbsoluteGaloisGroup ℚ)
        (Multiplicative (Hom.ofIsogeny phi11).KerCoeff)) :=
  H1EquivOfSmulEqSelf smul_kerCoeff_phi11

/-- **`χ_c` kills the inertia group of every prime** for `c ∈ Sel_φ,{5,11}`. -/
theorem strictChar_apply_inertia
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11).KerCoeff} (hc : c ∈ strictSelmer τ)
    (v : HeightOneSpectrum (𝓞 ℚ)) {g : AbsoluteGaloisGroup (v.adicCompletion ℚ)}
    (hg : g ∈ separableClosureInertiaSubgroup (v.adicCompletion ℚ)) :
    Additive.toMul (strictChar c) (absoluteGaloisGroupMap (τ (.inl v)) g) = 1 := by
  induction c using QuotientAddGroup.induction_on with
  | H f =>
  have h := kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer hc v
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1, unramifiedH1_def,
    AddMonoidHom.mem_ker] at h
  have h' := h
  erw [explicitMap1_mk] at h'
  have htriv : ∀ (s : separableClosureInertiaSubgroup (v.adicCompletion ℚ))
      (m : (Hom.ofIsogeny (phi11.baseChange (v.adicCompletion ℚ))).KerCoeff), s • m = m :=
    fun s m ↦ smul_kerCoeff_baseChange_phi11 _ (τ (.inl v)) (s : AbsoluteGaloisGroup _) m
  have h2 := congrArg (H1EquivOfSmulEqSelf htriv) h'
  rw [H1EquivOfSmulEqSelf_mk, map_zero] at h2
  have h3 := DFunLike.congr_fun (congrArg Additive.toMul h2) ⟨g, hg⟩
  rw [Z1EquivOfSmulEqSelf_apply] at h3
  have h4 : phi11.kerCoeffBaseChange (τ (.inl v))
      ((f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny phi11).KerCoeff)
        (absoluteGaloisGroupMap (τ (.inl v)) g)) = 0 := by
    simpa [cocyclesMap1_apply] using h3
  have h5 : (f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny phi11).KerCoeff)
      (absoluteGaloisGroupMap (τ (.inl v)) g) = 0 :=
    (kerCoeffBaseChange_phi11_bijective _ (τ (.inl v))).1 (by rw [h4, map_zero])
  rw [strictChar]
  erw [H1EquivOfSmulEqSelf_mk smul_kerCoeff_phi11, Z1EquivOfSmulEqSelf_apply smul_kerCoeff_phi11,
    h5]
  rfl

variable (τ)

/-- **`Sel_φ,{5,11} = 0`**: no cyclic quintic character of `G_ℚ` is unramified everywhere. -/
theorem strictSelmer_eq_bot : strictSelmer τ = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  have h1 := S56.Sha27Three.eq_one_of_forall_inertia (Additive.toMul (strictChar c))
    (fun v ↦ τ (.inl v)) (fun v _ hg ↦ strictChar_apply_inertia hc v hg)
  rw [AddSubgroup.mem_bot]
  apply strictChar.injective
  rw [map_zero]
  exact congrArg Additive.ofMul h1

end TauTrack.Szpiro.SelmerDual
