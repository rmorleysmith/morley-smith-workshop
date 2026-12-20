module

public import TauTrack.Kolyvagin.RingClassTower
public import TauTrack.Kolyvagin.HeegnerSingular
public import TauTrack.LargeImage.ComplexConj
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.ClassFieldTheory.Global.FrobeniusGeneration
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.Unramified.AlgEquiv
import all Mathlib.Algebra.Field.Defs
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.FieldTheory.Normal.Defs
import all Mathlib.Logic.Function.Basic
import all Mathlib.ModelTheory.Syntax
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import all TauCeti.CategoryTheory.Exact.Abelian
import all TauCeti.CategoryTheory.Exact.Projective
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.GroupTheory.Abelianization.Transfer
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.CoprimeNorm
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import all TauCeti.RepresentationTheory.RestrictScalars
import all TauCeti.RepresentationTheory.Subrepresentation
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.Topology.PathComponent
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.Kolyvagin.ChebotarevStep
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.FiniteSingular
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.S54.Gauss32
import all TauTrack.S73.RibetWalk
import all TauTrack.Siegel.Hodge
import all TauTrack.Szpiro.ShaThree11
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Kummer.SUnitRadical
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.Units.Candidates

/-!
# Dihedrality, compatible tower generators, transversals, and automatic divisibility

This file bridges `RingClassTower.lean`, `HeegnerSingular.lean`, and `LargeImage/ComplexConj.lean`
so that Kolyvagin's Theorem K1 can be instantiated directly over the genuine ring class tower
`K[s] = ringClassFieldOf K (∏ q ∈ s, prim q)` for an arbitrary imaginary quadratic field `K` (of
arbitrary class number `h(K)`):

1. **Generalized dihedrality of `ringClassFieldOf K f`** (Section 1):
   * `conjGal_mem_fixingSubgroup_ringClassFieldOf`: `K[f]/ℚ` is Galois — conjugation by any
     `τ ∈ G_ℚ` normalises `G_{K[f]}` (proved via Chebotarev `infinite_frobeniusPrimeSet` and
     `ncard_primesOver_ringClassField_eq_finrank_iff`).
   * `res_conjGal_ringClassFieldOf` and `abelianGaloisLevel_res_conjGal_ringClassFieldOf`: if
     `τ ∉ G_K`, then conjugation by `τ` acts on `Gal(K[f]/K)` by inversion `σ ↦ σ⁻¹` (proved via
     `closure_isArithFrobAt_eq_top` on unramified Frobenii `v ∤ f`, using `v · τ₀(v) = (N(v))`
     generated by a rational integer in `O_f`).
   * `exists_complexConj_of_isTotallyComplex`: packages complex conjugation from
     `LargeImage/ComplexConj.lean` for any totally complex number field `K`.
2. **Compatible projections and tower generators on `K[s]`** (Section 2):
   * `abelianGalProj`: canonical restriction `AbelianGal K L₂ →* AbelianGal K L₁` for `L₁ ≤ L₂`.
   * `ringClassFieldOf_inf_erase_eq_one`: `K[{q}] ⊓ K[s \ q] = K[∅]` for inert primes `q ∈ s`.
   * `ringClassRelGalEquiv`: `Gal(K[s]/K[s \ q]) ≃* Gal(K[{q}]/K[∅])` (cyclic of order `ℓ_q + 1`).
   * `ringClassGen`: lifting a fixed generator `γ_q` of `Gal(K[{q}]/K[∅])` uniquely to
     `σ s q ∈ Gal(K[s]/K[s \ q])` gives on-the-nose compatibility `proj (σ s t) = σ (s.erase q) t`,
     `orderOf (σ s q) = ℓ_q + 1`, and `Subgroup.closure (σ s '' s) = Gal(K[s]/K[∅])`.
3. **Arbitrary-class-number transversals** (Section 3):
   * `ringClassBaseSection` and `ringClassTransversal`: lifting `Gal(K[∅]/K)` once into `G_K` and
     projecting to `Gal(K[s]/K)` yields a transversal `R s` of `Gal(K[s]/K) / Gal(K[s]/K[∅])` with
     `Finset.image proj (R s) = R (s.erase q)` and `Set.InjOn proj (R s)` on the nose.
4. **Automatic divisibility from `KolyvaginPlace`** (Section 4):
   * `dvd_card_add_one_and_trace_of_kolyvaginPlace` and
     `dvd_prime_add_one_and_trace_of_kolyvaginPlace`: at any Kolyvagin place of good reduction for
     an odd prime `p`, both `p ∣ #𝓀[k_v] + 1` and `(p : ℤ) ∣ a_{k_v}` hold automatically.
   * `KolyvaginPlace.w_asIdeal_eq_span_prime` and `KolyvaginPlace.prime_injective`: over `k = ℚ`,
     every Kolyvagin place has `w = (ℓ)` inert and is determined by its rational prime `ℓ`.

Classical: Cox, *Primes of the Form x² + ny²*, §9; Gross, *Kolyvagin's work on modular elliptic
curves* (1991), §§2–5.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.NumberFieldOrder TauCeti.LocalFieldsRamification
  IsDedekindDomain NumberField ValuativeRel IsLocalRing
open scoped Pointwise AdicCompletionExtension

/-! ### Section 1: Generalized dihedrality of `ringClassFieldOf K f` -/

section RingClassDihedral

private theorem ideal_map_symm_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) : Ideal.map e.symm (Ideal.map e I) = I := by
  ext x
  simp only [Ideal.mem_map_iff_of_surjective _ e.symm.surjective,
    Ideal.mem_map_iff_of_surjective _ e.surjective]
  refine ⟨?_, fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
  rw [e.symm_apply_apply] at h
  exact h ▸ hz

private theorem ideal_map_map_symm {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal S) : Ideal.map e (Ideal.map e.symm I) = I :=
  ideal_map_symm_map e.symm I

variable {K : Type} [Field K] [NumberField K] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)

/-- Conjugation by `τ ∈ G_ℚ` transported to a `ℚ`-automorphism of `Kˢ` along `sepEquiv ℚ K σ₀`. -/
private noncomputable def sepConj (τ : AbsoluteGaloisGroup ℚ) :
    SeparableClosure K ≃ₐ[ℚ] SeparableClosure K :=
  (sepEquiv ℚ K σ₀).symm.trans (τ.trans (sepEquiv ℚ K σ₀))

private theorem sepConj_apply (τ : AbsoluteGaloisGroup ℚ) (x : SeparableClosure K) :
    sepConj σ₀ τ x =
      (separableClosureRingEquiv ℚ K σ₀).symm (τ (separableClosureRingEquiv ℚ K σ₀ x)) :=
  rfl

private theorem sepConj_symm_apply (τ : AbsoluteGaloisGroup ℚ) (x : SeparableClosure K) :
    (sepConj σ₀ τ).symm x =
      (separableClosureRingEquiv ℚ K σ₀).symm (τ⁻¹ (separableClosureRingEquiv ℚ K σ₀ x)) :=
  rfl

/-- **Complex conjugation package** for a totally complex number field `K` and an elliptic curve
`W/ℚ` at an odd prime `p`: supplies `τ ∈ G_ℚ` satisfying all conjugation hypotheses of
`HeegnerSystem.selmerSpace_eq_span`. -/
theorem exists_complexConj_of_isTotallyComplex [IsTotallyComplex K]
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ τ : AbsoluteGaloisGroup ℚ,
      τ * τ = 1 ∧
      τ ∉ σ₀.fieldRange.fixingSubgroup ∧
      (∀ P : W.TorsionCoeff p, τ • τ • P = P) ∧
      (∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P) := by
  obtain ⟨j⟩ := TauTrack.LargeImage.exists_complexConj_embedding
  obtain ⟨τ, hτ⟩ := TauTrack.LargeImage.exists_complexConj j
  have hsq : τ * τ = 1 := TauTrack.LargeImage.complexConj_mul_self hτ
  refine ⟨τ, hsq,
    TauTrack.LargeImage.complexConj_not_mem_fixingSubgroup hτ σ₀
      (fun w => IsTotallyComplex.isComplex w),
    fun P => by rw [← mul_smul, hsq, one_smul],
    fun δ hδ => TauTrack.LargeImage.complexConj_ne_smul hτ W p hp δ hδ⟩

omit [NumberField K] in
/-- Transporting `primesOver` along a ring isomorphism of number fields intertwining base
automorphisms preserves the prime count. -/
private theorem ncard_primesOver_map_ringEquiv {L₁ L₂ : Type*} [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂] [Algebra K L₁] [Algebra K L₂]
    (τ₀ : K ≃+* K) (φ : L₁ ≃+* L₂)
    (hcomm : ∀ c : K, φ (algebraMap K L₁ c) = algebraMap K L₂ (τ₀ c))
    (p : Ideal (𝓞 K)) :
    ((Ideal.map (RingOfIntegers.mapRingEquiv τ₀) p).primesOver (𝓞 L₂)).ncard =
      (p.primesOver (𝓞 L₁)).ncard := by
  let τR : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv τ₀
  let φR : 𝓞 L₁ ≃+* 𝓞 L₂ := RingOfIntegers.mapRingEquiv φ
  have hcommR : ∀ c : 𝓞 K, φR (algebraMap (𝓞 K) (𝓞 L₁) c) =
      algebraMap (𝓞 K) (𝓞 L₂) (τR c) := fun c => by
    apply RingOfIntegers.coe_injective
    change φ (algebraMap K L₁ (c : K)) = algebraMap K L₂ (τ₀ (c : K))
    exact hcomm (c : K)
  have hcommR_symm : ∀ c : 𝓞 K, φR.symm (algebraMap (𝓞 K) (𝓞 L₂) c) =
      algebraMap (𝓞 K) (𝓞 L₁) (τR.symm c) := fun c => by
    apply φR.injective
    rw [RingEquiv.apply_symm_apply, hcommR, RingEquiv.apply_symm_apply]
  let e : p.primesOver (𝓞 L₁) ≃ (Ideal.map τR p).primesOver (𝓞 L₂) :=
    { toFun := fun ⟨Q, hQp, hQl⟩ =>
        ⟨Ideal.map φR Q, Ideal.map_isPrime_of_equiv φR, ⟨by
          ext x
          rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ τR.surjective,
            Ideal.mem_map_iff_of_surjective _ φR.surjective]
          constructor
          · rintro ⟨y, hy, rfl⟩
            refine ⟨algebraMap (𝓞 K) (𝓞 L₁) y, ?_, hcommR y⟩
            rw [← Ideal.mem_comap, ← Ideal.under_def, ← hQl.over]
            exact hy
          · rintro ⟨z, hz, hzx⟩
            have hz' : z = algebraMap (𝓞 K) (𝓞 L₁) (τR.symm x) := by
              rw [← hcommR_symm, ← hzx, RingEquiv.symm_apply_apply]
            rw [hz'] at hz
            have hx' : τR.symm x ∈ p := by
              rw [hQl.over, Ideal.under_def, Ideal.mem_comap]
              exact hz
            exact ⟨τR.symm x, hx', RingEquiv.apply_symm_apply τR x⟩⟩⟩
      invFun := fun ⟨Q, hQp, hQl⟩ =>
        ⟨Ideal.map φR.symm Q, Ideal.map_isPrime_of_equiv φR.symm, ⟨by
          ext x
          rw [Ideal.under_def, Ideal.mem_comap,
            Ideal.mem_map_iff_of_surjective _ φR.symm.surjective]
          constructor
          · intro hx
            refine ⟨algebraMap (𝓞 K) (𝓞 L₂) (τR x), ?_, ?_⟩
            · rw [← Ideal.mem_comap, ← Ideal.under_def, ← hQl.over]
              exact Ideal.mem_map_of_mem _ hx
            · rw [hcommR_symm, RingEquiv.symm_apply_apply]
          · rintro ⟨z, hz, hzx⟩
            have hz' : z = algebraMap (𝓞 K) (𝓞 L₂) (τR x) := by
              rw [← hcommR, ← hzx, RingEquiv.apply_symm_apply]
            rw [hz'] at hz
            have hmem : τR x ∈ Ideal.map τR p := by
              rw [hQl.over, Ideal.under_def, Ideal.mem_comap]
              exact hz
            obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ τR.surjective).mp hmem
            rwa [← τR.injective hyx]⟩⟩
      left_inv := fun ⟨Q, _, _⟩ => Subtype.ext (ideal_map_symm_map φR Q)
      right_inv := fun ⟨Q, _, _⟩ => Subtype.ext (ideal_map_map_symm φR Q) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr e).symm

omit [NumberField K] in
/-- `Ideal.map` along `RingOfIntegers.mapRingEquiv (RingEquiv.refl K)` is the identity on ideals. -/
private theorem ideal_map_refl (I : Ideal (𝓞 K)) :
    Ideal.map (RingOfIntegers.mapRingEquiv (RingEquiv.refl K)) I = I := by
  ext x
  rw [Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv (RingEquiv.refl K)).surjective]
  refine ⟨?_, fun hx => ⟨x, hx, RingOfIntegers.coe_injective rfl⟩⟩
  rintro ⟨y, hy, h⟩
  have hyx : y = x := Subtype.ext (congrArg Subtype.val h)
  rwa [← hyx]

/-- Every `ℚ`-automorphism of `K` preserves `(intAddMulOrder K f).toRingOfIntegers = ℤ + f 𝓞 K`. -/
private theorem mapRingEquiv_mem_intAddMulOrder (τ₀ : K ≃ₐ[ℚ] K) (f : ℕ) [NeZero f]
    {β : 𝓞 K} (hβ : β ∈ (intAddMulOrder K f).toRingOfIntegers) :
    RingOfIntegers.mapRingEquiv τ₀.toRingEquiv β ∈ (intAddMulOrder K f).toRingOfIntegers := by
  obtain ⟨a, y, rfl⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hβ
  rw [mem_toRingOfIntegers_intAddMulOrder]
  refine ⟨a, RingOfIntegers.mapRingEquiv τ₀.toRingEquiv y, ?_⟩
  simp only [map_add, map_mul, map_intCast, map_natCast]

/-- Every `ℚ`-automorphism of `K` preserves coprimality of an ideal to the conductor of `O_f`. -/
private theorem map_mem_integralIdealsPrimeTo_intAddMulOrder (hK : Module.finrank ℚ K = 2)
    (τ₀ : K ≃ₐ[ℚ] K) (f : ℕ) [NeZero f] {I : Ideal (𝓞 K)}
    (hI : I ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus) :
    Ideal.map (RingOfIntegers.mapRingEquiv τ₀.toRingEquiv) I ∈
      integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := by
  let τR : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv τ₀.toRingEquiv
  rw [NumberFieldOrder.mem_integralIdealsPrimeTo_conductorModulus_iff] at hI ⊢
  refine ⟨fun hbot => hI.1 ?_, ?_⟩
  · have h1 := congrArg (Ideal.map τR.symm) hbot
    rw [ideal_map_symm_map τR I, Ideal.map_bot] at h1
    exact h1
  · rw [conductor_intAddMulOrder hK f] at hI ⊢
    have hspan : Ideal.map τR (Ideal.span {(f : 𝓞 K)}) = Ideal.span {(f : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← hspan, ← Ideal.map_sup, hI.2]
    exact Ideal.map_top _

variable [Normal ℚ K]

private theorem sepConj_algebraMap (τ : AbsoluteGaloisGroup ℚ) (c : K) :
    sepConj σ₀ τ (algebraMap K (SeparableClosure K) c) =
      algebraMap K (SeparableClosure K) (σ₀.restrictNormalHom τ c) := by
  rw [sepConj_apply, separableClosureRingEquiv_algebraMap,
    ← AlgHom.restrictNormalHom_commutes σ₀ τ c,
    separableClosureRingEquiv_symm_apply_eq_algebraMap]

private theorem sepConj_symm_algebraMap (τ : AbsoluteGaloisGroup ℚ) (c : K) :
    (sepConj σ₀ τ).symm (algebraMap K (SeparableClosure K) c) =
      algebraMap K (SeparableClosure K) ((σ₀.restrictNormalHom τ).symm c) := by
  have h := sepConj_algebraMap σ₀ τ ((σ₀.restrictNormalHom τ).symm c)
  rw [AlgEquiv.apply_symm_apply] at h
  exact ((sepConj σ₀ τ).symm_apply_eq).mpr h.symm

private theorem conjGal_apply_eq (τ : AbsoluteGaloisGroup ℚ) (g : AbsoluteGaloisGroup K)
    (x : SeparableClosure K) :
    conjGal ℚ K σ₀ τ g x = (sepConj σ₀ τ).symm (g (sepConj σ₀ τ x)) := by
  change (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀).symm
      ⟨τ⁻¹ * (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g : AbsoluteGaloisGroup ℚ) * τ, _⟩ x = _
  rw [absoluteGaloisGroupEquivFixingSubgroup_symm_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    absoluteGaloisGroupEquivFixingSubgroup_apply]
  rfl

/-- The conjugate intermediate field `τ(L)` inside `Kˢ`, with `y ∈ conjField σ₀ τ L ↔ τ⁻¹ y ∈ L`. -/
private noncomputable def conjField (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) :
    IntermediateField K (SeparableClosure K) where
  carrier := {y | (sepConj σ₀ τ).symm y ∈ L}
  mul_mem' {a b} ha hb := by
    change (sepConj σ₀ τ).symm (a * b) ∈ L
    rw [map_mul]
    exact L.mul_mem ha hb
  one_mem' := by
    change (sepConj σ₀ τ).symm 1 ∈ L
    rw [map_one]
    exact L.one_mem
  add_mem' {a b} ha hb := by
    change (sepConj σ₀ τ).symm (a + b) ∈ L
    rw [map_add]
    exact L.add_mem ha hb
  zero_mem' := by
    change (sepConj σ₀ τ).symm 0 ∈ L
    rw [map_zero]
    exact L.zero_mem
  algebraMap_mem' c := by
    change (sepConj σ₀ τ).symm (algebraMap K (SeparableClosure K) c) ∈ L
    rw [sepConj_symm_algebraMap]
    exact L.algebraMap_mem _
  inv_mem' {a} ha := by
    change (sepConj σ₀ τ).symm a⁻¹ ∈ L
    rw [map_inv₀]
    exact L.inv_mem ha

private theorem mem_conjField_iff (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) (y : SeparableClosure K) :
    y ∈ conjField σ₀ τ L ↔ (sepConj σ₀ τ).symm y ∈ L :=
  Iff.rfl

private theorem sepConj_mem_conjField_iff (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) (x : SeparableClosure K) :
    sepConj σ₀ τ x ∈ conjField σ₀ τ L ↔ x ∈ L := by
  rw [mem_conjField_iff, AlgEquiv.symm_apply_apply]

/-- `sepConj σ₀ τ` restricts to a `ℚ`-algebra isomorphism `L ≃ₐ[ℚ] conjField σ₀ τ L`. -/
private noncomputable def conjFieldEquiv (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) :
    L ≃ₐ[ℚ] conjField σ₀ τ L where
  toFun x := ⟨sepConj σ₀ τ x.1, (sepConj_mem_conjField_iff σ₀ τ L x.1).mpr x.2⟩
  invFun y := ⟨(sepConj σ₀ τ).symm y.1, y.2⟩
  left_inv x := Subtype.ext ((sepConj σ₀ τ).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((sepConj σ₀ τ).apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' q := Subtype.ext <| by
    change sepConj σ₀ τ (algebraMap ℚ (SeparableClosure K) q) =
      algebraMap ℚ (SeparableClosure K) q
    exact (sepConj σ₀ τ).commutes q

private theorem conjFieldEquiv_algebraMap (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) (c : K) :
    conjFieldEquiv σ₀ τ L (algebraMap K L c) =
      algebraMap K (conjField σ₀ τ L) (σ₀.restrictNormalHom τ c) :=
  Subtype.ext (sepConj_algebraMap σ₀ τ c)

private theorem fixingSubgroup_conjField (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) :
    (conjField σ₀ τ L).fixingSubgroup =
      L.fixingSubgroup.comap
        (conjGal ℚ K σ₀ τ : AbsoluteGaloisGroup K →* AbsoluteGaloisGroup K) := by
  ext g
  simp only [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg x hx
    change conjGal ℚ K σ₀ τ g x = x
    rw [conjGal_apply_eq]
    have h1 := hg (sepConj σ₀ τ x) ((sepConj_mem_conjField_iff σ₀ τ L x).mpr hx)
    rw [h1, AlgEquiv.symm_apply_apply]
  · intro hg y hy
    have h1 : conjGal ℚ K σ₀ τ g ((sepConj σ₀ τ).symm y) = (sepConj σ₀ τ).symm y :=
      hg ((sepConj σ₀ τ).symm y) hy
    rw [conjGal_apply_eq, AlgEquiv.apply_symm_apply] at h1
    have h2 := congrArg (sepConj σ₀ τ) h1
    rwa [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h2

private theorem conjField_finrank (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] :
    FiniteDimensional K (conjField σ₀ τ L) ∧
      Module.finrank K (conjField σ₀ τ L) = Module.finrank K L := by
  have : FiniteDimensional ℚ L := Module.Finite.trans (R := ℚ) K L
  have hfinQ : FiniteDimensional ℚ (conjField σ₀ τ L) :=
    Module.Finite.equiv (conjFieldEquiv σ₀ τ L).toLinearEquiv
  have hfinK : FiniteDimensional K (conjField σ₀ τ L) :=
    Module.Finite.of_restrictScalars_finite ℚ K (conjField σ₀ τ L)
  have hQ : Module.finrank ℚ (conjField σ₀ τ L) = Module.finrank ℚ L :=
    (conjFieldEquiv σ₀ τ L).symm.toLinearEquiv.finrank_eq
  have h1 := Module.finrank_mul_finrank ℚ K L
  have h2 := Module.finrank_mul_finrank ℚ K (conjField σ₀ τ L)
  rw [hQ, ← h1] at h2
  exact ⟨hfinK, Nat.eq_of_mul_eq_mul_left Module.finrank_pos h2⟩

private theorem conjField_isGalois (τ : AbsoluteGaloisGroup ℚ)
    (L : IntermediateField K (SeparableClosure K)) [IsGalois K L] :
    IsGalois K (conjField σ₀ τ L) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixingSubgroup_conjField]
  exact Subgroup.Normal.comap L.fixingSubgroup_normal _

/-- The ring class field `K[f]` is invariant under every `τ ∈ G_ℚ`: `conjField σ₀ τ K[f] = K[f]`.
Proved by Chebotarev on `K[f] ⊔ τ(K[f])`: if `τ(K[f]) ≰ K[f]`, some `σ ∈ Gal(M/K[f]) \ Gal(M/τK[f])`
is realized as Frobenius at a prime `v ∤ f`, so `v` splits in `K[f]`, hence `v = (β)` with
`β ∈ O_f`, hence `τ₀⁻¹(v) = (τ₀⁻¹(β))` splits in `K[f]`, hence `v` splits in `τ(K[f])`, forcing
`σ ∈ Gal(M/τ(K[f]))`. -/
private theorem conjField_ringClassFieldOf_eq (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] (τ : AbsoluteGaloisGroup ℚ) :
    conjField σ₀ τ (ringClassFieldOf K f) = ringClassFieldOf K f := by
  let L := ringClassFieldOf K f
  let L' := conjField σ₀ τ L
  have ⟨hfinL', hrankL'⟩ := conjField_finrank σ₀ τ L
  have : NumberField L' := NumberField.of_module_finite K L'
  have : IsGalois K L' := conjField_isGalois σ₀ τ L
  -- First prove `L' ≤ L`, then use equal degrees over `K` to conclude `L' = L`.
  suffices hle : L' ≤ L by
    refine le_antisymm hle ?_
    have htop : (L'.comap L.val : IntermediateField K L).toSubmodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      let e : L' ≃ₐ[K] (L'.comap L.val : IntermediateField K L) :=
        { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      change Module.finrank K (L'.comap L.val : IntermediateField K L) = Module.finrank K L
      rw [← e.toLinearEquiv.finrank_eq, hrankL']
    intro x hx
    have hmem : (⟨x, hx⟩ : L) ∈ (L'.comap L.val : IntermediateField K L).toSubmodule := by
      rw [htop]; trivial
    exact hmem
  by_contra hnotle
  let M : IntermediateField K (SeparableClosure K) := L ⊔ L'
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_sup L L'
  have : NumberField M := NumberField.of_module_finite K M
  have : IsGalois K M := by
    rw [← InfiniteGalois.normal_iff_isGalois, IntermediateField.fixingSubgroup_sup]
    exact Subgroup.normal_inf_normal L.fixingSubgroup L'.fixingSubgroup
  let LM : IntermediateField K M := L.comap M.val
  let L'M : IntermediateField K M := L'.comap M.val
  have hLM_not : ¬ LM.fixingSubgroup ≤ L'M.fixingSubgroup := by
    intro hsub
    have hsub' : L'M ≤ LM := by
      rw [← IsGalois.fixedField_fixingSubgroup L'M, ← IsGalois.fixedField_fixingSubgroup LM]
      exact IntermediateField.fixedField_antitone hsub
    apply hnotle
    intro x hx
    have hxM : x ∈ M := (le_sup_right : L' ≤ M) hx
    have hxL'M : (⟨x, hxM⟩ : M) ∈ L'M := hx
    exact hsub' hxL'M
  rw [IsConcreteLE.not_le_iff_exists] at hLM_not
  obtain ⟨σ, hσL, hσL'⟩ := hLM_not
  -- By Chebotarev on `M/K`, choose a prime `v ∤ f` whose Frobenius class in `M` is `[σ]`.
  let S : Finset (HeightOneSpectrum (𝓞 K)) := (intAddMulOrder K f).conductorModulus.support
  obtain ⟨v, hvFrob, hvS⟩ :=
    ((Chebotarev.infinite_frobeniusPrimeSet K M (ConjClasses.mk σ)).sdiff S.finite_toSet).nonempty
  obtain ⟨⟨Q, hQp, hQl⟩, hσQ⟩ :=
    Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hvFrob
  have : Q.IsPrime := hQp
  have : Q.LiesOver v.asIdeal := hQl
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hvFrob Q
  -- Since `σ ∈ LM.fixingSubgroup` and `LM/K` is normal, `v` splits completely in `LM ≃ L`.
  have hv_split_LM : (v.asIdeal.primesOver (𝓞 LM)).ncard = Module.finrank K LM := by
    rw [Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le]
    intro Q' hQ'
    have : Q'.IsPrime := hQ'.1
    have : Q'.LiesOver v.asIdeal := hQ'.2
    have : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
      Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hvFrob Q'
    obtain ⟨γ, hγ⟩ :=
      Chebotarev.exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk hvFrob Q'
    rw [← Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q' hγ, Subgroup.zpowers_le]
    have hnorm : LM.fixingSubgroup.Normal := by
      have : Normal K LM := by
        let eL : L ≃ₐ[K] LM :=
          { toFun := fun x => ⟨⟨x.1, (le_sup_left : L ≤ M) x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl
            commutes' := fun _ => rfl }
        exact Normal.of_algEquiv eL
      exact LM.fixingSubgroup_normal
    exact hnorm.conj_mem σ hσL γ
  let eL : L ≃ₐ[K] LM :=
    { toFun := fun x => ⟨⟨x.1, (le_sup_left : L ≤ M) x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hv_split_L : (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L := by
    have h1 := ncard_primesOver_map_ringEquiv (RingEquiv.refl K) eL.toRingEquiv
      (fun c => eL.commutes c) v.asIdeal
    rw [ideal_map_refl] at h1
    rw [← h1, hv_split_LM, eL.toLinearEquiv.finrank_eq]
  -- Since `v ∤ f` splits in `L = K[f]`, `v = (β)` with `β ∈ O_f`.
  have hv_primeTo : v.asIdeal ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := by
    rw [NumberFieldArithmetic.mem_integralIdealsAway_iff]
    refine ⟨v.ne_bot, fun q hq hdvd => ?_⟩
    have hqv : q = v := HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
    exact hvS (hqv ▸ hq)
  let Jv : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := ⟨v.asIdeal, hv_primeTo⟩
  have : (Jv : Ideal (𝓞 K)).IsMaximal := v.isMaximal
  obtain ⟨β, hβ, hvβ⟩ :=
    (ncard_primesOver_ringClassField_eq_finrank_iff (intAddMulOrder K f) Jv).mp hv_split_L
  change v.asIdeal = Ideal.span {β} at hvβ
  -- Apply `τ₀⁻¹` to get `τ₀⁻¹(v) = (τ₀⁻¹(β))` with `τ₀⁻¹(β) ∈ O_f`, so `τ₀⁻¹(v)` splits in `L`.
  let τ₀ : K ≃ₐ[ℚ] K := σ₀.restrictNormalHom τ
  let τR : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv τ₀.toRingEquiv
  have hv'_primeTo :
      Ideal.map τR.symm v.asIdeal ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
    map_mem_integralIdealsPrimeTo_intAddMulOrder hK τ₀.symm f hv_primeTo
  let Jv' : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
    ⟨Ideal.map τR.symm v.asIdeal, hv'_primeTo⟩
  have : (Jv' : Ideal (𝓞 K)).IsMaximal := Ideal.map_isMaximal_of_equiv τR.symm
  have hv'_split_L :
      ((Jv' : Ideal (𝓞 K)).primesOver (𝓞 L)).ncard = Module.finrank K L := by
    refine (ncard_primesOver_ringClassField_eq_finrank_iff (intAddMulOrder K f) Jv').mpr ?_
    refine ⟨τR.symm β, mapRingEquiv_mem_intAddMulOrder τ₀.symm f hβ, ?_⟩
    change Ideal.map τR.symm v.asIdeal = Ideal.span {τR.symm β}
    rw [hvβ, Ideal.map_span, Set.image_singleton]
  -- Transport complete splitting along `conjFieldEquiv : L ≃ₐ[ℚ] L'`: `v` splits in `L'`.
  have hv_split_L' : (v.asIdeal.primesOver (𝓞 L')).ncard = Module.finrank K L' := by
    have h1 := ncard_primesOver_map_ringEquiv τ₀.toRingEquiv (conjFieldEquiv σ₀ τ L).toRingEquiv
      (fun c => conjFieldEquiv_algebraMap σ₀ τ L c) (Jv' : Ideal (𝓞 K))
    change ((Ideal.map τR (Ideal.map τR.symm v.asIdeal)).primesOver (𝓞 L')).ncard =
      ((Jv' : Ideal (𝓞 K)).primesOver (𝓞 L)).ncard at h1
    rw [ideal_map_map_symm τR v.asIdeal] at h1
    rw [h1, hv'_split_L, hrankL']
  -- Hence `v` splits completely in `L'M`, forcing `σ ∈ L'M.fixingSubgroup`, contradiction.
  let eL' : L' ≃ₐ[K] L'M :=
    { toFun := fun x => ⟨⟨x.1, (le_sup_right : L' ≤ M) x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hv_split_L'M : (v.asIdeal.primesOver (𝓞 L'M)).ncard = Module.finrank K L'M := by
    have h1 := ncard_primesOver_map_ringEquiv (RingEquiv.refl K) eL'.toRingEquiv
      (fun c => eL'.commutes c) v.asIdeal
    rw [ideal_map_refl] at h1
    rw [h1, hv_split_L', eL'.toLinearEquiv.finrank_eq]
  exact hσL' ((Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le v.asIdeal L'M).1
    hv_split_L'M Q ⟨hQp, hQl⟩ hσQ.mem_stabilizer)

/-- **`K[f]/ℚ` is Galois**: conjugation by any `τ ∈ G_ℚ` normalises
`(ringClassFieldOf K f).fixingSubgroup`. -/
theorem conjGal_mem_fixingSubgroup_ringClassFieldOf (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] (τ : AbsoluteGaloisGroup ℚ) {g : AbsoluteGaloisGroup K}
    (hg : g ∈ (ringClassFieldOf K f).fixingSubgroup) :
    conjGal ℚ K σ₀ τ g ∈ (ringClassFieldOf K f).fixingSubgroup := by
  have h1 : g ∈ (conjField σ₀ τ (ringClassFieldOf K f)).fixingSubgroup := by
    rwa [conjField_ringClassFieldOf_eq σ₀ hK f τ]
  rw [fixingSubgroup_conjField, Subgroup.mem_comap] at h1
  exact h1

/-- **Generalized dihedrality of `ringClassFieldOf K f`**: if `τ ∈ G_ℚ \ G_K`, then conjugation by
`τ` acts as inversion `σ ↦ σ⁻¹` on `Gal(K[f]/K)`. -/
theorem res_conjGal_ringClassFieldOf (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] {τ : AbsoluteGaloisGroup ℚ} (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (h : AbsoluteGaloisGroup K) :
    AlgEquiv.restrictNormalHom (ringClassFieldOf K f) (conjGal ℚ K σ₀ τ h) =
      (AlgEquiv.restrictNormalHom (ringClassFieldOf K f) h)⁻¹ := by
  let L := ringClassFieldOf K f
  have hinv : conjField σ₀ τ L = L := conjField_ringClassFieldOf_eq σ₀ hK f τ
  let τL : L ≃ₐ[ℚ] L :=
    (conjFieldEquiv σ₀ τ L).trans ((IntermediateField.equivOfEq hinv).restrictScalars ℚ)
  let τ₀ : K ≃ₐ[ℚ] K := σ₀.restrictNormalHom τ
  have hτL_coe : ∀ x : L, (τL x : SeparableClosure K) = sepConj σ₀ τ (x : SeparableClosure K) :=
    fun _ => rfl
  have hτL_symm_coe : ∀ x : L,
      (τL.symm x : SeparableClosure K) = (sepConj σ₀ τ).symm (x : SeparableClosure K) :=
    fun _ => rfl
  have hτL_alg : ∀ c : K, τL (algebraMap K L c) = algebraMap K L (τ₀ c) := fun c =>
    Subtype.ext (sepConj_algebraMap σ₀ τ c)
  have hτL_symm_alg : ∀ c : K, τL.symm (algebraMap K L c) = algebraMap K L (τ₀.symm c) := fun c =>
    Subtype.ext (sepConj_symm_algebraMap σ₀ τ c)
  -- Conjugation by `τL` as a group endomorphism of `Gal(L/K)`.
  let conjL : Gal(L/K) →* Gal(L/K) :=
    { toFun := fun σ =>
        AlgEquiv.ofRingEquiv (R := K)
          (f := τL.toRingEquiv.trans (σ.toRingEquiv.trans τL.symm.toRingEquiv))
          (fun c => by
            simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hτL_alg,
              AlgEquiv.commutes, hτL_symm_alg, AlgEquiv.symm_apply_apply])
      map_one' := AlgEquiv.ext fun x => by
        change τL.symm (τL x) = x
        exact τL.symm_apply_apply x
      map_mul' := fun σ₁ σ₂ => AlgEquiv.ext fun x => by
        change τL.symm (σ₁ (σ₂ (τL x))) = τL.symm (σ₁ (τL (τL.symm (σ₂ (τL x)))))
        rw [τL.apply_symm_apply] }
  have hres_conj : ∀ g : AbsoluteGaloisGroup K,
      AlgEquiv.restrictNormalHom L (conjGal ℚ K σ₀ τ g) =
        conjL (AlgEquiv.restrictNormalHom L g) := fun g => by
    apply AlgEquiv.ext
    intro x
    apply L.val.injective
    have hLHS : L.val (AlgEquiv.restrictNormalHom L (conjGal ℚ K σ₀ τ g) x) =
        conjGal ℚ K σ₀ τ g x.1 := AlgEquiv.restrictNormal_commutes (conjGal ℚ K σ₀ τ g) L x
    have hRHS : L.val (conjL (AlgEquiv.restrictNormalHom L g) x) =
        (sepConj σ₀ τ).symm (L.val (AlgEquiv.restrictNormalHom L g (τL x))) := rfl
    change L.val _ = L.val _
    rw [hLHS, hRHS, conjGal_apply_eq]
    exact congrArg (sepConj σ₀ τ).symm (AlgEquiv.restrictNormal_commutes g L (τL x)).symm
  rw [hres_conj h]
  -- Compare `conjL` and `inv` on the abelian group `Gal(L/K)` via Frobenius generation outside `f`.
  let H : Subgroup Gal(L/K) :=
    { carrier := {σ | conjL σ = σ⁻¹}
      one_mem' := by change conjL 1 = 1⁻¹; rw [map_one, inv_one]
      mul_mem' := fun {a b} ha hb => by
        change conjL (a * b) = (a * b)⁻¹
        rw [map_mul, ha, hb, mul_inv_rev, (algEquiv_commute_of_isAbelianGalois b⁻¹ a⁻¹).eq]
      inv_mem' := fun {a} ha => by
        change conjL a⁻¹ = (a⁻¹)⁻¹
        rw [map_inv, ha] }
  suffices htop : H = ⊤ by
    have hmem : AlgEquiv.restrictNormalHom L h ∈ H := htop ▸ Subgroup.mem_top _
    exact hmem
  -- Identify `τ₀.symm` with `quadraticConj` from a quadratic presentation `K = ℚ(√d)`.
  obtain ⟨θ, d, hmin, hgen, _⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hτ₀_ne : τ₀ ≠ 1 := by
    intro h1
    apply hτ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    have hx := AlgHom.restrictNormalHom_commutes σ₀ τ x
    change σ₀ (τ₀ x) = τ (σ₀ x) at hx
    rw [h1, AlgEquiv.one_apply] at hx
    exact hx.symm
  have hcard_K : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
    have : IsGalois ℚ K := ⟨⟩
    rw [IsGalois.card_aut_eq_finrank, hK]
  have hτ₀_eq : τ₀.symm = NumberField.quadraticConj hmin hgen := by
    let : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
    let : DecidableEq (K ≃ₐ[ℚ] K) := Classical.decEq _
    have hpair : ({1, NumberField.quadraticConj hmin hgen} : Finset (K ≃ₐ[ℚ] K)) =
        Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair (NumberField.quadraticConj_ne_one hmin hgen).symm,
        ← Nat.card_eq_fintype_card, hcard_K]
    have hmem : τ₀.symm ∈ ({1, NumberField.quadraticConj hmin hgen} : Finset (K ≃ₐ[ℚ] K)) :=
      hpair ▸ Finset.mem_univ _
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    refine hmem.resolve_left fun h1 => hτ₀_ne ?_
    have h1' := congrArg AlgEquiv.symm h1
    exact (by simpa using h1' : τ₀ = AlgEquiv.symm 1).trans (AlgEquiv.ext fun _ => rfl)
  -- Apply `closure_isArithFrobAt_eq_top` away from the primes dividing `f`.
  let S : Finset (HeightOneSpectrum (𝓞 K)) := (intAddMulOrder K f).conductorModulus.support
  have : Group.IsSolvable Gal(L/K) :=
    Group.isSolvable_of_surjective (f := (AbelianGal.mulEquiv K L).toMonoidHom)
      (AbelianGal.mulEquiv K L).surjective
  rw [eq_top_iff, ← closure_isArithFrobAt_eq_top (K := K) (L := L) S, Subgroup.closure_le]
  rintro σ ⟨v, hvS, ⟨Q, hQl⟩, hσQ⟩
  have hv_ndvd : ¬ v.asIdeal ∣ Ideal.span {(f : 𝓞 K)} := by
    intro hdvd
    apply hvS
    rw [Modulus.mem_support_iff, conductorModulus_finitePart, conductor_intAddMulOrder hK f]
    exact hdvd
  have : Q.asIdeal.LiesOver v.asIdeal := hQl
  have : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal :=
    isUnramifiedAt_ringClassFieldOf hK f hv_ndvd Q.asIdeal
  -- Transport `Q` and `v` along `τL.symm` and `τ₀.symm`.
  let τLR : 𝓞 L ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv τL.toRingEquiv
  let τ₀R : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv τ₀.toRingEquiv
  let Q' : Ideal (𝓞 L) := Ideal.map τLR.symm Q.asIdeal
  let v' : Ideal (𝓞 K) := Ideal.map τ₀R.symm v.asIdeal
  have : Q'.IsPrime := Ideal.map_isPrime_of_equiv τLR.symm
  have hcommR : ∀ c : 𝓞 K, τLR (algebraMap (𝓞 K) (𝓞 L) c) =
      algebraMap (𝓞 K) (𝓞 L) (τ₀R c) := fun c => by
    apply RingOfIntegers.coe_injective
    change τL (algebraMap K L (c : K)) = algebraMap K L (τ₀ (c : K))
    exact hτL_alg (c : K)
  have hcommR_symm : ∀ c : 𝓞 K, τLR.symm (algebraMap (𝓞 K) (𝓞 L) c) =
      algebraMap (𝓞 K) (𝓞 L) (τ₀R.symm c) := fun c => by
    apply RingOfIntegers.coe_injective
    change τL.symm (algebraMap K L (c : K)) = algebraMap K L (τ₀.symm (c : K))
    exact hτL_symm_alg (c : K)
  have hQ'_lies : Q'.LiesOver v' := ⟨by
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ τLR.symm.surjective]
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ τ₀R.symm.surjective).mp hx
      refine ⟨algebraMap (𝓞 K) (𝓞 L) y, ?_, hcommR_symm y⟩
      rw [← Ideal.mem_comap, ← Ideal.under_def, ← hQl.over]
      exact hy
    · rintro ⟨z, hz, hzx⟩
      have hz' : z = algebraMap (𝓞 K) (𝓞 L) (τ₀R x) := by
        rw [← hcommR, ← hzx, RingEquiv.apply_symm_apply]
      rw [hz'] at hz
      have hx' : τ₀R x ∈ v.asIdeal := by
        rw [hQl.over, Ideal.under_def, Ideal.mem_comap]
        exact hz
      exact (Ideal.mem_map_iff_of_surjective _ τ₀R.symm.surjective).mpr
        ⟨τ₀R x, hx', RingEquiv.symm_apply_apply τ₀R x⟩⟩
  have : Q'.LiesOver v' := hQ'_lies
  -- `conjL σ` is an arithmetic Frobenius at `Q'`.
  have hcard_eq : Nat.card (𝓞 K ⧸ Q'.under (𝓞 K)) = Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
    rw [← hQ'_lies.over, ← hQl.over]
    let eQ : (𝓞 K ⧸ v.asIdeal) ≃+* (𝓞 K ⧸ v') :=
      Ideal.quotientEquiv v.asIdeal v' τ₀R.symm rfl
    exact (Nat.card_congr eQ.toEquiv).symm
  have hconj_frob : IsArithFrobAt (𝓞 K) (conjL σ) Q' := by
    intro x
    rw [MulSemiringAction.toAlgHom_apply, hcard_eq]
    have hmemQ := hσQ (τLR x)
    rw [MulSemiringAction.toAlgHom_apply] at hmemQ
    have hsmul : τLR.symm (σ • τLR x) = conjL σ • x := by
      apply RingOfIntegers.coe_injective
      change τL.symm (σ (τL (x : L))) = (conjL σ) (x : L)
      rfl
    have hmap : τLR.symm (σ • τLR x - τLR x ^ Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K))) ∈ Q' :=
      Ideal.mem_map_of_mem _ hmemQ
    simpa only [map_sub, map_pow, hsmul, RingEquiv.symm_apply_apply] using hmap
  -- Both `v` and `v'` are coprime to `f`, so `ringClassArtinEquiv` evaluates both Frobenii.
  have hv_pt : v.asIdeal ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := by
    rw [NumberFieldArithmetic.mem_integralIdealsAway_iff]
    refine ⟨v.ne_bot, fun q hq hdvd => ?_⟩
    have hqv : q = v := HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
    exact hvS (hqv ▸ hq)
  have hv'_pt : v' ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
    map_mem_integralIdealsPrimeTo_intAddMulOrder hK τ₀.symm f hv_pt
  let Jv : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := ⟨v.asIdeal, hv_pt⟩
  let Jv' : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := ⟨v', hv'_pt⟩
  have hv'_ne : v' ≠ ⊥ :=
    ((intAddMulOrder K f).mem_integralIdealsPrimeTo_conductorModulus_iff.mp hv'_pt).1
  let v'_spec : HeightOneSpectrum (𝓞 K) := ⟨v', Ideal.map_isPrime_of_equiv τ₀R.symm, hv'_ne⟩
  have hv'_ndvd : ¬ v'_spec.asIdeal ∣ Ideal.span {(f : 𝓞 K)} := by
    intro hdvd
    have hcop := ((intAddMulOrder K f).mem_integralIdealsPrimeTo_conductorModulus_iff.mp hv'_pt).2
    rw [conductor_intAddMulOrder hK f] at hcop
    have hle : Ideal.span {(f : 𝓞 K)} ≤ v' := Ideal.dvd_iff_le.mp hdvd
    have htop : v' = ⊤ := by rw [← sup_eq_left.mpr hle]; exact hcop
    exact v'_spec.isPrime.ne_top htop
  have : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
    isUnramifiedAt_ringClassFieldOf hK f hv'_ndvd Q'
  have hσ_eq : σ = ringClassArtinEquiv (intAddMulOrder K f) ((intAddMulOrder K f).picClass Jv) :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσQ
      (isArithFrobAt_ringClassArtinEquiv_picClass (intAddMulOrder K f) Jv Q.asIdeal)
  have hconj_eq : conjL σ =
      ringClassArtinEquiv (intAddMulOrder K f) ((intAddMulOrder K f).picClass Jv') :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hconj_frob
      (isArithFrobAt_ringClassArtinEquiv_picClass (intAddMulOrder K f) Jv' Q')
  -- `v · v' = (N(v))` is generated by a rational integer `∈ O_f`, so `[v] · [v'] = 1` in `Pic O_f`.
  have hmul_eq : (Jv * Jv' : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus).1 =
      Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.relNorm ℤ v.asIdeal) := by
    change v.asIdeal * Ideal.map τ₀R.symm v.asIdeal = _
    have hτR_eq : τ₀R.symm = NumberField.ringOfIntegersQuadraticConj hmin hgen := by
      ext x
      change τ₀.symm (x : K) = NumberField.quadraticConj hmin hgen (x : K)
      rw [hτ₀_eq]
    rw [hτR_eq]
    exact NumberField.mul_map_ringOfIntegersQuadraticConj_eq_map_relNorm hmin hgen v.asIdeal
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal (Ideal.relNorm ℤ v.asIdeal)).principal
  have hpic_one : (intAddMulOrder K f).picClass (Jv * Jv') = 1 := by
    rw [NumberFieldOrder.picClass_eq_one_iff]
    refine ⟨(n : 𝓞 K), mem_toRingOfIntegers_intAddMulOrder.mpr ⟨n, 0, by simp⟩, ?_⟩
    rw [hmul_eq, hn, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton,
      algebraMap_int_eq, eq_intCast]
  rw [map_mul] at hpic_one
  change conjL σ = σ⁻¹
  rw [hconj_eq, hσ_eq, ← map_inv, eq_inv_of_mul_eq_one_right hpic_one]

/-- **Generalized dihedrality on `abelianGaloisLevel`**: directly supplies `HeegnerConj.res_conjGal`
for every ring class field `ringClassFieldOf K f`. -/
theorem abelianGaloisLevel_res_conjGal_ringClassFieldOf (hK : Module.finrank ℚ K = 2)
    (W : WeierstrassCurve K) (f : ℕ) [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    {τ : AbsoluteGaloisGroup ℚ} (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (h : AbsoluteGaloisGroup K) :
    (abelianGaloisLevel W (ringClassFieldOf K f)).res (conjGal ℚ K σ₀ τ h) =
      ((abelianGaloisLevel W (ringClassFieldOf K f)).res h)⁻¹ := by
  apply AbelianGal.ext
  exact res_conjGal_ringClassFieldOf σ₀ hK f hτ h

end RingClassDihedral

/-! ### Section 2: Compatible projections and tower generators on `K[s]` -/

section AbelianProj

variable {K : Type*} [Field K]

/-- Canonical restriction homomorphism `AbelianGal K L₂ →* AbelianGal K L₁` for finite abelian
intermediate fields `L₁ ≤ L₂` of `Kˢ/K`. -/
noncomputable def abelianGalProj {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂) :
    AbelianGal K L₂ →* AbelianGal K L₁ :=
  (AbelianGal.mulEquiv K L₁).symm.toMonoidHom.comp
    ((IntermediateField.inclusion hle).restrictNormalHom.comp
      (AbelianGal.mulEquiv K L₂).toMonoidHom)

theorem abelianGalProj_res (W : WeierstrassCurve K)
    {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [DecidableEq L₁] [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [DecidableEq L₂] [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂)
    (g : AbsoluteGaloisGroup K) :
    abelianGalProj hle ((abelianGaloisLevel W L₂).res g) = (abelianGaloisLevel W L₁).res g := by
  apply AbelianGal.ext
  change (IntermediateField.inclusion hle).restrictNormalHom (AlgEquiv.restrictNormalHom L₂ g) =
    AlgEquiv.restrictNormalHom L₁ g
  apply AlgEquiv.ext
  intro x
  apply L₁.val.injective
  have h1 : L₂.val (IntermediateField.inclusion hle
      ((IntermediateField.inclusion hle).restrictNormalHom (AlgEquiv.restrictNormalHom L₂ g) x)) =
      L₂.val ((AlgEquiv.restrictNormalHom L₂ g) (IntermediateField.inclusion hle x)) :=
    congrArg L₂.val (AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle) _ x)
  have h2 := AlgEquiv.restrictNormal_commutes g L₂ (IntermediateField.inclusion hle x)
  have h3 := AlgEquiv.restrictNormal_commutes g L₁ x
  exact h1.trans (h2.trans h3.symm)

theorem abelianGalProj_restrictNormalHom {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂)
    (g : AbsoluteGaloisGroup K) :
    abelianGalProj hle ((AbelianGal.mulEquiv K L₂).symm (AlgEquiv.restrictNormalHom L₂ g)) =
      (AbelianGal.mulEquiv K L₁).symm (AlgEquiv.restrictNormalHom L₁ g) := by
  classical
  let W : WeierstrassCurve K := ⟨0, 0, 0, 0, 0⟩
  exact abelianGalProj_res W hle g

theorem abelianGalProj_comp {L₁ L₂ L₃ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [FiniteDimensional K L₂] [IsAbelianGalois K L₂]
    [FiniteDimensional K L₃] [IsAbelianGalois K L₃]
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (σ : AbelianGal K L₃) :
    abelianGalProj h₁₂ (abelianGalProj h₂₃ σ) = abelianGalProj (h₁₂.trans h₂₃) σ := by
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L₃)
    (SeparableClosure K) σ.val
  have hσ : σ = (AbelianGal.mulEquiv K L₃).symm (AlgEquiv.restrictNormalHom L₃ g) :=
    AbelianGal.ext hg.symm
  rw [hσ, abelianGalProj_restrictNormalHom, abelianGalProj_restrictNormalHom,
    abelianGalProj_restrictNormalHom]

theorem abelianGalProj_refl {L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L] [IsAbelianGalois K L] (σ : AbelianGal K L) :
    abelianGalProj (le_refl L) σ = σ := by
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L)
    (SeparableClosure K) σ.val
  have hσ : σ = (AbelianGal.mulEquiv K L).symm (AlgEquiv.restrictNormalHom L g) :=
    AbelianGal.ext hg.symm
  rw [hσ, abelianGalProj_restrictNormalHom]

theorem abelianGalProj_surjective {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂) :
    Function.Surjective (abelianGalProj hle) := by
  intro σ₁
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L₁)
    (SeparableClosure K) σ₁.val
  refine ⟨(AbelianGal.mulEquiv K L₂).symm (AlgEquiv.restrictNormalHom L₂ g), ?_⟩
  rw [abelianGalProj_restrictNormalHom]
  exact AbelianGal.ext hg

theorem mem_ker_abelianGalProj_iff {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂) (σ : AbelianGal K L₂) :
    σ ∈ (abelianGalProj hle).ker ↔ σ.val ∈ (L₁.comap L₂.val).fixingSubgroup := by
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    have h1 : (IntermediateField.inclusion hle).restrictNormalHom σ.val = 1 :=
      congrArg AbelianGal.val h
    have h2 := AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle) σ.val ⟨y.1, hy⟩
    rw [h1, AlgEquiv.one_apply] at h2
    exact h2.symm
  · intro h
    apply AbelianGal.ext
    apply AlgEquiv.ext
    intro x
    apply (IntermediateField.inclusion hle).injective
    change IntermediateField.inclusion hle
        ((IntermediateField.inclusion hle).restrictNormalHom σ.val x) =
      IntermediateField.inclusion hle x
    rw [AlgHom.restrictNormalHom_commutes]
    exact h (IntermediateField.inclusion hle x) x.2

/-- The kernel of `abelianGalProj hle` is isomorphic to the fixing subgroup of `L₁` in
`Gal(L₂/K)`. -/
noncomputable def kerAbelianGalProjEquiv {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂) :
    (abelianGalProj hle).ker ≃* (L₁.comap L₂.val).fixingSubgroup where
  toFun σ := ⟨σ.1.val, (mem_ker_abelianGalProj_iff hle σ.1).mp σ.2⟩
  invFun τ := ⟨⟨τ.1⟩, (mem_ker_abelianGalProj_iff hle ⟨τ.1⟩).mpr τ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end AbelianProj

section RingClassTowerGenerators

variable {K : Type} [Field K] [NumberField K]

/-- Generic `finrank_mul_finrank` helper avoiding subtype-`SMul` loops on intermediate fields. -/
private theorem finrank_mul_finrank_intermediate {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (E : IntermediateField F L) :
    Module.finrank F E * Module.finrank E L = Module.finrank F L := by
  have : IsScalarTower F E L := E.isScalarTower_mid'
  exact Module.finrank_mul_finrank F E L

omit [NumberField K] in
/-- Equal intermediate fields `L₁ = L₂` have equal relative degree over any subfield `L₀ ≤ L₁`. -/
theorem finrank_comap_of_eq {L₀ L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L₀] [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    (h : L₁ = L₂) (hle : L₀ ≤ L₁) :
    Module.finrank (L₀.comap L₂.val) L₂ = Module.finrank (L₀.comap L₁.val) L₁ := by
  have hle₂ : L₀ ≤ L₂ := h ▸ hle
  let e : L₁ ≃ₐ[K] L₂ := IntermediateField.equivOfEq h
  let f1 : L₀ ≃ₐ[K] (L₀.comap L₁.val : IntermediateField K L₁) :=
    { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let f2 : L₀ ≃ₐ[K] (L₀.comap L₂.val : IntermediateField K L₂) :=
    { toFun := fun x => ⟨⟨x.1, hle₂ x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have h1 := finrank_mul_finrank_intermediate (L₀.comap L₁.val)
  have h2 := finrank_mul_finrank_intermediate (L₀.comap L₂.val)
  rw [f1.symm.toLinearEquiv.finrank_eq] at h1
  rw [f2.symm.toLinearEquiv.finrank_eq, ← e.toLinearEquiv.finrank_eq, ← h1] at h2
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h2

/-- Helper: `ringClassFieldOf K f₁ = ringClassFieldOf K f₂` when `f₁ = f₂`. -/
theorem ringClassFieldOf_congr {f₁ f₂ : ℕ} [NeZero f₁] [NeZero f₂] (h : f₁ = f₂) :
    ringClassFieldOf K f₁ = ringClassFieldOf K f₂ := by
  subst h; rfl

variable {ι : Type*}

/-- Conductor `∏ q ∈ s, prim q` attached to a finite set `s` of Kolyvagin primes. -/
def conductorOf (prim : ι → ℕ) (s : Finset ι) : ℕ :=
  ∏ q ∈ s, prim q

instance conductorOf_neZero {prim : ι → ℕ} [∀ q, NeZero (prim q)] (s : Finset ι) :
    NeZero (conductorOf prim s) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun q _ => NeZero.ne (prim q)⟩

@[simp]
theorem conductorOf_empty (prim : ι → ℕ) : conductorOf prim ∅ = 1 :=
  Finset.prod_empty

@[simp]
theorem conductorOf_singleton (prim : ι → ℕ) (q : ι) : conductorOf prim {q} = prim q :=
  Finset.prod_singleton _ _

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem conductorOf_dvd_of_subset (prim : ι → ℕ) {s t : Finset ι} (hts : t ⊆ s) :
    conductorOf prim t ∣ conductorOf prim s :=
  Finset.prod_dvd_prod_of_subset t s prim hts

theorem conductorOf_eq_erase_mul (prim : ι → ℕ) {s : Finset ι} {q : ι} (hq : q ∈ s) :
    conductorOf prim s = conductorOf prim (s.erase q) * prim q :=
  (Finset.prod_erase_mul s prim hq).symm

theorem not_dvd_conductorOf_erase {prim : ι → ℕ} (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (s : Finset ι) (q : ι) :
    ¬ prim q ∣ conductorOf prim (s.erase q) := by
  suffices ∀ t : Finset ι, q ∉ t → ¬ prim q ∣ ∏ x ∈ t, prim x from
    this (s.erase q) (Finset.notMem_erase q s)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ hdvd
    rw [Finset.prod_empty] at hdvd
    exact (hprime q).not_dvd_one hdvd
  | @insert a t ha ih =>
    intro hq hdvd
    rw [Finset.prod_insert ha] at hdvd
    rcases (hprime q).dvd_mul.mp hdvd with hqa | hqt
    · have hne : q ≠ a := fun h => hq (h ▸ Finset.mem_insert_self a t)
      exact hne (hinj ((Nat.prime_dvd_prime_iff_eq (hprime q) (hprime a)).mp hqa))
    · exact ih (fun h => hq (Finset.mem_insert_of_mem h)) hqt

/-- **Disjointness of Kolyvagin layers**: for `q ∈ s`, `K[{q}] ⊓ K[s \ q] = K[∅]`, because
`K[{q}]/K[∅]` is totally ramified at `q` while `K[s \ q]` is unramified at `q`. -/
theorem ringClassFieldOf_inf_erase_eq_one (hK : Module.finrank ℚ K = 2)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q : ι} :
    ringClassFieldOf K (conductorOf prim {q}) ⊓ ringClassFieldOf K (conductorOf prim (s.erase q)) =
      ringClassFieldOf K (conductorOf prim ∅) := by
  let Lq := ringClassFieldOf K (conductorOf prim {q})
  let Lr := ringClassFieldOf K (conductorOf prim (s.erase q))
  refine le_antisymm ?_ (le_inf (ringClassFieldOf_le hK (one_dvd _))
    (ringClassFieldOf_le hK (one_dvd _)))
  -- Transport total ramification from `L1q = ringClassFieldOf K (1 * prim q)` to `Lq`.
  have h1q : (1 : ℕ) * prim q = conductorOf prim {q} := by simp
  let L1q := ringClassFieldOf K (1 * prim q)
  have hLq_eq : L1q = Lq := ringClassFieldOf_congr h1q
  let v := place q
  obtain ⟨Q, hQmax, hQlies⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (R := 𝓞 K) (S := 𝓞 L1q) v.asIdeal (fun x hx => by
      have h0 : x = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L1q)
        (by simpa [RingHom.mem_ker] using hx)
      rw [h0]; exact v.asIdeal.zero_mem)
  have hQne : Q ≠ ⊥ := fun hbot => v.ne_bot <| by
    have h1 : Q.under (𝓞 K) = v.asIdeal := hQlies
    rw [hbot, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L1q))] at h1
    exact h1.symm
  let w : HeightOneSpectrum (𝓞 L1q) := ⟨Q, hQmax.isPrime, hQne⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hQlies.symm⟩
  have hI_eq : w.asIdeal.inertia Gal(L1q/K) =
      ((ringClassFieldOf K 1).comap L1q.val).fixingSubgroup :=
    inertia_ringClassFieldOf_mul_eq hK 1 (hprime q) (Nat.Prime.not_dvd_one (hprime q)) (hplace q) w
  -- Pass to the finite Galois compositum `M = L1q ⊔ Lr` to transfer unramifiedness cleanly to `I`.
  let M : IntermediateField K (SeparableClosure K) := L1q ⊔ Lr
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_sup L1q Lr
  have : NumberField M := NumberField.of_module_finite K M
  have : IsGalois K M := by
    rw [← InfiniteGalois.normal_iff_isGalois, IntermediateField.fixingSubgroup_sup]
    exact Subgroup.normal_inf_normal L1q.fixingSubgroup Lr.fixingSubgroup
  let LrM : IntermediateField K M := Lr.comap M.val
  let IM : IntermediateField K M := (Lq ⊓ Lr).comap M.val
  let I : IntermediateField K L1q := (Lq ⊓ Lr).comap L1q.val
  have hv_ndvd : ¬ v.asIdeal ∣ Ideal.span {(conductorOf prim (s.erase q) : 𝓞 K)} := by
    rw [hplace q, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
    intro hdvd
    exact not_dvd_conductorOf_erase hprime hinj s q (RingOfIntegers.natCast_dvd_natCast.mp hdvd)
  have hLr_unram : Algebra.IsUnramifiedIn (𝓞 Lr) v.asIdeal := by
    intro P hPp hPl
    exact @isUnramifiedAt_ringClassFieldOf K _ _ hK (conductorOf prim (s.erase q)) _ v hv_ndvd
      P hPp hPl
  let eLr : Lr ≃ₐ[K] LrM :=
    { toFun := fun x => ⟨⟨x.1, (le_sup_right : Lr ≤ M) x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hLrM_unram : Algebra.IsUnramifiedIn (𝓞 LrM) v.asIdeal :=
    ((RingOfIntegers.mapAlgEquiv (k := K) eLr).isUnramifiedIn_iff v.asIdeal).mp hLr_unram
  have hIM_le_LrM : IM ≤ LrM := fun _ hy => hy.2
  have hIM_unram : Algebra.IsUnramifiedIn (𝓞 IM) v.asIdeal := by
    rw [Ideal.isUnramifiedIn_iff_forall_inertia_le] at hLrM_unram ⊢
    intro Qm hQm
    exact (hLrM_unram Qm hQm).trans (IntermediateField.fixingSubgroup_antitone hIM_le_LrM)
  let eI : IM ≃ₐ[K] I :=
    { toFun := fun x => ⟨⟨x.1.1, hLq_eq.symm.le x.2.1⟩, x.2⟩
      invFun := fun y => ⟨⟨y.1.1, (le_sup_left : L1q ≤ M) y.1.2⟩, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hI_unram_in : Algebra.IsUnramifiedIn (𝓞 I) v.asIdeal :=
    ((RingOfIntegers.mapAlgEquiv (k := K) eI).isUnramifiedIn_iff v.asIdeal).mp hIM_unram
  have hI_unram : w.asIdeal.inertia Gal(L1q/K) ≤ I.fixingSubgroup :=
    (Ideal.isUnramifiedIn_iff_forall_inertia_le v.asIdeal I).mp hI_unram_in w.asIdeal
      ⟨w.isPrime, ⟨hQlies.symm⟩⟩
  -- From `L0'.fixingSubgroup = I_w ≤ I.fixingSubgroup`, deduce `I ≤ L0'` and hence `Lq ⊓ Lr ≤ L0`.
  have hsub_fix : ((ringClassFieldOf K 1).comap L1q.val).fixingSubgroup ≤ I.fixingSubgroup :=
    hI_eq ▸ hI_unram
  have hsub_field : I ≤ (ringClassFieldOf K 1).comap L1q.val := by
    rw [← IsGalois.fixedField_fixingSubgroup I,
      ← IsGalois.fixedField_fixingSubgroup ((ringClassFieldOf K 1).comap L1q.val)]
    exact IntermediateField.fixedField_antitone hsub_fix
  intro x hx
  have hx1 : x ∈ L1q := hLq_eq.symm.le hx.1
  exact hsub_field (show (⟨x, hx1⟩ : L1q) ∈ I from hx)

/-- **Step Galois isomorphism**: for `q ∈ s`, restriction from `K[s]` to `K[{q}]` induces an
isomorphism `Gal(K[s]/K[s \ q]) ≃* Gal(K[{q}]/K[∅])`. -/
noncomputable def ringClassRelGalEquiv [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q : ι} (hq : q ∈ s) :
    (abelianGalProj (ringClassFieldOf_le hK
        (conductorOf_dvd_of_subset prim (Finset.erase_subset q s)))).ker ≃*
      (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim {q})))).ker := by
  let Ls := ringClassFieldOf K (conductorOf prim s)
  let Lr := ringClassFieldOf K (conductorOf prim (s.erase q))
  let Lq := ringClassFieldOf K (conductorOf prim {q})
  let L0 := ringClassFieldOf K (conductorOf prim ∅)
  have hLr_s : Lr ≤ Ls := ringClassFieldOf_le hK
    (conductorOf_dvd_of_subset prim (Finset.erase_subset q s))
  have hLq_s : Lq ≤ Ls := ringClassFieldOf_le hK
    (conductorOf_dvd_of_subset prim (Finset.singleton_subset_iff.mpr hq))
  have hL0_q : L0 ≤ Lq := ringClassFieldOf_le hK (one_dvd _)
  have hL0_r : L0 ≤ Lr := ringClassFieldOf_le hK (one_dvd _)
  -- The restriction map `Gal(Ls/Lr) →* Gal(Lq/L0)`.
  let φ : (abelianGalProj hLr_s).ker →* (abelianGalProj hL0_q).ker :=
    { toFun := fun σ => ⟨abelianGalProj hLq_s σ.1, by
        rw [MonoidHom.mem_ker, abelianGalProj_comp, ← abelianGalProj_comp hL0_r hLr_s,
          MonoidHom.mem_ker.mp σ.2, map_one]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  -- Surjectivity: the fixed field of `φ.range` in `Lq` lies in `Lq ⊓ Lr = L0`.
  have hsurj : Function.Surjective φ := by
    let U : Subgroup Gal(Lq/K) :=
      ((abelianGalProj hLr_s).ker.map (abelianGalProj hLq_s)).map (AbelianGal.mulEquiv K Lq)
    have hfix_le : IntermediateField.fixedField U ≤ L0.comap Lq.val := by
      intro y hy
      have hy_Lq : (y : SeparableClosure K) ∈ Lq := y.2
      have hy_Lr : (y : SeparableClosure K) ∈ Lr := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup Lr]
        intro ⟨g, hg⟩
        have hgs : (AbelianGal.mulEquiv K Ls).symm (AlgEquiv.restrictNormalHom Ls g) ∈
            (abelianGalProj hLr_s).ker := by
          rw [MonoidHom.mem_ker, abelianGalProj_restrictNormalHom]
          apply AbelianGal.ext
          change AlgEquiv.restrictNormalHom Lr g = 1
          rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
          exact hg
        have hgq : AlgEquiv.restrictNormalHom Lq g ∈ U := by
          refine ⟨(AbelianGal.mulEquiv K Lq).symm (AlgEquiv.restrictNormalHom Lq g), ?_, rfl⟩
          exact ⟨(AbelianGal.mulEquiv K Ls).symm (AlgEquiv.restrictNormalHom Ls g), hgs,
            abelianGalProj_restrictNormalHom hLq_s g⟩
        have hact := hy ⟨AlgEquiv.restrictNormalHom Lq g, hgq⟩
        have hcoe := congrArg Lq.val hact
        have hcomm := AlgEquiv.restrictNormal_commutes g Lq y
        exact hcomm.symm.trans hcoe
      have hinf : Lq ⊓ Lr = L0 :=
        ringClassFieldOf_inf_erase_eq_one hK hprime hinj place hplace s (q := q)
      change (y : SeparableClosure K) ∈ L0
      rw [← hinf]
      exact ⟨hy_Lq, hy_Lr⟩
    have hU_ge : (L0.comap Lq.val).fixingSubgroup ≤ U := by
      rw [← IntermediateField.fixingSubgroup_fixedField U]
      exact IntermediateField.fixingSubgroup_antitone hfix_le
    intro ⟨τ, hτ⟩
    have hτU : τ.val ∈ U := hU_ge ((mem_ker_abelianGalProj_iff hL0_q τ).mp hτ)
    obtain ⟨τ', ⟨σ, hσ, hστ'⟩, hτ'eq⟩ := hτU
    refine ⟨⟨σ, hσ⟩, Subtype.ext ?_⟩
    apply AbelianGal.ext
    rw [← hτ'eq]
    exact congrArg AbelianGal.val hστ'
  -- Equal cardinalities: both kernels have order `prim q + 1`.
  haveI : Fact (prim q).Prime := ⟨hprime q⟩
  have hinert : (Ideal.span {(prim q : 𝓞 K)}).IsPrime := hplace q ▸ (place q).isPrime
  have hcard_dom : Nat.card (abelianGalProj hLr_s).ker = prim q + 1 := by
    rw [Nat.card_congr (kerAbelianGalProjEquiv hLr_s).toEquiv,
      Nat.card_congr (IntermediateField.fixingSubgroupEquiv (Lr.comap Ls.val)).toEquiv,
      IsGalois.card_aut_eq_finrank]
    have hEq : ringClassFieldOf K (conductorOf prim (s.erase q) * prim q) = Ls :=
      ringClassFieldOf_congr (conductorOf_eq_erase_mul prim hq).symm
    rw [finrank_comap_of_eq hEq (ringClassFieldOf_le hK (dvd_mul_right _ _))]
    exact finrank_ringClassFieldOf_mul_over hK (conductorOf prim (s.erase q))
      (not_dvd_conductorOf_erase hprime hinj s q) hinert (Or.inr hdiscr)
  have hcard_cod : Nat.card (abelianGalProj hL0_q).ker = prim q + 1 := by
    rw [Nat.card_congr (kerAbelianGalProjEquiv hL0_q).toEquiv,
      Nat.card_congr (IntermediateField.fixingSubgroupEquiv (L0.comap Lq.val)).toEquiv,
      IsGalois.card_aut_eq_finrank]
    have hEq : ringClassFieldOf K (1 * prim q) = Lq := ringClassFieldOf_congr (by simp)
    change Module.finrank ((ringClassFieldOf K 1).comap Lq.val) Lq = prim q + 1
    rw [finrank_comap_of_eq hEq (ringClassFieldOf_le hK (dvd_mul_right 1 _))]
    exact finrank_ringClassFieldOf_mul_over hK 1
      (Nat.Prime.not_dvd_one (hprime q)) hinert (Or.inr hdiscr)
  haveI : Finite (abelianGalProj hLr_s).ker :=
    Finite.of_injective (fun x => x.1.val) (fun _ _ h => Subtype.ext (AbelianGal.ext h))
  haveI : Finite (abelianGalProj hL0_q).ker :=
    Finite.of_injective (fun x => x.1.val) (fun _ _ h => Subtype.ext (AbelianGal.ext h))
  letI : Fintype (abelianGalProj hLr_s).ker := Fintype.ofFinite _
  letI : Fintype (abelianGalProj hL0_q).ker := Fintype.ofFinite _
  let e0 : (abelianGalProj hLr_s).ker ≃ (abelianGalProj hL0_q).ker :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcard_cod])
  have hinj_φ : Function.Injective φ :=
    Function.Injective.of_comp (f := e0.symm)
      ((Finite.injective_iff_surjective (f := e0.symm ∘ φ)).mpr (e0.symm.surjective.comp hsurj))
  exact MulEquiv.ofBijective φ ⟨hinj_φ, hsurj⟩

theorem ringClassRelGalEquiv_apply [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q : ι} (hq : q ∈ s)
    (σ : (abelianGalProj (ringClassFieldOf_le hK
      (conductorOf_dvd_of_subset prim (Finset.erase_subset q s)))).ker) :
    (ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hq σ :
        AbelianGal K (ringClassFieldOf K (conductorOf prim {q}))) =
      abelianGalProj (ringClassFieldOf_le hK
        (conductorOf_dvd_of_subset prim (Finset.singleton_subset_iff.mpr hq))) σ.1 :=
  rfl

omit [DecidableEq ι] in
/-- `Gal(K[{q}]/K[∅])` is cyclic of order `prim q + 1`. -/
theorem isCyclic_ker_abelianGalProj_singleton (hK : Module.finrank ℚ K = 2)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)}) (q : ι) :
    IsCyclic (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim {q})))).ker := by
  have : Fact (prim q).Prime := ⟨hprime q⟩
  have hcyc := isCyclic_fixingSubgroup_ringClassFieldOf_mul hK 1
    (Nat.Prime.not_dvd_one (hprime q)) (hplace q)
  have hEq : ringClassFieldOf K (1 * prim q) = ringClassFieldOf K (conductorOf prim {q}) :=
    ringClassFieldOf_congr (by simp)
  let e : ringClassFieldOf K (1 * prim q) ≃ₐ[K] ringClassFieldOf K (conductorOf prim {q}) :=
    IntermediateField.equivOfEq hEq
  let eGal : Gal(ringClassFieldOf K (1 * prim q)/K) ≃*
      Gal(ringClassFieldOf K (conductorOf prim {q})/K) := AlgEquiv.autCongr e
  have hsub : ((ringClassFieldOf K 1).comap
        (ringClassFieldOf K (1 * prim q)).val).fixingSubgroup.map eGal.toMonoidHom =
      ((ringClassFieldOf K 1).comap
        (ringClassFieldOf K (conductorOf prim {q})).val).fixingSubgroup := by
    ext σ
    simp only [Subgroup.mem_map, IntermediateField.mem_fixingSubgroup_iff, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨τ, hτ, rfl⟩ y hy
      have hy1 : (e.symm y).1 ∈ ringClassFieldOf K 1 := hy
      have h1 := hτ (e.symm y) hy1
      change e (τ (e.symm y)) = y
      rw [h1, e.apply_symm_apply]
    · intro hσ
      refine ⟨eGal.symm σ, fun y hy => ?_, eGal.apply_symm_apply σ⟩
      have hy2 : (e y).1 ∈ ringClassFieldOf K 1 := hy
      have h1 := hσ (e y) hy2
      change e.symm (σ (e y)) = y
      rw [h1, e.symm_apply_apply]
  let eSub : ((ringClassFieldOf K 1).comap (ringClassFieldOf K (1 * prim q)).val).fixingSubgroup ≃*
      ((ringClassFieldOf K 1).comap
        (ringClassFieldOf K (conductorOf prim {q})).val).fixingSubgroup :=
    (eGal.subgroupMap _).trans (MulEquiv.subgroupCongr hsub)
  let eFull := (kerAbelianGalProjEquiv (ringClassFieldOf_le hK
    (one_dvd (conductorOf prim {q})))).trans eSub.symm
  exact isCyclic_of_injective eFull.toMonoidHom eFull.injective

omit [DecidableEq ι] in
theorem natCard_ker_abelianGalProj_singleton [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)}) (q : ι) :
    Nat.card (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim {q})))).ker =
      prim q + 1 := by
  have : Fact (prim q).Prime := ⟨hprime q⟩
  have hinert : (Ideal.span {(prim q : 𝓞 K)}).IsPrime := hplace q ▸ (place q).isPrime
  let Lq := ringClassFieldOf K (conductorOf prim {q})
  let L0 := ringClassFieldOf K 1
  have hL0_q : L0 ≤ Lq := ringClassFieldOf_le hK (one_dvd _)
  rw [Nat.card_congr (kerAbelianGalProjEquiv hL0_q).toEquiv,
    Nat.card_congr (IntermediateField.fixingSubgroupEquiv (L0.comap Lq.val)).toEquiv,
    IsGalois.card_aut_eq_finrank]
  have hEq : ringClassFieldOf K (1 * prim q) = Lq := ringClassFieldOf_congr (by simp)
  rw [finrank_comap_of_eq hEq (ringClassFieldOf_le hK (dvd_mul_right 1 _))]
  exact finrank_ringClassFieldOf_mul_over hK 1
    (Nat.Prime.not_dvd_one (hprime q)) hinert (Or.inr hdiscr)

/-- Fixed generator `γ_q` of the cyclic group `Gal(K[{q}]/K[∅])` of order `prim q + 1`. -/
noncomputable def ringClassSingletonGen (hK : Module.finrank ℚ K = 2)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)}) (q : ι) :
    (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim {q})))).ker :=
  haveI := isCyclic_ker_abelianGalProj_singleton hK hprime place hplace q
  (IsCyclic.exists_generator
    (α := (abelianGalProj (ringClassFieldOf_le hK
      (one_dvd (conductorOf prim {q})))).ker)).choose

omit [DecidableEq ι] in
theorem zpowers_ringClassSingletonGen_eq_top (hK : Module.finrank ℚ K = 2)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)}) (q : ι) :
    Subgroup.zpowers (ringClassSingletonGen hK hprime place hplace q) = ⊤ := by
  have := isCyclic_ker_abelianGalProj_singleton hK hprime place hplace q
  rw [eq_top_iff]
  intro x _
  exact (IsCyclic.exists_generator
    (α := (abelianGalProj (ringClassFieldOf_le hK
      (one_dvd (conductorOf prim {q})))).ker)).choose_spec x

/-- **Compatible tower generator `σ s q ∈ Gal(K[s]/K[s \ q])`**: lifts the fixed generator `γ_q` of
`Gal(K[{q}]/K[∅])` uniquely along `ringClassRelGalEquiv` when `q ∈ s`, and is `1` for `q ∉ s`. -/
noncomputable def ringClassGen [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) (q : ι) :
    AbelianGal K (ringClassFieldOf K (conductorOf prim s)) :=
  if hq : q ∈ s then
    ((ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hq).symm
      (ringClassSingletonGen hK hprime place hplace q)).1
  else 1

theorem ringClassGen_mem_ker_erase [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q : ι} (hq : q ∈ s) :
    ringClassGen hK hdiscr hprime hinj place hplace s q ∈
      (abelianGalProj (ringClassFieldOf_le hK
        (conductorOf_dvd_of_subset prim (Finset.erase_subset q s)))).ker := by
  simp only [ringClassGen, hq, ↓reduceDIte]
  exact ((ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hq).symm _).2

theorem abelianGalProj_ringClassGen_singleton [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q : ι} (hq : q ∈ s) :
    abelianGalProj (ringClassFieldOf_le hK
        (conductorOf_dvd_of_subset prim (Finset.singleton_subset_iff.mpr hq)))
        (ringClassGen hK hdiscr hprime hinj place hplace s q) =
      (ringClassSingletonGen hK hprime place hplace q).1 := by
  simp only [ringClassGen, hq, ↓reduceDIte]
  have h := (ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hq).apply_symm_apply
    (ringClassSingletonGen hK hprime place hplace q)
  exact congrArg Subtype.val h

/-- **`orderOf (σ s q) = prim q + 1`** for every `q ∈ s`. -/
theorem orderOf_ringClassGen [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q : ι} (hq : q ∈ s) :
    orderOf (ringClassGen hK hdiscr hprime hinj place hplace s q) = prim q + 1 := by
  simp only [ringClassGen, hq, ↓reduceDIte]
  rw [Subgroup.orderOf_coe,
    (ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hq).symm.orderOf_eq,
    ← Nat.card_zpowers, zpowers_ringClassSingletonGen_eq_top, Subgroup.card_top]
  exact natCard_ker_abelianGalProj_singleton hK hdiscr hprime place hplace q

/-- **`(σ s q) ^ (prim q + 1) = 1`** for every `q ∈ s` (supplies `HeegnerSystem.pow_m`). -/
theorem ringClassGen_pow_eq_one [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q : ι} (hq : q ∈ s) :
    ringClassGen hK hdiscr hprime hinj place hplace s q ^ (prim q + 1) = 1 := by
  rw [← orderOf_ringClassGen hK hdiscr hprime hinj place hplace s hq]
  exact pow_orderOf_eq_one _

/-- **On-the-nose compatibility `proj (σ s t) = σ (s.erase q) t`** for `t ∈ s.erase q`
(supplies `hproj_σ` in `HeegnerSystem.incl_sum_derivative_eq_derivativePoint`). -/
theorem abelianGalProj_ringClassGen [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) {q t : ι} (ht : t ∈ s.erase q) :
    abelianGalProj (ringClassFieldOf_le hK
        (conductorOf_dvd_of_subset prim (Finset.erase_subset q s)))
        (ringClassGen hK hdiscr hprime hinj place hplace s t) =
      ringClassGen hK hdiscr hprime hinj place hplace (s.erase q) t := by
  have hts : t ∈ s := Finset.mem_of_mem_erase ht
  set x := abelianGalProj (ringClassFieldOf_le hK
    (conductorOf_dvd_of_subset prim (Finset.erase_subset q s)))
    (ringClassGen hK hdiscr hprime hinj place hplace s t)
  have hx_ker : x ∈ (abelianGalProj (ringClassFieldOf_le hK
      (conductorOf_dvd_of_subset prim (Finset.erase_subset t (s.erase q))))).ker := by
    rw [MonoidHom.mem_ker, abelianGalProj_comp]
    have hsub : (s.erase q).erase t ⊆ s.erase t :=
      Finset.erase_subset_erase t (Finset.erase_subset q s)
    rw [← abelianGalProj_comp (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim hsub))
      (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim (Finset.erase_subset t s)))]
    rw [MonoidHom.mem_ker.mp (ringClassGen_mem_ker_erase hK hdiscr hprime hinj place hplace s hts),
      map_one]
  have hx_sing : abelianGalProj (ringClassFieldOf_le hK
      (conductorOf_dvd_of_subset prim (Finset.singleton_subset_iff.mpr ht))) x =
      (ringClassSingletonGen hK hprime place hplace t).1 := by
    rw [abelianGalProj_comp]
    exact abelianGalProj_ringClassGen_singleton hK hdiscr hprime hinj place hplace s hts
  have heq : (⟨x, hx_ker⟩ : (abelianGalProj (ringClassFieldOf_le hK
      (conductorOf_dvd_of_subset prim (Finset.erase_subset t (s.erase q))))).ker) =
      (ringClassRelGalEquiv hK hdiscr hprime hinj place hplace (s.erase q) ht).symm
        (ringClassSingletonGen hK hprime place hplace t) := by
    apply (ringClassRelGalEquiv hK hdiscr hprime hinj place hplace (s.erase q) ht).injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext hx_sing
  simpa only [ringClassGen, ht, ↓reduceDIte] using congrArg Subtype.val heq

/-- **Generation**: the compatible generators `σ s q` (`q ∈ s`) generate `Gal(K[s]/K[∅])`. -/
theorem closure_ringClassGen_eq_ker [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) :
    Subgroup.closure (ringClassGen hK hdiscr hprime hinj place hplace s '' (s : Set ι)) =
      (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim s)))).ker := by
  suffices ∀ n (s : Finset ι), s.card = n →
      Subgroup.closure (ringClassGen hK hdiscr hprime hinj place hplace s '' (s : Set ι)) =
        (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim s)))).ker from
    this s.card s rfl
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    rw [Finset.coe_empty, Set.image_empty, Subgroup.closure_empty]
    ext g
    rw [Subgroup.mem_bot, MonoidHom.mem_ker]
    have hrefl : abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim (∅ : Finset ι))))
        g = g := abelianGalProj_refl g
    rw [hrefl]
    exact Iff.rfl
  | succ n ih =>
    intro s hs
    obtain ⟨q, hqs⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hcard_erase : (s.erase q).card = n := by
      rw [Finset.card_erase_of_mem hqs, hs]; omega
    have hih := ih (s.erase q) hcard_erase
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨t, ht, rfl⟩
      have hmem := ringClassGen_mem_ker_erase hK hdiscr hprime hinj place hplace s ht
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rw [← abelianGalProj_comp (ringClassFieldOf_le hK (one_dvd _))
        (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim (Finset.erase_subset t s))),
        MonoidHom.mem_ker.mp hmem, map_one]
    · intro g hg
      let proj := abelianGalProj (ringClassFieldOf_le hK
        (conductorOf_dvd_of_subset prim (Finset.erase_subset q s)))
      let g₀ := proj g
      have hg₀ : g₀ ∈ (abelianGalProj (ringClassFieldOf_le hK
          (one_dvd (conductorOf prim (s.erase q))))).ker := by
        rw [MonoidHom.mem_ker, abelianGalProj_comp]
        exact MonoidHom.mem_ker.mp hg
      have hg₀_cl : g₀ ∈ Subgroup.closure
          (ringClassGen hK hdiscr hprime hinj place hplace (s.erase q) ''
            ((s.erase q : Finset ι) : Set ι)) := hih.symm.le hg₀
      have hmap : Subgroup.closure
          (ringClassGen hK hdiscr hprime hinj place hplace (s.erase q) ''
            ((s.erase q : Finset ι) : Set ι)) =
          (Subgroup.closure (ringClassGen hK hdiscr hprime hinj place hplace s ''
            ((s.erase q : Finset ι) : Set ι))).map proj := by
        rw [MonoidHom.map_closure, ← Set.image_comp]
        congr 1
        refine Set.image_congr fun t ht => ?_
        exact (abelianGalProj_ringClassGen hK hdiscr hprime hinj place hplace s ht).symm
      rw [hmap, Subgroup.mem_map] at hg₀_cl
      obtain ⟨h₁, hh₁, hh₁_proj⟩ := hg₀_cl
      have hh₁_in : h₁ ∈ Subgroup.closure
          (ringClassGen hK hdiscr hprime hinj place hplace s '' (s : Set ι)) :=
        Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset q s))) hh₁
      -- Now `h₁⁻¹ * g ∈ ker proj = Gal(K[s]/K[s.erase q]) = ⟨σ s q⟩`.
      have hker : h₁⁻¹ * g ∈ proj.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hh₁_proj, inv_mul_cancel]
      have hgen_q : (⟨h₁⁻¹ * g, hker⟩ : proj.ker) ∈
          Subgroup.zpowers ((ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hqs).symm
            (ringClassSingletonGen hK hprime place hplace q)) := by
        have h1 := zpowers_ringClassSingletonGen_eq_top hK hprime place hplace q
        have hmem : ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hqs
            ⟨h₁⁻¹ * g, hker⟩ ∈
              Subgroup.zpowers (ringClassSingletonGen hK hprime place hplace q) := by
          rw [h1]; trivial
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
        apply (ringClassRelGalEquiv hK hdiscr hprime hinj place hplace s hqs).injective
        rw [map_zpow, MulEquiv.apply_symm_apply]
        exact hk
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgen_q
      have hpow : ringClassGen hK hdiscr hprime hinj place hplace s q ^ k = h₁⁻¹ * g := by
        have hk' := congrArg Subtype.val hk
        simpa only [ringClassGen, hqs, ↓reduceDIte, Subgroup.coe_zpow] using hk'
      have hrem : h₁⁻¹ * g ∈ Subgroup.closure
          (ringClassGen hK hdiscr hprime hinj place hplace s '' (s : Set ι)) := by
        rw [← hpow]
        have hq_mem : ringClassGen hK hdiscr hprime hinj place hplace s q ∈
            Subgroup.closure
              (ringClassGen hK hdiscr hprime hinj place hplace s '' (s : Set ι)) :=
          Subgroup.subset_closure ⟨q, Finset.mem_coe.mpr hqs, rfl⟩
        exact Subgroup.zpow_mem _ hq_mem k
      have hmul := Subgroup.mul_mem _ hh₁_in hrem
      simpa only [mul_inv_cancel_left] using hmul

/-- **Inertia lift of `σ s q`**: for any `q ∈ s` and embedding `τ : Kˢ →ₐ[K] K_{place q}ˢ`,
`σ s q` lifts to an element of local inertia `separableClosureInertiaSubgroup` (supplies `hram` in
B7 `HeegnerSystem.locAt_not_mem_unramifiedAt`). -/
theorem exists_mem_inertia_res_eq_ringClassGen [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (W : WeierstrassCurve K)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) [DecidableEq (ringClassFieldOf K (conductorOf prim s))]
    {q : ι} (hq : q ∈ s)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure ((place q).adicCompletion K)) :
    ∃ g ∈ separableClosureInertiaSubgroup ((place q).adicCompletion K),
      (abelianGaloisLevel W (ringClassFieldOf K (conductorOf prim s))).res
          (absoluteGaloisGroupMap τ g) =
        ringClassGen hK hdiscr hprime hinj place hplace s q := by
  let f := conductorOf prim (s.erase q)
  let ℓ := prim q
  have hEq : ringClassFieldOf K (f * ℓ) = ringClassFieldOf K (conductorOf prim s) :=
    ringClassFieldOf_congr (conductorOf_eq_erase_mul prim hq).symm
  let e : ringClassFieldOf K (f * ℓ) ≃ₐ[K] ringClassFieldOf K (conductorOf prim s) :=
    IntermediateField.equivOfEq hEq
  let σ : Gal(ringClassFieldOf K (conductorOf prim s)/K) :=
    (ringClassGen hK hdiscr hprime hinj place hplace s q).val
  have hσ_fix : σ ∈ ((ringClassFieldOf K f).comap
      (ringClassFieldOf K (conductorOf prim s)).val).fixingSubgroup :=
    (mem_ker_abelianGalProj_iff _ _).mp
      (ringClassGen_mem_ker_erase hK hdiscr hprime hinj place hplace s hq)
  let σ' : Gal(ringClassFieldOf K (f * ℓ)/K) := (AlgEquiv.autCongr e).symm σ
  have hσ'_fix : σ' ∈ ((ringClassFieldOf K f).comap
      (ringClassFieldOf K (f * ℓ)).val).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    change e.symm (σ (e y)) = y
    have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ_fix (e y) hy
    rw [h1, e.symm_apply_apply]
  obtain ⟨g, hgI, hgres⟩ := inertia_surjective_ringClassFieldOf_mul hK f (hprime q)
    (not_dvd_conductorOf_erase hprime hinj s q) (hplace q) τ hσ'_fix
  refine ⟨g, hgI, AbelianGal.ext <| AlgEquiv.ext fun x => ?_⟩
  apply (ringClassFieldOf K (conductorOf prim s)).val.injective
  have h1 := AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g)
    (ringClassFieldOf K (conductorOf prim s)) x
  have h2 := AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g)
    (ringClassFieldOf K (f * ℓ)) (e.symm x)
  rw [show AlgEquiv.restrictNormal (absoluteGaloisGroupMap τ g) (ringClassFieldOf K (f * ℓ)) = σ'
    from hgres] at h2
  have h3 : (e (σ' (e.symm x)) : SeparableClosure K) = (σ x : SeparableClosure K) := by
    change (e (e.symm (σ (e (e.symm x)))) : SeparableClosure K) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  exact h1.trans (h2.symm.trans h3)

end RingClassTowerGenerators

/-! ### Section 3: Arbitrary-class-number transversals `R s` -/

section RingClassTransversal

variable {K : Type} [Field K] [NumberField K]

theorem restrictNormalHom_base_surjective (K : Type) [Field K] [NumberField K] :
    Function.Surjective (fun g : AbsoluteGaloisGroup K =>
      (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).symm
        (AlgEquiv.restrictNormalHom (ringClassFieldOf K 1) g)) :=
  (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).symm.surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := ringClassFieldOf K 1)
      (SeparableClosure K))

/-- One fixed global section `Gal(K[1]/K) → G_K` of restriction to the Hilbert class field
`K[1] = ringClassFieldOf K 1`. -/
noncomputable def ringClassBaseSection (K : Type) [Field K] [NumberField K] :
    AbelianGal K (ringClassFieldOf K 1) → AbsoluteGaloisGroup K :=
  Function.surjInv (restrictNormalHom_base_surjective K)

theorem restrictNormalHom_ringClassBaseSection (γ : AbelianGal K (ringClassFieldOf K 1)) :
    (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).symm
      (AlgEquiv.restrictNormalHom (ringClassFieldOf K 1) (ringClassBaseSection K γ)) = γ :=
  Function.surjInv_eq (restrictNormalHom_base_surjective K) γ

variable {ι : Type*}

/-- **Arbitrary-class-number transversal `R s`** of `Gal(K[s]/K) / Gal(K[s]/K[∅])`: the image of
`ringClassBaseSection K` under restriction `G_K → Gal(K[s]/K)`. -/
noncomputable def ringClassTransversal (K : Type) [Field K] [NumberField K]
    (prim : ι → ℕ) [∀ q, NeZero (prim q)] (s : Finset ι) :
    Finset (AbelianGal K (ringClassFieldOf K (conductorOf prim s))) := by
  classical
  letI : Finite (AbelianGal K (ringClassFieldOf K 1)) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  letI : Fintype (AbelianGal K (ringClassFieldOf K 1)) := Fintype.ofFinite _
  exact Finset.univ.image fun γ =>
    (AbelianGal.mulEquiv K (ringClassFieldOf K (conductorOf prim s))).symm
      (AlgEquiv.restrictNormalHom (ringClassFieldOf K (conductorOf prim s))
        (ringClassBaseSection K γ))

theorem mem_ringClassTransversal_iff {prim : ι → ℕ} [∀ q, NeZero (prim q)] (s : Finset ι)
    (r : AbelianGal K (ringClassFieldOf K (conductorOf prim s))) :
    r ∈ ringClassTransversal K prim s ↔
      ∃ γ : AbelianGal K (ringClassFieldOf K 1),
        (AbelianGal.mulEquiv K (ringClassFieldOf K (conductorOf prim s))).symm
          (AlgEquiv.restrictNormalHom (ringClassFieldOf K (conductorOf prim s))
            (ringClassBaseSection K γ)) = r := by
  classical
  simp [ringClassTransversal]

variable [DecidableEq ι]

/-- **`R s` is a transversal of `Gal(K[s]/K) / Gal(K[s]/K[∅])`** (supplies
`HeegnerSystem.isTransversal` for arbitrary class number `h(K)`). -/
theorem ringClassTransversal_isTransversal [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] (hprime : ∀ q, (prim q).Prime)
    (hinj : Function.Injective prim) (place : ι → HeightOneSpectrum (𝓞 K))
    (hplace : ∀ q, (place q).asIdeal = Ideal.span {(prim q : 𝓞 K)})
    (s : Finset ι) (g : AbelianGal K (ringClassFieldOf K (conductorOf prim s))) :
    ∃! r, r ∈ ringClassTransversal K prim s ∧
      r⁻¹ * g ∈ Subgroup.closure
        (ringClassGen hK hdiscr hprime hinj place hplace s '' (s : Set ι)) := by
  rw [closure_ringClassGen_eq_ker hK hdiscr hprime hinj place hplace s]
  let hle := ringClassFieldOf_le hK (one_dvd (conductorOf prim s))
  let γ₀ : AbelianGal K (ringClassFieldOf K 1) := abelianGalProj hle g
  refine ⟨(AbelianGal.mulEquiv K (ringClassFieldOf K (conductorOf prim s))).symm
      (AlgEquiv.restrictNormalHom (ringClassFieldOf K (conductorOf prim s))
        (ringClassBaseSection K γ₀)), ⟨?_, ?_⟩, ?_⟩
  · exact (mem_ringClassTransversal_iff s _).mpr ⟨γ₀, rfl⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, abelianGalProj_restrictNormalHom,
      restrictNormalHom_ringClassBaseSection]
    exact inv_mul_cancel γ₀
  · rintro r' ⟨hr', hker⟩
    obtain ⟨γ', rfl⟩ := (mem_ringClassTransversal_iff s r').mp hr'
    rw [MonoidHom.mem_ker, map_mul, map_inv, abelianGalProj_restrictNormalHom,
      restrictNormalHom_ringClassBaseSection] at hker
    have hγ : γ' = γ₀ := inv_mul_eq_one.mp hker
    rw [hγ]

omit [DecidableEq ι] in
/-- **On-the-nose image compatibility**: `Finset.image proj (R s) = R t` for every `t ⊆ s`
(supplies `hproj_R_img` in `HeegnerSystem.incl_sum_derivative_eq_derivativePoint`). -/
theorem ringClassTransversal_image (hK : Module.finrank ℚ K = 2)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] {s t : Finset ι} (hts : t ⊆ s)
    [DecidableEq (AbelianGal K (ringClassFieldOf K (conductorOf prim t)))] :
    Finset.image
        (abelianGalProj (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim hts)))
        (ringClassTransversal K prim s) =
      ringClassTransversal K prim t := by
  ext x
  simp only [Finset.mem_image, mem_ringClassTransversal_iff]
  constructor
  · rintro ⟨r, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, (abelianGalProj_restrictNormalHom _ _).symm⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨_, ⟨γ, rfl⟩, abelianGalProj_restrictNormalHom _ _⟩

omit [DecidableEq ι] in
/-- **On-the-nose injectivity of projection on `R s`**: `Set.InjOn proj (R s)` for every `t ⊆ s`
(supplies `hproj_R_inj` in `HeegnerSystem.incl_sum_derivative_eq_derivativePoint`). -/
theorem ringClassTransversal_injOn (hK : Module.finrank ℚ K = 2)
    {prim : ι → ℕ} [∀ q, NeZero (prim q)] {s t : Finset ι} (hts : t ⊆ s) :
    Set.InjOn
      (abelianGalProj (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim hts)))
      (ringClassTransversal K prim s) := by
  intro r₁ hr₁ r₂ hr₂ heq
  obtain ⟨γ₁, rfl⟩ := (mem_ringClassTransversal_iff s r₁).mp (Finset.mem_coe.mp hr₁)
  obtain ⟨γ₂, rfl⟩ := (mem_ringClassTransversal_iff s r₂).mp (Finset.mem_coe.mp hr₂)
  have h1 := congrArg (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim t)))) heq
  rw [abelianGalProj_comp, abelianGalProj_comp, abelianGalProj_restrictNormalHom,
    abelianGalProj_restrictNormalHom, restrictNormalHom_ringClassBaseSection,
    restrictNormalHom_ringClassBaseSection] at h1
  rw [h1]

end RingClassTransversal

/-! ### Section 4: Automatic divisibility from `KolyvaginPlace` -/

section KolyvaginDivisibility

/-- **Automatic divisibility at a Kolyvagin place** (over any base number field `k`): for an odd
prime `p` and a Kolyvagin place `ℓ` of good reduction, both `p ∣ #𝓀[k_v] + 1` and
`(p : ℤ) ∣ a_{k_v}(Ẽ)` hold automatically from `KolyvaginPlace.exists_torsion_quadFrob_ne`. -/
theorem dvd_card_add_one_and_trace_of_kolyvaginPlace
    {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    {W : WeierstrassCurve k} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ℓ : KolyvaginPlace K W p)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic] :
    p ∣ Nat.card 𝓀[ℓ.v.adicCompletion k] + 1 ∧
      (p : ℤ) ∣ ((integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
        (residue 𝒪[ℓ.v.adicCompletion k])).frobeniusTrace := by
  classical
  have hp : p.Prime := Fact.out
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  let : Fintype 𝓀[kv] := Fintype.ofFinite 𝓀[kv]
  let : Fintype 𝓀[Kw] := Fintype.ofFinite 𝓀[Kw]
  let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
  have hdeg : Module.finrank 𝓀[kv] 𝓀[Kw] = 2 := ℓ.isKolyvagin.inertiaDegree_eq
  obtain ⟨⟨P₁, hP₁p, hP₁ne⟩, ⟨P₂, hP₂p, hP₂ne⟩⟩ := ℓ.exists_torsion_quadFrob_ne
  have : Finite (C⁄𝓀[Kw]).toAffine.Point :=
    Finite.of_injective (fun Q : (C⁄𝓀[Kw]).toAffine.Point => match Q with
      | .zero => (none : Option (𝓀[Kw] × 𝓀[Kw]))
      | .some x y _ => some (x, y))
      (fun a b h => by cases a <;> cases b <;> simp_all)
  -- `P₂ + Fr(P₂)` is a nonzero `p`-torsion point in `ker(Fr - id)`, so `p ∣ #ker(Fr - id)`.
  let xplus : (quadFrob C - AddMonoidHom.id (C⁄𝓀[Kw]).toAffine.Point).ker :=
    ⟨P₂ + quadFrob C P₂, by
      change quadFrob C (P₂ + quadFrob C P₂) - (P₂ + quadFrob C P₂) = 0
      rw [map_add, quadFrob_quadFrob C hdeg]; abel⟩
  have hxplus_ne : xplus ≠ 0 := fun h0 =>
    hP₂ne (eq_neg_of_add_eq_zero_right (congrArg Subtype.val h0))
  have hxplus_p : p • xplus = 0 := Subtype.ext <| by
    change p • (P₂ + quadFrob C P₂) = 0
    rw [nsmul_add, ← map_nsmul]
    change p • P₂ + quadFrob C (p • P₂) = 0
    rw [hP₂p, map_zero, add_zero]
  have hdvd_sub : p ∣ Nat.card (quadFrob C - AddMonoidHom.id (C⁄𝓀[Kw]).toAffine.Point).ker := by
    have hord : addOrderOf xplus = p :=
      ((hp.dvd_iff_eq (AddMonoid.addOrderOf_eq_one_iff.not.mpr hxplus_ne)).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hxplus_p)).symm
    have h1 := addOrderOf_dvd_natCard xplus
    rwa [hord] at h1
  -- `P₁ - Fr(P₁)` is a nonzero `p`-torsion point in `ker(Fr + id)`, so `p ∣ #ker(Fr + id)`.
  let xminus : (quadFrob C + AddMonoidHom.id (C⁄𝓀[Kw]).toAffine.Point).ker :=
    ⟨P₁ - quadFrob C P₁, by
      change quadFrob C (P₁ - quadFrob C P₁) + (P₁ - quadFrob C P₁) = 0
      rw [map_sub, quadFrob_quadFrob C hdeg]; abel⟩
  have hxminus_ne : xminus ≠ 0 := fun h0 =>
    hP₁ne (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
  have hxminus_p : p • xminus = 0 := Subtype.ext <| by
    change p • (P₁ - quadFrob C P₁) = 0
    rw [nsmul_sub, ← map_nsmul]
    change p • P₁ - quadFrob C (p • P₁) = 0
    rw [hP₁p, map_zero, sub_self]
  have hdvd_add : p ∣ Nat.card (quadFrob C + AddMonoidHom.id (C⁄𝓀[Kw]).toAffine.Point).ker := by
    have hord : addOrderOf xminus = p :=
      ((hp.dvd_iff_eq (AddMonoid.addOrderOf_eq_one_iff.not.mpr hxminus_ne)).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hxminus_p)).symm
    have h1 := addOrderOf_dvd_natCard xminus
    rwa [hord] at h1
  -- Combine `p ∣ (q + 1 - a)` and `p ∣ (q + 1 + a)` using `p ≠ 2`.
  have hZ_sub : (p : ℤ) ∣ (Nat.card 𝓀[kv] : ℤ) + 1 - C.frobeniusTrace := by
    rw [← natCard_ker_quadFrob_sub_id C hdeg]
    exact_mod_cast hdvd_sub
  have hZ_add : (p : ℤ) ∣ (Nat.card 𝓀[kv] : ℤ) + 1 + C.frobeniusTrace := by
    rw [← natCard_ker_quadFrob_add_id C hdeg]
    exact_mod_cast hdvd_add
  have hcop : IsCoprime (p : ℤ) 2 :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h))
  have h2q : (p : ℤ) ∣ 2 * ((Nat.card 𝓀[kv] : ℤ) + 1) := by
    have h := dvd_add hZ_sub hZ_add
    convert h using 1
    ring
  have h2a : (p : ℤ) ∣ 2 * C.frobeniusTrace := by
    have h := dvd_sub hZ_add hZ_sub
    convert h using 1
    ring
  refine ⟨?_, hcop.dvd_of_dvd_mul_left h2a⟩
  have hqZ : (p : ℤ) ∣ ((Nat.card 𝓀[kv] + 1 : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcop.dvd_of_dvd_mul_left h2q
  exact_mod_cast hqZ

/-- For a finite place `v` of `ℚ`, the residue field of `ℚ_v` has cardinality the rational prime
underlying `v`. -/
theorem natCard_residueField_rat_eq_primesEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card 𝓀[v.adicCompletion ℚ] = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  rw [v.natCard_residueField_adicCompletion_eq_absNorm (K := ℚ),
    Rat.HeightOneSpectrum.absNorm_asIdeal]
  rfl

private theorem isElliptic_integralModel_congr {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) :
    (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

private theorem integralModel_frobeniusTrace_congr {L : Type*} [Field L] [ValuativeRel L]
    [Finite 𝓀[L]] {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    ((integralModel 𝒪[L] E₁).map (residue 𝒪[L])).frobeniusTrace =
      ((integralModel 𝒪[L] E₂).map (residue 𝒪[L])).frobeniusTrace := by
  subst h; rfl

/-- **Automatic divisibility at a Kolyvagin place over `ℚ`**: for an odd prime `p` and a Kolyvagin
place `ℓ` of good reduction above a rational prime `q = primesEquiv ℓ.v`, both `p ∣ q + 1` and
`(p : ℤ) ∣ a_q` hold automatically. -/
theorem dvd_prime_add_one_and_trace_of_kolyvaginPlace
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ℓ : KolyvaginPlace K W p)
    [hint : IsIntegral 𝒪[ℓ.v.adicCompletion ℚ] (W⁄(ℓ.v.adicCompletion ℚ))]
    [hell : (integralModel 𝒪[ℓ.v.adicCompletion ℚ] (W⁄(ℓ.v.adicCompletion ℚ))).IsElliptic] :
    p ∣ (Rat.HeightOneSpectrum.primesEquiv ℓ.v : ℕ) + 1 ∧
      (p : ℤ) ∣ ((integralModel 𝒪[ℓ.v.adicCompletion ℚ] (W⁄(ℓ.v.adicCompletion ℚ))).map
        (residue 𝒪[ℓ.v.adicCompletion ℚ])).frobeniusTrace := by
  have hWeq : W⁄(ℓ.v.adicCompletion ℚ) =
      @WeierstrassCurve.baseChange ℚ _ W (ℓ.v.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ ℓ.v) := by
    change W.map _ = W.map _
    congr 1
    exact RingHom.ext fun q => by simp
  have hint' : IsIntegral 𝒪[ℓ.v.adicCompletion ℚ]
      (@WeierstrassCurve.baseChange ℚ _ W (ℓ.v.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ ℓ.v)) := hWeq ▸ hint
  have hell' := @isElliptic_integralModel_congr _ _ _ _ _ hWeq hint hint' hell
  have h := @dvd_card_add_one_and_trace_of_kolyvaginPlace ℚ K _ _ _ _ _ _ W p _ hp2 ℓ hint' hell'
  rw [natCard_residueField_rat_eq_primesEquiv,
    ← @integralModel_frobeniusTrace_congr _ _ _ _ _ _ hWeq hint hint'] at h
  exact h

/-- Over `ℚ`, a Kolyvagin place `ℓ` in a quadratic field `K` lies over an inert rational prime `q`,
so `ℓ.w.asIdeal = Ideal.span {(q : 𝓞 K)}`. -/
theorem KolyvaginPlace.w_asIdeal_eq_span_prime
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (hK : Module.finrank ℚ K = 2)
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] (ℓ : KolyvaginPlace K W p) :
    ℓ.w.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv ℓ.v : ℕ) : 𝓞 K)} := by
  set q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv ℓ.v
  have hv : ℓ.v.asIdeal = Ideal.span {((q : ℕ) : 𝓞 ℚ)} := by
    have h := Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := 𝓞 ℚ) q
    simpa [q] using h
  have hle : Ideal.span {((q : ℕ) : 𝓞 K)} ≤ ℓ.w.asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hmem : ((q : ℕ) : 𝓞 ℚ) ∈ ℓ.v.asIdeal := by rw [hv]; exact Ideal.subset_span rfl
    rw [ℓ.liesOver.over, Ideal.under_def, Ideal.mem_comap, map_natCast] at hmem
    exact hmem
  have hnorm_span : Ideal.absNorm (Ideal.span {((q : ℕ) : 𝓞 K)}) = (q : ℕ) ^ 2 := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK]
  have hdeg : Module.finrank 𝓀[ℓ.v.adicCompletion ℚ] 𝓀[ℓ.w.adicCompletion K] = 2 :=
    ℓ.isKolyvagin.inertiaDegree_eq
  have hnorm_w : Ideal.absNorm ℓ.w.asIdeal = (q : ℕ) ^ 2 := by
    rw [← ℓ.w.natCard_residueField_adicCompletion_eq_absNorm (K := K),
      Module.natCard_eq_pow_finrank (K := 𝓀[ℓ.v.adicCompletion ℚ]) (V := 𝓀[ℓ.w.adicCompletion K]),
      natCard_residueField_rat_eq_primesEquiv, hdeg]
  have hq0 : (q : ℕ) ≠ 0 := q.2.ne_zero
  have hdvd : ℓ.w.asIdeal ∣ Ideal.span {((q : ℕ) : 𝓞 K)} := Ideal.dvd_iff_le.mpr hle
  obtain ⟨J, hJ⟩ := hdvd
  have hNJ : Ideal.absNorm J = 1 := by
    have h := congrArg Ideal.absNorm hJ
    rw [hnorm_span, map_mul, hnorm_w] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hq0) 2) (by simpa using h.symm)
  rw [Ideal.absNorm_eq_one_iff.mp hNJ, Ideal.mul_top] at hJ
  exact hJ.symm

/-- Over `ℚ`, a Kolyvagin place in a quadratic field is uniquely determined by its underlying
rational prime. -/
theorem KolyvaginPlace.prime_injective
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (hK : Module.finrank ℚ K = 2)
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] :
    Function.Injective
      (fun ℓ : KolyvaginPlace K W p => (Rat.HeightOneSpectrum.primesEquiv ℓ.v : ℕ)) := by
  intro ℓ₁ ℓ₂ h
  dsimp only at h
  apply KolyvaginPlace.w_injective
  ext1
  rw [KolyvaginPlace.w_asIdeal_eq_span_prime hK ℓ₁,
    KolyvaginPlace.w_asIdeal_eq_span_prime hK ℓ₂, h]

end KolyvaginDivisibility

end TauTrack.Kolyvagin
