module

public import TauTrack.Heegner.MainTheoremCM
public import TauTrack.Heegner.Level11JMap
public import TauTrack.Heegner.Level11Kronecker
public import TauTrack.Heegner.Level11
public import TauTrack.Heegner.Level11Neg8
public import TauTrack.Kolyvagin.Main
public import TauTrack.Szpiro.EichlerShimura11
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Basic
public import TauCeti.FieldTheory.IsAlgClosed.Automorphism
public import TauCeti.RingTheory.Valuation.RootMonic
import all Mathlib.Algebra.Algebra.Hom
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.Algebra.Group.Subgroup.Defs
import all Mathlib.Algebra.Group.Subgroup.Map
import all Mathlib.Algebra.GroupWithZero.Units.Basic
import all Mathlib.Algebra.Module.Submodule.RestrictScalars
import all Mathlib.Algebra.Star.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Combinatorics.SimpleGraph.Maps
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.Set.Operations
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.GroupTheory.Index
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.ModelTheory.Syntax
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import all Mathlib.NumberTheory.Padics.HeightOneSpectrum
import all Mathlib.RingTheory.ClassGroup.Basic
import all Mathlib.RingTheory.FractionalIdeal.Basic
import all Mathlib.RingTheory.FractionalIdeal.Operations
import all Mathlib.RingTheory.Ideal.Maps
import all Mathlib.RingTheory.Ideal.Span
import all Mathlib.RingTheory.PicardGroup
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Index
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Class
import all TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
import all TauCeti.NumberTheory.NumberField.Global.Orders.Hom
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.Global.Orders.Picard
import all TauCeti.NumberTheory.NumberField.Global.Orders.ProperIdeal
import all TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RepresentationTheory.RestrictScalars
import all TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.Topology.PathComponent
import all TauTrack.ElevenFive.Torsion
import all TauTrack.Heegner.Level11JMap
import all TauTrack.Heegner.Level11Kronecker
import all TauTrack.Heegner.Level11Neg8
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.Index11.Saturation
import all TauTrack.Kolyvagin.ChebotarevStep
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DerivativeInvariance
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.FiniteSingular
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RingClassDihedral
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.LevelEleven.Basic
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Szpiro.ShaThree11
import TauCeti.Algebra.BigOperators.Group.Finset.Attach
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.Algebra.Module.Injective.SelfInjective
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Data.Finset.Image
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Nat.Pow
import TauCeti.Data.ZMod.OrderOf
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.Logic.Function.Basic
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Weight
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FractionalIdeal
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.ElementaryTwoQuotient
import TauCeti.NumberTheory.NumberField.SUnits.Lattice
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.Order.SupIndep
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Valuation.Continuous.Basic
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.Gross37Twists

/-!
# Unconditional Level-11 Heegner Point System and `Ш(11a1/ℚ)[p] = 0`

This file assembles the five H2 building blocks (`MainTheoremCM`, `Level11JMap`,
`Level11Kronecker`, `Level11`, `Level11Neg8`) into `TauTrack.Kolyvagin.RingClassHeegnerPoints`
for `11a1` (`TauCeti.WorkedExamples.curve11a2`) over class-number-one imaginary quadratic fields
in which `11` splits — in particular `K = ℚ(√−7)` and `K = ℚ(√−2)` — and deduces completely
unconditionally:

* `sha_11a1_three_eq_bot`: `rank 11a1(ℚ) = 0 ∧ Ш(11a1/ℚ)[3] = 0`
* `sha_11a1_seven_eq_bot`: `rank 11a1(ℚ) = 0 ∧ Ш(11a1/ℚ)[7] = 0`
* `sha_11a1_thirteen_eq_bot`: `rank 11a1(ℚ) = 0 ∧ Ш(11a1/ℚ)[13] = 0`
* `sha_11a1_seventeen_eq_bot`: `rank 11a1(ℚ) = 0 ∧ Ш(11a1/ℚ)[17] = 0`
* `sha_11a1_nineteen_eq_bot`: `rank 11a1(ℚ) = 0 ∧ Ш(11a1/ℚ)[19] = 0`
-/

@[expose] public section

noncomputable section

open UpperHalfPlane hiding I
open Complex NumberField IsDedekindDomain IsLocalRing ValuativeRel WeierstrassCurve
open TauCeti TauCeti.WorkedExamples TauCeti.ModularForm TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.Level11JMap
open TauTrack.Heegner.Level11Kronecker TauTrack.Heegner.Level11 TauTrack.Heegner.Level11Neg8
open TauTrack.Kolyvagin TauTrack.Szpiro.EichlerShimura TauTrack.Szpiro.X0Eleven
open scoped NumberField AdicCompletionExtension MatrixGroups PeriodPair nonZeroDivisors Polynomial

namespace TauTrack.Heegner.Level11HeegnerSystem

/-! ## Section 1: Bad Primes `badPrimes11`, Good Reduction, and Frobenius Trace Bridge -/

/-- The finite set of bad rational primes `{2, 3, 5, 7, 11}` excluded from Kolyvagin places for
`11a1`. Excluding `{2, 3, 5, 7, 11}` simultaneously ensures good reduction (`≠ 11`), invertibility
of `30` (`≥ 13`), and `f ≥ 13` for every nonempty Kolyvagin conductor. -/
def badPrimes11 : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∈ ({2, 3, 5, 7, 11} : Finset ℕ)}

theorem finite_badPrimes11 : badPrimes11.Finite := by
  refine Set.Finite.preimage ?_ (Finset.finite_toSet ({2, 3, 5, 7, 11} : Finset ℕ))
  exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn

theorem hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes11) :
    HasGoodReductionAt (curve11a2⁄ℚ) v := by
  refine hasGoodReductionAt_of_not_dvd curve11a2 v ?_
  rw [Δ_curve11a2]
  intro hdvd
  set q : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hq : q.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have h1 : q ∣ 11 ^ 5 := by
    have := Int.natCast_dvd.mp hdvd
    simpa [q] using this
  have h2 : q ∣ 11 := hq.dvd_of_dvd_pow h1
  have h3 : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
  exact hv (by simp [badPrimes11, q, h3])

private theorem thirteen_le_of_prime_not_mem_badPrimes11 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ badPrimes11) :
    13 ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  set q : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hq : q.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  by_contra hlt
  push Not at hlt
  have hmem : q ∈ ({2, 3, 5, 7, 11} : Finset ℕ) := by
    have h2 : 2 ≤ q := hq.two_le
    interval_cases q <;> first | decide | exact absurd hq (by decide)
  exact hv hmem

private theorem kolyvaginPrime_ge_thirteen {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime]
    (q : KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11) :
    13 ≤ kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q :=
  thirteen_le_of_prime_not_mem_badPrimes11 q.2

private theorem kolyvaginPrime_ne_eleven {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime]
    (q : KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11) :
    kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q ≠ 11 := by
  have := kolyvaginPrime_ge_thirteen q
  omega

theorem not_eleven_dvd_kolyvaginConductor {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) :
    ¬ 11 ∣ kolyvaginConductor s := by
  classical
  have h11 : Nat.Prime 11 := by norm_num
  induction s using Finset.induction with
  | empty =>
    rw [kolyvaginConductor, conductorOf, Finset.prod_empty]
    exact h11.not_dvd_one
  | @insert q s hq ih =>
    rw [kolyvaginConductor, conductorOf, Finset.prod_insert hq]
    intro hdvd
    rcases h11.dvd_mul.mp hdvd with hq' | hs'
    · exact kolyvaginPrime_ne_eleven q
        ((Nat.prime_dvd_prime_iff_eq h11 (kolyvaginPrime_prime q)).mp hq').symm
    · exact ih hs'

theorem thirteen_le_kolyvaginConductor_of_nonempty {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime]
    {s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)} (hs : s.Nonempty) :
    13 ≤ kolyvaginConductor s := by
  obtain ⟨q, hq⟩ := hs
  have hdvd : kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q ∣ kolyvaginConductor s :=
    Finset.dvd_prod_of_mem _ hq
  have hpos : 0 < kolyvaginConductor s := NeZero.pos _
  exact (kolyvaginPrime_ge_thirteen q).trans (Nat.le_of_dvd hpos hdvd)

private theorem frobeniusTrace_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    (W.map e.toRingHom).frobeniusTrace = W.frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.frobeniusTrace_def,
    WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def,
    Nat.card_congr e.symm.toEquiv]
  congr 1
  have hbij :
      {p : F₁ × F₁ // W.toAffine.Equation p.1 p.2} ≃
        {p : F₂ × F₂ // (W.map e.toRingHom).toAffine.Equation p.1 p.2} :=
    (Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun ⟨x, y⟩ => by
      simp only [Equiv.prodCongr_apply, Prod.map_apply,
        WeierstrassCurve.Affine.equation_iff, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
      constructor
      · intro h
        have h' := congrArg e h
        simpa [map_add, map_mul, map_pow] using h'
      · intro h
        apply e.injective
        simpa [map_add, map_mul, map_pow] using h
  exact congrArg (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) (Nat.card_congr hbij).symm

/-- At every place `v ∉ badPrimes11`, `frobeniusTraceAt (curve11a2⁄ℚ) v` equals `newform11 q`. -/
private theorem frobeniusTraceAt_curve11a2_eq_newform11 (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes11) :
    frobeniusTraceAt (curve11a2⁄ℚ) v (hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 v hv) =
      newform11 (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  set q : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hq : q.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have : Fact q.Prime := ⟨hq⟩
  have hq11 : q ≠ 11 := by
    have := thirteen_le_of_prime_not_mem_badPrimes11 hv
    omega
  let kv := v.adicCompletion ℚ
  let O := 𝒪[kv]
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have hgood := hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 v hv
  let _ : IsIntegral O (ratAdicBaseChange (curve11a2⁄ℚ) v) := hgood.choose
  have hbase : (curve11a2.map (Int.castRingHom O)).baseChange kv =
      ratAdicBaseChange (curve11a2⁄ℚ) v := by
    simp only [ratAdicBaseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg curve11a2.map (RingHom.ext_int _ _)
  have hred : reducedCurveAt (curve11a2⁄ℚ) v hgood = curve11a2.map (Int.castRingHom 𝓀[kv]) := by
    unfold reducedCurveAt
    rw [integralModel_eq_of_baseChange_eq hbase, WeierstrassCurve.map_map]
    exact congrArg curve11a2.map (RingHom.ext_int _ _)
  have hcard : Nat.card 𝓀[kv] = q := natCard_residueField_rat_eq_primesEquiv v
  have hchar : CharP 𝓀[kv] q := by
    refine (CharP.charP_iff_prime_eq_zero hq).mpr ?_
    have hq0 : ((q : ℕ) • (1 : 𝓀[kv])) = 0 := by
      rw [← hcard]
      exact card_nsmul_eq_zero' (x := (1 : 𝓀[kv]))
    simpa [nsmul_eq_mul] using hq0
  let f : ZMod q →+* 𝓀[kv] := ZMod.castHom (dvd_refl q) 𝓀[kv]
  have hf_bij : Function.Bijective f := by
    have hinj : Function.Injective f := f.injective
    have : Fintype 𝓀[kv] := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]
  let e : ZMod q ≃+* 𝓀[kv] := RingEquiv.ofBijective f hf_bij
  have hmap : curve11a2.map (Int.castRingHom 𝓀[kv]) =
      (curve11a2.map (Int.castRingHom (ZMod q))).map e.toRingHom := by
    rw [WeierstrassCurve.map_map]
    exact congrArg curve11a2.map (RingHom.ext_int _ _)
  rw [frobeniusTraceAt, hred, hmap, frobeniusTrace_map_ringEquiv e]
  exact frobeniusTrace_curve11a2_eq_newform11 q hq11

/-! ## Section 2: Complex Embedding `ψ`, Complex Conjugation `τ₀`, and Base Data -/

section ComplexEmbedding

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

theorem exists_embQ_comp_sigma0 (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (ιK : K →+* ℂ) :
    ∃ ψQ : SeparableClosure ℚ →+* ℂ, ∀ x : K, ψQ (σ₀ x) = ιK x := by
  classical
  let emb0 : SeparableClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ₀ : K →+* ℂ := emb0.toRingHom.comp σ₀.toRingHom
  let φ₁ : K →+* ℂ := ιK
  let φ₂ : K →+* ℂ := (starRingEnd ℂ).comp ιK
  have hne : φ₁ ≠ φ₂ := by
    intro h
    have hcomp := IsTotallyComplex.isComplex (InfinitePlace.mk ιK)
    have hnotreal : ¬ ComplexEmbedding.IsReal ιK := fun hr =>
      (InfinitePlace.not_isReal_iff_isComplex.mpr hcomp) (InfinitePlace.isReal_mk_iff.mpr hr)
    apply hnotreal
    rw [ComplexEmbedding.isReal_iff]
    exact h.symm
  have hcard : Fintype.card (K →+* ℂ) = 2 := by
    rw [NumberField.Embeddings.card K ℂ, hK]
  have hor : φ₀ = φ₁ ∨ φ₀ = φ₂ := by
    have hpair : ({φ₁, φ₂} : Finset (K →+* ℂ)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair hne, hcard]
    have hmem : φ₀ ∈ ({φ₁, φ₂} : Finset (K →+* ℂ)) := hpair.symm ▸ Finset.mem_univ φ₀
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hor with h1 | h2
  · refine ⟨emb0.toRingHom, fun x => ?_⟩
    exact congrArg (fun f : K →+* ℂ => f x) h1
  · refine ⟨(starRingEnd ℂ).comp emb0.toRingHom, fun x => ?_⟩
    have hx := congrArg (fun f : K →+* ℂ => starRingEnd ℂ (f x)) h2
    simpa [φ₀, φ₂] using hx

/-- Lift `ιK : K →+* ℂ` along `σ₀ : K →ₐ[ℚ] SeparableClosure ℚ` to an embedding
`SeparableClosure ℚ →+* ℂ`. -/
def embQ (hK : Module.finrank ℚ K = 2) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (ιK : K →+* ℂ) : SeparableClosure ℚ →+* ℂ :=
  (exists_embQ_comp_sigma0 hK σ₀ ιK).choose

private theorem embQ_sigma0 (hK : Module.finrank ℚ K = 2) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (ιK : K →+* ℂ) (x : K) : embQ hK σ₀ ιK (σ₀ x) = ιK x :=
  (exists_embQ_comp_sigma0 hK σ₀ ιK).choose_spec x

/-- The induced complex embedding `SeparableClosure K →+* ℂ` extending `ιK` compatibly with
`separableClosureRingEquiv ℚ K σ₀`. -/
def embK (hK : Module.finrank ℚ K = 2) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (ιK : K →+* ℂ) : SeparableClosure K →+* ℂ :=
  (embQ hK σ₀ ιK).comp (separableClosureRingEquiv ℚ K σ₀).toRingHom

private theorem embK_algebraMap (hK : Module.finrank ℚ K = 2) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (ιK : K →+* ℂ) (x : K) :
    embK hK σ₀ ιK (algebraMap K (SeparableClosure K) x) = ιK x := by
  change embQ hK σ₀ ιK (separableClosureRingEquiv ℚ K σ₀ (algebraMap K (SeparableClosure K) x)) = _
  rw [separableClosureRingEquiv_algebraMap, embQ_sigma0]

private theorem embK_comp_algebraMap (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (ιK : K →+* ℂ) :
    (embK hK σ₀ ιK).comp (algebraMap K (SeparableClosure K)) = ιK :=
  RingHom.ext (embK_algebraMap hK σ₀ ιK)

theorem exists_preimage_conj_embQ (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (ιK : K →+* ℂ) (z : SeparableClosure ℚ) :
    ∃ w : SeparableClosure ℚ, embQ hK σ₀ ιK w = starRingEnd ℂ (embQ hK σ₀ ιK z) := by
  set P : ℚ[X] := minpoly ℚ z
  have halg : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hsep : P.Separable := (minpoly.irreducible halg).separable
  have hsplits : (P.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
    IsSepClosed.splits_codomain _ hsep
  have hmon : (P.map (algebraMap ℚ (SeparableClosure ℚ))).Monic := (minpoly.monic halg).map _
  have hprod : P.map (algebraMap ℚ (SeparableClosure ℚ)) =
      ((P.map (algebraMap ℚ (SeparableClosure ℚ))).roots.map
        fun a => Polynomial.X - Polynomial.C a).prod := by
    have h := hsplits.eq_prod_roots
    rw [hmon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hcomp : (embQ hK σ₀ ιK).comp (algebraMap ℚ (SeparableClosure ℚ)) = algebraMap ℚ ℂ :=
    RingHom.ext fun q => by simp
  have hprodC : P.map (algebraMap ℚ ℂ) =
      ((P.map (algebraMap ℚ (SeparableClosure ℚ))).roots.map
        fun a => Polynomial.X - Polynomial.C (embQ hK σ₀ ιK a)).prod := by
    rw [← hcomp, ← Polynomial.map_map]
    conv_lhs => rw [hprod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => by
      simp [Function.comp_apply])
  have hroot_z : (P.map (algebraMap ℚ ℂ)).eval (embQ hK σ₀ ιK z) = 0 := by
    rw [← hcomp, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_map,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hroot_conj : (P.map (algebraMap ℚ ℂ)).eval (starRingEnd ℂ (embQ hK σ₀ ιK z)) = 0 := by
    have h1 := congrArg (starRingEnd ℂ) hroot_z
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at h1
    have hq : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
      RingHom.ext fun q => by simp
    rw [hq, ← Polynomial.eval_map] at h1
    exact h1
  rw [hprodC, Polynomial.eval_multiset_prod, Multiset.map_map] at hroot_conj
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hroot_conj)
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hw
  exact ⟨w, hw.symm⟩

/-- Complex conjugation on `SeparableClosure ℚ`, pulled back from `starRingEnd ℂ` along `embQ`. -/
def complexConjQ (hK : Module.finrank ℚ K = 2) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (ιK : K →+* ℂ) : AbsoluteGaloisGroup ℚ where
  toFun z := (exists_preimage_conj_embQ hK σ₀ ιK z).choose
  invFun z := (exists_preimage_conj_embQ hK σ₀ ιK z).choose
  left_inv z := (embQ hK σ₀ ιK).injective (by
    rw [(exists_preimage_conj_embQ hK σ₀ ιK _).choose_spec,
      (exists_preimage_conj_embQ hK σ₀ ιK z).choose_spec, Complex.conj_conj])
  right_inv z := (embQ hK σ₀ ιK).injective (by
    rw [(exists_preimage_conj_embQ hK σ₀ ιK _).choose_spec,
      (exists_preimage_conj_embQ hK σ₀ ιK z).choose_spec, Complex.conj_conj])
  map_mul' x y := (embQ hK σ₀ ιK).injective (by
    rw [(exists_preimage_conj_embQ hK σ₀ ιK (x * y)).choose_spec, map_mul, map_mul, map_mul,
      (exists_preimage_conj_embQ hK σ₀ ιK x).choose_spec,
      (exists_preimage_conj_embQ hK σ₀ ιK y).choose_spec])
  map_add' x y := (embQ hK σ₀ ιK).injective (by
    rw [(exists_preimage_conj_embQ hK σ₀ ιK (x + y)).choose_spec, map_add, map_add, map_add,
      (exists_preimage_conj_embQ hK σ₀ ιK x).choose_spec,
      (exists_preimage_conj_embQ hK σ₀ ιK y).choose_spec])
  commutes' q := (embQ hK σ₀ ιK).injective (by
    rw [(exists_preimage_conj_embQ hK σ₀ ιK _).choose_spec]
    simp)

private theorem embQ_complexConjQ (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (ιK : K →+* ℂ) (z : SeparableClosure ℚ) :
    embQ hK σ₀ ιK (complexConjQ hK σ₀ ιK z) = starRingEnd ℂ (embQ hK σ₀ ιK z) :=
  (exists_preimage_conj_embQ hK σ₀ ιK z).choose_spec

theorem complexConjQ_not_mem_fixingSubgroup (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (ιK : K →+* ℂ) :
    complexConjQ hK σ₀ ιK ∉ σ₀.fieldRange.fixingSubgroup := by
  intro hmem
  have hcomp := IsTotallyComplex.isComplex (InfinitePlace.mk ιK)
  have hnotreal : ¬ ComplexEmbedding.IsReal ιK := fun hr =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hcomp) (InfinitePlace.isReal_mk_iff.mpr hr)
  apply hnotreal
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have hfix : complexConjQ hK σ₀ ιK (σ₀ x) = σ₀ x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem (σ₀ x) ⟨x, rfl⟩
  have h := congrArg (embQ hK σ₀ ιK) hfix
  rw [embQ_complexConjQ, embQ_sigma0] at h
  exact h

lemma curve11a2_baseChange_K (K : Type*) [Field K] [Algebra ℚ K] :
    (curve11a2⁄ℚ)⁄K = curve11a2⁄K := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg curve11a2.map (RingHom.ext_int _ _)

lemma curve11a2_baseChange_KL (K L : Type*) [Field K] [Algebra ℚ K]
    [Field L] [Algebra K L] :
    ((curve11a2⁄ℚ)⁄K)⁄L = curve11a2⁄L := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg curve11a2.map (RingHom.ext_int _ _)

/-- Identify `(((curve11a2⁄ℚ)⁄K)⁄L)(L)` with `(curve11a2⁄L)(L)`. -/
def toCurve11 (K L : Type*) [Field K] [Algebra ℚ K]
    [Field L] [DecidableEq L] [Algebra K L] :
    (((curve11a2⁄ℚ)⁄K)⁄L).toAffine.Point ≃+ (curve11a2⁄L).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
    (curve11a2_baseChange_KL K L)

/-- Push a point of `(((curve11a2⁄ℚ)⁄K)⁄L)(L)` to `11a1(ℂ)` along a ring hom `φ : L →+* ℂ`. -/
def mapPointToC (K L : Type*) [Field K] [Algebra ℚ K]
    [Field L] [DecidableEq L] [Algebra K L] (φ : L →+* ℂ) :
    (((curve11a2⁄ℚ)⁄K)⁄L).toAffine.Point →+ (curve11a2⁄ℂ).toAffine.Point :=
  letI := Classical.decEq ℂ
  (Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom φ)).comp
    (toCurve11 K L).toAddMonoidHom

private theorem mapPointToC_some (K L : Type*) [Field K] [Algebra ℚ K]
    [Field L] [DecidableEq L] [Algebra K L] (φ : L →+* ℂ)
    {x y : L} (hns : (((curve11a2⁄ℚ)⁄K)⁄L).toAffine.Nonsingular x y) :
    ∃ hns' : (curve11a2⁄ℂ).toAffine.Nonsingular (φ x) (φ y),
      mapPointToC K L φ (.some x y hns) = .some (φ x) (φ y) hns' := by
  let _ := Classical.decEq ℂ
  have h1 : mapPointToC K L φ (.some x y hns) =
      Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom φ)
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
          (curve11a2_baseChange_KL K L) (.some x y hns)) := rfl
  rw [h1, AddEquiv.cast_apply, Affine.Point.cast_some (curve11a2_baseChange_KL K L),
    Affine.Point.map_some]
  exact ⟨_, rfl⟩

theorem mapPointToC_injective (K L : Type*) [Field K] [Algebra ℚ K]
    [Field L] [DecidableEq L] [Algebra K L] (φ : L →+* ℂ) :
    Function.Injective (mapPointToC K L φ) := by
  let _ := Classical.decEq ℂ
  exact (Affine.Point.map_injective (RingHom.toIntAlgHom φ)).comp (toCurve11 K L).injective

/-- Push a point of `((curve11a2⁄ℚ)⁄K).PointCoeff` to `11a1(ℂ)` along `ψ : Kˢ →+* ℂ`. -/
private def mapPointCoeffToC (K : Type*) [Field K] [Algebra ℚ K]
    (ψ : SeparableClosure K →+* ℂ) :
    ((curve11a2⁄ℚ)⁄K).PointCoeff →+ (curve11a2⁄ℂ).toAffine.Point :=
  letI := Classical.decEq (AlgebraicClosure K)
  (mapPointToC K (SeparableClosure K) ψ).comp ((curve11a2⁄ℚ)⁄K).pointCoeffEquiv.symm.toAddMonoidHom

private theorem mapPointCoeffToC_injective (K : Type*) [Field K] [Algebra ℚ K]
    (ψ : SeparableClosure K →+* ℂ) :
    Function.Injective (mapPointCoeffToC K ψ) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  exact (mapPointToC_injective K (SeparableClosure K) ψ).comp
    ((curve11a2⁄ℚ)⁄K).pointCoeffEquiv.symm.injective

private theorem mapPointCoeffToC_incl (K : Type*) [Field K] [Algebra ℚ K]
    (ψ : SeparableClosure K →+* ℂ) (L : IntermediateField K (SeparableClosure K))
    [DecidableEq L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (P : (((curve11a2⁄ℚ)⁄K)⁄L).toAffine.Point) :
    mapPointCoeffToC K ψ ((abelianGaloisLevel ((curve11a2⁄ℚ)⁄K) L).incl P) =
      mapPointToC K L (ψ.comp L.val.toRingHom) P := by
  let _ := Classical.decEq (AlgebraicClosure K)
  cases P with
  | zero =>
    change mapPointCoeffToC K ψ ((abelianGaloisLevel ((curve11a2⁄ℚ)⁄K) L).incl 0) =
      mapPointToC K L (ψ.comp L.val.toRingHom) 0
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    have hincl : (abelianGaloisLevel ((curve11a2⁄ℚ)⁄K) L).incl (.some x y hns) =
        ((curve11a2⁄ℚ)⁄K).pointCoeffEquiv
          (.some (L.val x) (L.val y)
            ((((curve11a2⁄ℚ)⁄K).toAffine.baseChange_nonsingular L.val.injective x y).mpr hns)) :=
      rfl
    rw [hincl, mapPointCoeffToC, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    obtain ⟨h1, e1⟩ := mapPointToC_some K (SeparableClosure K) ψ
      ((((curve11a2⁄ℚ)⁄K).toAffine.baseChange_nonsingular L.val.injective x y).mpr hns)
    obtain ⟨h2, e2⟩ := mapPointToC_some K L (ψ.comp L.val.toRingHom) hns
    rw [e1, e2]
    rfl

private theorem mapPointCoeffToC_basePointCoeff (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K]
    (ψ : SeparableClosure K →+* ℂ) (P : ((curve11a2⁄ℚ)⁄K).toAffine.Point) :
    mapPointCoeffToC K ψ (((curve11a2⁄ℚ)⁄K).basePointCoeff P) =
      letI := Classical.decEq ℂ
      Affine.Point.map (W' := curve11a2.toAffine)
        (RingHom.toIntAlgHom (ψ.comp (algebraMap K (SeparableClosure K))))
        (AddEquiv.cast (M := fun V : WeierstrassCurve K => V.toAffine.Point)
          (curve11a2_baseChange_K K) P) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let _ := Classical.decEq ℂ
  cases P with
  | zero =>
    change mapPointCoeffToC K ψ (((curve11a2⁄ℚ)⁄K).basePointCoeff 0) =
      Affine.Point.map (W' := curve11a2.toAffine)
        (RingHom.toIntAlgHom (ψ.comp (algebraMap K (SeparableClosure K))))
        (AddEquiv.cast (M := fun V : WeierstrassCurve K => V.toAffine.Point)
          (curve11a2_baseChange_K K) 0)
    rw [map_zero, map_zero, map_zero, map_zero]
  | some x y hns =>
    rw [basePointCoeff_some, mapPointCoeffToC, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, AddEquiv.cast_apply,
      Affine.Point.cast_some (curve11a2_baseChange_K K), Affine.Point.map_some]
    obtain ⟨h1, e1⟩ := mapPointToC_some K (SeparableClosure K) ψ
      (x := algebraMap K (SeparableClosure K) x) (y := algebraMap K (SeparableClosure K) y)
      ((((curve11a2⁄ℚ)⁄K).toAffine.baseChange_nonsingular
        (Algebra.ofId K (SeparableClosure K)).injective x y).mpr hns)
    rw [e1]
    rfl

private theorem mapPointCoeffToC_conjPoint [IsGalois ℚ K] (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (ιK : K →+* ℂ)
    (P : ((curve11a2⁄ℚ)⁄K).PointCoeff) :
    mapPointCoeffToC K (embK hK σ₀ ιK)
        (conjPoint ℚ K σ₀ (curve11a2⁄ℚ) (complexConjQ hK σ₀ ιK) P) =
      letI := Classical.decEq ℂ
      Affine.Point.map (W' := curve11a2.toAffine)
        (RingHom.toIntAlgHom (starRingEnd ℂ))
        (mapPointCoeffToC K (embK hK σ₀ ιK) P) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  let _ := Classical.decEq ℂ
  set e := separableClosureRingEquiv ℚ K σ₀
  set τ₀ := complexConjQ hK σ₀ ιK
  have hconj : ∀ z : SeparableClosure ℚ,
      embK hK σ₀ ιK (sepEquiv ℚ K σ₀ (τ₀ z)) = starRingEnd ℂ (embK hK σ₀ ιK (sepEquiv ℚ K σ₀ z)) :=
    fun z => by
      change embQ hK σ₀ ιK (e (e.symm (τ₀ z))) = starRingEnd ℂ (embQ hK σ₀ ιK (e (e.symm z)))
      rw [e.apply_symm_apply, e.apply_symm_apply, embQ_complexConjQ]
  obtain ⟨Q, rfl⟩ := (pointEquiv ℚ K σ₀ (curve11a2⁄ℚ)).surjective P
  obtain ⟨R, rfl⟩ := (curve11a2⁄ℚ).pointCoeffEquiv.surjective Q
  cases R with
  | zero =>
    change mapPointCoeffToC K (embK hK σ₀ ιK)
        (conjPoint ℚ K σ₀ (curve11a2⁄ℚ) τ₀
          (pointEquiv ℚ K σ₀ (curve11a2⁄ℚ) ((curve11a2⁄ℚ).pointCoeffEquiv 0))) =
      Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom (starRingEnd ℂ))
        (mapPointCoeffToC K (embK hK σ₀ ιK)
          (pointEquiv ℚ K σ₀ (curve11a2⁄ℚ) ((curve11a2⁄ℚ).pointCoeffEquiv 0)))
    rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | some x y hns =>
    rw [conjPoint, conjCoeff_apply, AddEquiv.symm_apply_apply, smul_pointCoeffEquiv]
    change mapPointCoeffToC K (embK hK σ₀ ιK)
        ((curve11a2⁄ℚ).pointCoeffBaseChange (sepEquiv ℚ K σ₀ : _ →ₐ[ℚ] _)
          ((curve11a2⁄ℚ).pointCoeffEquiv
            (Affine.Point.map τ₀.toAlgHom (.some x y hns)))) =
      Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom (starRingEnd ℂ))
        (mapPointCoeffToC K (embK hK σ₀ ιK)
          ((curve11a2⁄ℚ).pointCoeffBaseChange (sepEquiv ℚ K σ₀ : _ →ₐ[ℚ] _)
            ((curve11a2⁄ℚ).pointCoeffEquiv (.some x y hns))))
    rw [Affine.Point.map_some, pointCoeffBaseChange_pointCoeffEquiv_some,
      pointCoeffBaseChange_pointCoeffEquiv_some, mapPointCoeffToC, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply]
    simp only [mapPointToC, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, toCurve11,
      AddEquiv.cast_apply, Affine.Point.cast_some (curve11a2_baseChange_KL K (SeparableClosure K)),
      Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hconj x, hconj y⟩

end ComplexEmbedding

/-- Concrete arithmetic data for a class-number-one imaginary quadratic field `K` in which `11`
splits, needed to construct the level-11 Heegner point system on `11a1`. -/
structure HeegnerBase11 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2) where
  hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3
  hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1
  ιK : K →+* ℂ
  galConj : K ≃ₐ[ℚ] K
  ιK_galConj : ∀ x : K, ιK (galConj x) = starRingEnd ℂ (ιK x)
  hIm_lower : ∀ y : 𝓞 K, y ∉ Set.range ((↑) : ℤ → 𝓞 K) → (1 : ℝ) < |(ιK (y : K)).im|
  π11 : 𝓞 K
  π11_bar : 𝓞 K
  π11_mul_bar : π11 * π11_bar = 11
  hπ11_bar_eq : (π11_bar : K) = galConj (π11 : K)
  hπ11_cop : Ideal.span {π11} ⊔ Ideal.span {π11_bar} = ⊤
  τ₁ : ℍ
  yK : ((curve11a2⁄ℚ)⁄K).toAffine.Point
  hyK_C : Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom ιK)
    (AddEquiv.cast (M := fun V : WeierstrassCurve K => V.toAffine.Point)
      (curve11a2_baseChange_K K) yK) = point11C τ₁
  hlat_top : ((scaleGL 11 • τ₁).periodPair.lattice : Set ℂ) =
    ιK '' (Set.range (algebraMap (𝓞 K) K))
  hlat_bot : (((Units.mk0 (11 : ℂ) (by norm_num)) • τ₁.periodPair).lattice : Set ℂ) =
    ιK '' (algebraMap (𝓞 K) K '' (Ideal.span {π11} : Set (𝓞 K)))
  hconj_τ₁ : point11C (negConj τ₁) = T11 - point11C τ₁
  hyK_int : ∃ x y h, yK = .some x y h ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y

/-! ## Section 3: Level-11 Ideal Arithmetic, 12-Point Fiber Uniqueness & Shimura Reciprocity -/

section Level11IdealAndFiber

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [DecidableEq K] {hK : Module.finrank ℚ K = 2}

/-! ### 3.1 The split prime ideals `N11`, `N11_bar` and Picard class `cN11` -/

def N11 (B : HeegnerBase11 K hK) : Ideal (𝓞 K) := Ideal.span {B.π11}
private def N11_bar (B : HeegnerBase11 K hK) : Ideal (𝓞 K) := Ideal.span {B.π11_bar}

private theorem galConj_invol (B : HeegnerBase11 K hK) (x : K) :
    B.galConj (B.galConj x) = x :=
  B.ιK.injective (by rw [B.ιK_galConj, B.ιK_galConj, Complex.conj_conj])

private theorem galConj_ne_one (B : HeegnerBase11 K hK) : B.galConj ≠ 1 := by
  intro h
  have hcomp := IsTotallyComplex.isComplex (InfinitePlace.mk B.ιK)
  have hnotreal : ¬ ComplexEmbedding.IsReal B.ιK := fun hr =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hcomp) (InfinitePlace.isReal_mk_iff.mpr hr)
  apply hnotreal
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have hx := congrArg (fun f : K ≃ₐ[ℚ] K => B.ιK (f x)) h
  simpa [B.ιK_galConj] using hx

private theorem mem_range_ratCast_of_galConj_eq (B : HeegnerBase11 K hK) {x : K}
    (hx : B.galConj x = x) : x ∈ Set.range (algebraMap ℚ K) := by
  classical
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hK]
  have hpair : ({(1 : K ≃ₐ[ℚ] K), B.galConj} : Finset (K ≃ₐ[ℚ] K)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair (galConj_ne_one B).symm, hcard]
  have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ x = x := by
    intro σ
    have hmem : σ ∈ ({(1 : K ≃ₐ[ℚ] K), B.galConj} : Finset (K ≃ₐ[ℚ] K)) :=
      hpair.symm ▸ Finset.mem_univ σ
    rcases Finset.mem_insert.mp hmem with rfl | h2
    · rfl
    · rw [Finset.mem_singleton.mp h2]; exact hx
  have hmem_ff : x ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) := fun σ => hfix σ.1
  rw [IsGalois.fixedField_top] at hmem_ff
  exact hmem_ff

private theorem normSq_unit_eq_one (B : HeegnerBase11 K hK) (u : (𝓞 K)ˣ) :
    Complex.normSq (B.ιK ((u : 𝓞 K) : K)) = 1 := by
  have hint_mul : ∀ v : 𝓞 K, ∃ m : ℤ, ((v : K) * B.galConj (v : K)) = (m : K) := by
    intro v
    have hfix : B.galConj ((v : K) * B.galConj (v : K)) = (v : K) * B.galConj (v : K) := by
      rw [map_mul, galConj_invol, mul_comm]
    obtain ⟨q, hq⟩ := mem_range_ratCast_of_galConj_eq B hfix
    have hv_int : IsIntegral ℤ (v : K) := v.2
    have hgv_int : IsIntegral ℤ (B.galConj (v : K)) :=
      IsIntegral.map (B.galConj.toAlgHom.restrictScalars ℤ) hv_int
    have hq_int : IsIntegral ℤ q :=
      (isIntegral_algebraMap_iff (A := ℚ) (B := K)).mp (hq.symm ▸ hv_int.mul hgv_int)
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    refine ⟨m, ?_⟩
    rw [← hq, ← hm]
    simp
  let uinv : 𝓞 K := ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  obtain ⟨m, hm⟩ := hint_mul (u : 𝓞 K)
  obtain ⟨n, hn⟩ := hint_mul uinv
  have hmnK : ((m * n : ℤ) : K) = 1 := by
    push_cast
    rw [← hm, ← hn]
    have hinv : ((u : 𝓞 K) : K) * (uinv : K) = 1 := by
      have h1 : (u : 𝓞 K) * uinv = 1 := u.mul_inv
      exact_mod_cast congrArg (algebraMap (𝓞 K) K) h1
    calc ((u : 𝓞 K) : K) * B.galConj ((u : 𝓞 K) : K) *
          ((uinv : K) * B.galConj (uinv : K))
        = (((u : 𝓞 K) : K) * (uinv : K)) *
            B.galConj (((u : 𝓞 K) : K) * (uinv : K)) := by
              rw [map_mul]; ring
      _ = 1 := by rw [hinv, map_one, mul_one]
  have hmn : m * n = 1 := by exact_mod_cast hmnK
  have hm_eq : (m : ℝ) = Complex.normSq (B.ιK ((u : 𝓞 K) : K)) := by
    have hC := congrArg B.ιK hm
    rw [map_mul, B.ιK_galConj, map_intCast, Complex.mul_conj] at hC
    exact_mod_cast hC.symm
  have hm_pos : 0 < m := by
    have hne : B.ιK ((u : 𝓞 K) : K) ≠ 0 := by
      intro h0
      have hu0 : ((u : 𝓞 K) : K) = 0 := B.ιK.injective (h0.trans (map_zero B.ιK).symm)
      have : (u : 𝓞 K) = 0 := RingOfIntegers.coe_injective hu0
      exact u.ne_zero this
    have hpos : (0 : ℝ) < (m : ℝ) := hm_eq ▸ Complex.normSq_pos.mpr hne
    exact_mod_cast hpos
  have hm1 : m = 1 := by
    have hdvd : m ∣ 1 := ⟨n, hmn.symm⟩
    have habs : m.natAbs = 1 := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hdvd)
    omega
  rw [← hm_eq, hm1, Int.cast_one]

private theorem unit_eq_one_or_neg_one (B : HeegnerBase11 K hK) (u : (𝓞 K)ˣ) :
    (u : 𝓞 K) = 1 ∨ (u : 𝓞 K) = -1 := by
  have hZ : (u : 𝓞 K) ∈ Set.range ((↑) : ℤ → 𝓞 K) := by
    by_contra hnot
    have him : (1 : ℝ) < |(B.ιK ((u : 𝓞 K) : K)).im| := B.hIm_lower (u : 𝓞 K) hnot
    have hsq : (1 : ℝ) < (B.ιK ((u : 𝓞 K) : K)).im ^ 2 := by
      have h1 : |(1 : ℝ)| < |(B.ιK ((u : 𝓞 K) : K)).im| := by simpa using him
      have h2 := sq_lt_sq.mpr h1
      linarith
    have hns : (B.ιK ((u : 𝓞 K) : K)).im ^ 2 ≤ Complex.normSq (B.ιK ((u : 𝓞 K) : K)) := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (B.ιK ((u : 𝓞 K) : K)).re]
    linarith [normSq_unit_eq_one B u]
  obtain ⟨m, hm⟩ := hZ
  have h1 : Complex.normSq (B.ιK ((u : 𝓞 K) : K)) = 1 := normSq_unit_eq_one B u
  have hmC : B.ιK ((u : 𝓞 K) : K) = (m : ℂ) := by
    have h := congrArg (fun x : 𝓞 K => B.ιK (algebraMap (𝓞 K) K x)) hm
    simpa [map_intCast] using h.symm
  rw [hmC, Complex.normSq_intCast] at h1
  have hm2 : m * m = 1 := by exact_mod_cast (by linarith : (m : ℝ) * m = 1)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm2 with ⟨h, _⟩ | ⟨h, _⟩
  · left; rw [← hm, h]; simp
  · right; rw [← hm, h]; simp

private theorem N11_mul_N11_bar (B : HeegnerBase11 K hK) :
    N11 B * N11_bar B = Ideal.span {(11 : 𝓞 K)} := by
  rw [N11, N11_bar, Ideal.span_singleton_mul_span_singleton, B.π11_mul_bar]

private theorem normSq_π11 (B : HeegnerBase11 K hK) :
    Complex.normSq (B.ιK (B.π11 : K)) = 11 := by
  have hC := congrArg (fun x : 𝓞 K => B.ιK (algebraMap (𝓞 K) K x)) B.π11_mul_bar
  rw [map_mul, map_mul, map_ofNat, map_ofNat] at hC
  change B.ιK (B.π11 : K) * B.ιK (B.π11_bar : K) = 11 at hC
  rw [B.hπ11_bar_eq, B.ιK_galConj, Complex.mul_conj] at hC
  exact_mod_cast hC

private theorem absNorm_N11 (B : HeegnerBase11 K hK) :
    Ideal.absNorm (N11 B) = 11 ∧ Ideal.absNorm (N11_bar B) = 11 := by
  have hprod : Ideal.absNorm (N11 B) * Ideal.absNorm (N11_bar B) = 11 * 11 := by
    rw [← map_mul, N11_mul_N11_bar,
      show (11 : 𝓞 K) = ((11 : ℕ) : 𝓞 K) by norm_num,
      Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, sq]
  have h11 : Nat.Prime 11 := by norm_num
  have hne1 : Ideal.absNorm (N11 B) ≠ 1 := by
    intro h1
    have htop : N11 B = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
    rw [N11, Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    have hns : Complex.normSq (B.ιK (B.π11 : K)) = 1 := by
      rw [← hu]; exact normSq_unit_eq_one B u
    linarith [normSq_π11 B]
  have hne1' : Ideal.absNorm (N11_bar B) ≠ 1 := by
    intro h1
    have htop : N11_bar B = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
    rw [N11_bar, Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    have hns : Complex.normSq (B.ιK (B.π11_bar : K)) = 1 := by
      rw [← hu]; exact normSq_unit_eq_one B u
    have h2 : Complex.normSq (B.ιK (B.π11_bar : K)) = Complex.normSq (B.ιK (B.π11 : K)) := by
      rw [B.hπ11_bar_eq, B.ιK_galConj, Complex.normSq_conj]
    linarith [normSq_π11 B]
  have hdvd : Ideal.absNorm (N11 B) ∣ 11 ^ 2 := ⟨Ideal.absNorm (N11_bar B), by rw [sq, ← hprod]⟩
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow h11).mp hdvd
  interval_cases k
  · rw [pow_zero] at hk; exact absurd hk hne1
  · rw [pow_one] at hk
    refine ⟨hk, ?_⟩
    rw [hk] at hprod
    omega
  · rw [hk] at hprod
    have : Ideal.absNorm (N11_bar B) = 1 := by nlinarith
    exact absurd this hne1'

private theorem N11_ne_bot (B : HeegnerBase11 K hK) : N11 B ≠ ⊥ := by
  intro h
  have := (absNorm_N11 B).1
  rw [h, Ideal.absNorm_bot] at this
  norm_num at this

private theorem N11_bar_ne_bot (B : HeegnerBase11 K hK) : N11_bar B ≠ ⊥ := by
  intro h
  have := (absNorm_N11 B).2
  rw [h, Ideal.absNorm_bot] at this
  norm_num at this

private theorem N11_ne_N11_bar (B : HeegnerBase11 K hK) : N11 B ≠ N11_bar B := by
  intro h
  have htop : N11 B = ⊤ := by
    have := B.hπ11_cop
    change N11 B ⊔ N11_bar B = ⊤ at this
    rwa [← h, sup_idem] at this
  have h1 := (absNorm_N11 B).1
  rw [htop, Ideal.absNorm_top] at h1
  norm_num at h1

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem isMaximal_of_absNorm_prime {I : Ideal (𝓞 K)} (hI : (Ideal.absNorm I).Prime) :
    I.IsMaximal := by
  refine ⟨fun htop => by rw [htop, Ideal.absNorm_top] at hI; exact hI.ne_one rfl, fun J hIJ => ?_⟩
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hIJ.le
  have hmul : Ideal.absNorm J * Ideal.absNorm L = Ideal.absNorm I := by
    rw [← map_mul, ← hL]
  rcases hI.eq_one_or_self_of_dvd (Ideal.absNorm J) ⟨Ideal.absNorm L, hmul.symm⟩ with h1 | hself
  · exact Ideal.absNorm_eq_one_iff.mp h1
  · exfalso
    have hL1 : Ideal.absNorm L = 1 := by
      rw [hself] at hmul
      exact Nat.eq_of_mul_eq_mul_left hI.pos (by simpa using hmul)
    rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
    exact hIJ.ne hL

private theorem isMaximal_N11 (B : HeegnerBase11 K hK) : (N11 B).IsMaximal :=
  isMaximal_of_absNorm_prime ((absNorm_N11 B).1 ▸ (by norm_num : Nat.Prime 11))

private theorem isMaximal_N11_bar (B : HeegnerBase11 K hK) : (N11_bar B).IsMaximal :=
  isMaximal_of_absNorm_prime ((absNorm_N11 B).2 ▸ (by norm_num : Nat.Prime 11))

theorem N11_mem_primeTo (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    N11 B ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := by
  rw [(intAddMulOrder K f).mem_integralIdealsPrimeTo_conductorModulus_iff,
    conductor_intAddMulOrder hK f]
  refine ⟨N11_ne_bot B, (Ideal.eq_top_iff_one _).mpr ?_⟩
  have hcop : IsCoprime (11 : ℤ) (f : ℤ) :=
    (Nat.prime_iff_prime_int.mp (by norm_num)).coprime_iff_not_dvd.mpr (by exact_mod_cast hf11)
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (11 : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) := by
    exact_mod_cast huv.symm
  have h11_mem : (11 : 𝓞 K) ∈ N11 B := by
    rw [← B.π11_mul_bar]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  rw [h1]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ h11_mem)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

private theorem N11_bar_mem_primeTo (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf11 : ¬ 11 ∣ f) :
    N11_bar B ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := by
  rw [(intAddMulOrder K f).mem_integralIdealsPrimeTo_conductorModulus_iff,
    conductor_intAddMulOrder hK f]
  refine ⟨N11_bar_ne_bot B, (Ideal.eq_top_iff_one _).mpr ?_⟩
  have hcop : IsCoprime (11 : ℤ) (f : ℤ) :=
    (Nat.prime_iff_prime_int.mp (by norm_num)).coprime_iff_not_dvd.mpr (by exact_mod_cast hf11)
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (11 : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) := by
    exact_mod_cast huv.symm
  have h11_mem : (11 : 𝓞 K) ∈ N11_bar B := by
    rw [← B.π11_mul_bar]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  rw [h1]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ h11_mem)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

def N11PrimeTo (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
  ⟨N11 B, N11_mem_primeTo B f hf11⟩

private def N11BarPrimeTo (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
  ⟨N11_bar B, N11_bar_mem_primeTo B f hf11⟩

/-- The invertible `O_f`-ideal `𝔫_f = N11 ∩ O_f`. -/
def idealN11 (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    (intAddMulOrder K f).invertibleProperFractionalIdeals :=
  (intAddMulOrder K f).integralIdealsAwayConductorToInvertible
    ((intAddMulOrder K f).integralIdealsAwayConductorEquiv.symm (N11PrimeTo B f hf11))

/-- The Picard class `cN11 f = [N11 ∩ O_f] ∈ Pic O_f`. -/
def cN11 (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    Pic (intAddMulOrder K f) :=
  (intAddMulOrder K f).picClass (N11PrimeTo B f hf11)

private theorem mkPic_idealN11 (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    (intAddMulOrder K f).mkPic (idealN11 B f hf11) = cN11 B f hf11 := rfl

private theorem picClass_N11Bar_eq_inv (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf11 : ¬ 11 ∣ f) :
    (intAddMulOrder K f).picClass (N11BarPrimeTo B f hf11) = (cN11 B f hf11)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [cN11, ← map_mul, (intAddMulOrder K f).picClass_eq_one_iff]
  refine ⟨(11 : 𝓞 K), Subalgebra.natCast_mem _ 11, ?_⟩
  exact N11_mul_N11_bar B

/-- For `f ≥ 13` with `11 ∤ f`, the Picard class `[N11 ∩ O_f]` does NOT have order dividing `2`. -/
private theorem cN11_sq_ne_one (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f) :
    (cN11 B f hf11) ^ 2 ≠ 1 := by
  intro hsq
  rw [cN11, ← map_pow, (intAddMulOrder K f).picClass_eq_one_iff] at hsq
  obtain ⟨β, hβO, hβspan⟩ := hsq
  change (N11 B) ^ 2 = Ideal.span {β} at hβspan
  obtain ⟨a, y, hy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hβO
  by_cases hyZ : y ∈ Set.range ((↑) : ℤ → 𝓞 K)
  · obtain ⟨k, rfl⟩ := hyZ
    set m : ℤ := a + (f : ℤ) * k
    have hβm : β = (m : 𝓞 K) := by rw [hy]; push_cast [m]; ring
    have hnorm : m.natAbs ^ 2 = 121 := by
      have h1 := congrArg Ideal.absNorm hβspan
      rw [map_pow, (absNorm_N11 B).1, hβm] at h1
      have h2 : Ideal.span {(m : 𝓞 K)} = Ideal.span {((m.natAbs : ℕ) : 𝓞 K)} := by
        rcases Int.natAbs_eq m with hm | hm
        · rw [hm]; simp
        · conv_lhs => rw [hm]
          simp [Ideal.span_singleton_neg]
      rw [h2, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK] at h1
      omega
    have hm11 : m.natAbs = 11 := by
      have hZ : (m.natAbs : ℤ) ^ 2 = 11 ^ 2 := by exact_mod_cast hnorm
      have h0 : (0 : ℤ) ≤ m.natAbs := Int.natCast_nonneg _
      have : (m.natAbs : ℤ) = 11 := by nlinarith
      exact_mod_cast this
    have hspan11 : Ideal.span {β} = Ideal.span {(11 : 𝓞 K)} := by
      rw [hβm]
      rcases Int.natAbs_eq m with hm | hm
      · rw [hm, hm11]; simp
      · rw [hm, hm11]; simp [Ideal.span_singleton_neg]
    rw [hspan11, ← N11_mul_N11_bar B, sq] at hβspan
    exact N11_ne_N11_bar B (mul_left_cancel₀ (N11_ne_bot B) hβspan)
  · have him_y : (1 : ℝ) ≤ |(B.ιK (y : K)).im| := le_of_lt (B.hIm_lower y hyZ)
    have him_β : (B.ιK (β : K)).im = (f : ℝ) * (B.ιK (y : K)).im := by
      have hC := congrArg (fun x : 𝓞 K => B.ιK (algebraMap (𝓞 K) K x)) hy
      rw [map_add, map_mul, map_intCast, map_natCast, map_add, map_mul, map_intCast,
        map_natCast] at hC
      have hIm := congrArg Complex.im hC
      simpa using hIm
    have h13 : (13 : ℝ) ≤ |(B.ιK (β : K)).im| := by
      rw [him_β, abs_mul, abs_of_nonneg (Nat.cast_nonneg f)]
      have hfR : (13 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf13
      nlinarith
    have h169 : (169 : ℝ) ≤ Complex.normSq (B.ιK (β : K)) := by
      have hsq1 : (169 : ℝ) ≤ (B.ιK (β : K)).im ^ 2 := by
        have h := sq_le_sq.mpr (show |(13 : ℝ)| ≤ |(B.ιK (β : K)).im| by simpa using h13)
        linarith
      have hsq2 : (B.ιK (β : K)).im ^ 2 ≤ Complex.normSq (B.ιK (β : K)) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (B.ιK (β : K)).re]
      linarith
    have hspan_sq : Ideal.span {B.π11 ^ 2} = Ideal.span {β} := by
      rw [← hβspan, N11, Ideal.span_singleton_pow]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_sq.symm
    have hnorm_β : Complex.normSq (B.ιK (β : K)) = 121 := by
      have hβu : β = B.π11 ^ 2 * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
        have h1 := congrArg (· * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) hu
        rw [mul_assoc, u.mul_inv, mul_one] at h1
        exact h1
      have hβC : B.ιK (β : K) = B.ιK (B.π11 : K) ^ 2 * B.ιK (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
        have hC := congrArg (fun x : 𝓞 K => B.ιK (algebraMap (𝓞 K) K x)) hβu
        simpa [map_mul, map_pow] using hC
      rw [hβC, Complex.normSq_mul, map_pow, normSq_unit_eq_one B u⁻¹, mul_one,
        normSq_π11 B]
      norm_num
    linarith

private theorem one_lt_natCard_pic_of_ge_thirteen (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f) :
    1 < Nat.card (Pic (intAddMulOrder K f)) := by
  have hne : cN11 B f hf11 ≠ 1 := fun h => cN11_sq_ne_one B f hf13 hf11 (by rw [h, one_pow])
  have : Nontrivial (Pic (intAddMulOrder K f)) := ⟨⟨cN11 B f hf11, 1, hne⟩⟩
  exact Finite.one_lt_card

private theorem one_lt_natCard_pic_mul_eleven (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f) :
    1 < Nat.card (Pic (intAddMulOrder K (f * 11))) := by
  have hsurj := mapPic_conductorOrderHom_surjective hK f 11
  have hle : Nat.card (Pic (intAddMulOrder K f)) ≤ Nat.card (Pic (intAddMulOrder K (f * 11))) :=
    Nat.card_le_card_of_surjective _ hsurj
  exact (one_lt_natCard_pic_of_ge_thirteen B f hf13 hf11).trans_le hle

private theorem jPic_not_mem_range_ιK_of_one_lt (B : HeegnerBase11 K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK)
    (m : ℕ) [NeZero m] (hm : 1 < Nat.card (Pic (intAddMulOrder K m)))
    (c : Pic (intAddMulOrder K m)) :
    jPic K hK ψ m c ∉ Set.range B.ιK := by
  rintro ⟨a, ha⟩
  have hj_eq : jRCF K hK ψ m c = algebraMap K (ringClassFieldOf K m) a := by
    apply (ringClassFieldOf K m).val.injective
    apply ψ.injective
    change ψ ((ringClassFieldOf K m).val (jRCF K hK ψ m c)) =
      ψ ((ringClassFieldOf K m).val (algebraMap K (ringClassFieldOf K m) a))
    rw [psi_jRCF, ← ha, (ringClassFieldOf K m).val.commutes a, ← RingHom.comp_apply, hψ]
  have hbot : IntermediateField.adjoin K ({jRCF K hK ψ m c} : Set (ringClassFieldOf K m)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [hj_eq, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact IntermediateField.algebraMap_mem _ a
  have htop := adjoin_jRCF_eq_top hK ψ m c
  rw [hbot] at htop
  have hfin : Module.finrank K (ringClassFieldOf K m) = 1 := by
    have h1 : Module.finrank K (⊥ : IntermediateField K (ringClassFieldOf K m)) = 1 :=
      IntermediateField.finrank_bot
    rw [htop] at h1
    simpa [IntermediateField.finrank_top'] using h1
  have hcard : Nat.card (Pic (intAddMulOrder K m)) = 1 := by
    have he := ringClassArtinEquiv (intAddMulOrder K m)
    rw [Nat.card_congr he.toEquiv, IsGalois.card_aut_eq_finrank, hfin]
  omega

/-! ### 3.2 Reusable index-`q` sublattice classification for `O_f`-ideals (`q ∤ f`) -/

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem mem_intAddMulOrder_of_prime_mul_mem (f q : ℕ) [NeZero f] (hq : q.Prime)
    (hndvd : ¬ q ∣ f) {x : 𝓞 K}
    (hx : (q : 𝓞 K) * x ∈ (intAddMulOrder K f).toRingOfIntegers) :
    x ∈ (intAddMulOrder K f).toRingOfIntegers := by
  obtain ⟨a, y, hxy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hx
  have hcop : IsCoprime (q : ℤ) (f : ℤ) :=
    (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr (by exact_mod_cast hndvd)
  obtain ⟨u, v, huv⟩ := hcop
  have huvO : (u : 𝓞 K) * (q : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) = 1 := by exact_mod_cast huv
  rw [mem_toRingOfIntegers_intAddMulOrder]
  refine ⟨u * a, (u : 𝓞 K) * y + (v : 𝓞 K) * x, ?_⟩
  calc x = 1 * x := (one_mul x).symm
    _ = ((u : 𝓞 K) * (q : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K)) * x := by rw [huvO]
    _ = (u : 𝓞 K) * ((q : 𝓞 K) * x) + (v : 𝓞 K) * (f : 𝓞 K) * x := by ring
    _ = (u : 𝓞 K) * ((a : 𝓞 K) + (f : 𝓞 K) * y) + (v : 𝓞 K) * (f : 𝓞 K) * x := by rw [hxy]
    _ = ((u * a : ℤ) : 𝓞 K) + (f : 𝓞 K) * ((u : 𝓞 K) * y + (v : 𝓞 K) * x) := by push_cast; ring

private def mulSubring (S : AddSubgroup K) : Subring K where
  carrier := {x : K | ∀ y ∈ S, x * y ∈ S}
  mul_mem' ha hb y hy := by rw [mul_assoc]; exact ha _ (hb y hy)
  one_mem' y hy := by rwa [one_mul]
  add_mem' ha hb y hy := by rw [add_mul]; exact S.add_mem (ha y hy) (hb y hy)
  zero_mem' y _ := by rw [zero_mul]; exact S.zero_mem
  neg_mem' ha y hy := by rw [neg_mul]; exact S.neg_mem (ha y hy)

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem sublattice_index_prime_multiplierRing (hK : Module.finrank ℚ K = 2)
    (f q : ℕ) [NeZero f] [NeZero q] (hq : q.Prime) (hndvd : ¬ q ∣ f)
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals)
    (S : AddSubgroup K)
    (hSI : S ≤ (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
      Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup)
    (hidx : S.relIndex
      (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
        Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup = q) :
    let O_f := intAddMulOrder K f
    let O_fq := intAddMulOrder K (f * q)
    let R := mulSubring S
    O_fq.toSubalgebra.toSubring ≤ R ∧ R ≤ O_f.toSubalgebra.toSubring ∧
      (R = O_f.toSubalgebra.toSubring ∨ R = O_fq.toSubalgebra.toSubring) := by
  let O_f := intAddMulOrder K f
  let O_fq := intAddMulOrder K (f * q)
  let I_add : AddSubgroup K :=
    (((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
      Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  let R := mulSubring S
  have hqI : ∀ y ∈ I_add, (q : K) * y ∈ S := by
    intro y hy
    have hcard : Nat.card (I_add ⧸ S.addSubgroupOf I_add) = q := by
      rw [← AddSubgroup.index_eq_card]; exact hidx
    have : Finite (I_add ⧸ S.addSubgroupOf I_add) :=
      Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
    have h0 : q • (QuotientAddGroup.mk (⟨y, hy⟩ : I_add) : I_add ⧸ S.addSubgroupOf I_add) = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    simpa [AddSubgroup.mem_addSubgroupOf, nsmul_eq_mul] using h0
  have hOfq_le : O_fq.toSubalgebra.toSubring ≤ R := by
    intro x hx y hy
    have hx_int : x ∈ O_fq.toSubalgebra := hx
    obtain ⟨w, hw⟩ := O_fq.toRingOfIntegersEquiv.surjective ⟨x, hx_int⟩
    obtain ⟨a, z, haz⟩ := mem_toRingOfIntegers_intAddMulOrder.mp w.property
    have hxe : x = (a : K) + (f : K) * (q : K) * (z : K) := by
      have h1 : (w.1 : K) = x := congrArg (fun t : O_fq.toSubalgebra => (t : K)) hw
      have h2 := congrArg (algebraMap (𝓞 K) K) haz
      rw [map_add, map_mul, map_intCast, map_natCast, Nat.cast_mul] at h2
      rw [← h1]
      change (algebraMap (𝓞 K) K w.1) = _
      rw [h2]
    rw [hxe, add_mul]
    refine S.add_mem ?_ ?_
    · simpa [zsmul_eq_mul] using S.zsmul_mem hy a
    · have hfz : (f : K) * (z : K) ∈ O_f.toSubalgebra := by
        have hmem : (f : 𝓞 K) * z ∈ O_f.toRingOfIntegers := by
          rw [mem_toRingOfIntegers_intAddMulOrder]
          exact ⟨0, z, by simp⟩
        have h := (O_f.toRingOfIntegersEquiv ⟨(f : 𝓞 K) * z, hmem⟩).property
        simpa [map_mul, map_natCast] using h
      have hfzy : (f : K) * (z : K) * y ∈ I_add :=
        ((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
          Submodule O_f.toSubalgebra K).smul_mem ⟨_, hfz⟩ (hSI hy)
      have h := hqI _ hfzy
      convert h using 1
      ring
  have hR_le : R ≤ O_f.toSubalgebra.toSubring := by
    intro x hx
    have hS_ne : S.toIntSubmodule ≠ ⊥ := by
      obtain ⟨y₀, hy₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (FractionalIdeal.coeToSubmodule_ne_bot.mpr (O_f.invertible_isProper I).ne_zero)
      intro hbot
      have hq0 : (q : K) * y₀ = 0 := by
        have hm : (q : K) * y₀ ∈ S.toIntSubmodule := hqI y₀ hy₀
        rw [hbot] at hm; exact hm
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero) hy₀0 hq0
    have hI_fg : (((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
        Submodule O_f.toSubalgebra K).restrictScalars ℤ).FG := by
      obtain ⟨b, hb⟩ := O_f.exists_basis_restrictScalars_eq_span (O_f.invertible_isProper I).ne_zero
      rw [hb]
      exact Submodule.fg_span (Set.finite_range b)
    have hS_fg : S.toIntSubmodule.FG := by
      have : Module.Finite ℤ (((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
          Submodule O_f.toSubalgebra K).restrictScalars ℤ) := Module.Finite.iff_fg.mpr hI_fg
      have hle_mod : S.toIntSubmodule ≤
          ((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
            Submodule O_f.toSubalgebra K).restrictScalars ℤ := hSI
      let S' : Submodule ℤ (((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
          Submodule O_f.toSubalgebra K).restrictScalars ℤ) :=
        S.toIntSubmodule.comap (Submodule.subtype _)
      have hfg' : S'.FG := IsNoetherian.noetherian S'
      have hmap : S'.map (Submodule.subtype _) = S.toIntSubmodule :=
        Submodule.map_comap_eq_self (by simpa using hle_mod)
      rw [← hmap]
      exact hfg'.map _
    have hx_int : IsIntegral ℤ x :=
      isIntegral_of_smul_mem_submodule S.toIntSubmodule hS_ne hS_fg x fun y hy => hx y hy
    let xO : 𝓞 K := ⟨x, hx_int⟩
    have hqx_mul : (q : K) * x ∈ O_f.multiplierRing I := by
      rw [O_f.mem_multiplierRing_iff]
      intro y hy
      have h1 : (q : K) * y ∈ S := hqI y hy
      have h2 : x * ((q : K) * y) ∈ S := hx _ h1
      have h3 : (q : K) * x * y ∈ S := by convert h2 using 1; ring
      exact hSI h3
    rw [(O_f.isProperFractionalIdeal_def _).mp (O_f.invertible_isProper I)] at hqx_mul
    have hqx_O : (q : 𝓞 K) * xO ∈ O_f.toRingOfIntegers := by
      change algebraMap (𝓞 K) K ((q : 𝓞 K) * xO) ∈ O_f.toSubalgebra
      rw [map_mul, map_natCast]
      exact hqx_mul
    have hx_Of : xO ∈ O_f.toRingOfIntegers :=
      mem_intAddMulOrder_of_prime_mul_mem f q hq hndvd hqx_O
    exact hx_Of
  refine ⟨hOfq_le, hR_le, ?_⟩
  have hidx_O : O_fq.toSubalgebra.toSubring.toAddSubgroup.relIndex
      O_f.toSubalgebra.toSubring.toAddSubgroup = q := by
    let emb : 𝓞 K →+ K := (algebraMap (𝓞 K) K).toAddMonoidHom
    have h1 : O_fq.toSubalgebra.toSubring.toAddSubgroup =
        (Subalgebra.toSubmodule O_fq.toRingOfIntegers).toAddSubgroup.map emb := by
      ext z
      simp only [Subring.mem_toAddSubgroup, Subalgebra.mem_toSubring, AddSubgroup.mem_map,
        Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, emb]
      constructor
      · intro hz
        obtain ⟨w, hw⟩ := O_fq.toRingOfIntegersEquiv.surjective ⟨z, hz⟩
        exact ⟨w.1, w.2, congrArg Subtype.val hw⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
    have h2 : O_f.toSubalgebra.toSubring.toAddSubgroup =
        (Subalgebra.toSubmodule O_f.toRingOfIntegers).toAddSubgroup.map emb := by
      ext z
      simp only [Subring.mem_toAddSubgroup, Subalgebra.mem_toSubring, AddSubgroup.mem_map,
        Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, emb]
      constructor
      · intro hz
        obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective ⟨z, hz⟩
        exact ⟨w.1, w.2, congrArg Subtype.val hw⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
    rw [h1, h2, AddSubgroup.relIndex_map_map_of_injective _ _ RingOfIntegers.coe_injective]
    have hle_B : (Subalgebra.toSubmodule O_fq.toRingOfIntegers).toAddSubgroup ≤
        (Subalgebra.toSubmodule O_f.toRingOfIntegers).toAddSubgroup :=
      toRingOfIntegers_le_toRingOfIntegers_iff.mpr
        ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (dvd_mul_right f q))
    have hmul := AddSubgroup.relIndex_mul_index hle_B
    have hi1 : (Subalgebra.toSubmodule O_fq.toRingOfIntegers).toAddSubgroup.index = f * q := by
      rw [← index_eq_addSubgroup_index, index_intAddMulOrder, hK, pow_one]
    have hi2 : (Subalgebra.toSubmodule O_f.toRingOfIntegers).toAddSubgroup.index = f := by
      rw [← index_eq_addSubgroup_index, index_intAddMulOrder, hK, pow_one]
    rw [hi1, hi2] at hmul
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos f) (by rw [hmul, mul_comm])
  have hmul_R := AddSubgroup.relIndex_mul_relIndex
    O_fq.toSubalgebra.toSubring.toAddSubgroup R.toAddSubgroup
    O_f.toSubalgebra.toSubring.toAddSubgroup hOfq_le hR_le
  rw [hidx_O] at hmul_R
  rcases (Nat.dvd_prime hq).mp ⟨R.toAddSubgroup.relIndex O_f.toSubalgebra.toSubring.toAddSubgroup,
      hmul_R.symm⟩ with h1 | hq'
  · right
    have hadd : O_fq.toSubalgebra.toSubring.toAddSubgroup = R.toAddSubgroup :=
      le_antisymm hOfq_le (AddSubgroup.relIndex_eq_one.mp h1)
    exact (Subring.toAddSubgroup_injective hadd).symm
  · left
    rw [hq'] at hmul_R
    have h1 : R.toAddSubgroup.relIndex O_f.toSubalgebra.toSubring.toAddSubgroup = 1 :=
      Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using hmul_R)
    have hadd : R.toAddSubgroup = O_f.toSubalgebra.toSubring.toAddSubgroup :=
      le_antisymm hR_le (AddSubgroup.relIndex_eq_one.mp h1)
    exact Subring.toAddSubgroup_injective hadd

/-- The invertible `O_f`-ideal `𝔫̄_f = N11_bar ∩ O_f`. -/
private def idealN11_bar (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    (intAddMulOrder K f).invertibleProperFractionalIdeals :=
  (intAddMulOrder K f).integralIdealsAwayConductorToInvertible
    ((intAddMulOrder K f).integralIdealsAwayConductorEquiv.symm (N11BarPrimeTo B f hf11))

private theorem mkPic_idealN11_bar (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf11 : ¬ 11 ∣ f) :
    (intAddMulOrder K f).mkPic (idealN11_bar B f hf11) = (cN11 B f hf11)⁻¹ := by
  have h : (intAddMulOrder K f).mkPic (idealN11_bar B f hf11) =
      (intAddMulOrder K f).picClass (N11BarPrimeTo B f hf11) := rfl
  rw [h, picClass_N11Bar_eq_inv B f hf11]

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem relIndex_mul_nat_eq_sq (hK : Module.finrank ℚ K = 2)
    (f q : ℕ) [NeZero f] (hq : q.Prime)
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals) :
    let O_f := intAddMulOrder K f
    let I_add : AddSubgroup K :=
      (((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
        Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
    (I_add.map (AddMonoidHom.mulLeft (q : K))).relIndex I_add = q ^ 2 := by
  let O_f := intAddMulOrder K f
  let I_add : AddSubgroup K :=
    (((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
      Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  obtain ⟨b, hb⟩ := O_f.exists_basis_restrictScalars_eq_span (O_f.invertible_isProper I).ne_zero
  let b' : Module.Basis (Fin 2) ℚ K := b.reindex (finCongr hK)
  have hI_span : (I_add : Set K) = (Submodule.span ℤ (Set.range b') : Set K) := by
    have hrange : Set.range b' = Set.range b := b.range_reindex (finCongr hK)
    rw [hrange, ← hb]
    rfl
  have hb'_mem : ∀ i : Fin 2, b' i ∈ I_add := fun i => by
    change b' i ∈ (I_add : Set K)
    rw [hI_span]
    exact Submodule.subset_span ⟨i, rfl⟩
  let eHom : (Fin 2 → ℤ) →+ I_add :=
    { toFun := fun v => ⟨v 0 • b' 0 + v 1 • b' 1,
        I_add.add_mem (I_add.zsmul_mem (hb'_mem 0) (v 0)) (I_add.zsmul_mem (hb'_mem 1) (v 1))⟩
      map_zero' := by ext; simp
      map_add' := fun v w => by
        ext
        change ((v 0 + w 0 : ℤ) • b' 0 + (v 1 + w 1 : ℤ) • b' 1) =
          (v 0 • b' 0 + v 1 • b' 1) + (w 0 • b' 0 + w 1 • b' 1)
        simp only [zsmul_eq_mul, Int.cast_add]; ring }
  have he_bij : Function.Bijective eHom := by
    constructor
    · intro v w hvw
      have hval : (v 0 : ℚ) • b' 0 + (v 1 : ℚ) • b' 1 = (w 0 : ℚ) • b' 0 + (w 1 : ℚ) • b' 1 := by
        have h1 : v 0 • b' 0 + v 1 • b' 1 = w 0 • b' 0 + w 1 • b' 1 := congrArg Subtype.val hvw
        simpa [zsmul_eq_mul, Rat.smul_def] using h1
      have hsub : ((v 0 - w 0 : ℤ) : ℚ) • b' 0 + ((v 1 - w 1 : ℤ) : ℚ) • b' 1 = 0 := by
        push_cast; rw [sub_smul, sub_smul]; linear_combination hval
      have hli := Fintype.linearIndependent_iff.mp b'.linearIndependent
        (fun i => ((v i - w i : ℤ) : ℚ)) (by simpa [Fin.sum_univ_two] using hsub)
      ext i
      have hi : ((v i - w i : ℤ) : ℚ) = 0 := hli i
      have hi' : v i - w i = 0 := by exact_mod_cast hi
      omega
    · rintro ⟨x, hx⟩
      have hx' : x ∈ Submodule.span ℤ (Set.range b') := by
        change x ∈ (Submodule.span ℤ (Set.range b') : Set K)
        rw [← hI_span]; exact hx
      have hpair : Set.range b' = {b' 0, b' 1} := by
        ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
          Fin.exists_fin_two]
        exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      rw [hpair, Submodule.mem_span_pair] at hx'
      obtain ⟨c0, c1, hc⟩ := hx'
      refine ⟨![c0, c1], ?_⟩
      ext
      simpa [eHom] using hc
  let e : (Fin 2 → ℤ) ≃+ I_add := AddEquiv.ofBijective eHom he_bij
  let red : (Fin 2 → ℤ) →+ (Fin 2 → ZMod q) :=
    { toFun := fun v i => (v i : ZMod q)
      map_zero' := by ext i; simp
      map_add' := fun v w => by ext i; simp }
  let φ : I_add →+ (Fin 2 → ZMod q) := red.comp e.symm.toAddMonoidHom
  have : NeZero q := ⟨hq.ne_zero⟩
  have hφ_surj : Function.Surjective φ := by
    intro y
    refine ⟨e (fun i => (y i).val), ?_⟩
    simp only [φ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    ext i
    simp [red]
  have hφ_ker : φ.ker = (I_add.map (AddMonoidHom.mulLeft (q : K))).addSubgroupOf I_add := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map,
      AddMonoidHom.coe_mulLeft]
    constructor
    · intro hx
      have hdvd : ∀ i : Fin 2, (q : ℤ) ∣ e.symm x i := fun i => by
        have hi : ((e.symm x i : ℤ) : ZMod q) = 0 := congrFun hx i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
      choose w hw using hdvd
      refine ⟨(e w : K), (e w).2, ?_⟩
      have heq : e.symm x = (q : ℤ) • w := by
        ext i; simp [hw i]
      have hx' : x = e ((q : ℤ) • w) := by rw [← heq, AddEquiv.apply_symm_apply]
      have hval : (x : K) = (q : ℤ) • (e w : K) := by
        rw [hx', map_zsmul]; rfl
      simpa [zsmul_eq_mul] using hval.symm
    · rintro ⟨y, hy, hyx⟩
      have hxeq : x = (q : ℤ) • (⟨y, hy⟩ : I_add) := by
        ext; simpa [zsmul_eq_mul] using hyx.symm
      rw [hxeq, map_zsmul]
      ext i
      simp [φ, red]
  change ((I_add.map (AddMonoidHom.mulLeft (q : K))).addSubgroupOf I_add).index = q ^ 2
  rw [AddSubgroup.index_eq_card, ← hφ_ker]
  have heq := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
  rw [Nat.card_congr heq.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
/-- If an index-`q` (`q ∤ f`) sublattice `S ≤ I` is `O_f`-stable, then `S` arises from an ideal
`M` of `𝓞 K` strictly between `(q)` and `⊤` via `S = (M ∩ O_f) · I`. -/
private theorem exists_ideal_extension_of_sublattice_index_prime (hK : Module.finrank ℚ K = 2)
    (f q : ℕ) [NeZero f] (hq : q.Prime) (hndvd : ¬ q ∣ f)
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals)
    (S : AddSubgroup K)
    (hSI : S ≤ (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
      Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup)
    (hidx : S.relIndex
      (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
        Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup = q)
    (hOf : ∀ a ∈ (intAddMulOrder K f).toSubalgebra, ∀ y ∈ S, a * y ∈ S) :
    ∃ M : Ideal (𝓞 K), Ideal.span {(q : 𝓞 K)} ≤ M ∧ M ≠ ⊤ ∧ M ≠ Ideal.span {(q : 𝓞 K)} ∧
      (∀ x : K, x ∈ S ↔ x ∈
        (((M.comap (intAddMulOrder K f).toRingOfIntegers.val).map
          (intAddMulOrder K f).toRingOfIntegersEquiv.toRingHom :
            Ideal (intAddMulOrder K f).toSubalgebra) :
          FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) *
            (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K)) := by
  let O_f := intAddMulOrder K f
  let I_frac : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K := I
  let I_add : AddSubgroup K :=
    ((I_frac : Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  have hqI : ∀ y ∈ I_add, (q : K) * y ∈ S := by
    intro y hy
    have hcard : Nat.card (I_add ⧸ S.addSubgroupOf I_add) = q := by
      rw [← AddSubgroup.index_eq_card]; exact hidx
    have : Finite (I_add ⧸ S.addSubgroupOf I_add) :=
      Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
    have h0 : q • (QuotientAddGroup.mk (⟨y, hy⟩ : I_add) : I_add ⧸ S.addSubgroupOf I_add) = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    simpa [AddSubgroup.mem_addSubgroupOf, nsmul_eq_mul] using h0
  let S_mod : Submodule O_f.toSubalgebra K :=
    { carrier := S
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun a _ hx => hOf a.1 a.2 _ hx }
  let F_S : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K :=
    ⟨S_mod, by
      obtain ⟨a, ha, haS⟩ := I_frac.isFractional
      exact ⟨a, ha, fun b hb => haS b (hSI hb)⟩⟩
  have hFS_le : F_S ≤ I_frac := fun x hx => hSI hx
  let I_inv : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K :=
    ((I⁻¹ : O_f.invertibleProperFractionalIdeals) : FractionalIdeal _ K)
  have hI_mul_inv : I_frac * I_inv = 1 := by
    change (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) *
      ((I⁻¹ : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv_mul_I : I_inv * I_frac = 1 := by rw [mul_comm, hI_mul_inv]
  let Q_frac : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K := F_S * I_inv
  have hQ_le_one : Q_frac ≤ 1 := by
    calc Q_frac = F_S * I_inv := rfl
      _ ≤ I_frac * I_inv := mul_le_mul_of_nonneg_right hFS_le bot_le
      _ = 1 := hI_mul_inv
  have hFS_eq : F_S = Q_frac * I_frac := by
    dsimp only [Q_frac]
    rw [mul_assoc, hinv_mul_I, mul_one]
  let A_sub : Ideal O_f.toSubalgebra :=
    { carrier := {a : O_f.toSubalgebra | (a : K) ∈ Q_frac}
      add_mem' := fun ha hb => Q_frac.val.add_mem ha hb
      zero_mem' := Q_frac.val.zero_mem
      smul_mem' := fun c _ hx => Q_frac.val.smul_mem c hx }
  have hA_coe : (A_sub : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) = Q_frac := by
    apply FractionalIdeal.ext
    intro x
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      have hx1 : x ∈ (1 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := hQ_le_one hx
      rw [FractionalIdeal.mem_one_iff] at hx1
      obtain ⟨a, rfl⟩ := hx1
      exact ⟨a, hx, rfl⟩
  have hq_mem_Asub : (q : O_f.toSubalgebra) ∈ A_sub := by
    change ((q : O_f.toSubalgebra) : K) ∈ Q_frac
    have hle : FractionalIdeal.spanSingleton (nonZeroDivisors O_f.toSubalgebra) (q : K) * I_frac ≤
        F_S := by
      intro x hx
      rw [FractionalIdeal.mem_singleton_mul] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hqI y hy
    have hle' :
        FractionalIdeal.spanSingleton (nonZeroDivisors O_f.toSubalgebra) (q : K) ≤ Q_frac := by
      calc FractionalIdeal.spanSingleton _ (q : K)
          = FractionalIdeal.spanSingleton _ (q : K) * (I_frac * I_inv) := by
              rw [hI_mul_inv, mul_one]
        _ = (FractionalIdeal.spanSingleton _ (q : K) * I_frac) * I_inv := by
              rw [mul_assoc]
        _ ≤ F_S * I_inv := mul_le_mul_of_nonneg_right hle bot_le
    exact hle' (FractionalIdeal.mem_spanSingleton_self _ (q : K))
  let A : Ideal O_f.toRingOfIntegers := A_sub.comap O_f.toRingOfIntegersEquiv.toRingHom
  have hq_mem_A : (q : O_f.toRingOfIntegers) ∈ A := by
    change O_f.toRingOfIntegersEquiv (q : O_f.toRingOfIntegers) ∈ A_sub
    simpa [map_natCast] using hq_mem_Asub
  let M : Ideal (𝓞 K) := A.map O_f.toRingOfIntegers.val
  have hq_le_M : Ideal.span {(q : 𝓞 K)} ≤ M := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hq_mem_A
  have hA_eq_comap : A = M.comap O_f.toRingOfIntegers.val := by
    refine le_antisymm Ideal.le_comap_map fun x hx => ?_
    have hxM : (x : 𝓞 K) ∈ M := hx
    have hcop : IsCoprime (q : ℤ) (f : ℤ) :=
      (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr (by exact_mod_cast hndvd)
    obtain ⟨u, v, huv⟩ := hcop
    have huvO : (u : 𝓞 K) * (q : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) = 1 := by exact_mod_cast huv
    have hdecomp : ∀ y ∈ M, ∃ a ∈ A, ∃ z : 𝓞 K, y = (a : 𝓞 K) + (q : 𝓞 K) * z := by
      intro y hy
      change y ∈ Submodule.span (𝓞 K) (O_f.toRingOfIntegers.val '' (A : Set _)) at hy
      induction hy using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, ha, rfl⟩ := hw
        exact ⟨a, ha, 0, by simp⟩
      | zero => exact ⟨0, A.zero_mem, 0, by simp⟩
      | add w₁ w₂ _ _ h₁ h₂ =>
        obtain ⟨a₁, ha₁, z₁, hw₁⟩ := h₁
        obtain ⟨a₂, ha₂, z₂, hw₂⟩ := h₂
        exact ⟨a₁ + a₂, A.add_mem ha₁ ha₂, z₁ + z₂, by rw [hw₁, hw₂]; push_cast; ring⟩
      | smul c w _ hw =>
        obtain ⟨a, ha, z, hw'⟩ := hw
        have hvf : (v : 𝓞 K) * (f : 𝓞 K) * c ∈ O_f.toRingOfIntegers := by
          rw [mem_toRingOfIntegers_intAddMulOrder]
          exact ⟨0, (v : 𝓞 K) * c, by ring⟩
        let b : O_f.toRingOfIntegers := ⟨(v : 𝓞 K) * (f : 𝓞 K) * c, hvf⟩
        refine ⟨b * a, A.mul_mem_left b ha, (u : 𝓞 K) * c * (a : 𝓞 K) + c * z, ?_⟩
        change c * w = ((b * a : O_f.toRingOfIntegers) : 𝓞 K) +
          (q : 𝓞 K) * ((u : 𝓞 K) * c * (a : 𝓞 K) + c * z)
        have hba : ((b * a : O_f.toRingOfIntegers) : 𝓞 K) =
            (v : 𝓞 K) * (f : 𝓞 K) * c * (a : 𝓞 K) := rfl
        rw [hba, hw']
        calc c * ((a : 𝓞 K) + (q : 𝓞 K) * z)
            = 1 * c * (a : 𝓞 K) + (q : 𝓞 K) * (c * z) := by ring
          _ = ((u : 𝓞 K) * (q : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K)) * c * (a : 𝓞 K) +
                (q : 𝓞 K) * (c * z) := by rw [huvO]
          _ = (v : 𝓞 K) * (f : 𝓞 K) * c * (a : 𝓞 K) +
                (q : 𝓞 K) * ((u : 𝓞 K) * c * (a : 𝓞 K) + c * z) := by ring
    obtain ⟨a, ha, z, hxz⟩ := hdecomp (x : 𝓞 K) hxM
    have hqz : (q : 𝓞 K) * z ∈ O_f.toRingOfIntegers := by
      have heq : (q : 𝓞 K) * z = ((x - a : O_f.toRingOfIntegers) : 𝓞 K) := by
        change (q : 𝓞 K) * z = (x : 𝓞 K) - (a : 𝓞 K)
        linear_combination -hxz
      rw [heq]
      exact (x - a).2
    have hz_mem : z ∈ O_f.toRingOfIntegers :=
      mem_intAddMulOrder_of_prime_mul_mem f q hq hndvd hqz
    let zO : O_f.toRingOfIntegers := ⟨z, hz_mem⟩
    have hx_eq : x = a + (q : O_f.toRingOfIntegers) * zO := by
      apply Subtype.ext
      simpa [zO] using hxz
    rw [hx_eq]
    exact A.add_mem ha (A.mul_mem_right zO hq_mem_A)
  have hAsub_eq :
      A_sub = (M.comap O_f.toRingOfIntegers.val).map O_f.toRingOfIntegersEquiv.toRingHom := by
    rw [← hA_eq_comap]
    exact (Ideal.map_comap_of_surjective _ O_f.toRingOfIntegersEquiv.surjective A_sub).symm
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    have hA_top : A = ⊤ := by rw [hA_eq_comap, htop, Ideal.comap_top]
    have hAsub_top : A_sub = ⊤ := by
      rw [hAsub_eq, ← hA_eq_comap, hA_top, Ideal.map_top]
    have hQ1 : Q_frac = 1 := by
      rw [← hA_coe, hAsub_top, FractionalIdeal.coeIdeal_top]
    have hSI_eq : S = I_add := by
      ext x
      change x ∈ F_S ↔ x ∈ I_frac
      rw [hFS_eq, hQ1, one_mul]
    rw [hSI_eq, AddSubgroup.relIndex_self] at hidx
    exact hq.ne_one hidx.symm
  have hM_ne_span : M ≠ Ideal.span {(q : 𝓞 K)} := by
    intro hspan
    have hA_span : A = Ideal.span {(q : O_f.toRingOfIntegers)} := by
      rw [hA_eq_comap, hspan]
      ext x
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨z, hz⟩
        have hz_mem : z ∈ O_f.toRingOfIntegers :=
          mem_intAddMulOrder_of_prime_mul_mem f q hq hndvd (hz ▸ x.2)
        refine ⟨⟨z, hz_mem⟩, Subtype.ext hz⟩
      · rintro ⟨z, hz⟩
        exact ⟨z.1, congrArg Subtype.val hz⟩
    have hAsub_span : A_sub = Ideal.span {(q : O_f.toSubalgebra)} := by
      rw [hAsub_eq, ← hA_eq_comap, hA_span, Ideal.map_span, Set.image_singleton, map_natCast]
    have hQ_span :
        Q_frac = FractionalIdeal.spanSingleton (nonZeroDivisors O_f.toSubalgebra) (q : K) := by
      rw [← hA_coe, hAsub_span, FractionalIdeal.coeIdeal_span_singleton]
      rfl
    have hS_eq : S = I_add.map (AddMonoidHom.mulLeft (q : K)) := by
      ext x
      change x ∈ F_S ↔ _
      rw [hFS_eq, hQ_span, FractionalIdeal.mem_singleton_mul]
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩⟩
    rw [hS_eq, relIndex_mul_nat_eq_sq hK f q hq I] at hidx
    have h2 : 2 ≤ q := hq.two_le
    nlinarith
  refine ⟨M, hq_le_M, hM_ne_top, hM_ne_span, fun x => ?_⟩
  change x ∈ F_S ↔ _
  rw [hFS_eq, ← hA_coe, hAsub_eq]

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
/-- If an index-`q` (`q ∤ f`) sublattice `S ≤ I` has multiplier ring `O_{f * q}`, then `S` is a
proper invertible `O_{f * q}`-ideal whose extension to `O_f` is `I`. -/
private theorem sublattice_index_prime_isProper_and_span (hK : Module.finrank ℚ K = 2)
    (f q : ℕ) [NeZero f] [NeZero q] (hq : q.Prime)
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals)
    (S : AddSubgroup K)
    (hSI : S ≤ (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
      Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup)
    (hidx : S.relIndex
      (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
        Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup = q)
    (hR : (∀ x : K, (∀ y ∈ S, x * y ∈ S) ↔ x ∈ (intAddMulOrder K (f * q)).toSubalgebra)) :
    ∃ J : (intAddMulOrder K (f * q)).invertibleProperFractionalIdeals,
      (∀ x : K, x ∈ S ↔
        x ∈ (J : FractionalIdeal (nonZeroDivisors (intAddMulOrder K (f * q)).toSubalgebra) K)) ∧
      (conductorOrderHom hK f q).mapInvertible J = I := by
  let O_f := intAddMulOrder K f
  let O_fq := intAddMulOrder K (f * q)
  let I_frac : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K := I
  let I_add : AddSubgroup K :=
    ((I_frac : Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  have hqI : ∀ y ∈ I_add, (q : K) * y ∈ S := by
    intro y hy
    have hcard : Nat.card (I_add ⧸ S.addSubgroupOf I_add) = q := by
      rw [← AddSubgroup.index_eq_card]; exact hidx
    have : Finite (I_add ⧸ S.addSubgroupOf I_add) :=
      Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
    have h0 : q • (QuotientAddGroup.mk (⟨y, hy⟩ : I_add) : I_add ⧸ S.addSubgroupOf I_add) = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    simpa [AddSubgroup.mem_addSubgroupOf, nsmul_eq_mul] using h0
  have hq_Of_le : ∀ x ∈ O_f.toSubalgebra, (q : K) * x ∈ O_fq.toSubalgebra := by
    intro x hx
    obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective ⟨x, hx⟩
    obtain ⟨a, z, haz⟩ := mem_toRingOfIntegers_intAddMulOrder.mp w.2
    have hmem : (q : 𝓞 K) * w.1 ∈ O_fq.toRingOfIntegers := by
      rw [mem_toRingOfIntegers_intAddMulOrder]
      refine ⟨(q : ℤ) * a, z, ?_⟩
      rw [haz]; push_cast; ring
    have h := (O_fq.toRingOfIntegersEquiv ⟨(q : 𝓞 K) * w.1, hmem⟩).2
    have hwval : algebraMap (𝓞 K) K w.1 = x := congrArg Subtype.val hw
    change algebraMap (𝓞 K) K ((q : 𝓞 K) * w.1) ∈ O_fq.toSubalgebra at h
    rwa [map_mul, map_natCast, hwval] at h
  let S_mod : Submodule O_fq.toSubalgebra K :=
    { carrier := S
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun a _ hx => (hR a.1).mpr a.2 _ hx }
  have hS_frac : IsFractional (nonZeroDivisors O_fq.toSubalgebra) S_mod := by
    obtain ⟨a, ha, haI⟩ := I_frac.isFractional
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      have ha' : a = 0 := Subtype.ext h0
      rw [ha'] at ha
      exact nonZeroDivisors.coe_ne_zero ⟨0, ha⟩ rfl
    let a' : O_fq.toSubalgebra := ⟨(q : K) * (a : K), hq_Of_le a.1 a.2⟩
    have ha'0 : a' ≠ 0 := by
      intro h0
      have : (q : K) * (a : K) = 0 := congrArg Subtype.val h0
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero) ha0 this
    refine ⟨a', mem_nonZeroDivisors_of_ne_zero ha'0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := haI b (hSI hb)
    refine ⟨⟨(q : K) * (c : K), hq_Of_le c.1 c.2⟩, ?_⟩
    change (q : K) * (c : K) = (q : K) * (a : K) * b
    have hc' : (c : K) = (a : K) * b := hc
    rw [hc']; ring
  let F_S : FractionalIdeal (nonZeroDivisors O_fq.toSubalgebra) K := ⟨S_mod, hS_frac⟩
  have hFS_ne0 : F_S ≠ 0 := by
    obtain ⟨y₀, hy₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (FractionalIdeal.coeToSubmodule_ne_bot.mpr (O_f.invertible_isProper I).ne_zero)
    intro h0
    have hm : (q : K) * y₀ ∈ F_S := hqI y₀ hy₀
    rw [h0, FractionalIdeal.mem_zero_iff] at hm
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero) hy₀0 hm
  have hFS_proper : O_fq.IsProperFractionalIdeal F_S := by
    rw [O_fq.isProperFractionalIdeal_def]
    ext x
    rw [O_fq.mem_multiplierRing_iff]
    exact hR x
  have hFS_unit : IsUnit F_S :=
    IsProperFractionalIdeal.isUnit_of_finrank_eq_two hK hFS_proper
  let J : O_fq.invertibleProperFractionalIdeals := hFS_unit.unit
  have hJ_coe : (J : FractionalIdeal (nonZeroDivisors O_fq.toSubalgebra) K) = F_S :=
    hFS_unit.unit_spec
  refine ⟨J, fun x => by rw [hJ_coe]; rfl, ?_⟩
  apply Units.ext
  apply FractionalIdeal.ext
  intro x
  rw [Hom.coe_mapInvertible, Hom.mem_mapFractionalIdeal_iff, hJ_coe]
  let E_mod : Submodule O_f.toSubalgebra K :=
    Submodule.span O_f.toSubalgebra ((conductorOrderHom hK f q) '' (F_S : Set K))
  have hE_eq : E_mod = Submodule.span O_f.toSubalgebra (S : Set K) := by
    dsimp only [E_mod]
    congr 1
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  let E_add : AddSubgroup K := (E_mod.restrictScalars ℤ).toAddSubgroup
  have hSE : S ≤ E_add := by
    intro y hy
    change y ∈ E_mod
    rw [hE_eq]
    exact Submodule.subset_span hy
  have hEI : E_add ≤ I_add := by
    intro y hy
    change y ∈ E_mod at hy
    rw [hE_eq] at hy
    have hle : Submodule.span O_f.toSubalgebra (S : Set K) ≤
        (I_frac : Submodule O_f.toSubalgebra K) := by
      rw [Submodule.span_le]
      exact hSI
    exact hle hy
  have hmul := AddSubgroup.relIndex_mul_relIndex S E_add I_add hSE hEI
  rw [hidx] at hmul
  have hE_ne_S : E_add ≠ S := by
    intro hES
    have hOf_le_Ofq : O_f.toSubalgebra ≤ O_fq.toSubalgebra := by
      intro a ha
      rw [← hR a]
      intro y hy
      have : a * y ∈ E_add := by
        change (⟨a, ha⟩ : O_f.toSubalgebra) • y ∈ E_mod
        rw [hE_eq]
        exact Submodule.smul_mem _ (⟨a, ha⟩ : O_f.toSubalgebra) (Submodule.subset_span hy)
      rwa [hES] at this
    have hdvd : f * q ∣ f :=
      (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mp hOf_le_Ofq
    have hle : f * q ≤ f := Nat.le_of_dvd (NeZero.pos f) hdvd
    have h2 : 2 ≤ q := hq.two_le
    nlinarith [NeZero.pos f]
  have hSE_dvd : S.relIndex E_add ∣ q := ⟨E_add.relIndex I_add, hmul.symm⟩
  rcases (Nat.dvd_prime hq).mp hSE_dvd with h1 | hq'
  · exfalso
    exact hE_ne_S (le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) hSE)
  · rw [hq'] at hmul
    have h1 : E_add.relIndex I_add = 1 :=
      Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using hmul)
    have hEI_eq : E_add = I_add := le_antisymm hEI (AddSubgroup.relIndex_eq_one.mp h1)
    change x ∈ E_add ↔ x ∈ I_add
    rw [hEI_eq]

/-- Complete classification of index-`11` sublattices of an invertible `O_f`-ideal (`11 ∤ f`):
either `idealN11 * I`, `idealN11_bar * I`, or a proper invertible `O_{11f}`-ideal extending to
`I`. -/
private theorem index_eleven_sublattice_classification (B : HeegnerBase11 K hK)
    (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f)
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals)
    (S : AddSubgroup K)
    (hSI : S ≤ (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
      Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup)
    (hidx : S.relIndex
      (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
        Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup = 11) :
    (∀ x : K, x ∈ S ↔
      x ∈ ((idealN11 B f hf11 * I : (intAddMulOrder K f).invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K)) ∨
    (∀ x : K, x ∈ S ↔
      x ∈ ((idealN11_bar B f hf11 * I : (intAddMulOrder K f).invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K)) ∨
    ∃ J : (intAddMulOrder K (f * 11)).invertibleProperFractionalIdeals,
      (∀ x : K, x ∈ S ↔
        x ∈ (J : FractionalIdeal (nonZeroDivisors (intAddMulOrder K (f * 11)).toSubalgebra) K)) ∧
      (conductorOrderHom hK f 11).mapInvertible J = I := by
  have h11 : Nat.Prime 11 := by norm_num
  have : NeZero (11 : ℕ) := ⟨by norm_num⟩
  have ⟨_, _, hR_cases⟩ := sublattice_index_prime_multiplierRing hK f 11 h11 hf11 I S hSI hidx
  rcases hR_cases with hR_Of | hR_Of11
  · have hOf : ∀ a ∈ (intAddMulOrder K f).toSubalgebra, ∀ y ∈ S, a * y ∈ S := fun a ha y hy => by
      have hm : a ∈ mulSubring S := by rw [hR_Of]; exact ha
      exact hm y hy
    obtain ⟨M, h11_le, hM_ne_top, hM_ne_span, hS_iff⟩ :=
      exists_ideal_extension_of_sublattice_index_prime hK f 11 h11 hf11 I S hSI hidx hOf
    have hM_cases : M = N11 B ∨ M = N11_bar B := by
      have hdvd : M ∣ N11 B * N11_bar B :=
        Ideal.dvd_iff_le.mpr (by rw [N11_mul_N11_bar B]; exact h11_le)
      by_cases hMN : M ≤ N11 B
      · obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hMN
        have hQ_dvd : Q ∣ N11_bar B := by
          obtain ⟨R', hR'⟩ := hdvd
          refine ⟨R', mul_left_cancel₀ (N11_ne_bot B) ?_⟩
          rw [← mul_assoc, ← hQ, hR']
        have hQ_le : N11_bar B ≤ Q := Ideal.dvd_iff_le.mp hQ_dvd
        by_cases hQt : Q = ⊤
        · left; rw [hQ, hQt, Ideal.mul_top]
        · exfalso
          have hQN : N11_bar B = Q := (isMaximal_N11_bar B).eq_of_le hQt hQ_le
          rw [← hQN, N11_mul_N11_bar B] at hQ
          exact hM_ne_span hQ
      · right
        have hsup : M ⊔ N11 B = ⊤ := by
          by_contra hne
          have heq : N11 B = M ⊔ N11 B := (isMaximal_N11 B).eq_of_le hne le_sup_right
          exact hMN (heq ▸ le_sup_left)
        have hcop : IsCoprime M (N11 B) := Ideal.isCoprime_iff_sup_eq.mpr hsup
        have hMdvd : M ∣ N11_bar B := hcop.dvd_of_dvd_mul_left hdvd
        exact ((isMaximal_N11_bar B).eq_of_le hM_ne_top (Ideal.dvd_iff_le.mp hMdvd)).symm
    rcases hM_cases with rfl | rfl
    · left
      have hIdeq :
          (((N11 B).comap (intAddMulOrder K f).toRingOfIntegers.val).map
              (intAddMulOrder K f).toRingOfIntegersEquiv.toRingHom :
                FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) =
            (idealN11 B f hf11 : FractionalIdeal _ K) := by
        rw [idealN11, (intAddMulOrder K f).coe_integralIdealsAwayConductorToInvertible_apply]
        congr 1
      intro x
      rw [hS_iff x, Units.val_mul, hIdeq]
    · right; left
      have hIdeq :
          (((N11_bar B).comap (intAddMulOrder K f).toRingOfIntegers.val).map
              (intAddMulOrder K f).toRingOfIntegersEquiv.toRingHom :
                FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) =
            (idealN11_bar B f hf11 : FractionalIdeal _ K) := by
        rw [idealN11_bar, (intAddMulOrder K f).coe_integralIdealsAwayConductorToInvertible_apply]
        congr 1
      intro x
      rw [hS_iff x, Units.val_mul, hIdeq]
  · right; right
    refine sublattice_index_prime_isProper_and_span hK f 11 h11 I S hSI hidx fun x => ?_
    change x ∈ mulSubring S ↔ _
    rw [hR_Of11]; rfl

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
/-- For an inert prime `q ∤ f`, every index-`q` sublattice of an invertible `O_f`-ideal `I` is a
proper invertible `O_{fq}`-ideal extending to `I`. -/
private theorem index_inert_sublattice_isProper_and_span (hK : Module.finrank ℚ K = 2)
    (f q : ℕ) [NeZero f] [NeZero q] (hq : q.Prime) (hndvd : ¬ q ∣ f)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals)
    (S : AddSubgroup K)
    (hSI : S ≤ (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
      Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup)
    (hidx : S.relIndex
      (((I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
        Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup = q) :
    ∃ J : (intAddMulOrder K (f * q)).invertibleProperFractionalIdeals,
      (∀ x : K, x ∈ S ↔
        x ∈ (J : FractionalIdeal (nonZeroDivisors (intAddMulOrder K (f * q)).toSubalgebra) K)) ∧
      (conductorOrderHom hK f q).mapInvertible J = I := by
  have ⟨_, _, hR_cases⟩ := sublattice_index_prime_multiplierRing hK f q hq hndvd I S hSI hidx
  rcases hR_cases with hR_Of | hR_Ofq
  · exfalso
    have hOf : ∀ a ∈ (intAddMulOrder K f).toSubalgebra, ∀ y ∈ S, a * y ∈ S := fun a ha y hy => by
      have hm : a ∈ mulSubring S := by rw [hR_Of]; exact ha
      exact hm y hy
    obtain ⟨M, hq_le, hM_ne_top, hM_ne_span, _⟩ :=
      exists_ideal_extension_of_sublattice_index_prime hK f q hq hndvd I S hSI hidx hOf
    have hne_bot : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨(q : 𝓞 K), Ideal.mem_span_singleton_self _, ?_⟩
      exact_mod_cast hq.ne_zero
    have hmax : (Ideal.span {(q : 𝓞 K)}).IsMaximal := hinert.isMaximal hne_bot
    exact hM_ne_span (hmax.eq_of_le hM_ne_top hq_le).symm
  · refine sublattice_index_prime_isProper_and_span hK f q hq I S hSI hidx fun x => ?_
    change x ∈ mulSubring S ↔ _
    rw [hR_Ofq]; rfl

/-! ### 3.3 Twelve-point fiber uniqueness on `X₀(11)` -/

private theorem j_eq_jPic_of_homothetic (B : HeegnerBase11 K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK)
    (m : ℕ) [NeZero m] (I : (intAddMulOrder K m).invertibleProperFractionalIdeals)
    (τ : ℍ) (u : ℂˣ)
    (hτ : ((u • τ.periodPair).lattice : Set ℂ) =
      B.ιK '' (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K m).toSubalgebra) K)) :
    TauCeti.ModularForm.j τ = jPic K hK ψ m ((intAddMulOrder K m).mkPic I) := by
  rw [jPic, hψ, jPicOfEmbedding_mkPic_eq hK B.ιK m I hτ]
  have h := PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul
    (L := τ.periodPair) (L' := u • τ.periodPair) (c := u) rfl
  rw [h, UpperHalfPlane.weierstrassCurve_j_periodPair]

private theorem X_ne_sixteen_of_j_eleven_not_mem_range (B : HeegnerBase11 K hK)
    (z : ℍ) (hj : TauCeti.ModularForm.j (scaleGL 11 • z) ∉ Set.range B.ιK) :
    X z ≠ 16 := by
  classical
  intro hX
  have hcurve := curve_identity z
  rw [hX] at hcurve
  have hfac : (Y z - 60) * (Y z + 61) = 0 := by linear_combination hcurve
  have hY60 : Y z = 60 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hY : Y z = -61 := by linear_combination h2
      apply point11C_ne_T11 z
      rw [point11C_eq_some, T11_eq_some, Affine.Point.some.injEq]
      exact ⟨hX, hY⟩
  have hpt_neg : point11C z = -T11 := by
    rw [point11C_eq_some, T11_eq_some, Affine.Point.neg_some, Affine.Point.some.injEq]
    refine ⟨hX, ?_⟩
    rw [hY60]
    simp [Affine.negY]
    norm_num
  have hpt_w : point11C (w11 z) = -ElevenFive.P11 (F := ℂ) (by norm_num) := by
    rw [point11C_w11, hpt_neg, sub_neg_eq_add, ← two_nsmul]
    exact ElevenFive.two_nsmul_R (F := ℂ) (by norm_num)
  have hXYw : X (w11 z) = 5 ∧ Y (w11 z) = -6 := by
    rw [point11C_eq_some, ElevenFive.P11, Affine.Point.neg_some, Affine.Point.some.injEq] at hpt_w
    refine ⟨hpt_w.1, ?_⟩
    rw [hpt_w.2]
    simp [Affine.negY]
    norm_num
  have hXw16 : X (w11 z) ≠ 16 := by rw [hXYw.1]; norm_num
  have hjw : TauCeti.ModularForm.j (w11 z) = B.ιK (J1 (5 : K) (-6)) := by
    rw [← J1_XY_eq_j hXw16, hXYw.1, hXYw.2]
    simpa [map_ofNat, map_neg] using J1_map B.ιK (5 : K) (-6)
  have hj_eq : TauCeti.ModularForm.j (scaleGL 11 • z) = TauCeti.ModularForm.j (w11 z) := by
    have hw : w11 z = ModularGroup.S • (scaleGL 11 • z) := by
      apply UpperHalfPlane.ext
      rw [coe_w11]
      have hS : ((ModularGroup.S • (scaleGL 11 • z) : ℍ) : ℂ) =
          -((scaleGL 11 • z : ℍ) : ℂ)⁻¹ := by
        simpa using congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul (scaleGL 11 • z))
      rw [hS, coe_scaleGL_smul]
      push_cast; ring
    rw [hw, TauCeti.ModularForm.j_smul_SL2Z]
  exact hj ⟨J1 (5 : K) (-6), by rw [← hjw, hj_eq]⟩

private theorem X_w11_ne_sixteen_of_j_not_mem_range (B : HeegnerBase11 K hK)
    (z : ℍ) (hj : TauCeti.ModularForm.j z ∉ Set.range B.ιK) :
    X (w11 z) ≠ 16 := by
  have hj' : TauCeti.ModularForm.j (scaleGL 11 • w11 z) ∉ Set.range B.ιK := by
    have heq : TauCeti.ModularForm.j (scaleGL 11 • w11 z) = TauCeti.ModularForm.j z := by
      have hw : w11 (w11 z) = ModularGroup.S • (scaleGL 11 • w11 z) := by
        apply UpperHalfPlane.ext
        rw [coe_w11]
        have hS : ((ModularGroup.S • (scaleGL 11 • w11 z) : ℍ) : ℂ) =
            -((scaleGL 11 • w11 z : ℍ) : ℂ)⁻¹ := by
          simpa using congrArg UpperHalfPlane.coe
            (UpperHalfPlane.modular_S_smul (scaleGL 11 • w11 z))
        rw [hS, coe_scaleGL_smul]
        push_cast; ring
      have hj1 : TauCeti.ModularForm.j (w11 (w11 z)) =
          TauCeti.ModularForm.j (scaleGL 11 • w11 z) := by
        rw [hw, TauCeti.ModularForm.j_smul_SL2Z]
      rw [w11_w11 z] at hj1
      exact hj1.symm
    rwa [heq]
  exact X_ne_sixteen_of_j_eleven_not_mem_range B (w11 z) hj'

/-- The `12` explicit `Γ₀(11)\SL₂(ℤ)` coset representatives `{S} ∪ {!![1, 0; k, 1] | k < 11}`. -/
private def cosetMat11 : Option (Fin 11) → SL(2, ℤ)
  | none => ModularGroup.S
  | some k => ⟨!![1, 0; (k : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩

private theorem cosetMat11_some_zero : cosetMat11 (some 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cosetMat11]

/-- Auxiliary homothety factor for each of the `12` index-`11` sublattices of `τ.periodPair`. -/
private noncomputable def cosetScale11 (τ : ℍ) : Option (Fin 11) → ℂˣ
  | none => Units.mk0 (τ : ℂ) τ.ne_zero
  | some k => Units.mk0 ((k.1 : ℂ) * (τ : ℂ) + 1) (by
      intro h0
      by_cases hk : k.1 = 0
      · simp [hk] at h0
      · have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, Complex.one_im, Complex.zero_im] at him
        have hpos : (0 : ℝ) < (k.1 : ℝ) * (τ : ℂ).im :=
          mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) τ.im_pos
        linarith)

private theorem cosetScale11_smul_sub (τ : ℍ) (i : Option (Fin 11)) :
    (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice ≤
      τ.periodPair.lattice := by
  cases i with
  | none =>
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    have h1 : (cosetScale11 τ none : ℂ) *
        (scaleGL 11 • (cosetMat11 none • τ)).periodPair.ω₁ = -11 := by
      simp only [cosetScale11, cosetMat11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        coe_scaleGL_smul, UpperHalfPlane.modular_S_smul]
      have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
      push_cast; field_simp
    have h2 : (cosetScale11 τ none : ℂ) *
        (scaleGL 11 • (cosetMat11 none • τ)).periodPair.ω₂ = (τ : ℂ) := by
      simp [cosetScale11]
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
    refine PeriodPair.mem_lattice.mpr ⟨n, m * (-11), ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
    push_cast; ring
  | some k =>
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    have hden0 : (k.1 : ℂ) * (τ : ℂ) + 1 ≠ 0 := (cosetScale11 τ (some k)).ne_zero
    have hγ : ((cosetMat11 (some k) • τ : ℍ) : ℂ) = (τ : ℂ) / ((k.1 : ℂ) * (τ : ℂ) + 1) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [cosetMat11]
    have h1 : (cosetScale11 τ (some k) : ℂ) *
        (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₁ = 11 * (τ : ℂ) := by
      simp only [cosetScale11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, coe_scaleGL_smul, hγ]
      push_cast; field_simp
    have h2 : (cosetScale11 τ (some k) : ℂ) *
        (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₂ = (k.1 : ℂ) * (τ : ℂ) + 1 := by
      simp [cosetScale11]
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
    refine PeriodPair.mem_lattice.mpr ⟨11 * m + (k.1 : ℤ) * n, n, ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
    push_cast; ring

private theorem cosetScale11_smul_relIndex (τ : ℍ) (i : Option (Fin 11)) :
    (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice.toAddSubgroup.relIndex
      τ.periodPair.lattice.toAddSubgroup = 11 := by
  cases i with
  | none =>
    have h1 : (0 : ℤ) * τ.periodPair.ω₁ + (-11 : ℤ) * τ.periodPair.ω₂ =
        (cosetScale11 τ none : ℂ) * (scaleGL 11 • (cosetMat11 none • τ)).periodPair.ω₁ := by
      simp only [cosetScale11, cosetMat11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, UpperHalfPlane.modular_S_smul]
      have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
      push_cast; field_simp; ring
    have h2 : (1 : ℤ) * τ.periodPair.ω₁ + (0 : ℤ) * τ.periodPair.ω₂ =
        (cosetScale11 τ none : ℂ) * (scaleGL 11 • (cosetMat11 none • τ)).periodPair.ω₂ := by
      simp [cosetScale11]
    rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (cosetScale11 τ none) h1 h2]
    norm_num
  | some k =>
    have hden0 : (k.1 : ℂ) * (τ : ℂ) + 1 ≠ 0 := (cosetScale11 τ (some k)).ne_zero
    have hγ : ((cosetMat11 (some k) • τ : ℍ) : ℂ) = (τ : ℂ) / ((k.1 : ℂ) * (τ : ℂ) + 1) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [cosetMat11]
    have h1 : (11 : ℤ) * τ.periodPair.ω₁ + (0 : ℤ) * τ.periodPair.ω₂ =
        (cosetScale11 τ (some k) : ℂ) * (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₁ := by
      simp only [cosetScale11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, hγ]
      have hmul : ((k.1 : ℂ) * (τ : ℂ) + 1) * ((11 : ℂ) * ((τ : ℂ) / ((k.1 : ℂ) * (τ : ℂ) + 1))) =
          11 * (τ : ℂ) := by
        field_simp
      push_cast
      linear_combination -hmul
    have h2 : (k.1 : ℤ) * τ.periodPair.ω₁ + (1 : ℤ) * τ.periodPair.ω₂ =
        (cosetScale11 τ (some k) : ℂ) * (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₂ := by
      simp [cosetScale11]
    rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (cosetScale11 τ (some k)) h1 h2]
    norm_num

private theorem cosetScale11_lattice_injective (τ : ℍ) :
    Function.Injective fun i : Option (Fin 11) =>
      (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice := by
  have huniq : ∀ (a b c d : ℤ), (a : ℂ) * (τ : ℂ) + (b : ℂ) = (c : ℂ) * (τ : ℂ) + (d : ℂ) →
      a = c ∧ b = d := by
    intro a b c d h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero] at him
    have hacR : (a : ℝ) = (c : ℝ) := mul_right_cancel₀ τ.im_pos.ne' him
    have hac : a = c := by exact_mod_cast hacR
    subst hac
    have hbdC : (b : ℂ) = (d : ℂ) := by linear_combination h
    exact ⟨rfl, by exact_mod_cast hbdC⟩
  have hmem_some : ∀ (k : Fin 11) (a b : ℤ),
      (a : ℂ) * (τ : ℂ) + (b : ℂ) ∈
        (cosetScale11 τ (some k) • (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair).lattice →
      (11 : ℤ) ∣ (a - (k.1 : ℤ) * b) := by
    intro k a b h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    have hden0 : (k.1 : ℂ) * (τ : ℂ) + 1 ≠ 0 := (cosetScale11 τ (some k)).ne_zero
    have hγ : ((cosetMat11 (some k) • τ : ℍ) : ℂ) = (τ : ℂ) / ((k.1 : ℂ) * (τ : ℂ) + 1) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [cosetMat11]
    have h1 : (cosetScale11 τ (some k) : ℂ) *
        (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₁ = 11 * (τ : ℂ) := by
      simp only [cosetScale11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, coe_scaleGL_smul, hγ]
      push_cast; field_simp
    have h2 : (cosetScale11 τ (some k) : ℂ) *
        (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₂ = (k.1 : ℂ) * (τ : ℂ) + 1 := by
      simp [cosetScale11]
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2] at hmn
    have heq : ((11 * m + (k.1 : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ) =
        (a : ℂ) * (τ : ℂ) + (b : ℂ) := by
      push_cast; linear_combination hmn
    obtain ⟨ha, hb⟩ := huniq _ _ _ _ heq
    subst hb
    refine ⟨m, ?_⟩
    linarith
  intro i j hij
  dsimp only at hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k =>
      exfalso
      have hτ_mem : (τ : ℂ) ∈
          (cosetScale11 τ none • (scaleGL 11 • (cosetMat11 none • τ)).periodPair).lattice := by
        refine PeriodPair.mem_lattice.mpr ⟨0, 1, ?_⟩
        simp [cosetScale11]
      rw [hij] at hτ_mem
      have hdvd := hmem_some k 1 0 (by simpa using hτ_mem)
      simp at hdvd
  | some k₁ =>
    cases j with
    | none =>
      exfalso
      have hτ_mem : (τ : ℂ) ∈
          (cosetScale11 τ none • (scaleGL 11 • (cosetMat11 none • τ)).periodPair).lattice := by
        refine PeriodPair.mem_lattice.mpr ⟨0, 1, ?_⟩
        simp [cosetScale11]
      rw [← hij] at hτ_mem
      have hdvd := hmem_some k₁ 1 0 (by simpa using hτ_mem)
      simp at hdvd
    | some k₂ =>
      congr 1
      have hmem : (k₁.1 : ℂ) * (τ : ℂ) + 1 ∈
          (cosetScale11 τ (some k₁) •
            (scaleGL 11 • (cosetMat11 (some k₁) • τ)).periodPair).lattice := by
        refine PeriodPair.mem_lattice.mpr ⟨0, 1, ?_⟩
        simp [cosetScale11]
      rw [hij] at hmem
      have hdvd := hmem_some k₂ (k₁.1 : ℤ) 1 (by simpa using hmem)
      have hlt1 : k₁.1 < 11 := k₁.2
      have hlt2 : k₂.1 < 11 := k₂.2
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : t = 0 := by nlinarith
      ext
      omega

/-- **General 12-Point Fiber Uniqueness Theorem**: for any `f ≥ 13` with `11 ∤ f`, any invertible
`O_f`-ideal `I`, and any `τ : ℍ` whose lattice is homothetic to `ιK(I)`, the point `point11C τ`
satisfies `X τ ≠ 16`, `X (w11 τ) ≠ 16`, and is the UNIQUE point `P = (x, y) ∈ 11a1(ℂ)` with
`x ≠ 16`, `J1 x y = j τ`, and `J2 P = j (scaleGL 11 • τ)`. -/
private theorem unique_point11C_of_J1_J2 (B : HeegnerBase11 K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK)
    (f : ℕ) [NeZero f] (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f)
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals)
    (τ : ℍ) (u : ℂˣ)
    (hτ : ((u • τ.periodPair).lattice : Set ℂ) =
      B.ιK '' (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K)) :
    X τ ≠ 16 ∧ X (w11 τ) ≠ 16 ∧
      ∀ (P : (curve11a2⁄ℂ).toAffine.Point) (x y : ℂ) (hns : (curve11a2⁄ℂ).toAffine.Nonsingular x y),
        P = .some x y hns → x ≠ 16 → J1 x y = TauCeti.ModularForm.j τ →
        J2 P = TauCeti.ModularForm.j (scaleGL 11 • τ) → P = point11C τ := by
  classical
  let O_f := intAddMulOrder K f
  let I_frac : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K := I
  let I_add : AddSubgroup K :=
    ((I_frac : Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  have h11 : Nat.Prime 11 := by norm_num
  have : NeZero (11 : ℕ) := ⟨by norm_num⟩
  -- Pull back the 12 index-11 sublattices of `u • τ.periodPair` to `K`.
  let subLat : Option (Fin 11) → PeriodPair := fun i =>
    (u * cosetScale11 τ i) • (scaleGL 11 • (cosetMat11 i • τ)).periodPair
  let S_K : Option (Fin 11) → AddSubgroup K := fun i =>
    (subLat i).lattice.toAddSubgroup.comap B.ιK.toAddMonoidHom
  have hsubLat_le : ∀ i, (subLat i).lattice ≤ (u • τ.periodPair).lattice := fun i z hz => by
    have hmul : (subLat i).lattice =
        (u • (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair)).lattice := by
      simp [subLat, mul_smul]
    rw [hmul, PeriodPair.lattice_smul] at hz
    rw [PeriodPair.lattice_smul]
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨v, cosetScale11_smul_sub τ i hv, rfl⟩
  have hS_K_im : ∀ i, ((subLat i).lattice : Set ℂ) = B.ιK '' (S_K i : Set K) := fun i => by
    ext z
    constructor
    · intro hz
      have hzI : z ∈ ((u • τ.periodPair).lattice : Set ℂ) := hsubLat_le i hz
      rw [hτ] at hzI
      obtain ⟨x, _, rfl⟩ := hzI
      exact ⟨x, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  have hS_K_le : ∀ i, S_K i ≤ I_add := fun i x hx => by
    have hzI : B.ιK x ∈ ((u • τ.periodPair).lattice : Set ℂ) := hsubLat_le i hx
    rw [hτ] at hzI
    obtain ⟨y, hy, hyx⟩ := hzI
    rwa [← B.ιK.injective hyx]
  have hS_K_idx : ∀ i, (S_K i).relIndex I_add = 11 := fun i => by
    have him1 : (S_K i).map B.ιK.toAddMonoidHom = (subLat i).lattice.toAddSubgroup := by
      ext z
      change z ∈ (B.ιK '' (S_K i : Set K)) ↔ z ∈ ((subLat i).lattice : Set ℂ)
      rw [hS_K_im i]
    have him2 : I_add.map B.ιK.toAddMonoidHom = (u • τ.periodPair).lattice.toAddSubgroup := by
      ext z
      change z ∈ (B.ιK '' (I_frac : Set K)) ↔ z ∈ ((u • τ.periodPair).lattice : Set ℂ)
      rw [hτ]
    rw [← AddSubgroup.relIndex_map_map_of_injective (S_K i) I_add
      (show Function.Injective B.ιK.toAddMonoidHom from B.ιK.injective), him1, him2]
    have hmapU : ∀ P : PeriodPair, (u • P).lattice.toAddSubgroup =
        P.lattice.toAddSubgroup.map (AddMonoidHom.mulLeft (u : ℂ)) := fun P => by
      ext z
      simp only [Submodule.mem_toAddSubgroup, PeriodPair.lattice_smul, Submodule.mem_map,
        AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, LinearMap.mulLeft_apply]
    have hmul : (subLat i).lattice =
        (u • (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair)).lattice := by
      simp [subLat, mul_smul]
    rw [hmul, hmapU, hmapU,
      AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ u.ne_zero)]
    exact cosetScale11_smul_relIndex τ i
  have hS_K_inj : Function.Injective S_K := by
    intro i j hij
    have hlat : (subLat i).lattice = (subLat j).lattice := by
      apply SetLike.coe_injective
      rw [hS_K_im i, hS_K_im j, hij]
    have hlat' : (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice =
        (cosetScale11 τ j • (scaleGL 11 • (cosetMat11 j • τ)).periodPair).lattice := by
      have h1 : (subLat i).lattice =
          (u • (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair)).lattice := by
        simp [subLat, mul_smul]
      have h2 : (subLat j).lattice =
          (u • (cosetScale11 τ j • (scaleGL 11 • (cosetMat11 j • τ)).periodPair)).lattice := by
        simp [subLat, mul_smul]
      rw [h1, h2] at hlat
      have h3 := PeriodPair.lattice_smul_eq_of_lattice_eq u⁻¹ hlat
      simpa [inv_smul_smul] using h3
    exact cosetScale11_lattice_injective τ hlat'
  -- Step 1: `j (scaleGL 11 • (cosetMat11 i • τ)) ∉ Set.range B.ιK` and `j τ ∉ Set.range B.ιK`.
  have hjτ_not : TauCeti.ModularForm.j τ ∉ Set.range B.ιK := by
    rw [j_eq_jPic_of_homothetic B ψ hψ f I τ u hτ]
    exact jPic_not_mem_range_ιK_of_one_lt B ψ hψ f
      (one_lt_natCard_pic_of_ge_thirteen B f hf13 hf11) _
  have hXw_ne : ∀ i : Option (Fin 11), X (w11 (cosetMat11 i • τ)) ≠ 16 := fun i => by
    apply X_w11_ne_sixteen_of_j_not_mem_range B
    rw [TauCeti.ModularForm.j_smul_SL2Z]
    exact hjτ_not
  have hX_ne : ∀ i : Option (Fin 11), X (cosetMat11 i • τ) ≠ 16 := fun i => by
    apply X_ne_sixteen_of_j_eleven_not_mem_range B
    rcases index_eleven_sublattice_classification B f hf11 I (S_K i) (hS_K_le i) (hS_K_idx i)
      with hN | hNb | ⟨J, hJ, _⟩
    · have hlat : ((subLat i).lattice : Set ℂ) =
          B.ιK '' ((idealN11 B f hf11 * I : O_f.invertibleProperFractionalIdeals) :
            FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
        rw [hS_K_im i]; congr 1; ext x; exact hN x
      rw [j_eq_jPic_of_homothetic B ψ hψ f (idealN11 B f hf11 * I)
        (scaleGL 11 • (cosetMat11 i • τ)) (u * cosetScale11 τ i) hlat]
      exact jPic_not_mem_range_ιK_of_one_lt B ψ hψ f
        (one_lt_natCard_pic_of_ge_thirteen B f hf13 hf11) _
    · have hlat : ((subLat i).lattice : Set ℂ) =
          B.ιK '' ((idealN11_bar B f hf11 * I : O_f.invertibleProperFractionalIdeals) :
            FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
        rw [hS_K_im i]; congr 1; ext x; exact hNb x
      rw [j_eq_jPic_of_homothetic B ψ hψ f (idealN11_bar B f hf11 * I)
        (scaleGL 11 • (cosetMat11 i • τ)) (u * cosetScale11 τ i) hlat]
      exact jPic_not_mem_range_ιK_of_one_lt B ψ hψ f
        (one_lt_natCard_pic_of_ge_thirteen B f hf13 hf11) _
    · have hlat : ((subLat i).lattice : Set ℂ) =
          B.ιK '' (J : FractionalIdeal
            (nonZeroDivisors (intAddMulOrder K (f * 11)).toSubalgebra) K) := by
        rw [hS_K_im i]; congr 1; ext x; exact hJ x
      rw [j_eq_jPic_of_homothetic B ψ hψ (f * 11) J
        (scaleGL 11 • (cosetMat11 i • τ)) (u * cosetScale11 τ i) hlat]
      exact jPic_not_mem_range_ιK_of_one_lt B ψ hψ (f * 11)
        (one_lt_natCard_pic_mul_eleven B f hf13 hf11) _
  -- Step 2: All 12 `j (scaleGL 11 • (cosetMat11 i • τ))` values are pairwise distinct.
  have hj11_inj : Function.Injective (fun i : Option (Fin 11) =>
      TauCeti.ModularForm.j (scaleGL 11 • (cosetMat11 i • τ))) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hS_ne : S_K i ≠ S_K j := fun h => hne (hS_K_inj h)
    have hhom : PeriodPairHomothetyClass.mk (subLat i) =
        PeriodPairHomothetyClass.mk (subLat j) := by
      apply PeriodPairHomothetyClass.j_injective
      simp only [PeriodPairHomothetyClass.j_mk]
      have h1 : (subLat i).weierstrassCurve.j =
          TauCeti.ModularForm.j (scaleGL 11 • (cosetMat11 i • τ)) := by
        have h := PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul
          (L := (scaleGL 11 • (cosetMat11 i • τ)).periodPair) (L' := subLat i)
          (c := u * cosetScale11 τ i) rfl
        rw [h, UpperHalfPlane.weierstrassCurve_j_periodPair]
      have h2 : (subLat j).weierstrassCurve.j =
          TauCeti.ModularForm.j (scaleGL 11 • (cosetMat11 j • τ)) := by
        have h := PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul
          (L := (scaleGL 11 • (cosetMat11 j • τ)).periodPair) (L' := subLat j)
          (c := u * cosetScale11 τ j) rfl
        rw [h, UpperHalfPlane.weierstrassCurve_j_periodPair]
      rw [h1, h2, hij]
    obtain ⟨w, hw⟩ := PeriodPair.homothetic_def.mp (PeriodPairHomothetyClass.mk_eq_mk_iff.mp hhom)
    -- Pull `w : ℂˣ` back to `α : Kˣ` with `S_K j = α · S_K i`.
    obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (FractionalIdeal.coeToSubmodule_ne_bot.mpr (O_f.invertible_isProper I).ne_zero)
    have h11x₀ : (11 : K) * x₀ ∈ S_K i := by
      have hcard : Nat.card (I_add ⧸ (S_K i).addSubgroupOf I_add) = 11 := by
        rw [← AddSubgroup.index_eq_card]; exact hS_K_idx i
      have : Finite (I_add ⧸ (S_K i).addSubgroupOf I_add) :=
        Nat.finite_of_card_ne_zero (by omega)
      have h0 : 11 • (QuotientAddGroup.mk (⟨x₀, hx₀⟩ : I_add) :
          I_add ⧸ (S_K i).addSubgroupOf I_add) = 0 := by
        rw [← hcard]; exact card_nsmul_eq_zero'
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
      simpa [AddSubgroup.mem_addSubgroupOf, nsmul_eq_mul] using h0
    have h11x₀_ne : (11 : K) * x₀ ≠ 0 := mul_ne_zero (by norm_num) hx₀0
    have hw_mem : (w : ℂ) * B.ιK ((11 : K) * x₀) ∈ ((subLat j).lattice : Set ℂ) := by
      change (w : ℂ) * B.ιK ((11 : K) * x₀) ∈ (subLat j).lattice
      rw [hw, PeriodPair.mul_mem_lattice_smul_iff]
      exact h11x₀
    rw [hS_K_im j] at hw_mem
    obtain ⟨y₀, hy₀, hy₀eq⟩ := hw_mem
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy₀eq
      exact mul_ne_zero w.ne_zero
        ((map_ne_zero_iff B.ιK B.ιK.injective).mpr h11x₀_ne) hy₀eq.symm
    let α : Kˣ := Units.mk0 (y₀ / ((11 : K) * x₀)) (div_ne_zero hy₀_ne h11x₀_ne)
    have hια : B.ιK (α : K) = (w : ℂ) := by
      simp only [α, Units.val_mk0, map_div₀, hy₀eq,
        mul_div_cancel_right₀ _ ((map_ne_zero_iff B.ιK B.ιK.injective).mpr h11x₀_ne)]
    have hιαinv : B.ιK ((α⁻¹ : Kˣ) : K) = (w⁻¹ : ℂ) := by
      apply eq_inv_of_mul_eq_one_right
      rw [← hια, ← map_mul, Units.mul_inv, map_one]
    have hS_scale : ∀ x : K, x ∈ S_K j ↔ ((α⁻¹ : Kˣ) : K) * x ∈ S_K i := fun x => by
      change B.ιK x ∈ (subLat j).lattice ↔ B.ιK (((α⁻¹ : Kˣ) : K) * x) ∈ (subLat i).lattice
      rw [hw, map_mul, hιαinv, PeriodPair.lattice_smul, Submodule.mem_map]
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hz' : z = (w⁻¹ : ℂ) * B.ιK x := by
          simp only [LinearMap.mulLeft_apply] at hzx
          rw [← hzx, ← mul_assoc, inv_mul_cancel₀ w.ne_zero, one_mul]
        rwa [← hz']
      · intro hx
        refine ⟨(w⁻¹ : ℂ) * B.ιK x, hx, ?_⟩
        simp [LinearMap.mulLeft_apply]
    have hmul_eq : mulSubring (S_K i) = mulSubring (S_K j) := by
      ext z
      change (∀ y ∈ S_K i, z * y ∈ S_K i) ↔ (∀ y ∈ S_K j, z * y ∈ S_K j)
      constructor
      · intro hz y hy
        rw [hS_scale] at hy ⊢
        have := hz _ hy
        convert this using 1; ring
      · intro hz y hy
        have hy' : (α : K) * y ∈ S_K j := by
          rw [hS_scale, ← mul_assoc, Units.inv_mul, one_mul]; exact hy
        have hzy := hz _ hy'
        rw [hS_scale] at hzy
        have heq : ((α⁻¹ : Kˣ) : K) * (z * ((α : K) * y)) = z * y := by
          calc ((α⁻¹ : Kˣ) : K) * (z * ((α : K) * y))
              = z * ((((α⁻¹ : Kˣ) : K) * (α : K)) * y) := by ring
            _ = z * y := by rw [Units.inv_mul, one_mul]
        rwa [heq] at hzy
    have hS_mul_α : ∀ y : K, y ∈ S_K i ↔ (α : K) * y ∈ S_K j := fun y => by
      rw [hS_scale, ← mul_assoc, Units.inv_mul, one_mul]
    rcases index_eleven_sublattice_classification B f hf11 I (S_K i) (hS_K_le i) (hS_K_idx i)
      with hiN | hiNb | ⟨Ji, hJi, hJi_ext⟩
    · rcases index_eleven_sublattice_classification B f hf11 I (S_K j) (hS_K_le j) (hS_K_idx j)
        with hjN | hjNb | ⟨Jj, hJj, _⟩
      · exact hS_ne (by ext x; rw [hiN x, hjN x])
      · -- `idealN11_bar * I = (α) * (idealN11 * I)` → `cN11^2 = 1`, contradiction!
        have heq_frac :
            (toPrincipalIdeal O_f.toSubalgebra K α * (idealN11 B f hf11 * I) :
              O_f.invertibleProperFractionalIdeals) = idealN11_bar B f hf11 * I := by
          apply Units.ext; apply FractionalIdeal.ext; intro x
          rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul, ← hjNb x]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact (hS_mul_α y).mp ((hiN y).mpr hy)
          · intro hx
            refine ⟨((α⁻¹ : Kˣ) : K) * x, (hiN _).mp ((hS_scale x).mp hx), ?_⟩
            rw [← mul_assoc, Units.mul_inv, one_mul]
        have hpic := congrArg O_f.mkPic heq_frac
        simp only [map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul] at hpic
        dsimp only [O_f] at hpic
        rw [mkPic_idealN11, mkPic_idealN11_bar] at hpic
        have hinv : cN11 B f hf11 = (cN11 B f hf11)⁻¹ := mul_right_cancel hpic
        exact cN11_sq_ne_one B f hf13 hf11 (by rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel _)
      · exfalso
        have hOf_le : O_f.toSubalgebra.toSubring ≤ mulSubring (S_K i) := fun a ha y hy => by
          rw [hiN] at hy ⊢
          exact ((idealN11 B f hf11 * I : O_f.invertibleProperFractionalIdeals) :
            FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K).val.smul_mem
              (⟨a, ha⟩ : O_f.toSubalgebra) hy
        rw [hmul_eq] at hOf_le
        have hR_Of11 : mulSubring (S_K j) = (intAddMulOrder K (f * 11)).toSubalgebra.toSubring := by
          ext z
          change (∀ y ∈ S_K j, z * y ∈ S_K j) ↔
            z ∈ (intAddMulOrder K (f * 11)).toSubalgebra.toSubring
          have hprop := ((intAddMulOrder K (f * 11)).isProperFractionalIdeal_def Jj).mp
            ((intAddMulOrder K (f * 11)).invertible_isProper Jj)
          rw [← hprop, (intAddMulOrder K (f * 11)).mem_multiplierRing_iff]
          exact ⟨fun h y hy => (hJj _).mp (h y ((hJj _).mpr hy)),
            fun h y hy => (hJj _).mpr (h y ((hJj _).mp hy))⟩
        rw [hR_Of11] at hOf_le
        have hdvd : f * 11 ∣ f :=
          (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mp hOf_le
        have hle := Nat.le_of_dvd (NeZero.pos f) hdvd
        omega
    · rcases index_eleven_sublattice_classification B f hf11 I (S_K j) (hS_K_le j) (hS_K_idx j)
        with hjN | hjNb | ⟨Jj, hJj, _⟩
      · have heq_frac :
            (toPrincipalIdeal O_f.toSubalgebra K α * (idealN11_bar B f hf11 * I) :
              O_f.invertibleProperFractionalIdeals) = idealN11 B f hf11 * I := by
          apply Units.ext; apply FractionalIdeal.ext; intro x
          rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul, ← hjN x]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact (hS_mul_α y).mp ((hiNb y).mpr hy)
          · intro hx
            refine ⟨((α⁻¹ : Kˣ) : K) * x, (hiNb _).mp ((hS_scale x).mp hx), ?_⟩
            rw [← mul_assoc, Units.mul_inv, one_mul]
        have hpic := congrArg O_f.mkPic heq_frac
        simp only [map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul] at hpic
        dsimp only [O_f] at hpic
        rw [mkPic_idealN11, mkPic_idealN11_bar] at hpic
        have hinv : (cN11 B f hf11)⁻¹ = cN11 B f hf11 := mul_right_cancel hpic
        exact cN11_sq_ne_one B f hf13 hf11 (by rw [sq]; nth_rw 1 [← hinv]; exact inv_mul_cancel _)
      · exact hS_ne (by ext x; rw [hiNb x, hjNb x])
      · exfalso
        have hOf_le : O_f.toSubalgebra.toSubring ≤ mulSubring (S_K i) := fun a ha y hy => by
          rw [hiNb] at hy ⊢
          exact ((idealN11_bar B f hf11 * I : O_f.invertibleProperFractionalIdeals) :
            FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K).val.smul_mem
              (⟨a, ha⟩ : O_f.toSubalgebra) hy
        rw [hmul_eq] at hOf_le
        have hR_Of11 : mulSubring (S_K j) = (intAddMulOrder K (f * 11)).toSubalgebra.toSubring := by
          ext z
          change (∀ y ∈ S_K j, z * y ∈ S_K j) ↔
            z ∈ (intAddMulOrder K (f * 11)).toSubalgebra.toSubring
          have hprop := ((intAddMulOrder K (f * 11)).isProperFractionalIdeal_def Jj).mp
            ((intAddMulOrder K (f * 11)).invertible_isProper Jj)
          rw [← hprop, (intAddMulOrder K (f * 11)).mem_multiplierRing_iff]
          exact ⟨fun h y hy => (hJj _).mp (h y ((hJj _).mpr hy)),
            fun h y hy => (hJj _).mpr (h y ((hJj _).mp hy))⟩
        rw [hR_Of11] at hOf_le
        have hdvd : f * 11 ∣ f :=
          (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mp hOf_le
        have hle := Nat.le_of_dvd (NeZero.pos f) hdvd
        omega
    · rcases index_eleven_sublattice_classification B f hf11 I (S_K j) (hS_K_le j) (hS_K_idx j)
        with hjN | hjNb | ⟨Jj, hJj, hJj_ext⟩
      · exfalso
        have hOf_le : O_f.toSubalgebra.toSubring ≤ mulSubring (S_K j) := fun a ha y hy => by
          rw [hjN] at hy ⊢
          exact ((idealN11 B f hf11 * I : O_f.invertibleProperFractionalIdeals) :
            FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K).val.smul_mem
              (⟨a, ha⟩ : O_f.toSubalgebra) hy
        rw [← hmul_eq] at hOf_le
        have hR_Of11 : mulSubring (S_K i) = (intAddMulOrder K (f * 11)).toSubalgebra.toSubring := by
          ext z
          change (∀ y ∈ S_K i, z * y ∈ S_K i) ↔
            z ∈ (intAddMulOrder K (f * 11)).toSubalgebra.toSubring
          have hprop := ((intAddMulOrder K (f * 11)).isProperFractionalIdeal_def Ji).mp
            ((intAddMulOrder K (f * 11)).invertible_isProper Ji)
          rw [← hprop, (intAddMulOrder K (f * 11)).mem_multiplierRing_iff]
          exact ⟨fun h y hy => (hJi _).mp (h y ((hJi _).mpr hy)),
            fun h y hy => (hJi _).mpr (h y ((hJi _).mp hy))⟩
        rw [hR_Of11] at hOf_le
        have hdvd : f * 11 ∣ f :=
          (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mp hOf_le
        have hle := Nat.le_of_dvd (NeZero.pos f) hdvd
        omega
      · exfalso
        have hOf_le : O_f.toSubalgebra.toSubring ≤ mulSubring (S_K j) := fun a ha y hy => by
          rw [hjNb] at hy ⊢
          exact ((idealN11_bar B f hf11 * I : O_f.invertibleProperFractionalIdeals) :
            FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K).val.smul_mem
              (⟨a, ha⟩ : O_f.toSubalgebra) hy
        rw [← hmul_eq] at hOf_le
        have hR_Of11 : mulSubring (S_K i) = (intAddMulOrder K (f * 11)).toSubalgebra.toSubring := by
          ext z
          change (∀ y ∈ S_K i, z * y ∈ S_K i) ↔
            z ∈ (intAddMulOrder K (f * 11)).toSubalgebra.toSubring
          have hprop := ((intAddMulOrder K (f * 11)).isProperFractionalIdeal_def Ji).mp
            ((intAddMulOrder K (f * 11)).invertible_isProper Ji)
          rw [← hprop, (intAddMulOrder K (f * 11)).mem_multiplierRing_iff]
          exact ⟨fun h y hy => (hJi _).mp (h y ((hJi _).mpr hy)),
            fun h y hy => (hJi _).mpr (h y ((hJi _).mp hy))⟩
        rw [hR_Of11] at hOf_le
        have hdvd : f * 11 ∣ f :=
          (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mp hOf_le
        have hle := Nat.le_of_dvd (NeZero.pos f) hdvd
        omega
      · -- Both `Ji, Jj` are `O_{11f}`-ideals extending to `I`; `Jj = (α) * Ji` gives `I = (α) * I`.
        have hJj_eq : toPrincipalIdeal (intAddMulOrder K (f * 11)).toSubalgebra K α * Ji = Jj := by
          apply Units.ext; apply FractionalIdeal.ext; intro x
          rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul, ← hJj x]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact (hS_mul_α y).mp ((hJi y).mpr hy)
          · intro hx
            refine ⟨((α⁻¹ : Kˣ) : K) * x, (hJi _).mp ((hS_scale x).mp hx), ?_⟩
            rw [← mul_assoc, Units.mul_inv, one_mul]
        have hI_eq : toPrincipalIdeal O_f.toSubalgebra K α * I = I := by
          have hm := congrArg (conductorOrderHom hK f 11).mapInvertible hJj_eq
          rw [map_mul, hJi_ext, hJj_ext] at hm
          convert hm using 2
          apply Units.ext; apply FractionalIdeal.ext; intro x
          rw [Hom.coe_mapInvertible, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
            Hom.mapFractionalIdeal_spanSingleton]
          rfl
        have hα_mul : (α : K) ∈ O_f.multiplierRing I := by
          rw [O_f.mem_multiplierRing_iff]
          intro y hy
          have : (α : K) * y ∈ (toPrincipalIdeal O_f.toSubalgebra K α * I :
              O_f.invertibleProperFractionalIdeals).val := by
            rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
            exact ⟨y, hy, rfl⟩
          rwa [hI_eq] at this
        have hαinv_mul : ((α⁻¹ : Kˣ) : K) ∈ O_f.multiplierRing I := by
          rw [O_f.mem_multiplierRing_iff]
          intro y hy
          rw [← hI_eq, Units.val_mul, coe_toPrincipalIdeal,
            FractionalIdeal.mem_singleton_mul] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          rwa [← mul_assoc, Units.inv_mul, one_mul]
        rw [(O_f.isProperFractionalIdeal_def I).mp (O_f.invertible_isProper I)] at hα_mul hαinv_mul
        have hα_int : IsIntegral ℤ (α : K) := by
          obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective ⟨(α : K), hα_mul⟩
          have hval : (w.1 : K) = (α : K) := congrArg Subtype.val hw
          exact hval ▸ w.1.2
        have hαinv_int : IsIntegral ℤ ((α⁻¹ : Kˣ) : K) := by
          obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective ⟨((α⁻¹ : Kˣ) : K), hαinv_mul⟩
          have hval : (w.1 : K) = ((α⁻¹ : Kˣ) : K) := congrArg Subtype.val hw
          exact hval ▸ w.1.2
        let uO : (𝓞 K)ˣ :=
          { val := ⟨(α : K), hα_int⟩
            inv := ⟨((α⁻¹ : Kˣ) : K), hαinv_int⟩
            val_inv := Subtype.ext (Units.mul_inv α)
            inv_val := Subtype.ext (Units.inv_mul α) }
        have hα_pm : (α : K) = 1 ∨ (α : K) = -1 := by
          rcases unit_eq_one_or_neg_one B uO with h1 | hm1
          · left; exact congrArg Subtype.val h1
          · right; exact congrArg Subtype.val hm1
        apply hS_ne
        ext x
        rw [hS_mul_α x]
        rcases hα_pm with h1 | hm1
        · rw [h1, one_mul]
        · rw [hm1, neg_one_mul, AddSubgroup.neg_mem_iff]
  -- Step 3: Conclude by `card_fiber_J1_le_twelve`.
  have hXτ : X τ ≠ 16 := by
    have := hX_ne (some 0)
    rwa [cosetMat11_some_zero, one_smul] at this
  have hXwτ : X (w11 τ) ≠ 16 := by
    have := hXw_ne (some 0)
    rwa [cosetMat11_some_zero, one_smul] at this
  refine ⟨hXτ, hXwτ, fun P x y hns hP hx hJ1 hJ2 => ?_⟩
  let pts : Option (Fin 11) → (curve11a2⁄ℂ).toAffine.Point := fun i => point11C (cosetMat11 i • τ)
  have hpts_J2 : ∀ i, J2 (pts i) = TauCeti.ModularForm.j (scaleGL 11 • (cosetMat11 i • τ)) :=
    fun i => J2_XY_eq_j_eleven (hXw_ne i)
  have hpts_inj : Function.Injective pts := fun i j hij =>
    hj11_inj (by dsimp only; rw [← hpts_J2 i, ← hpts_J2 j, hij])
  let S12 : Finset (curve11a2⁄ℂ).toAffine.Point := Finset.univ.image pts
  have hS12_card : S12.card = 12 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ]
    decide
  have hS12_mem : ∀ Q ∈ S12, ∃ xq yq hq,
      Q = .some xq yq hq ∧ xq ≠ 16 ∧ J1 xq yq = TauCeti.ModularForm.j τ := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hQ
    refine ⟨X (cosetMat11 i • τ), Y (cosetMat11 i • τ), nonsingular_XY _, rfl, hX_ne i, ?_⟩
    rw [J1_XY_eq_j (hX_ne i), TauCeti.ModularForm.j_smul_SL2Z]
  have hP_mem : P ∈ S12 := by
    by_contra hnot
    have hle := card_fiber_J1_le_twelve (TauCeti.ModularForm.j τ) (insert P S12) (by
      intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact ⟨x, y, hns, hP, hx, hJ1⟩
      · exact hS12_mem Q hQ')
    rw [Finset.card_insert_of_notMem hnot, hS12_card] at hle
    omega
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP_mem
  have hi0 : i = some 0 := by
    apply hj11_inj
    dsimp only
    rw [← hpts_J2 i, hJ2, cosetMat11_some_zero, one_smul]
  rw [hi0]
  simp [pts, cosetMat11_some_zero]

/-! ### 3.4 Heegner points `heegnerTau`, `yHeegner`, and Shimura reciprocity -/

private theorem exists_periodPair_of_invertible (B : HeegnerBase11 K hK)
    {O : NumberFieldOrder K} (I : O.invertibleProperFractionalIdeals) :
    ∃ L : PeriodPair, (L.lattice : Set ℂ) =
      B.ιK '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
  obtain ⟨b, hb⟩ := O.exists_basis_restrictScalars_eq_span (O.invertible_isProper I).ne_zero
  let b' : Module.Basis (Fin 2) ℚ K := b.reindex (finCongr hK)
  have hrange : Set.range b = {b' 0, b' 1} := by
    rw [← b.range_reindex (finCongr hK)]
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  have hli_R : LinearIndependent ℝ ![B.ιK (b' 0), B.ιK (b' 1)] := by
    have hb0 : b' 0 ≠ 0 := b'.ne_zero 0
    have hι0 : B.ιK (b' 0) ≠ 0 := (map_ne_zero_iff B.ιK B.ιK.injective).mpr hb0
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hratC : B.ιK (b' 1 / b' 0) = ((-(g 0 / g 1) : ℝ) : ℂ) := by
        rw [map_div₀]
        have hg1C : (g 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
        rw [div_eq_iff hι0]
        push_cast
        field_simp
        linear_combination hg
      have hconj : B.galConj (b' 1 / b' 0) = b' 1 / b' 0 := by
        apply B.ιK.injective
        rw [B.ιK_galConj, hratC, Complex.conj_ofReal]
      obtain ⟨q, hq⟩ := mem_range_ratCast_of_galConj_eq B hconj
      have hlin : q • b' 0 + (-1 : ℚ) • b' 1 = 0 := by
        have hq' : (q : K) * b' 0 = b' 1 := by
          have := (div_eq_iff hb0).mp hq.symm
          simpa using this.symm
        simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_one]
        linear_combination hq'
      have h0 := Fintype.linearIndependent_iff.mp b'.linearIndependent ![q, -1]
        (by simpa [Fin.sum_univ_two] using hlin) 1
      norm_num at h0
    have hg0 : g 0 = 0 := by
      rw [hg1, Complex.ofReal_zero, zero_mul, add_zero] at hg
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right hι0)
    fin_cases i
    · exact hg0
    · exact hg1
  refine ⟨⟨B.ιK (b' 0), B.ιK (b' 1), hli_R⟩, ?_⟩
  have hI' : ((I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) : Set K) =
      (Submodule.span ℤ {b' 0, b' 1} : Set K) := by
    rw [← hrange, ← hb, Submodule.coe_restrictScalars, FractionalIdeal.coeToSet_coeToSubmodule]
  rw [hI', PeriodPair.lattice]
  simpa [Set.image_pair] using
    congrArg SetLike.coe (Submodule.map_span B.ιK.toIntAlgHom.toLinearMap {b' 0, b' 1}).symm

private theorem cosetMat11_periodPair_homothetic (τ : ℍ) (i : Option (Fin 11)) :
    (cosetScale11 τ i • (cosetMat11 i • τ).periodPair).lattice = τ.periodPair.lattice := by
  cases i with
  | none =>
    have h1 : (cosetScale11 τ none : ℂ) * (cosetMat11 none • τ).periodPair.ω₁ = -1 := by
      simp only [cosetScale11, cosetMat11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.modular_S_smul]
      have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
      field_simp
    have h2 : (cosetScale11 τ none : ℂ) * (cosetMat11 none • τ).periodPair.ω₂ = (τ : ℂ) := by
      simp [cosetScale11]
    apply le_antisymm
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
      refine PeriodPair.mem_lattice.mpr ⟨n, -m, ?_⟩
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast; ring
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
      simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
      push_cast; ring
  | some k =>
    have hden0 : (k.1 : ℂ) * (τ : ℂ) + 1 ≠ 0 := (cosetScale11 τ (some k)).ne_zero
    have hγ : ((cosetMat11 (some k) • τ : ℍ) : ℂ) = (τ : ℂ) / ((k.1 : ℂ) * (τ : ℂ) + 1) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [cosetMat11]
    have h1 :
        (cosetScale11 τ (some k) : ℂ) * (cosetMat11 (some k) • τ).periodPair.ω₁ = (τ : ℂ) := by
      simp only [cosetScale11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, hγ]
      field_simp
    have h2 : (cosetScale11 τ (some k) : ℂ) * (cosetMat11 (some k) • τ).periodPair.ω₂ =
        (k.1 : ℂ) * (τ : ℂ) + 1 := by
      simp [cosetScale11]
    apply le_antisymm
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
      refine PeriodPair.mem_lattice.mpr ⟨m + (k.1 : ℤ) * n, n, ?_⟩
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast; ring
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      refine PeriodPair.mem_lattice.mpr ⟨m - (k.1 : ℤ) * n, n, ?_⟩
      simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
      push_cast; ring

private theorem cosetScale11_surjective_sublattice (τ : ℍ) (M : Submodule ℤ ℂ)
    (hM_le : M ≤ τ.periodPair.lattice)
    (hM_idx : M.toAddSubgroup.relIndex τ.periodPair.lattice.toAddSubgroup = 11) :
    ∃ i : Option (Fin 11),
      (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice = M := by
  let L := τ.periodPair.lattice.toAddSubgroup
  have h11L : ∀ z ∈ L, (11 : ℤ) • z ∈ M.toAddSubgroup := by
    intro z hz
    have hcard : Nat.card (L ⧸ M.toAddSubgroup.addSubgroupOf L) = 11 := by
      rw [← AddSubgroup.index_eq_card]; exact hM_idx
    have : Finite (L ⧸ M.toAddSubgroup.addSubgroupOf L) :=
      Nat.finite_of_card_ne_zero (by omega)
    have h0 : 11 • (QuotientAddGroup.mk (⟨z, hz⟩ : L) :
        L ⧸ M.toAddSubgroup.addSubgroupOf L) = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    simpa [AddSubgroup.mem_addSubgroupOf] using h0
  have hτL : (τ : ℂ) ∈ L := PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩
  have h1L : (1 : ℂ) ∈ L := PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩
  have hle_eq : ∀ i : Option (Fin 11),
      (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice ≤ M →
      (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice = M := by
    intro i hi
    have hmul := AddSubgroup.relIndex_mul_relIndex
      (cosetScale11 τ i • (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice.toAddSubgroup
      M.toAddSubgroup L hi hM_le
    rw [cosetScale11_smul_relIndex τ i, hM_idx] at hmul
    have h1 : (cosetScale11 τ i •
        (scaleGL 11 • (cosetMat11 i • τ)).periodPair).lattice.toAddSubgroup.relIndex
          M.toAddSubgroup = 1 := by omega
    exact Submodule.toAddSubgroup_injective (le_antisymm hi (AddSubgroup.relIndex_eq_one.mp h1))
  by_cases hτM : (τ : ℂ) ∈ M
  · refine ⟨none, hle_eq none ?_⟩
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    have h1 : (cosetScale11 τ none : ℂ) *
        (scaleGL 11 • (cosetMat11 none • τ)).periodPair.ω₁ = -11 := by
      simp only [cosetScale11, cosetMat11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        coe_scaleGL_smul, UpperHalfPlane.modular_S_smul]
      have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
      push_cast; field_simp
    have h2 : (cosetScale11 τ none : ℂ) *
        (scaleGL 11 • (cosetMat11 none • τ)).periodPair.ω₂ = (τ : ℂ) := by
      simp [cosetScale11]
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
    have h11_mem : (11 : ℂ) ∈ M := by simpa using h11L 1 h1L
    have hm11 : (m : ℂ) * (-11 : ℂ) ∈ M := by
      have : (-m) • (11 : ℂ) ∈ M := M.smul_mem (-m) h11_mem
      simpa [zsmul_eq_mul] using this
    have hnτ : (n : ℂ) * (τ : ℂ) ∈ M := by
      have : n • (τ : ℂ) ∈ M := M.smul_mem n hτM
      simpa [zsmul_eq_mul] using this
    exact M.add_mem hm11 hnτ
  · let Q := L ⧸ M.toAddSubgroup.addSubgroupOf L
    have hcardQ : Nat.card Q = 11 := by rw [← AddSubgroup.index_eq_card]; exact hM_idx
    have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
    let qMap : ZMod 11 →+ Q :=
      ZMod.lift 11 ⟨{ toFun := fun a : ℤ => a • (QuotientAddGroup.mk (⟨(τ : ℂ), hτL⟩ : L) : Q)
                      map_zero' := by simp
                      map_add' := fun a b => add_zsmul _ a b }, by
        change (11 : ℤ) • (QuotientAddGroup.mk (⟨(τ : ℂ), hτL⟩ : L) : Q) = 0
        rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
        exact h11L (τ : ℂ) hτL⟩
    have hq_coe : ∀ n : ℤ, qMap (n : ZMod 11) =
        n • (QuotientAddGroup.mk (⟨(τ : ℂ), hτL⟩ : L) : Q) := fun n => ZMod.lift_coe 11 _ n
    have hq_inj : Function.Injective qMap := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      by_contra ha0
      have ha_unit : IsUnit a := isUnit_iff_ne_zero.mpr ha0
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha_unit
      have h1 : qMap 1 = 0 := by
        have hba : qMap (b.val • a) = 0 := by
          rw [map_nsmul, ha, smul_zero]
        have hba' : b.val • a = 1 := by
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, hb]
        rwa [hba'] at hba
      have hτ0 : (QuotientAddGroup.mk (⟨(τ : ℂ), hτL⟩ : L) : Q) = 0 := by
        have hq1 := hq_coe 1
        rw [Int.cast_one, one_zsmul] at hq1
        exact hq1.symm.trans h1
      rw [QuotientAddGroup.eq_zero_iff] at hτ0
      exact hτM hτ0
    have hq_surj : Function.Surjective qMap := by
      have : Fintype Q := Fintype.ofFinite Q
      have hcard_eq : Fintype.card (ZMod 11) = Fintype.card Q := by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, hcardQ]
      exact (Fintype.bijective_iff_injective_and_card qMap).mpr ⟨hq_inj, hcard_eq⟩ |>.2
    obtain ⟨a, ha⟩ := hq_surj (-(QuotientAddGroup.mk (⟨(1 : ℂ), h1L⟩ : L) : Q))
    let k : Fin 11 := ⟨a.val, a.val_lt⟩
    have hk_mem : (k.1 : ℂ) * (τ : ℂ) + 1 ∈ M := by
      have ha' : qMap ((k.1 : ℤ) : ZMod 11) =
          -(QuotientAddGroup.mk (⟨(1 : ℂ), h1L⟩ : L) : Q) := by
        simpa [k, ZMod.natCast_zmod_val] using ha
      have hqa : qMap ((k.1 : ℤ) : ZMod 11) =
          (k.1 : ℤ) • (QuotientAddGroup.mk (⟨(τ : ℂ), hτL⟩ : L) : Q) := hq_coe (k.1 : ℤ)
      rw [hqa] at ha'
      have hsum : (k.1 : ℤ) • (QuotientAddGroup.mk (⟨(τ : ℂ), hτL⟩ : L) : Q) +
          (QuotientAddGroup.mk (⟨(1 : ℂ), h1L⟩ : L) : Q) = 0 := by
        rw [ha', neg_add_cancel]
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
        QuotientAddGroup.eq_zero_iff] at hsum
      simpa [AddSubgroup.mem_addSubgroupOf, zsmul_eq_mul] using hsum
    refine ⟨some k, hle_eq (some k) ?_⟩
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    have hden0 : (k.1 : ℂ) * (τ : ℂ) + 1 ≠ 0 := (cosetScale11 τ (some k)).ne_zero
    have hγ : ((cosetMat11 (some k) • τ : ℍ) : ℂ) = (τ : ℂ) / ((k.1 : ℂ) * (τ : ℂ) + 1) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [cosetMat11]
    have h1 : (cosetScale11 τ (some k) : ℂ) *
        (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₁ = 11 * (τ : ℂ) := by
      simp only [cosetScale11, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, coe_scaleGL_smul, hγ]
      push_cast; field_simp
    have h2 : (cosetScale11 τ (some k) : ℂ) *
        (scaleGL 11 • (cosetMat11 (some k) • τ)).periodPair.ω₂ = (k.1 : ℂ) * (τ : ℂ) + 1 := by
      simp [cosetScale11]
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, h1, h2]
    have h11τ : (11 : ℂ) * (τ : ℂ) ∈ M := by simpa [zsmul_eq_mul] using h11L (τ : ℂ) hτL
    have hm1 : (m : ℂ) * (11 * (τ : ℂ)) ∈ M := by
      convert M.smul_mem m h11τ using 1; simp only [zsmul_eq_mul]
    have hn2 : (n : ℂ) * ((k.1 : ℂ) * (τ : ℂ) + 1) ∈ M := by
      convert M.smul_mem n hk_mem using 1; simp only [zsmul_eq_mul]
    exact M.add_mem hm1 hn2

private theorem heegnerTau_one_spec (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    ((Units.mk0 (11 : ℂ) (by norm_num) • (scaleGL f • B.τ₁).periodPair).lattice : Set ℂ) =
      B.ιK '' ((idealN11 B f hf11 * 1 : (intAddMulOrder K f).invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) ∧
    (((1 : ℂˣ) • (scaleGL 11 • (scaleGL f • B.τ₁)).periodPair).lattice : Set ℂ) =
      B.ιK '' ((1 : (intAddMulOrder K f).invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) := by
  let O_f := intAddMulOrder K f
  have htop_eq : ((scaleGL 11 • (scaleGL f • B.τ₁)).periodPair.lattice : Set ℂ) =
      B.ιK '' (O_f.toSubalgebra : Set K) := by
    have h11f : ((scaleGL 11 • (scaleGL f • B.τ₁) : ℍ) : ℂ) =
        (f : ℂ) * ((scaleGL 11 • B.τ₁ : ℍ) : ℂ) := by
      rw [coe_scaleGL_smul, coe_scaleGL_smul, coe_scaleGL_smul]; ring
    ext z
    constructor
    · intro hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, h11f]
      have hτ_mem : ((scaleGL 11 • B.τ₁ : ℍ) : ℂ) ∈
          ((scaleGL 11 • B.τ₁).periodPair.lattice : Set ℂ) :=
        PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩
      rw [B.hlat_top] at hτ_mem
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hτ_mem
      have hmemO : (n : 𝓞 K) + (f : 𝓞 K) * ((m : 𝓞 K) * y) ∈ O_f.toRingOfIntegers := by
        rw [mem_toRingOfIntegers_intAddMulOrder]
        exact ⟨n, (m : 𝓞 K) * y, rfl⟩
      refine ⟨algebraMap (𝓞 K) K ((n : 𝓞 K) + (f : 𝓞 K) * ((m : 𝓞 K) * y)), hmemO, ?_⟩
      simp only [map_add, map_mul, map_intCast, map_natCast, hy]
      ring
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective ⟨x, hx⟩
      obtain ⟨a, y, hay⟩ := mem_toRingOfIntegers_intAddMulOrder.mp w.2
      have hyC : B.ιK (algebraMap (𝓞 K) K y) ∈
          ((scaleGL 11 • B.τ₁).periodPair.lattice : Set ℂ) := by
        rw [B.hlat_top]
        exact ⟨algebraMap (𝓞 K) K y, ⟨y, rfl⟩, rfl⟩
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hyC
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
      have hx_eq : B.ιK x = (a : ℂ) + (f : ℂ) * ((m : ℂ) * ((scaleGL 11 • B.τ₁ : ℍ) : ℂ) + n) := by
        have hwval : algebraMap (𝓞 K) K w.1 = x := congrArg Subtype.val hw
        rw [← hwval, hay]
        simp only [map_add, map_mul, map_intCast, map_natCast, hmn]
      rw [hx_eq]
      refine PeriodPair.mem_lattice.mpr ⟨m, a + (f : ℤ) * n, ?_⟩
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, h11f]
      push_cast; ring
  have htop : (((1 : ℂˣ) • (scaleGL 11 • (scaleGL f • B.τ₁)).periodPair).lattice : Set ℂ) =
      B.ιK '' ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    rw [one_smul, htop_eq]
    congr 1
    ext x
    change x ∈ O_f.toSubalgebra ↔ x ∈ (1 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K)
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  refine ⟨?_, htop⟩
  rw [mul_one]
  let L_bot : AddSubgroup ℂ :=
    (Units.mk0 (11 : ℂ) (by norm_num) • (scaleGL f • B.τ₁).periodPair).lattice.toAddSubgroup
  let L_top : AddSubgroup ℂ :=
    (scaleGL 11 • (scaleGL f • B.τ₁)).periodPair.lattice.toAddSubgroup
  let L_mid : AddSubgroup ℂ :=
    (((idealN11 B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
      Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.map B.ιK.toAddMonoidHom
  have h11f_coe : (Units.mk0 (11 : ℂ) (by norm_num) : ℂ) * (scaleGL f • B.τ₁).periodPair.ω₁ =
      ((scaleGL 11 • (scaleGL f • B.τ₁) : ℍ) : ℂ) := by
    simp only [Units.val_mk0, UpperHalfPlane.periodPair_ω₁, coe_scaleGL_smul]; ring
  have hbot_le_top : L_bot ≤ L_top := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
      UpperHalfPlane.periodPair_ω₂, mul_one]
    refine PeriodPair.mem_lattice.mpr ⟨m, 11 * n, ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      coe_scaleGL_smul]
    push_cast; ring
  have hbot_idx : L_bot.relIndex L_top = 11 := by
    have h1 : (1 : ℤ) * (scaleGL 11 • (scaleGL f • B.τ₁)).periodPair.ω₁ +
        (0 : ℤ) * (scaleGL 11 • (scaleGL f • B.τ₁)).periodPair.ω₂ =
        (Units.mk0 (11 : ℂ) (by norm_num) : ℂ) * (scaleGL f • B.τ₁).periodPair.ω₁ := by
      simp [coe_scaleGL_smul]
    have h2 : (0 : ℤ) * (scaleGL 11 • (scaleGL f • B.τ₁)).periodPair.ω₁ +
        (11 : ℤ) * (scaleGL 11 • (scaleGL f • B.τ₁)).periodPair.ω₂ =
        (Units.mk0 (11 : ℂ) (by norm_num) : ℂ) * (scaleGL f • B.τ₁).periodPair.ω₂ := by
      simp
    rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (Units.mk0 (11 : ℂ) (by norm_num)) h1 h2]
    norm_num
  have hmem_idealN11 : ∀ x : K, x ∈ (idealN11 B f hf11 :
      FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ↔
      ∃ w : O_f.toRingOfIntegers, w.1 ∈ N11 B ∧ algebraMap (𝓞 K) K w.1 = x := by
    intro x
    rw [idealN11, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective a
      have hwN : w.1 ∈ N11 B := by
        rw [← hw] at ha
        simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
          N11PrimeTo] using ha
      exact ⟨w, hwN, congrArg Subtype.val hw⟩
    · rintro ⟨w, hwN, rfl⟩
      refine ⟨O_f.toRingOfIntegersEquiv w, ?_, rfl⟩
      simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply, N11PrimeTo] using hwN
  have hbot_le_mid : L_bot ≤ L_mid := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
      UpperHalfPlane.periodPair_ω₂, mul_one]
    have h11τ : (11 : ℂ) * (B.τ₁ : ℂ) ∈
        ((Units.mk0 (11 : ℂ) (by norm_num) • B.τ₁.periodPair).lattice : Set ℂ) :=
      PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩
    rw [B.hlat_bot] at h11τ
    obtain ⟨_, ⟨y, hyN, rfl⟩, hyC⟩ := h11τ
    have h11N : (11 : 𝓞 K) ∈ N11 B := by
      rw [← B.π11_mul_bar]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hmemO : (n : 𝓞 K) * (11 : 𝓞 K) + (f : 𝓞 K) * ((m : 𝓞 K) * y) ∈ O_f.toRingOfIntegers := by
      rw [mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨11 * n, (m : 𝓞 K) * y, by push_cast; ring⟩
    have hmemN : (n : 𝓞 K) * (11 : 𝓞 K) + (f : 𝓞 K) * ((m : 𝓞 K) * y) ∈ N11 B :=
      (N11 B).add_mem ((N11 B).mul_mem_left _ h11N)
        ((N11 B).mul_mem_left _ ((N11 B).mul_mem_left _ hyN))
    refine ⟨algebraMap (𝓞 K) K ((n : 𝓞 K) * (11 : 𝓞 K) + (f : 𝓞 K) * ((m : 𝓞 K) * y)), ?_, ?_⟩
    · exact (hmem_idealN11 _).mpr ⟨⟨_, hmemO⟩, hmemN, rfl⟩
    · change B.ιK (algebraMap (𝓞 K) K ((n : 𝓞 K) * (11 : 𝓞 K) + (f : 𝓞 K) * ((m : 𝓞 K) * y))) = _
      simp only [map_add, map_mul, map_intCast, map_natCast, map_ofNat, hyC,
        UpperHalfPlane.periodPair_ω₁, coe_scaleGL_smul]
      ring
  have hmid_le_top : L_mid ≤ L_top := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨w, _, rfl⟩ := (hmem_idealN11 x).mp hx
    change B.ιK (algebraMap (𝓞 K) K w.1) ∈
      ((scaleGL 11 • (scaleGL f • B.τ₁)).periodPair.lattice : Set ℂ)
    rw [htop_eq]
    exact ⟨algebraMap (𝓞 K) K w.1, w.2, rfl⟩
  have hmid_ne_top : L_mid ≠ L_top := by
    intro heq
    have h1_mem : (1 : ℂ) ∈ L_mid := by
      rw [heq]; exact PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩
    obtain ⟨x, hx, hx1⟩ := h1_mem
    obtain ⟨w, hwN, rfl⟩ := (hmem_idealN11 x).mp hx
    have hw1 : w.1 = 1 := RingOfIntegers.coe_injective (B.ιK.injective (by simpa using hx1))
    rw [hw1] at hwN
    exact (isMaximal_N11 B).ne_top ((Ideal.eq_top_iff_one _).mpr hwN)
  have hmul := AddSubgroup.relIndex_mul_relIndex L_bot L_mid L_top hbot_le_mid hmid_le_top
  rw [hbot_idx] at hmul
  have hmid_dvd : L_mid.relIndex L_top ∣ 11 :=
    ⟨L_bot.relIndex L_mid, by rw [mul_comm]; exact hmul.symm⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hmid_dvd with h1 | h11'
  · exact absurd (le_antisymm hmid_le_top (AddSubgroup.relIndex_eq_one.mp h1)) hmid_ne_top
  · rw [h11'] at hmul
    have h1 : L_bot.relIndex L_mid = 1 := by omega
    have heq : L_bot = L_mid := le_antisymm hbot_le_mid (AddSubgroup.relIndex_eq_one.mp h1)
    exact congrArg SetLike.coe heq

theorem exists_heegnerTau (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f)
    (c : Pic (intAddMulOrder K f)) :
    ∃ (τ : ℍ) (I : (intAddMulOrder K f).invertibleProperFractionalIdeals) (u₁ u₂ : ℂˣ),
      (intAddMulOrder K f).mkPic I = c ∧
      ((u₁ • τ.periodPair).lattice : Set ℂ) =
        B.ιK '' ((idealN11 B f hf11 * I : (intAddMulOrder K f).invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) ∧
      ((u₂ • (scaleGL 11 • τ).periodPair).lattice : Set ℂ) =
        B.ιK '' (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) := by
  let O_f := intAddMulOrder K f
  obtain ⟨I, rfl⟩ := O_f.mkPic_surjective c
  let I' : O_f.invertibleProperFractionalIdeals := idealN11 B f hf11 * I
  obtain ⟨L, hL⟩ := exists_periodPair_of_invertible B I'
  obtain ⟨u₀, τ₀, hu₀⟩ := L.exists_lattice_eq_smul_periodPair
  have hτ₀ : ((u₀ • τ₀.periodPair).lattice : Set ℂ) =
      B.ιK '' (I' : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    rw [← hu₀, hL]
  let I_add : AddSubgroup K :=
    (((I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
      Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  let I'_add : AddSubgroup K :=
    (((I' : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
      Submodule O_f.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  let S11 : AddSubgroup K := I_add.map (AddMonoidHom.mulLeft (11 : K))
  have h11_ideal : idealN11 B f hf11 * idealN11_bar B f hf11 =
      toPrincipalIdeal O_f.toSubalgebra K (Units.mk0 (11 : K) (by norm_num)) := by
    apply Units.ext
    rw [idealN11, idealN11_bar, ← map_mul, ← map_mul,
      O_f.coe_integralIdealsAwayConductorToInvertible_eq_spanSingleton
        (Subalgebra.natCast_mem _ 11) (by
          rw [MulEquiv.apply_symm_apply]; exact N11_mul_N11_bar B),
      coe_toPrincipalIdeal]
    congr 1
  have hI'_le_I : I'_add ≤ I_add := by
    intro x hx
    have hx' : x ∈ (I' : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := hx
    rw [show (I' : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) =
      (idealN11 B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) *
        (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) from Units.val_mul _ _] at hx'
    have hle : (idealN11 B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ≤ 1 := by
      rw [idealN11, O_f.coe_integralIdealsAwayConductorToInvertible_apply]
      exact FractionalIdeal.coeIdeal_le_one
    have hmul_le : (idealN11 B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) *
        (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ≤
        (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      rw [FractionalIdeal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ :=
        (FractionalIdeal.mem_one_iff (nonZeroDivisors O_f.toSubalgebra)).mp (hle ha)
      exact (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K).val.smul_mem r hb
    exact hmul_le hx'
  have hS11_le_I' : S11 ≤ I'_add := by
    rintro x ⟨y, hy, rfl⟩
    have hmem : (11 : K) * y ∈ ((idealN11 B f hf11 * idealN11_bar B f hf11 * I :
        O_f.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      rw [h11_ideal, Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
      exact ⟨y, hy, rfl⟩
    have hle :
        (idealN11_bar B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ≤ 1 := by
      rw [idealN11_bar, O_f.coe_integralIdealsAwayConductorToInvertible_apply]
      exact FractionalIdeal.coeIdeal_le_one
    have hle' : ((idealN11 B f hf11 * idealN11_bar B f hf11 * I :
        O_f.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ≤
        (I' : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      simp only [I', Units.val_mul]
      rw [mul_assoc, FractionalIdeal.mul_le]
      intro a ha b hb
      have hnb_I : (idealN11_bar B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) *
          (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ≤
          (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
        rw [FractionalIdeal.mul_le]
        intro u hu v hv
        obtain ⟨r, rfl⟩ :=
          (FractionalIdeal.mem_one_iff (nonZeroDivisors O_f.toSubalgebra)).mp (hle hu)
        exact (I : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K).val.smul_mem r hv
      exact FractionalIdeal.mul_mem_mul ha (hnb_I hb)
    exact hle' hmem
  have hI'_ne_I : I'_add ≠ I_add := by
    intro heq
    have hI'_eq : I' = I := Units.ext (FractionalIdeal.ext fun x => by
      change x ∈ I'_add ↔ x ∈ I_add; rw [heq])
    have hN1 : idealN11 B f hf11 = 1 := mul_right_cancel (hI'_eq.trans (one_mul I).symm)
    have h1mem : (1 : K) ∈ (idealN11 B f hf11 :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      rw [hN1, Units.val_one]; exact FractionalIdeal.one_mem_one _
    rw [idealN11, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal] at h1mem
    obtain ⟨a, ha, ha1⟩ := h1mem
    have ha' : a = 1 := Subtype.ext ha1
    rw [ha', NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
      Ideal.mem_map_iff_of_surjective _ O_f.toRingOfIntegersEquiv.surjective] at ha
    obtain ⟨w, hw, hw1⟩ := ha
    have hw' : w = 1 := O_f.toRingOfIntegersEquiv.injective (by simpa using hw1)
    rw [hw'] at hw
    exact (isMaximal_N11 B).ne_top ((Ideal.eq_top_iff_one _).mpr hw)
  have hS11_ne_I' : S11 ≠ I'_add := by
    intro heq
    have hprod_eq : idealN11 B f hf11 * idealN11_bar B f hf11 * I = idealN11 B f hf11 * I := by
      apply Units.ext; apply FractionalIdeal.ext; intro x
      rw [h11_ideal, Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
      have hiff : x ∈ S11 ↔ x ∈ I'_add := by rw [heq]
      simp only [Units.val_mk0, S11, AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft] at hiff ⊢
      exact ⟨fun ⟨y, hy, h⟩ => hiff.mp ⟨y, hy, h.symm⟩,
        fun hx => let ⟨y, hy, h⟩ := hiff.mpr hx; ⟨y, hy, h.symm⟩⟩
    have hNb1 : idealN11_bar B f hf11 = 1 := by
      have h1 : idealN11 B f hf11 * idealN11_bar B f hf11 = idealN11 B f hf11 * 1 := by
        rw [mul_one]
        exact mul_right_cancel hprod_eq
      exact mul_left_cancel h1
    have h1mem : (1 : K) ∈ (idealN11_bar B f hf11 :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      rw [hNb1, Units.val_one]; exact FractionalIdeal.one_mem_one _
    rw [idealN11_bar, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal] at h1mem
    obtain ⟨a, ha, ha1⟩ := h1mem
    have ha' : a = 1 := Subtype.ext ha1
    rw [ha', NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
      Ideal.mem_map_iff_of_surjective _ O_f.toRingOfIntegersEquiv.surjective] at ha
    obtain ⟨w, hw, hw1⟩ := ha
    have hw' : w = 1 := O_f.toRingOfIntegersEquiv.injective (by simpa using hw1)
    rw [hw'] at hw
    exact (isMaximal_N11_bar B).ne_top ((Ideal.eq_top_iff_one _).mpr hw)
  have hS11_idx : S11.relIndex I'_add = 11 := by
    have hmul := AddSubgroup.relIndex_mul_relIndex S11 I'_add I_add hS11_le_I' hI'_le_I
    have h11_sq : S11.relIndex I_add = 11 ^ 2 := by
      have h := relIndex_mul_nat_eq_sq hK f 11 (by norm_num) I
      simpa only [S11, I_add, Nat.cast_ofNat] using h
    rw [h11_sq] at hmul
    have hne1 : S11.relIndex I'_add ≠ 1 := fun h =>
      hS11_ne_I' (le_antisymm hS11_le_I' (AddSubgroup.relIndex_eq_one.mp h))
    have hne2 : I'_add.relIndex I_add ≠ 1 := fun h =>
      hI'_ne_I (le_antisymm hI'_le_I (AddSubgroup.relIndex_eq_one.mp h))
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp
      ⟨I'_add.relIndex I_add, hmul.symm⟩
    interval_cases k
    · rw [pow_zero] at hk; exact absurd hk hne1
    · simpa using hk
    · rw [hk] at hmul
      have h1 : I'_add.relIndex I_add = 1 := by omega
      exact absurd h1 hne2
  let M_add : AddSubgroup ℂ :=
    (S11.map B.ιK.toAddMonoidHom).map (AddMonoidHom.mulLeft (u₀⁻¹ : ℂ))
  let M : Submodule ℤ ℂ := M_add.toIntSubmodule
  have hM_le : M ≤ τ₀.periodPair.lattice := by
    rintro z ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : B.ιK x ∈ (u₀ • τ₀.periodPair).lattice := by
      change B.ιK x ∈ ((u₀ • τ₀.periodPair).lattice : Set ℂ)
      rw [hτ₀]; exact ⟨x, hS11_le_I' hx, rfl⟩
    rw [PeriodPair.lattice_smul, Submodule.mem_map] at hx'
    obtain ⟨v, hv, hvx⟩ := hx'
    have hveq : (u₀⁻¹ : ℂ) * B.ιK x = v := by
      simp only [LinearMap.mulLeft_apply] at hvx
      rw [← hvx, ← mul_assoc, inv_mul_cancel₀ u₀.ne_zero, one_mul]
    simpa [hveq] using hv
  have hM_idx : M.toAddSubgroup.relIndex τ₀.periodPair.lattice.toAddSubgroup = 11 := by
    have hlat_eq : (I'_add.map B.ιK.toAddMonoidHom).map (AddMonoidHom.mulLeft (u₀⁻¹ : ℂ)) =
        τ₀.periodPair.lattice.toAddSubgroup := by
      ext z
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, Submodule.mem_toAddSubgroup]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hx' : B.ιK x ∈ (u₀ • τ₀.periodPair).lattice := by
          change B.ιK x ∈ ((u₀ • τ₀.periodPair).lattice : Set ℂ)
          rw [hτ₀]; exact ⟨x, hx, rfl⟩
        rw [PeriodPair.lattice_smul, Submodule.mem_map] at hx'
        obtain ⟨v, hv, hvx⟩ := hx'
        simp only [LinearMap.mulLeft_apply] at hvx
        change (u₀⁻¹ : ℂ) * B.ιK x ∈ τ₀.periodPair.lattice
        rwa [← hvx, ← mul_assoc, inv_mul_cancel₀ u₀.ne_zero, one_mul]
      · intro hz
        have hmem : (u₀ : ℂ) * z ∈ ((u₀ • τ₀.periodPair).lattice : Set ℂ) := by
          change (u₀ : ℂ) * z ∈ (u₀ • τ₀.periodPair).lattice
          rw [PeriodPair.lattice_smul]; exact Submodule.mem_map.mpr ⟨z, hz, rfl⟩
        rw [hτ₀] at hmem
        obtain ⟨x, hx, hxz⟩ := hmem
        refine ⟨B.ιK x, ⟨x, hx, rfl⟩, ?_⟩
        rw [hxz, ← mul_assoc, inv_mul_cancel₀ u₀.ne_zero, one_mul]
    change M_add.relIndex τ₀.periodPair.lattice.toAddSubgroup = 11
    rw [← hlat_eq,
      AddSubgroup.relIndex_map_map_of_injective _ _
        (show Function.Injective (AddMonoidHom.mulLeft (u₀⁻¹ : ℂ)) from
          mul_right_injective₀ (inv_ne_zero u₀.ne_zero)),
      AddSubgroup.relIndex_map_map_of_injective S11 I'_add
        (show Function.Injective B.ιK.toAddMonoidHom from B.ιK.injective), hS11_idx]
  obtain ⟨i, hi⟩ := cosetScale11_surjective_sublattice τ₀ M hM_le hM_idx
  let τ : ℍ := cosetMat11 i • τ₀
  let u₁ : ℂˣ := u₀ * cosetScale11 τ₀ i
  let u₂ : ℂˣ := Units.mk0 (11 : ℂ)⁻¹ (by norm_num) * u₀ * cosetScale11 τ₀ i
  refine ⟨τ, I, u₁, u₂, rfl, ?_, ?_⟩
  · have h1 : (u₁ • τ.periodPair).lattice = (u₀ • τ₀.periodPair).lattice := by
      calc (u₁ • τ.periodPair).lattice
          = (u₀ • (cosetScale11 τ₀ i • (cosetMat11 i • τ₀).periodPair)).lattice := by
              simp [u₁, τ, mul_smul]
        _ = (u₀ • τ₀.periodPair).lattice :=
              PeriodPair.lattice_smul_eq_of_lattice_eq u₀ (cosetMat11_periodPair_homothetic τ₀ i)
    rw [h1, hτ₀]
  · ext z
    have hmul : (u₂ • (scaleGL 11 • τ).periodPair).lattice =
        ((Units.mk0 (11 : ℂ)⁻¹ (by norm_num) * u₀) •
          (cosetScale11 τ₀ i • (scaleGL 11 • (cosetMat11 i • τ₀)).periodPair)).lattice := by
      simp [u₂, τ, mul_smul]
    change z ∈ (u₂ • (scaleGL 11 • τ).periodPair).lattice ↔ _
    rw [hmul, PeriodPair.lattice_smul, hi, Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨x, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ := hv
      refine ⟨y, hy, ?_⟩
      change B.ιK y = (11 : ℂ)⁻¹ * (u₀ : ℂ) * ((u₀ : ℂ)⁻¹ * B.ιK ((11 : K) * y))
      rw [map_mul, map_ofNat]
      have hu0 : (u₀ : ℂ) ≠ 0 := u₀.ne_zero
      field_simp
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(u₀⁻¹ : ℂ) * B.ιK ((11 : K) * y),
        ⟨B.ιK ((11 : K) * y), ⟨(11 : K) * y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      simp only [LinearMap.mulLeft_apply, Units.val_mul, Units.val_mk0, map_mul, map_ofNat]
      have hu0 : (u₀ : ℂ) ≠ 0 := u₀.ne_zero
      field_simp

/-- Canonical Heegner point `heegnerTau B f hf11 c ∈ ℍ` for `f ≥ 1`, `11 ∤ f`, `c : Pic O_f`,
chosen equal to `scaleGL f • B.τ₁` when `c = 1`. -/
noncomputable def heegnerTau (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf11 : ¬ 11 ∣ f) (c : Pic (intAddMulOrder K f)) : ℍ :=
  letI := Classical.decEq (Pic (intAddMulOrder K f))
  if c = 1 then scaleGL f • B.τ₁
  else (exists_heegnerTau B f hf11 c).choose

theorem heegnerTau_one (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) :
    heegnerTau B f hf11 1 = scaleGL f • B.τ₁ := by
  simp [heegnerTau]

private theorem heegnerTau_spec (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f)
    (c : Pic (intAddMulOrder K f)) :
    ∃ (I : (intAddMulOrder K f).invertibleProperFractionalIdeals) (u₁ u₂ : ℂˣ),
      (intAddMulOrder K f).mkPic I = c ∧
      ((u₁ • (heegnerTau B f hf11 c).periodPair).lattice : Set ℂ) =
        B.ιK '' ((idealN11 B f hf11 * I : (intAddMulOrder K f).invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) ∧
      ((u₂ • (scaleGL 11 • heegnerTau B f hf11 c).periodPair).lattice : Set ℂ) =
        B.ιK '' (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) := by
  classical
  by_cases hc : c = 1
  · subst hc
    rw [heegnerTau_one]
    exact ⟨1, Units.mk0 11 (by norm_num), 1, map_one _, (heegnerTau_one_spec B f hf11).1,
      (heegnerTau_one_spec B f hf11).2⟩
  · have hdef : heegnerTau B f hf11 c = (exists_heegnerTau B f hf11 c).choose := by
      unfold heegnerTau
      simp only [hc, ↓reduceIte]
    rw [hdef]
    exact (exists_heegnerTau B f hf11 c).choose_spec

private theorem j_heegnerTau (B : HeegnerBase11 K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK)
    (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) (c : Pic (intAddMulOrder K f)) :
    TauCeti.ModularForm.j (heegnerTau B f hf11 c) =
      jPic K hK ψ f (cN11 B f hf11 * c) := by
  obtain ⟨I, u₁, -, rfl, h1, -⟩ := heegnerTau_spec B f hf11 c
  rw [j_eq_jPic_of_homothetic B ψ hψ f (idealN11 B f hf11 * I) (heegnerTau B f hf11 _) u₁ h1,
    map_mul, mkPic_idealN11]

private theorem j_eleven_heegnerTau (B : HeegnerBase11 K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK)
    (f : ℕ) [NeZero f] (hf11 : ¬ 11 ∣ f) (c : Pic (intAddMulOrder K f)) :
    TauCeti.ModularForm.j (scaleGL 11 • heegnerTau B f hf11 c) = jPic K hK ψ f c := by
  obtain ⟨I, -, u₂, rfl, -, h2⟩ := heegnerTau_spec B f hf11 c
  exact j_eq_jPic_of_homothetic B ψ hψ f I (scaleGL 11 • heegnerTau B f hf11 _) u₂ h2

theorem exists_yHeegner (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (f : ℕ) [NeZero f] (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f)
    (c : Pic (intAddMulOrder K f)) :
    let L := ringClassFieldOf K f
    letI := Classical.decEq L
    ∃ (x y : L) (_hns : (((curve11a2⁄ℚ)⁄K)⁄L).toAffine.Nonsingular x y),
      embK hK σ₀ B.ιK (L.val x) = X (heegnerTau B f hf11 c) ∧
      embK hK σ₀ B.ιK (L.val y) = Y (heegnerTau B f hf11 c) := by
  classical
  let L := ringClassFieldOf K f
  let ψ := embK hK σ₀ B.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK := embK_comp_algebraMap hK σ₀ B.ιK
  let τ := heegnerTau B f hf11 c
  obtain ⟨I, u₁, -, rfl, h1, -⟩ := heegnerTau_spec B f hf11 c
  obtain ⟨hX16, hXw16, huniq⟩ := unique_point11C_of_J1_J2 B ψ hψ f hf13 hf11
    (idealN11 B f hf11 * I) τ u₁ h1
  let φ : L →+* ℂ := ψ.comp L.val.toRingHom
  let : Algebra L ℂ := φ.toAlgebra
  have hfix : ∀ σ : ℂ ≃ₐ[L] ℂ, σ (X τ) = X τ ∧ σ (Y τ) = Y τ := by
    intro σ
    have hj1 : σ (TauCeti.ModularForm.j τ) = TauCeti.ModularForm.j τ := by
      rw [j_heegnerTau B ψ hψ f hf11, ← psi_jRCF hK ψ f]
      exact σ.commutes (jRCF K hK ψ f _)
    have hj2 : σ (TauCeti.ModularForm.j (scaleGL 11 • τ)) =
        TauCeti.ModularForm.j (scaleGL 11 • τ) := by
      rw [j_eleven_heegnerTau B ψ hψ f hf11, ← psi_jRCF hK ψ f]
      exact σ.commutes (jRCF K hK ψ f _)
    let P' : (curve11a2⁄ℂ).toAffine.Point :=
      Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom σ.toRingHom) (point11C τ)
    have hP'_eq : P' = point11C τ := by
      apply huniq P' (σ (X τ)) (σ (Y τ)) _ rfl
      · intro h16; exact hX16 (σ.injective (by simpa [map_ofNat] using h16))
      · change J1 (σ.toRingHom (X τ)) (σ.toRingHom (Y τ)) = _
        rw [J1_map σ.toRingHom, J1_XY_eq_j hX16]
        exact hj1
      · rw [J2_map (RingHom.toIntAlgHom σ.toRingHom) (point11C τ), J2_XY_eq_j_eleven hXw16]
        exact hj2
    dsimp only [P'] at hP'_eq
    rw [point11C_eq_some, Affine.Point.map_some, Affine.Point.some.injEq] at hP'_eq
    exact hP'_eq
  obtain ⟨x, hx⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := L) (Ω := ℂ)
    (X τ)).mpr (fun σ => (hfix σ).1)
  obtain ⟨y, hy⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := L) (Ω := ℂ)
    (Y τ)).mpr (fun σ => (hfix σ).2)
  have hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
    apply φ.injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    change φ y ^ 2 + φ y = φ x ^ 3 - φ x ^ 2 - 10 * φ x - 20
    have hx' : φ x = X τ := hx
    have hy' : φ y = Y τ := hy
    rw [hx', hy']
    exact curve_identity τ
  have hns : (((curve11a2⁄ℚ)⁄K)⁄L).toAffine.Nonsingular x y := by
    have hE : (curve11a2⁄L).IsElliptic := ElevenFive.isElliptic_E11 (by norm_num)
    have hns0 : (curve11a2⁄L).toAffine.Nonsingular x y :=
      Affine.equation_iff_nonsingular.mp ((equation_curve11a2_iff x y).mpr hcurve)
    exact (curve11a2_baseChange_KL K L) ▸ hns0
  exact ⟨x, y, hns, hx, hy⟩

/-- The algebraic Heegner point `yHeegner B σ₀ f hf13 hf11 c ∈ E(K[f])` for `f ≥ 13`, `11 ∤ f`. -/
noncomputable def yHeegner (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (f : ℕ) [NeZero f] (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f)
    (c : Pic (intAddMulOrder K f)) :
    (((curve11a2⁄ℚ)⁄K)⁄(ringClassFieldOf K f)).toAffine.Point :=
  let h := exists_yHeegner B σ₀ f hf13 hf11 c
  .some h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose

theorem yHeegner_spec (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (f : ℕ) [NeZero f] (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f)
    (c : Pic (intAddMulOrder K f)) :
    ∃ (x y : ringClassFieldOf K f)
      (hns : (((curve11a2⁄ℚ)⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular x y),
      yHeegner B σ₀ f hf13 hf11 c = .some x y hns ∧
      embK hK σ₀ B.ιK ((ringClassFieldOf K f).val x) = X (heegnerTau B f hf11 c) ∧
      embK hK σ₀ B.ιK ((ringClassFieldOf K f).val y) = Y (heegnerTau B f hf11 c) := by
  let h := exists_yHeegner B σ₀ f hf13 hf11 c
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose, rfl,
    h.choose_spec.choose_spec.choose_spec.1, h.choose_spec.choose_spec.choose_spec.2⟩

theorem mapPointToC_yHeegner (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (f : ℕ) [NeZero f] (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f)
    (c : Pic (intAddMulOrder K f)) [DecidableEq (ringClassFieldOf K f)] :
    mapPointToC K (ringClassFieldOf K f)
        ((embK hK σ₀ B.ιK).comp (ringClassFieldOf K f).val.toRingHom)
        (yHeegner B σ₀ f hf13 hf11 c) =
      point11C (heegnerTau B f hf11 c) := by
  obtain ⟨x, y, hns, hy, hxC, hyC⟩ := yHeegner_spec B σ₀ f hf13 hf11 c
  obtain ⟨hnsC, hmap⟩ := mapPointToC_some K (ringClassFieldOf K f)
    ((embK hK σ₀ B.ιK).comp (ringClassFieldOf K f).val.toRingHom) hns
  rw [hy, hmap, point11C_eq_some, Affine.Point.some.injEq]
  exact ⟨hxC, hyC⟩

/-- **Exact Shimura Reciprocity on `X₀(11)`**: for `f ≥ 13` with `11 ∤ f` and any `g, c : Pic O_f`,
the Artin automorphism `ringClassArtinEquiv O_f g` acts on `yHeegner` via `cmSign`. -/
theorem artin_smul_yHeegner (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (f : ℕ) [NeZero f] (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f)
    (g c : Pic (intAddMulOrder K f)) [DecidableEq (ringClassFieldOf K f)] :
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        yHeegner B σ₀ f hf13 hf11 c =
      yHeegner B σ₀ f hf13 hf11
        (if cmSign K hK (embK hK σ₀ B.ιK) f then g * c else g⁻¹ * c) := by
  classical
  let L := ringClassFieldOf K f
  let ψ := embK hK σ₀ B.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK := embK_comp_algebraMap hK σ₀ B.ιK
  let φ : L →+* ℂ := ψ.comp L.val.toRingHom
  let σ : L ≃ₐ[K] L := ringClassArtinEquiv (intAddMulOrder K f) g
  let c' : Pic (intAddMulOrder K f) := if cmSign K hK ψ f then g * c else g⁻¹ * c
  apply mapPointToC_injective K L φ
  rw [mapPointToC_yHeegner]
  obtain ⟨x, y, hns, hy, hxC, hyC⟩ := yHeegner_spec B σ₀ f hf13 hf11 c
  obtain ⟨I, u₁, -, -, h1, -⟩ := heegnerTau_spec B f hf11 c
  obtain ⟨hX16, hXw16, -⟩ := unique_point11C_of_J1_J2 B ψ hψ f hf13 hf11
    (idealN11 B f hf11 * I) (heegnerTau B f hf11 c) u₁ h1
  obtain ⟨I', u₁', -, -, h1', -⟩ := heegnerTau_spec B f hf11 c'
  obtain ⟨-, -, huniq'⟩ := unique_point11C_of_J1_J2 B ψ hψ f hf13 hf11
    (idealN11 B f hf11 * I') (heegnerTau B f hf11 c') u₁' h1'
  have hP_eq : mapPointToC K L φ ((AbelianGal.mk σ) • yHeegner B σ₀ f hf13 hf11 c) =
      Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom (φ.comp σ.toRingHom))
        (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c)) := by
    rw [AbelianGal.smul_def, hy, Affine.Point.map_some]
    obtain ⟨hnsC, hmap⟩ := mapPointToC_some K L φ
      ((((curve11a2⁄ℚ)⁄K).toAffine.baseChange_nonsingular (f := σ.toAlgHom)
        σ.injective x y).mpr hns)
    rw [hmap]
    simp only [toCurve11, AddEquiv.cast_apply, Affine.Point.cast_some (curve11a2_baseChange_KL K L)]
    rfl
  have hxL16 : x ≠ 16 := fun h => hX16 (by rw [← hxC, h, map_ofNat, map_ofNat])
  have hJ1_L : J1 x y = jRCF K hK ψ f (cN11 B f hf11 * c) := by
    apply φ.injective
    rw [← J1_map φ, show φ x = X (heegnerTau B f hf11 c) from hxC,
      show φ y = Y (heegnerTau B f hf11 c) from hyC, J1_XY_eq_j hX16,
      j_heegnerTau B ψ hψ f hf11 c, ← psi_jRCF hK ψ f]
    rfl
  have hJ2_L : J2 (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c)) = jRCF K hK ψ f c := by
    apply φ.injective
    have hmap : Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom φ)
        (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c)) = point11C (heegnerTau B f hf11 c) :=
      mapPointToC_yHeegner B σ₀ f hf13 hf11 c
    calc φ (J2 (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c)))
        = J2 (Affine.Point.map (W' := curve11a2.toAffine) (RingHom.toIntAlgHom φ)
            (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c))) :=
            (J2_map (RingHom.toIntAlgHom φ) (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c))).symm
      _ = J2 (point11C (heegnerTau B f hf11 c)) := by rw [hmap]
      _ = TauCeti.ModularForm.j (scaleGL 11 • heegnerTau B f hf11 c) := J2_XY_eq_j_eleven hXw16
      _ = jPic K hK ψ f c := j_eleven_heegnerTau B ψ hψ f hf11 c
      _ = φ (jRCF K hK ψ f c) := (psi_jRCF hK ψ f c).symm
  obtain ⟨hnsC, hP_some⟩ := mapPointToC_some K L φ
    ((((curve11a2⁄ℚ)⁄K).toAffine.baseChange_nonsingular (f := σ.toAlgHom) σ.injective x y).mpr hns)
  have hP_some' : mapPointToC K L φ ((AbelianGal.mk σ) • yHeegner B σ₀ f hf13 hf11 c) =
      .some (φ (σ x)) (φ (σ y)) hnsC := by
    rw [AbelianGal.smul_def, hy, Affine.Point.map_some]
    exact hP_some
  apply huniq' _ (φ (σ x)) (φ (σ y)) hnsC hP_some'
  · intro h16
    exact hxL16 (σ.injective (φ.injective (by simpa [map_ofNat] using h16)))
  · rw [J1_map φ, show J1 (σ x) (σ y) = σ (J1 x y) from J1_map σ.toRingHom x y, hJ1_L,
      ringClassArtinEquiv_jRCF hK ψ f g (cN11 B f hf11 * c)]
    change ψ (L.val (jRCF K hK ψ f _)) = _
    rw [psi_jRCF, j_heegnerTau B ψ hψ f hf11 c']
    congr 1
    cases hsign : cmSign K hK ψ f <;> simp [c', hsign, mul_left_comm]
  · rw [hP_eq]
    calc J2 (Affine.Point.map (W' := curve11a2.toAffine)
            (RingHom.toIntAlgHom (φ.comp σ.toRingHom))
            (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c)))
        = φ (σ (J2 (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c)))) :=
            J2_map (RingHom.toIntAlgHom (φ.comp σ.toRingHom))
              (toCurve11 K L (yHeegner B σ₀ f hf13 hf11 c))
      _ = φ (jRCF K hK ψ f c') := by
            rw [hJ2_L, ringClassArtinEquiv_jRCF hK ψ f g c]
      _ = jPic K hK ψ f c' := psi_jRCF hK ψ f c'
      _ = TauCeti.ModularForm.j (scaleGL 11 • heegnerTau B f hf11 c') :=
            (j_eleven_heegnerTau B ψ hψ f hf11 c').symm

end Level11IdealAndFiber

/-! ## Section 4: Hecke–Picard Bijection and `(S2)` Trace Relation -/

section HeckePicardAndTrace

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [DecidableEq K] {hK : Module.finrank ℚ K = 2}

private def heckeRepOf (ℓ : ℕ) : Option (Fin ℓ) → FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)
  | none => heckeScaleMat ℓ
  | some k => heckeUpperTriMat ℓ k

private theorem heckeRepOf_injective {ℓ : ℕ} (hℓ : 1 < ℓ) : Function.Injective (heckeRepOf ℓ) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k =>
      exfalso
      have h00 := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) => M.val 0 0) hij
      simp [heckeRepOf, heckeScaleMat, heckeUpperTriMat] at h00
      omega
  | some k₁ =>
    cases j with
    | none =>
      exfalso
      have h00 := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) => M.val 0 0) hij
      simp [heckeRepOf, heckeScaleMat, heckeUpperTriMat] at h00
      omega
    | some k₂ =>
      congr 1
      have h01 := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) => M.val 0 1) hij
      simp only [heckeRepOf, heckeUpperTriMat, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Nat.cast_inj] at h01
      exact Fin.ext h01

private theorem coe_heckeRepOf_smul {ℓ : ℕ} (hℓ : ℓ.Prime) (τ : ℍ) (i : Option (Fin ℓ)) :
    ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (heckeRepOf ℓ i) • τ : ℍ) : ℂ) =
      match i with
      | none => (ℓ : ℂ) * (τ : ℂ)
      | some k => ((τ : ℂ) + (k.1 : ℂ)) / (ℓ : ℂ) := by
  have hdet : 0 < ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
      (heckeRepOf ℓ i)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ.pos
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  cases i with
  | none =>
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
    simp [heckeRepOf, heckeScaleMat]
  | some k =>
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
    simp [heckeRepOf, heckeUpperTriMat]

private theorem idealN11_not_sub_idealN11_bar (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf11 : ¬ 11 ∣ f) :
    ¬ ∀ x ∈ (idealN11 B f hf11 :
        FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K),
      x ∈ (idealN11_bar B f hf11 :
        FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) := by
  intro hsub_bar
  let O_f := intAddMulOrder K f
  obtain ⟨a, haN, b, hbNb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp B.hπ11_cop)
  have hcop : IsCoprime (11 : ℤ) (f : ℤ) :=
    (Nat.prime_iff_prime_int.mp (by norm_num)).coprime_iff_not_dvd.mpr (by exact_mod_cast hf11)
  obtain ⟨u, v, huv⟩ := hcop
  have huvO : (u : 𝓞 K) * (11 : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) = 1 := by exact_mod_cast huv
  have hvfa_O : (v : 𝓞 K) * (f : 𝓞 K) * a ∈ O_f.toRingOfIntegers := by
    rw [mem_toRingOfIntegers_intAddMulOrder]; exact ⟨0, (v : 𝓞 K) * a, by ring⟩
  have hvfa_N : (v : 𝓞 K) * (f : 𝓞 K) * a ∈ N11 B := (N11 B).mul_mem_left _ haN
  have hvfa_mem : algebraMap (𝓞 K) K ((v : 𝓞 K) * (f : 𝓞 K) * a) ∈
      (idealN11 B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    rw [idealN11, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal]
    refine ⟨O_f.toRingOfIntegersEquiv ⟨_, hvfa_O⟩, ?_, rfl⟩
    simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply, N11PrimeTo]
      using hvfa_N
  have hvfa_bar_frac := hsub_bar _ hvfa_mem
  rw [idealN11_bar, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
    FractionalIdeal.mem_coeIdeal] at hvfa_bar_frac
  obtain ⟨c, hc, hceq⟩ := hvfa_bar_frac
  obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective c
  have hwNb : w.1 ∈ N11_bar B := by
    rw [← hw] at hc
    simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
      N11BarPrimeTo] using hc
  have hweq : w.1 = (v : 𝓞 K) * (f : 𝓞 K) * a := by
    apply RingOfIntegers.coe_injective
    have h1 : (w.1 : K) = (c : K) := congrArg Subtype.val hw
    exact h1.trans hceq
  have hvfa_Nb : (v : 𝓞 K) * (f : 𝓞 K) * a ∈ N11_bar B := hweq ▸ hwNb
  have h11Nb : (11 : 𝓞 K) ∈ N11_bar B := by
    rw [← B.π11_mul_bar]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have haNb : a ∈ N11_bar B := by
    have hsplit : a = (u : 𝓞 K) * a * (11 : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) * a := by
      calc a = 1 * a := (one_mul a).symm
        _ = ((u : 𝓞 K) * (11 : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K)) * a := by rw [huvO]
        _ = _ := by ring
    rw [hsplit]
    exact (N11_bar B).add_mem ((N11_bar B).mul_mem_left _ h11Nb) hvfa_Nb
  have h1Nb : (1 : 𝓞 K) ∈ N11_bar B := hab ▸ (N11_bar B).add_mem haNb hbNb
  exact (isMaximal_N11_bar B).ne_top ((Ideal.eq_top_iff_one _).mpr h1Nb)

private noncomputable def heckeScaleUnit (ℓ : ℕ) (hℓ : ℓ.Prime) : Option (Fin ℓ) → ℂˣ
  | none => 1
  | some _ => Units.mk0 (ℓ : ℂ) (Nat.cast_ne_zero.mpr hℓ.ne_zero)

private noncomputable def heckeTauOf (τ : ℍ) (ℓ : ℕ) (hℓ : ℓ.Prime) (i : Option (Fin ℓ)) : ℍ :=
  FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (heckeRepOf ℓ i) • τ

private noncomputable def heckeTopLat (τ : ℍ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (i : Option (Fin ℓ)) : PeriodPair :=
  heckeScaleUnit ℓ hℓ i • (scaleGL 11 • heckeTauOf τ ℓ hℓ i).periodPair

private noncomputable def heckeBotLat (τ : ℍ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (i : Option (Fin ℓ)) : PeriodPair :=
  (Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ i) • (heckeTauOf τ ℓ hℓ i).periodPair

private theorem heckeTopLat_ω (τ : ℍ) {ℓ : ℕ} (hℓ : ℓ.Prime) (i : Option (Fin ℓ)) :
    (heckeTopLat τ ℓ hℓ i).ω₁ =
      (match i with
        | none => (ℓ : ℂ) * ((scaleGL 11 • τ : ℍ) : ℂ)
        | some k => ((scaleGL 11 • τ : ℍ) : ℂ) + 11 * (k.1 : ℂ)) ∧
    (heckeTopLat τ ℓ hℓ i).ω₂ = (match i with | none => 1 | some _ => (ℓ : ℂ)) := by
  cases i with
  | none =>
    refine ⟨?_, by simp [heckeTopLat, heckeScaleUnit]⟩
    simp only [heckeTopLat, heckeScaleUnit, PeriodPair.smul_ω₁, Units.val_one, one_mul,
      UpperHalfPlane.periodPair_ω₁, coe_scaleGL_smul, heckeTauOf,
      coe_heckeRepOf_smul hℓ τ none]
    ring
  | some k =>
    refine ⟨?_, by simp [heckeTopLat, heckeScaleUnit]⟩
    simp only [heckeTopLat, heckeScaleUnit, PeriodPair.smul_ω₁, Units.val_mk0,
      UpperHalfPlane.periodPair_ω₁, coe_scaleGL_smul, heckeTauOf,
      coe_heckeRepOf_smul hℓ τ (some k)]
    have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    field_simp; ring

private theorem heckeBotLat_ω (τ : ℍ) {ℓ : ℕ} (hℓ : ℓ.Prime) (i : Option (Fin ℓ)) :
    (heckeBotLat τ ℓ hℓ i).ω₁ =
      (match i with
        | none => (ℓ : ℂ) * ((scaleGL 11 • τ : ℍ) : ℂ)
        | some k => ((scaleGL 11 • τ : ℍ) : ℂ) + 11 * (k.1 : ℂ)) ∧
    (heckeBotLat τ ℓ hℓ i).ω₂ = (match i with | none => 11 | some _ => 11 * (ℓ : ℂ)) := by
  cases i with
  | none =>
    refine ⟨?_, by simp [heckeBotLat, heckeScaleUnit]⟩
    simp only [heckeBotLat, heckeScaleUnit, PeriodPair.smul_ω₁, Units.val_mk0,
      mul_one, UpperHalfPlane.periodPair_ω₁, heckeTauOf, coe_heckeRepOf_smul hℓ τ none,
      coe_scaleGL_smul]
    ring
  | some k =>
    refine ⟨?_, by simp [heckeBotLat, heckeScaleUnit]⟩
    simp only [heckeBotLat, heckeScaleUnit, PeriodPair.smul_ω₁, Units.val_mul, Units.val_mk0,
      UpperHalfPlane.periodPair_ω₁, heckeTauOf, coe_heckeRepOf_smul hℓ τ (some k),
      coe_scaleGL_smul]
    have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    field_simp; ring

private theorem heckeLat_sub_and_index (τ : ℍ) {ℓ : ℕ} (hℓ : ℓ.Prime) (i : Option (Fin ℓ)) :
    (heckeTopLat τ ℓ hℓ i).lattice ≤ (scaleGL 11 • τ).periodPair.lattice ∧
    (heckeTopLat τ ℓ hℓ i).lattice.toAddSubgroup.relIndex
      (scaleGL 11 • τ).periodPair.lattice.toAddSubgroup = ℓ ∧
    (heckeBotLat τ ℓ hℓ i).lattice ≤
      (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice ∧
    (heckeBotLat τ ℓ hℓ i).lattice.toAddSubgroup.relIndex
      (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice.toAddSubgroup = ℓ ∧
    (heckeBotLat τ ℓ hℓ i).lattice ≤ (heckeTopLat τ ℓ hℓ i).lattice ∧
    (heckeBotLat τ ℓ hℓ i).lattice.toAddSubgroup.relIndex
      (heckeTopLat τ ℓ hℓ i).lattice.toAddSubgroup = 11 := by
  let z11 : ℍ := scaleGL 11 • τ
  have htop_ω := heckeTopLat_ω τ hℓ i
  have hbot_ω := heckeBotLat_ω τ hℓ i
  have hω1 : (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₁ = (z11 : ℂ) := by
    simp [z11, coe_scaleGL_smul]
  have hω2 : (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₂ = 11 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [htop_ω.1, htop_ω.2]
    cases i with
    | none =>
      refine PeriodPair.mem_lattice.mpr ⟨m * (ℓ : ℤ), n, ?_⟩
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast; ring
    | some k =>
      refine PeriodPair.mem_lattice.mpr ⟨m, m * (11 * (k.1 : ℤ)) + n * (ℓ : ℤ), ?_⟩
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast; ring
  · cases i with
    | none =>
      change (heckeScaleUnit ℓ hℓ none •
          (scaleGL 11 • heckeTauOf τ ℓ hℓ none).periodPair).lattice.toAddSubgroup.relIndex
        z11.periodPair.lattice.toAddSubgroup = ℓ
      have h1 : (ℓ : ℤ) * z11.periodPair.ω₁ + (0 : ℤ) * z11.periodPair.ω₂ =
          (heckeScaleUnit ℓ hℓ none : ℂ) * (scaleGL 11 • heckeTauOf τ ℓ hℓ none).periodPair.ω₁ := by
        have := htop_ω.1
        simp only [heckeTopLat, PeriodPair.smul_ω₁] at this
        rw [this]; simp [z11]
      have h2 : (0 : ℤ) * z11.periodPair.ω₁ + (1 : ℤ) * z11.periodPair.ω₂ =
          (heckeScaleUnit ℓ hℓ none : ℂ) * (scaleGL 11 • heckeTauOf τ ℓ hℓ none).periodPair.ω₂ := by
        simp [heckeScaleUnit]
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (heckeScaleUnit ℓ hℓ none) h1 h2]; simp
    | some k =>
      change (heckeScaleUnit ℓ hℓ (some k) •
          (scaleGL 11 • heckeTauOf τ ℓ hℓ (some k)).periodPair).lattice.toAddSubgroup.relIndex
        z11.periodPair.lattice.toAddSubgroup = ℓ
      have h1 : ((1 : ℤ) : ℂ) * z11.periodPair.ω₁ +
          ((11 * (k.1 : ℤ) : ℤ) : ℂ) * z11.periodPair.ω₂ =
          (heckeScaleUnit ℓ hℓ (some k) : ℂ) *
            (scaleGL 11 • heckeTauOf τ ℓ hℓ (some k)).periodPair.ω₁ := by
        have := htop_ω.1
        simp only [heckeTopLat, PeriodPair.smul_ω₁] at this
        rw [this]; simp [z11]
      have h2 : ((0 : ℤ) : ℂ) * z11.periodPair.ω₁ + ((ℓ : ℤ) : ℂ) * z11.periodPair.ω₂ =
          (heckeScaleUnit ℓ hℓ (some k) : ℂ) *
            (scaleGL 11 • heckeTauOf τ ℓ hℓ (some k)).periodPair.ω₂ := by
        simp [heckeScaleUnit]
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (heckeScaleUnit ℓ hℓ (some k)) h1 h2]; simp
  · intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [hbot_ω.1, hbot_ω.2]
    cases i with
    | none =>
      refine PeriodPair.mem_lattice.mpr ⟨m * (ℓ : ℤ), n, ?_⟩
      rw [hω1, hω2]; push_cast; ring
    | some k =>
      refine PeriodPair.mem_lattice.mpr ⟨m, m * (k.1 : ℤ) + n * (ℓ : ℤ), ?_⟩
      rw [hω1, hω2]; push_cast; ring
  · cases i with
    | none =>
      change ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ none) •
          (heckeTauOf τ ℓ hℓ none).periodPair).lattice.toAddSubgroup.relIndex
        (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice.toAddSubgroup = ℓ
      have h1 : ((ℓ : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₁ +
          ((0 : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₂ =
          ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ none) : ℂ) *
            (heckeTauOf τ ℓ hℓ none).periodPair.ω₁ := by
        rw [← Units.val_mul, ← PeriodPair.smul_ω₁,
          show ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ none) •
            (heckeTauOf τ ℓ hℓ none).periodPair) = heckeBotLat τ ℓ hℓ none from rfl,
          hbot_ω.1, hω1, hω2]
        push_cast; ring
      have h2 : ((0 : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₁ +
          ((1 : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₂ =
          ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ none) : ℂ) *
            (heckeTauOf τ ℓ hℓ none).periodPair.ω₂ := by
        rw [← Units.val_mul, ← PeriodPair.smul_ω₂,
          show ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ none) •
            (heckeTauOf τ ℓ hℓ none).periodPair) = heckeBotLat τ ℓ hℓ none from rfl,
          hbot_ω.2, hω1, hω2]
        push_cast; ring
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs
        (Units.mk0 11 (by norm_num) * heckeScaleUnit ℓ hℓ none) h1 h2]
      simp
    | some k =>
      change ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ (some k)) •
          (heckeTauOf τ ℓ hℓ (some k)).periodPair).lattice.toAddSubgroup.relIndex
        (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice.toAddSubgroup = ℓ
      have h1 : ((1 : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₁ +
          ((k.1 : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₂ =
          ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ (some k)) : ℂ) *
            (heckeTauOf τ ℓ hℓ (some k)).periodPair.ω₁ := by
        rw [← Units.val_mul, ← PeriodPair.smul_ω₁,
          show ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ (some k)) •
            (heckeTauOf τ ℓ hℓ (some k)).periodPair) = heckeBotLat τ ℓ hℓ (some k) from rfl,
          hbot_ω.1, hω1, hω2]
        push_cast; ring
      have h2 : ((0 : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₁ +
          ((ℓ : ℤ) : ℂ) * (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).ω₂ =
          ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ (some k)) : ℂ) *
            (heckeTauOf τ ℓ hℓ (some k)).periodPair.ω₂ := by
        rw [← Units.val_mul, ← PeriodPair.smul_ω₂,
          show ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ (some k)) •
            (heckeTauOf τ ℓ hℓ (some k)).periodPair) = heckeBotLat τ ℓ hℓ (some k) from rfl,
          hbot_ω.2, hω1, hω2]
        push_cast; ring
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs
        (Units.mk0 11 (by norm_num) * heckeScaleUnit ℓ hℓ (some k)) h1 h2]
      simp
  · intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine PeriodPair.mem_lattice.mpr ⟨m, 11 * n, ?_⟩
    rw [hbot_ω.1, hbot_ω.2, htop_ω.1, htop_ω.2]
    cases i <;> (push_cast; ring)
  · change ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ i) •
        (heckeTauOf τ ℓ hℓ i).periodPair).lattice.toAddSubgroup.relIndex
      (heckeTopLat τ ℓ hℓ i).lattice.toAddSubgroup = 11
    have h1 : ((1 : ℤ) : ℂ) * (heckeTopLat τ ℓ hℓ i).ω₁ +
        ((0 : ℤ) : ℂ) * (heckeTopLat τ ℓ hℓ i).ω₂ =
        ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ i) : ℂ) *
          (heckeTauOf τ ℓ hℓ i).periodPair.ω₁ := by
      rw [← Units.val_mul, ← PeriodPair.smul_ω₁,
        show ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ i) •
          (heckeTauOf τ ℓ hℓ i).periodPair) = heckeBotLat τ ℓ hℓ i from rfl,
        hbot_ω.1, htop_ω.1]
      push_cast; ring
    have h2 : ((0 : ℤ) : ℂ) * (heckeTopLat τ ℓ hℓ i).ω₁ +
        ((11 : ℤ) : ℂ) * (heckeTopLat τ ℓ hℓ i).ω₂ =
        ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ i) : ℂ) *
          (heckeTauOf τ ℓ hℓ i).periodPair.ω₂ := by
      rw [← Units.val_mul, ← PeriodPair.smul_ω₂,
        show ((Units.mk0 (11 : ℂ) (by norm_num) * heckeScaleUnit ℓ hℓ i) •
          (heckeTauOf τ ℓ hℓ i).periodPair) = heckeBotLat τ ℓ hℓ i from rfl,
        hbot_ω.2, htop_ω.2]
      cases i <;> (push_cast; ring)
    rw [PeriodPair.relIndex_lattice_smul_eq_natAbs
      (Units.mk0 11 (by norm_num) * heckeScaleUnit ℓ hℓ i) h1 h2]
    norm_num

private theorem heckeTopLat_lattice_injective (τ : ℍ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    Function.Injective (fun i : Option (Fin ℓ) => (heckeTopLat τ ℓ hℓ i).lattice) := by
  let z11 : ℍ := scaleGL 11 • τ
  have huniqZ : ∀ (a b c d : ℤ),
      (a : ℂ) * (z11 : ℂ) + (b : ℂ) = (c : ℂ) * (z11 : ℂ) + (d : ℂ) → a = c ∧ b = d := by
    intro a b c d h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero] at him
    have hacR : (a : ℝ) = (c : ℝ) := mul_right_cancel₀ z11.im_pos.ne' him
    have hac : a = c := by exact_mod_cast hacR
    subst hac
    have hbdC : (b : ℂ) = (d : ℂ) := by linear_combination h
    exact ⟨rfl, by exact_mod_cast hbdC⟩
  have hmem_some : ∀ (k : Fin ℓ) (a b : ℤ),
      (a : ℂ) * (z11 : ℂ) + (b : ℂ) ∈ (heckeTopLat τ ℓ hℓ (some k)).lattice →
      (ℓ : ℤ) ∣ (b - 11 * (k.1 : ℤ) * a) := by
    intro k a b h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    rw [(heckeTopLat_ω τ hℓ (some k)).1, (heckeTopLat_ω τ hℓ (some k)).2] at hmn
    have heq : (m : ℂ) * (z11 : ℂ) + ((11 * (k.1 : ℤ) * m + (ℓ : ℤ) * n : ℤ) : ℂ) =
        (a : ℂ) * (z11 : ℂ) + (b : ℂ) := by push_cast; linear_combination hmn
    obtain ⟨hm, hn⟩ := huniqZ _ _ _ _ heq
    subst hm
    exact ⟨n, by linarith⟩
  intro i j hlat
  dsimp only at hlat
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k =>
      exfalso
      have h1 : (1 : ℂ) ∈ (heckeTopLat τ ℓ hℓ none).lattice := by
        refine PeriodPair.mem_lattice.mpr ⟨0, 1, ?_⟩
        rw [(heckeTopLat_ω τ hℓ none).1, (heckeTopLat_ω τ hℓ none).2]; simp
      rw [hlat] at h1
      have hdvd := hmem_some k 0 1 (by simpa using h1)
      simp only [mul_zero, sub_zero] at hdvd
      exact hℓ.ne_one (Nat.dvd_one.mp (by exact_mod_cast hdvd))
  | some k₁ =>
    cases j with
    | none =>
      exfalso
      have h1 : (1 : ℂ) ∈ (heckeTopLat τ ℓ hℓ none).lattice := by
        refine PeriodPair.mem_lattice.mpr ⟨0, 1, ?_⟩
        rw [(heckeTopLat_ω τ hℓ none).1, (heckeTopLat_ω τ hℓ none).2]; simp
      rw [← hlat] at h1
      have hdvd := hmem_some k₁ 0 1 (by simpa using h1)
      simp only [mul_zero, sub_zero] at hdvd
      exact hℓ.ne_one (Nat.dvd_one.mp (by exact_mod_cast hdvd))
    | some k₂ =>
      congr 1
      have hm : (z11 : ℂ) + 11 * (k₁.1 : ℂ) ∈ (heckeTopLat τ ℓ hℓ (some k₁)).lattice := by
        refine PeriodPair.mem_lattice.mpr ⟨1, 0, ?_⟩
        rw [(heckeTopLat_ω τ hℓ (some k₁)).1, (heckeTopLat_ω τ hℓ (some k₁)).2]; simp [z11]
      rw [hlat] at hm
      have hdvd := hmem_some k₂ 1 (11 * (k₁.1 : ℤ)) (by simpa [mul_comm] using hm)
      have hdvd' : (ℓ : ℤ) ∣ 11 * ((k₁.1 : ℤ) - (k₂.1 : ℤ)) := by convert hdvd using 1; ring
      have hcop : IsCoprime (ℓ : ℤ) (11 : ℤ) :=
        (Nat.prime_iff_prime_int.mp hℓ).coprime_iff_not_dvd.mpr fun h => by
          have h' : ℓ ∣ 11 := by exact_mod_cast h
          exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)
      obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left hdvd'
      have hlt1 : k₁.1 < ℓ := k₁.2
      have hlt2 : k₂.1 < ℓ := k₂.2
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero, sub_eq_zero] at ht
      exact Fin.ext (Int.ofNat.inj ht)

private theorem exists_hecke_ideal (B : HeegnerBase11 K hK)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ] (hf11 : ¬ 11 ∣ f)
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime) (hfℓ11 : ¬ 11 ∣ f * ℓ)
    (i : Option (Fin ℓ)) :
    let O_fℓ := intAddMulOrder K (f * ℓ)
    let τ : ℍ := scaleGL f • B.τ₁
    ∃ I : O_fℓ.invertibleProperFractionalIdeals,
      ((heckeTopLat τ ℓ hℓ i).lattice : Set ℂ) =
        B.ιK '' (I : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K) ∧
      ((heckeBotLat τ ℓ hℓ i).lattice : Set ℂ) =
        B.ιK '' ((idealN11 B (f * ℓ) hfℓ11 * I : O_fℓ.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K) ∧
      (conductorOrderHom hK f ℓ).mapInvertible I = 1 := by
  let O_f := intAddMulOrder K f
  let O_fℓ := intAddMulOrder K (f * ℓ)
  let τ : ℍ := scaleGL f • B.τ₁
  let z11 : ℍ := scaleGL 11 • τ
  have hτ_bot : ((Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice : Set ℂ) =
      B.ιK '' ((idealN11 B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    simpa [τ] using (heegnerTau_one_spec B f hf11).1
  have hτ_top : (z11.periodPair.lattice : Set ℂ) =
      B.ιK '' ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    simpa [z11, τ] using (heegnerTau_one_spec B f hf11).2
  obtain ⟨htop_sub, htop_idx, hbot_sub_base, hbot_idx_base, hbot_sub_top, hbot_idx_top⟩ :=
    heckeLat_sub_and_index τ hℓ i
  let S_top : AddSubgroup K :=
    (heckeTopLat τ ℓ hℓ i).lattice.toAddSubgroup.comap B.ιK.toAddMonoidHom
  let S_bot : AddSubgroup K :=
    (heckeBotLat τ ℓ hℓ i).lattice.toAddSubgroup.comap B.ιK.toAddMonoidHom
  have hStop_im : ((heckeTopLat τ ℓ hℓ i).lattice : Set ℂ) = B.ιK '' (S_top : Set K) := by
    ext z; constructor
    · intro hz
      have hz0 : z ∈ (z11.periodPair.lattice : Set ℂ) := htop_sub hz
      rw [hτ_top] at hz0; obtain ⟨x, _, rfl⟩ := hz0; exact ⟨x, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  have hSbot_im : ((heckeBotLat τ ℓ hℓ i).lattice : Set ℂ) = B.ιK '' (S_bot : Set K) := by
    ext z; constructor
    · intro hz
      have hz0 : z ∈ ((Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice : Set ℂ) :=
        hbot_sub_base hz
      rw [hτ_bot] at hz0; obtain ⟨x, _, rfl⟩ := hz0; exact ⟨x, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  let I1_add : AddSubgroup K :=
    (((1 : O_f.invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
        Submodule O_f.toSubalgebra K).restrictScalars ℤ |>.toAddSubgroup
  let IN_add : AddSubgroup K :=
    (((idealN11 B f hf11 : O_f.invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
        Submodule O_f.toSubalgebra K).restrictScalars ℤ |>.toAddSubgroup
  have hStop_le : S_top ≤ I1_add := fun x hx => by
    have hz : B.ιK x ∈ (z11.periodPair.lattice : Set ℂ) := htop_sub hx
    rw [hτ_top] at hz; obtain ⟨y, hy, hyx⟩ := hz; rwa [← B.ιK.injective hyx]
  have hSbot_le : S_bot ≤ IN_add := fun x hx => by
    have hz : B.ιK x ∈ ((Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice : Set ℂ) :=
      hbot_sub_base hx
    rw [hτ_bot] at hz; obtain ⟨y, hy, hyx⟩ := hz; rwa [← B.ιK.injective hyx]
  have hStop_idx : S_top.relIndex I1_add = ℓ := by
    have h1 : S_top.map B.ιK.toAddMonoidHom = (heckeTopLat τ ℓ hℓ i).lattice.toAddSubgroup := by
      ext z; change z ∈ B.ιK '' (S_top : Set K) ↔ z ∈ ((heckeTopLat τ ℓ hℓ i).lattice : Set ℂ)
      rw [hStop_im]
    have h2 : I1_add.map B.ιK.toAddMonoidHom = z11.periodPair.lattice.toAddSubgroup := by
      ext z
      change z ∈ B.ιK '' ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ↔ z ∈ (z11.periodPair.lattice : Set ℂ)
      rw [hτ_top]
    rw [← AddSubgroup.relIndex_map_map_of_injective S_top I1_add
      (show Function.Injective B.ιK.toAddMonoidHom from B.ιK.injective), h1, h2]
    exact htop_idx
  have hSbot_idx : S_bot.relIndex IN_add = ℓ := by
    have h1 : S_bot.map B.ιK.toAddMonoidHom = (heckeBotLat τ ℓ hℓ i).lattice.toAddSubgroup := by
      ext z; change z ∈ B.ιK '' (S_bot : Set K) ↔ z ∈ ((heckeBotLat τ ℓ hℓ i).lattice : Set ℂ)
      rw [hSbot_im]
    have h2 : IN_add.map B.ιK.toAddMonoidHom =
        (Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice.toAddSubgroup := by
      ext z
      change z ∈ B.ιK '' ((idealN11 B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) ↔
          z ∈ ((Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice : Set ℂ)
      rw [hτ_bot]
    rw [← AddSubgroup.relIndex_map_map_of_injective S_bot IN_add
      (show Function.Injective B.ιK.toAddMonoidHom from B.ιK.injective), h1, h2]
    exact hbot_idx_base
  obtain ⟨I, hI_mem, hI_ext⟩ :=
    index_inert_sublattice_isProper_and_span hK f ℓ hℓ hndvd hinert 1 S_top hStop_le hStop_idx
  obtain ⟨J, hJ_mem, hJ_ext⟩ :=
    index_inert_sublattice_isProper_and_span hK f ℓ hℓ hndvd hinert (idealN11 B f hf11)
      S_bot hSbot_le hSbot_idx
  have hJ_eq : J = idealN11 B (f * ℓ) hfℓ11 * I := by
    have hle : S_bot ≤ (((I : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K) :
        Submodule O_fℓ.toSubalgebra K).restrictScalars ℤ).toAddSubgroup := fun x hx =>
      (hI_mem x).mp (hbot_sub_top hx)
    have hidx : S_bot.relIndex
        ((((I : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K) :
          Submodule O_fℓ.toSubalgebra K).restrictScalars ℤ).toAddSubgroup) = 11 := by
      have h1 : S_bot.map B.ιK.toAddMonoidHom = (heckeBotLat τ ℓ hℓ i).lattice.toAddSubgroup := by
        ext z; change z ∈ B.ιK '' (S_bot : Set K) ↔ z ∈ ((heckeBotLat τ ℓ hℓ i).lattice : Set ℂ)
        rw [hSbot_im]
      have h2 : ((((I : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K) :
          Submodule O_fℓ.toSubalgebra K).restrictScalars ℤ).toAddSubgroup).map B.ιK.toAddMonoidHom =
          (heckeTopLat τ ℓ hℓ i).lattice.toAddSubgroup := by
        ext z
        change z ∈ (((((I : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K) :
          Submodule O_fℓ.toSubalgebra K).restrictScalars ℤ).toAddSubgroup).map
            B.ιK.toAddMonoidHom) ↔
            z ∈ ((heckeTopLat τ ℓ hℓ i).lattice : Set ℂ)
        rw [hStop_im]
        simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Set.mem_image]
        exact ⟨fun ⟨x, hx, hxz⟩ => ⟨x, (hI_mem x).mpr hx, hxz⟩,
          fun ⟨x, hx, hxz⟩ => ⟨x, (hI_mem x).mp hx, hxz⟩⟩
      rw [← AddSubgroup.relIndex_map_map_of_injective _ _
        (show Function.Injective B.ιK.toAddMonoidHom from B.ιK.injective), h1, h2]
      exact hbot_idx_top
    rcases index_eleven_sublattice_classification B (f * ℓ) hfℓ11 I S_bot hle hidx
      with hN | hNb | ⟨K', hK', _⟩
    · exact Units.ext (FractionalIdeal.ext fun x => by rw [← hJ_mem x, hN x])
    · exfalso
      apply idealN11_not_sub_idealN11_bar B f hf11
      have hJ_eq_bar : J = idealN11_bar B (f * ℓ) hfℓ11 * I :=
        Units.ext (FractionalIdeal.ext fun x => by rw [← hJ_mem x, hNb x])
      have hm := congrArg (conductorOrderHom hK f ℓ).mapInvertible hJ_eq_bar
      rw [hJ_ext, map_mul, hI_ext, mul_one] at hm
      intro x hx
      rw [hm, Hom.coe_mapInvertible, Hom.mem_mapFractionalIdeal_iff] at hx
      have hle_span : Submodule.span O_f.toSubalgebra
          ((conductorOrderHom hK f ℓ) '' ((idealN11_bar B (f * ℓ) hfℓ11 :
            FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K) : Set K)) ≤
          ((idealN11_bar B f hf11 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) :
            Submodule O_f.toSubalgebra K) := by
        rw [Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        rw [idealN11_bar, O_fℓ.coe_integralIdealsAwayConductorToInvertible_apply] at hy
        obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
        obtain ⟨w, hw⟩ := O_fℓ.toRingOfIntegersEquiv.surjective a
        have hwN : w.1 ∈ N11_bar B := by
          rw [← hw] at ha
          simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
            N11BarPrimeTo] using ha
        have hwOf : w.1 ∈ O_f.toRingOfIntegers :=
          toRingOfIntegers_le_toRingOfIntegers_iff.mpr
            ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (dvd_mul_right f ℓ)) w.2
        have ha_eq : (conductorOrderHom hK f ℓ).fieldHom (algebraMap O_fℓ.toSubalgebra K a) =
            algebraMap (𝓞 K) K w.1 := (congrArg Subtype.val hw).symm
        rw [ha_eq]
        change algebraMap (𝓞 K) K w.1 ∈ (idealN11_bar B f hf11 :
          FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K)
        rw [idealN11_bar, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
          FractionalIdeal.mem_coeIdeal]
        refine ⟨O_f.toRingOfIntegersEquiv ⟨w.1, hwOf⟩, ?_, rfl⟩
        simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
          N11BarPrimeTo] using hwN
      exact hle_span hx
    · exfalso
      have hOfℓ_le : O_fℓ.toSubalgebra.toSubring ≤ mulSubring S_bot := fun a ha y hy => by
        rw [hJ_mem] at hy ⊢
        exact (J : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K).val.smul_mem
          (⟨a, ha⟩ : O_fℓ.toSubalgebra) hy
      have hR_eq : mulSubring S_bot =
          (intAddMulOrder K (f * ℓ * 11)).toSubalgebra.toSubring := by
        ext z
        change (∀ y ∈ S_bot, z * y ∈ S_bot) ↔
          z ∈ (intAddMulOrder K (f * ℓ * 11)).toSubalgebra.toSubring
        have hprop := ((intAddMulOrder K (f * ℓ * 11)).isProperFractionalIdeal_def K').mp
          ((intAddMulOrder K (f * ℓ * 11)).invertible_isProper K')
        rw [← hprop, (intAddMulOrder K (f * ℓ * 11)).mem_multiplierRing_iff]
        exact ⟨fun h y hy => (hK' _).mp (h y ((hK' _).mpr hy)),
          fun h y hy => (hK' _).mpr (h y ((hK' _).mp hy))⟩
      rw [hR_eq] at hOfℓ_le
      have hdvd : f * ℓ * 11 ∣ f * ℓ :=
        (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mp hOfℓ_le
      have hle' := Nat.le_of_dvd (mul_pos (NeZero.pos f) hℓ.pos) hdvd
      nlinarith [NeZero.pos f, hℓ.pos]
  refine ⟨I, ?_, ?_, hI_ext⟩
  · rw [hStop_im]; congr 1; ext x; exact hI_mem x
  · rw [hSbot_im, ← hJ_eq]; congr 1; ext x; exact hJ_mem x

private theorem eq_of_mkPic_eq_and_mapInvertible_one (B : HeegnerBase11 K hK)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ]
    (I₁ I₂ : (intAddMulOrder K (f * ℓ)).invertibleProperFractionalIdeals)
    (hpic : (intAddMulOrder K (f * ℓ)).mkPic I₁ = (intAddMulOrder K (f * ℓ)).mkPic I₂)
    (h1 : (conductorOrderHom hK f ℓ).mapInvertible I₁ = 1)
    (h2 : (conductorOrderHom hK f ℓ).mapInvertible I₂ = 1) :
    I₁ = I₂ := by
  let O_f := intAddMulOrder K f
  let O_fℓ := intAddMulOrder K (f * ℓ)
  have hquot : O_fℓ.mkPic (I₁ * I₂⁻¹) = 1 := by rw [map_mul, map_inv, hpic, mul_inv_cancel]
  obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff_exists.mp hquot
  have hIeq : I₁ = toPrincipalIdeal O_fℓ.toSubalgebra K α * I₂ := by
    have := congrArg (· * I₂) hα; simpa [mul_assoc] using this.symm
  have h1_eq : toPrincipalIdeal O_f.toSubalgebra K α =
      (1 : O_f.invertibleProperFractionalIdeals) := by
    have hm := congrArg (conductorOrderHom hK f ℓ).mapInvertible hIeq
    rw [h1, map_mul, h2, mul_one, Hom.mapInvertible_toPrincipalIdeal] at hm
    exact hm.symm
  have hco : (toPrincipalIdeal O_f.toSubalgebra K α :
      FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) = 1 := by
    simpa [Units.val_one] using congrArg Units.val h1_eq
  have hα_Of : (α : K) ∈ O_f.toSubalgebra := by
    have hmem : (α : K) ∈ (1 : FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      rw [← hco, coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors O_f.toSubalgebra)).mp hmem
    exact ha ▸ a.2
  have hαinv_Of : ((α⁻¹ : Kˣ) : K) ∈ O_f.toSubalgebra := by
    have hmem : (1 : K) ∈ (toPrincipalIdeal O_f.toSubalgebra K α :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      rw [hco]; exact FractionalIdeal.one_mem_one _
    rw [coe_toPrincipalIdeal, FractionalIdeal.mem_spanSingleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hval : ((α⁻¹ : Kˣ) : K) = (a : K) := by
      have h1 : (a : K) * (α : K) = 1 := by simpa [Algebra.smul_def] using ha
      have := congrArg (· * ((α⁻¹ : Kˣ) : K)) h1
      simpa [mul_assoc] using this.symm
    rw [hval]; exact a.2
  have hα_int : IsIntegral ℤ (α : K) := by
    obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective ⟨(α : K), hα_Of⟩
    have h1 : (w.1 : K) = (α : K) := congrArg Subtype.val hw
    exact h1 ▸ w.1.2
  have hαinv_int : IsIntegral ℤ ((α⁻¹ : Kˣ) : K) := by
    obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective ⟨((α⁻¹ : Kˣ) : K), hαinv_Of⟩
    have h1 : (w.1 : K) = ((α⁻¹ : Kˣ) : K) := congrArg Subtype.val hw
    exact h1 ▸ w.1.2
  let uO : (𝓞 K)ˣ :=
    { val := ⟨(α : K), hα_int⟩
      inv := ⟨((α⁻¹ : Kˣ) : K), hαinv_int⟩
      val_inv := Subtype.ext (Units.mul_inv α)
      inv_val := Subtype.ext (Units.inv_mul α) }
  have hα_pm : (α : K) = 1 ∨ (α : K) = -1 := by
    rcases unit_eq_one_or_neg_one B uO with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  apply Units.ext; apply FractionalIdeal.ext; intro x
  rw [hIeq, Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
  rcases hα_pm with h | h
  · rw [h]; simp
  · rw [h]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [neg_one_mul]
      exact (I₂ : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K).val.neg_mem hy
    · intro hx
      exact ⟨-x, (I₂ : FractionalIdeal (nonZeroDivisors O_fℓ.toSubalgebra) K).val.neg_mem hx,
        by ring⟩

/-- **Hecke–Picard Bijection & Sum Identity**: for an inert prime `ℓ ≥ 13` with `ℓ ∤ f` and
`11 ∤ f`, the sum of `point11C (heegnerTau (f * ℓ) c)` over `c ∈ ker(Pic O_{fℓ} → Pic O_f)`
equals `newform11 ℓ • point11C (scaleGL f • B.τ₁)`. -/
private theorem sum_ker_point11C_heegnerTau (B : HeegnerBase11 K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ] (hf11 : ¬ 11 ∣ f)
    (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime) (hfℓ11 : ¬ 11 ∣ f * ℓ)
    (hcard_ker : Nat.card ((conductorOrderHom hK f ℓ).mapPic.ker) = ℓ + 1) :
    let kerPic := (conductorOrderHom hK f ℓ).mapPic.ker
    letI : Finite kerPic := Subtype.finite
    letI : Fintype kerPic := Fintype.ofFinite kerPic
    ∑ c : kerPic, point11C (heegnerTau B (f * ℓ) hfℓ11 c.1) =
      newform11 ℓ • point11C (scaleGL f • B.τ₁) := by
  classical
  dsimp only
  let O_fℓ := intAddMulOrder K (f * ℓ)
  let kerPic := (conductorOrderHom hK f ℓ).mapPic.ker
  let τ : ℍ := scaleGL f • B.τ₁
  have hℓ11 : ℓ ≠ 11 := by omega
  have hfℓ13 : 13 ≤ f * ℓ := by nlinarith [NeZero.pos f]
  have hI_ex := exists_hecke_ideal B f ℓ hf11 hℓ hndvd hinert hfℓ11
  choose I_H hlat_top hlat_bot hI_ext using hI_ex
  let mapKer : Option (Fin ℓ) → kerPic := fun i =>
    ⟨O_fℓ.mkPic (I_H i), by rw [MonoidHom.mem_ker, Hom.mapPic_mkPic, hI_ext i, map_one]⟩
  have hpt_match : ∀ i : Option (Fin ℓ),
      point11C (heckeTauOf τ ℓ hℓ i) = point11C (heegnerTau B (f * ℓ) hfℓ11 (mapKer i).1) := by
    intro i
    obtain ⟨hX16, hXw16, -⟩ := unique_point11C_of_J1_J2 B ψ hψ (f * ℓ) hfℓ13 hfℓ11
      (idealN11 B (f * ℓ) hfℓ11 * I_H i) (heckeTauOf τ ℓ hℓ i)
      (Units.mk0 11 (by norm_num) * heckeScaleUnit ℓ hℓ i) (hlat_bot i)
    obtain ⟨I', u₁', -, -, h1', -⟩ := heegnerTau_spec B (f * ℓ) hfℓ11 (mapKer i).1
    obtain ⟨-, -, huniq'⟩ := unique_point11C_of_J1_J2 B ψ hψ (f * ℓ) hfℓ13 hfℓ11
      (idealN11 B (f * ℓ) hfℓ11 * I') (heegnerTau B (f * ℓ) hfℓ11 (mapKer i).1) u₁' h1'
    apply huniq' (point11C (heckeTauOf τ ℓ hℓ i))
      (X (heckeTauOf τ ℓ hℓ i)) (Y (heckeTauOf τ ℓ hℓ i)) (nonsingular_XY _) rfl hX16
    · rw [J1_XY_eq_j hX16,
        j_eq_jPic_of_homothetic B ψ hψ (f * ℓ) (idealN11 B (f * ℓ) hfℓ11 * I_H i)
          (heckeTauOf τ ℓ hℓ i) (Units.mk0 11 (by norm_num) * heckeScaleUnit ℓ hℓ i) (hlat_bot i),
        map_mul, mkPic_idealN11, j_heegnerTau B ψ hψ (f * ℓ) hfℓ11]
    · rw [J2_XY_eq_j_eleven hXw16,
        j_eq_jPic_of_homothetic B ψ hψ (f * ℓ) (I_H i)
          (scaleGL 11 • heckeTauOf τ ℓ hℓ i) (heckeScaleUnit ℓ hℓ i) (hlat_top i),
        j_eleven_heegnerTau B ψ hψ (f * ℓ) hfℓ11]
  have hmapKer_inj : Function.Injective mapKer := fun i j hij => by
    have hIeq := eq_of_mkPic_eq_and_mapInvertible_one B f ℓ (I_H i) (I_H j)
      (congrArg Subtype.val hij) (hI_ext i) (hI_ext j)
    apply heckeTopLat_lattice_injective τ hℓ hℓ13
    apply SetLike.coe_injective
    rw [hlat_top i, hlat_top j, hIeq]
  let : Fintype kerPic := Fintype.ofFinite kerPic
  have hcard_eq : Fintype.card (Option (Fin ℓ)) = Fintype.card kerPic := by
    rw [Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_ker]
  let e : Option (Fin ℓ) ≃ kerPic :=
    Equiv.ofBijective mapKer ((Fintype.bijective_iff_injective_and_card mapKer).mpr
      ⟨hmapKer_inj, hcard_eq⟩)
  change ∑ c : kerPic, point11C (heegnerTau B (f * ℓ) hfℓ11 c.1) = _
  rw [← Fintype.sum_equiv e (fun i => point11C (heegnerTau B (f * ℓ) hfℓ11 (e i).1))
    (fun c => point11C (heegnerTau B (f * ℓ) hfℓ11 c.1)) (fun _ => rfl)]
  have hsum_eq : ∑ i : Option (Fin ℓ), point11C (heegnerTau B (f * ℓ) hfℓ11 (e i).1) =
      ∑ A ∈ heckeReps11 ℓ,
        point11C (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ) := by
    have him : heckeReps11 ℓ = Finset.univ.image (heckeRepOf ℓ) := by
      ext A
      simp only [heckeReps11, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some k, rfl⟩
      · rintro ⟨i, rfl⟩
        cases i with
        | none => exact Or.inl rfl
        | some k => exact Or.inr ⟨k, rfl⟩
    rw [him, Finset.sum_image (fun a _ b _ h => heckeRepOf_injective hℓ.one_lt h)]
    exact Finset.sum_congr rfl fun i _ => (hpt_match i).symm
  rw [hsum_eq, sum_point11C_heckeReps11 hℓ hℓ11 τ]

/-! ### 4.2 Level-`s` Heegner points `yAtLevel` and `(S2)` trace relation -/

open scoped Classical in
/-- The level-`s` Heegner point `y_s ∈ 11a1(K[s])`: base-change of `B.yK` at `s = ∅`, and
`yHeegner (kolyvaginConductor s) 1` when `s` is nonempty (so `kolyvaginConductor s ≥ 13`). -/
noncomputable def yAtLevel (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) :
    (((curve11a2⁄ℚ)⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  if hs : s.Nonempty then
    yHeegner B σ₀ (kolyvaginConductor s)
      (thirteen_le_kolyvaginConductor_of_nonempty hs)
      (not_eleven_dvd_kolyvaginConductor s) 1
  else
    Affine.Point.mapAlong (algebraMap K (ringClassFieldOf K (kolyvaginConductor s)))
      (algebraMap K (ringClassFieldOf K (kolyvaginConductor s))).injective B.yK

private theorem mapPointToC_yAtLevel (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11))
    [DecidableEq (ringClassFieldOf K (kolyvaginConductor s))] :
    mapPointToC K (ringClassFieldOf K (kolyvaginConductor s))
      ((embK hK σ₀ B.ιK).comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
      (yAtLevel B σ₀ p s) = point11C (scaleGL (kolyvaginConductor s) • B.τ₁) := by
  classical
  let L := ringClassFieldOf K (kolyvaginConductor s)
  let ψ := embK hK σ₀ B.ιK
  let φ : L →+* ℂ := ψ.comp L.val.toRingHom
  by_cases hs : s.Nonempty
  · simp only [yAtLevel, hs, ↓reduceDIte]
    rw [mapPointToC_yHeegner, heegnerTau_one]
  · simp only [yAtLevel, hs, ↓reduceDIte]
    have hs_emp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hcond : kolyvaginConductor s = 1 := by simp [hs_emp, kolyvaginConductor, conductorOf]
    have hsc1 : scaleGL (kolyvaginConductor s) • B.τ₁ = B.τ₁ := by
      apply UpperHalfPlane.ext
      simp [hcond]
    rw [hsc1, ← B.hyK_C]
    have hcomp : φ.comp (algebraMap K L) = B.ιK := by
      ext x
      change ψ (L.val (algebraMap K L x)) = B.ιK x
      rw [L.val.commutes, embK_algebraMap]
    obtain ⟨x, y, hns, hyK, -, -⟩ := B.hyK_int
    rw [hyK, Affine.Point.mapAlong_some, AddEquiv.cast_apply,
      Affine.Point.cast_some (curve11a2_baseChange_K K), Affine.Point.map_some]
    obtain ⟨_, hmap⟩ := mapPointToC_some K L φ
      ((((curve11a2⁄ℚ)⁄K).toAffine.map_nonsingular (algebraMap K L).injective x y).mpr hns)
    change mapPointToC K L φ (.some (algebraMap K L x) (algebraMap K L y)
      ((((curve11a2⁄ℚ)⁄K).toAffine.map_nonsingular (algebraMap K L).injective x y).mpr hns)) = _
    rw [hmap]
    simp only [Affine.Point.some.injEq]
    exact ⟨by simpa [RingHom.comp_apply] using congrFun (congrArg DFunLike.coe hcomp) x,
      by simpa [RingHom.comp_apply] using congrFun (congrArg DFunLike.coe hcomp) y⟩

theorem natCard_ker_mapPic_mul (B : HeegnerBase11 K hK) (f ℓ : ℕ) [NeZero f] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f) (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime) :
    Nat.card ((conductorOrderHom hK f ℓ).mapPic.ker) = ℓ + 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hsurj := mapPic_conductorOrderHom_surjective hK f ℓ
  have hmul : Nat.card (Pic (intAddMulOrder K (f * ℓ))) =
      Nat.card (Pic (intAddMulOrder K f)) * (ℓ + 1) := by
    have h1 := IsGalois.card_aut_eq_finrank K (ringClassFieldOf K (f * ℓ))
    have h2 := IsGalois.card_aut_eq_finrank K (ringClassFieldOf K f)
    rw [← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K (f * ℓ))).toEquiv] at h1
    rw [← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K f)).toEquiv] at h2
    rw [h1, h2]
    exact finrank_ringClassFieldOf_mul hK f hndvd hinert (Or.inr B.hdiscr)
  have hlag : Nat.card ((conductorOrderHom hK f ℓ).mapPic.ker) *
      Nat.card (Pic (intAddMulOrder K f)) = Nat.card (Pic (intAddMulOrder K (f * ℓ))) := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective (conductorOrderHom hK f ℓ).mapPic hsurj
    rw [← Nat.card_congr heq.toEquiv]
    exact Subgroup.card_mul_index (conductorOrderHom hK f ℓ).mapPic.ker
  rw [hmul, mul_comm] at hlag
  have hpos : 0 < Nat.card (Pic (intAddMulOrder K f)) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (by simpa [mul_comm] using hlag)

theorem sum_pow_smul_yHeegner (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (f ℓ f_s : ℕ) [NeZero f] [NeZero ℓ] [NeZero f_s] (hf_eq : f_s = f * ℓ)
    (hf11 : ¬ 11 ∣ f) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (hndvd : ¬ ℓ ∣ f) (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hf_s13 : 13 ≤ f_s) (hf_s11 : ¬ 11 ∣ f_s)
    [DecidableEq (ringClassFieldOf K f_s)]
    (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hmem : σ ∈ (abelianGalProj (ringClassFieldOf_le hK (hf_eq ▸ dvd_mul_right f ℓ))).ker)
    (hord : orderOf σ = ℓ + 1) :
    ∑ i ∈ Finset.range (ℓ + 1),
      mapPointToC K (ringClassFieldOf K f_s)
        ((embK hK σ₀ B.ιK).comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • yHeegner B σ₀ f_s hf_s13 hf_s11 1) =
      newform11 ℓ • point11C (scaleGL f • B.τ₁) := by
  classical
  subst hf_eq
  let O_fℓ := intAddMulOrder K (f * ℓ)
  let ψ := embK hK σ₀ B.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK := embK_comp_algebraMap hK σ₀ B.ιK
  let kerPic := (conductorOrderHom hK f ℓ).mapPic.ker
  have hcard_ker : Nat.card kerPic = ℓ + 1 :=
    natCard_ker_mapPic_mul B f ℓ hℓ hndvd hinert
  let g : Pic O_fℓ := (ringClassArtinEquiv O_fℓ).symm σ.val
  have hσ_eq : σ = AbelianGal.mk (ringClassArtinEquiv O_fℓ g) := by
    apply AbelianGal.ext; exact ((ringClassArtinEquiv O_fℓ).apply_symm_apply σ.val).symm
  have hg_ker : g ∈ kerPic := by
    rw [MonoidHom.mem_ker]
    apply (ringClassArtinEquiv (intAddMulOrder K f)).injective
    rw [map_one, ← restrictNormalHom_ringClassArtinEquiv hK f ℓ g]
    have h1 : (IntermediateField.inclusion
        (ringClassFieldOf_le hK (dvd_mul_right f ℓ))).restrictNormalHom
        σ.val = 1 := congrArg AbelianGal.val ((MonoidHom.mem_ker).mp hmem)
    dsimp only [g, O_fℓ]
    rw [MulEquiv.apply_symm_apply]
    exact h1
  have hord_g : orderOf g = ℓ + 1 := by
    have h1 : orderOf g = orderOf σ.val :=
      ((ringClassArtinEquiv O_fℓ).symm.orderOf_eq σ.val)
    have h2 : orderOf σ.val = orderOf σ := by
      have : σ.val = AbelianGal.mulEquiv K (ringClassFieldOf K (f * ℓ)) σ := rfl
      rw [this, (AbelianGal.mulEquiv K (ringClassFieldOf K (f * ℓ))).orderOf_eq]
    rw [h1, h2, hord]
  let g' : Pic O_fℓ := if cmSign K hK ψ (f * ℓ) then g else g⁻¹
  have hg'_ker : g' ∈ kerPic := by
    by_cases hs : cmSign K hK ψ (f * ℓ)
    · simpa [g', hs] using hg_ker
    · simpa [g', hs] using kerPic.inv_mem hg_ker
  have hord_g' : orderOf g' = ℓ + 1 := by
    by_cases hs : cmSign K hK ψ (f * ℓ)
    · simpa [g', hs] using hord_g
    · simpa [g', hs, orderOf_inv] using hord_g
  have hterm : ∀ i : ℕ,
      mapPointToC K (ringClassFieldOf K (f * ℓ))
        (ψ.comp (ringClassFieldOf K (f * ℓ)).val.toRingHom)
        ((σ ^ (i + 1)) • yHeegner B σ₀ (f * ℓ) hf_s13 hf_s11 1) =
      point11C (heegnerTau B (f * ℓ) hf_s11 (g' ^ (i + 1))) := by
    intro i
    have hpow : σ ^ (i + 1) = AbelianGal.mk (ringClassArtinEquiv O_fℓ (g ^ (i + 1))) := by
      apply AbelianGal.ext
      rw [hσ_eq]
      change (AbelianGal.mulEquiv K (ringClassFieldOf K (f * ℓ))
        ((AbelianGal.mk (ringClassArtinEquiv O_fℓ g)) ^ (i + 1))) = _
      rw [map_pow, map_pow]; rfl
    rw [hpow, artin_smul_yHeegner, mapPointToC_yHeegner]
    congr 2
    by_cases hs : cmSign K hK ψ (f * ℓ)
    · simp [g', hs, ψ]
    · simp [g', hs, ψ, inv_pow]
  have : Finite kerPic := Subtype.finite
  let : Fintype kerPic := Fintype.ofFinite kerPic
  let φIdx : Fin (ℓ + 1) → kerPic := fun i => ⟨g' ^ (i.1 + 1), kerPic.pow_mem hg'_ker (i.1 + 1)⟩
  have hφ_inj : Function.Injective φIdx := by
    intro i j hij
    have hpow_eq : g' ^ (i.1 + 1) = g' ^ (j.1 + 1) := congrArg Subtype.val hij
    have hpow_eq' : g' ^ i.1 = g' ^ j.1 := by
      rw [pow_succ, pow_succ] at hpow_eq
      exact mul_right_cancel hpow_eq
    have hi : i.1 < orderOf g' := by omega
    have hj : j.1 < orderOf g' := by omega
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hpow_eq')
  have hcard_eq : Fintype.card (Fin (ℓ + 1)) = Fintype.card kerPic := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_ker]
  let e : Fin (ℓ + 1) ≃ kerPic :=
    Equiv.ofBijective φIdx ((Fintype.bijective_iff_injective_and_card φIdx).mpr ⟨hφ_inj, hcard_eq⟩)
  calc ∑ i ∈ Finset.range (ℓ + 1),
        mapPointToC K (ringClassFieldOf K (f * ℓ))
          (ψ.comp (ringClassFieldOf K (f * ℓ)).val.toRingHom)
          ((σ ^ (i + 1)) • yHeegner B σ₀ (f * ℓ) hf_s13 hf_s11 1)
      = ∑ i ∈ Finset.range (ℓ + 1), point11C (heegnerTau B (f * ℓ) hf_s11 (g' ^ (i + 1))) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ i : Fin (ℓ + 1), point11C (heegnerTau B (f * ℓ) hf_s11 (e i).1) :=
        (Fin.sum_univ_eq_sum_range
          (fun k => point11C (heegnerTau B (f * ℓ) hf_s11 (g' ^ (k + 1)))) (ℓ + 1)).symm
    _ = ∑ c : kerPic, point11C (heegnerTau B (f * ℓ) hf_s11 c.1) :=
        Fintype.sum_equiv e (fun i => point11C (heegnerTau B (f * ℓ) hf_s11 (e i).1))
          (fun c => point11C (heegnerTau B (f * ℓ) hf_s11 c.1)) (fun _ => rfl)
    _ = newform11 ℓ • point11C (scaleGL f • B.τ₁) :=
        sum_ker_point11C_heegnerTau B ψ hψ f ℓ hf11 hℓ hℓ13 hndvd hinert hf_s11 hcard_ker

open scoped Classical in
/-- **(S2) Trace relation** for `yAtLevel` on `11a1`. -/
theorem trace_yAtLevel (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) (_hs : s.card ≤ 2)
    (q : KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11) (hq : q ∈ s) :
    (abelianGaloisLevel ((curve11a2⁄ℚ)⁄K)
        (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _
        (liftedNorm ℤ
          (ringClassGen hK B.hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
            (fun ℓ => ℓ.1.w) (kolyvaginPlace_asIdeal_eq hK) s q)
          (kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q + 1))
        (yAtLevel B σ₀ p s)) =
      frobeniusTraceAt (curve11a2⁄ℚ) q.1.v
          (hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 q.1.v q.2) •
        (abelianGaloisLevel ((curve11a2⁄ℚ)⁄K)
          (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (yAtLevel B σ₀ p (s.erase q)) := by
  let ψ := embK hK σ₀ B.ιK
  let ℓ := kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hℓ : ℓ.Prime := kolyvaginPrime_prime q
  have hℓ13 : 13 ≤ ℓ := kolyvaginPrime_ge_thirteen q
  have hndvd : ¬ ℓ ∣ f :=
    not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
  have hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  have hf11 : ¬ 11 ∣ f := not_eleven_dvd_kolyvaginConductor (s.erase q)
  have hf_s11 : ¬ 11 ∣ f_s := not_eleven_dvd_kolyvaginConductor s
  have hne : s.Nonempty := ⟨q, hq⟩
  have hf_s13 : 13 ≤ f_s := thirteen_le_kolyvaginConductor_of_nonempty hne
  have hf_eq : f_s = f * ℓ := by
    have hmul := Finset.mul_prod_erase s (kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11) hq
    exact hmul.symm.trans (mul_comm _ _)
  let σ := ringClassGen hK B.hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
    (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s q
  have hmem := ringClassGen_mem_ker_erase hK B.hdiscr kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s hq
  have hord := orderOf_ringClassGen hK B.hdiscr kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s hq
  apply mapPointCoeffToC_injective K ψ
  rw [mapPointCoeffToC_incl, map_zsmul, mapPointCoeffToC_incl]
  dsimp only [ψ]
  rw [mapPointToC_yAtLevel B σ₀ p (s.erase q),
    frobeniusTraceAt_curve11a2_eq_newform11 q.1.v q.2]
  have hy_eq : yAtLevel B σ₀ p s = yHeegner B σ₀ f_s hf_s13 hf_s11 1 := by
    simp only [yAtLevel, hne, ↓reduceDIte]; rfl
  rw [hy_eq, liftedNorm, map_sum, LinearMap.sum_apply, map_sum]
  have hstep : ∑ i ∈ Finset.range (ℓ + 1),
      mapPointToC K (ringClassFieldOf K f_s)
        (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        (groupRingAct _ _ (MonoidAlgebra.of ℤ _ (σ ^ (i + 1)))
          (yHeegner B σ₀ f_s hf_s13 hf_s11 1)) =
      ∑ i ∈ Finset.range (ℓ + 1),
        mapPointToC K (ringClassFieldOf K f_s)
          (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
          ((σ ^ (i + 1)) • yHeegner B σ₀ f_s hf_s13 hf_s11 1) :=
    Finset.sum_congr rfl fun i _ => by rw [groupRingAct_of]
  rw [hstep]
  exact sum_pow_smul_yHeegner B σ₀ f ℓ f_s hf_eq hf11 hℓ hℓ13 hndvd hinert hf_s13 hf_s11
    σ hmem hord

end HeckePicardAndTrace

/-! ## Section 5: `(S3)` Eichler–Shimura Frobenius Congruence -/

section FrobeniusCongruence

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [DecidableEq K] {hK : Module.finrank ℚ K = 2}

private theorem isIntegral_int_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {x : R} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  obtain ⟨p, hpM, hp0⟩ := hx
  refine ⟨p, hpM, ?_⟩
  have h := congrArg f hp0
  simp only [Polynomial.hom_eval₂, map_zero] at h ⊢
  rwa [show f.comp (algebraMap ℤ R) = algebraMap ℤ S from RingHom.ext_int _ _] at h

private theorem valuation_intCast_le_one {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (n : ℤ) :
    v (n : F) ≤ 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one]
    exact (v.map_add _ _).trans (max_le ih (by simp))
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact (v.map_add _ _).trans (max_le ih (by simp))

private theorem valuation_le_one_of_isIntegral_int {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {x : F} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  obtain ⟨p, hpM, hp0⟩ := hx
  refine v.le_one_of_root_monic (hpM.map (Int.castRingHom F)) (fun n _ => ?_) ?_
  · rw [Polynomial.coeff_map]
    exact valuation_intCast_le_one v (p.coeff n)
  · rw [Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hp0

private theorem evalPsi_map {R S : Type*} [CommRing R] [CommRing S]
    (P : Polynomial (MvPolynomial (Fin 2) R30)) (φ : R30 →+* R) (f : R →+* S) (t x y : R) :
    f (evalPsi P φ t x y) = evalPsi P (f.comp φ) (f t) (f x) (f y) := by
  simp only [evalPsi, specializePsi]
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.eval_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro j; fin_cases j <;> simp

private theorem yAtLevel_coords_integral (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) :
    ∃ (x y : ringClassFieldOf K (kolyvaginConductor s)) (hns : _),
      yAtLevel B σ₀ p s = .some x y hns ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y := by
  classical
  let L := ringClassFieldOf K (kolyvaginConductor s)
  let ψ := embK hK σ₀ B.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK := embK_comp_algebraMap hK σ₀ B.ιK
  let φ : L →+* ℂ := ψ.comp L.val.toRingHom
  by_cases hs : s.Nonempty
  · have hf13 : 13 ≤ kolyvaginConductor s := thirteen_le_kolyvaginConductor_of_nonempty hs
    have hf11 : ¬ 11 ∣ kolyvaginConductor s := not_eleven_dvd_kolyvaginConductor s
    obtain ⟨x, y, hns, hy, hxC, hyC⟩ :=
      yHeegner_spec B σ₀ (kolyvaginConductor s) hf13 hf11 1
    have hy_eq : yAtLevel B σ₀ p s = .some x y hns := by simp [yAtLevel, hs, hy]
    obtain ⟨I, u₁, -, -, h1, -⟩ := heegnerTau_spec B (kolyvaginConductor s) hf11 1
    obtain ⟨hX16, -, -⟩ := unique_point11C_of_J1_J2 B ψ hψ (kolyvaginConductor s) hf13 hf11
      (idealN11 B (kolyvaginConductor s) hf11 * I)
      (heegnerTau B (kolyvaginConductor s) hf11 1) u₁ h1
    have hx16 : x ≠ 16 := fun h => hX16 (by rw [← hxC, h, map_ofNat, map_ofNat])
    have hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
      apply φ.injective
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [show φ x = X (heegnerTau B (kolyvaginConductor s) hf11 1) from hxC,
        show φ y = Y (heegnerTau B (kolyvaginConductor s) hf11 1) from hyC]
      exact TauTrack.Szpiro.X0Eleven.curve_identity _
    have hJ1 : J1 x y = jRCF K hK ψ (kolyvaginConductor s)
        (cN11 B (kolyvaginConductor s) hf11 * 1) := by
      apply φ.injective
      rw [← J1_map φ, show φ x = X (heegnerTau B (kolyvaginConductor s) hf11 1) from hxC,
        show φ y = Y (heegnerTau B (kolyvaginConductor s) hf11 1) from hyC,
        J1_XY_eq_j hX16, j_heegnerTau B ψ hψ (kolyvaginConductor s) hf11 1, ← psi_jRCF hK ψ]
      rfl
    have hj_int : IsIntegral ℤ (J1 x y) := by
      rw [hJ1]; exact isIntegral_jRCF hK ψ (kolyvaginConductor s) _
    obtain ⟨hx_int, hy_int⟩ := isIntegral_XY_of_isIntegral_J1 hcurve hx16 hj_int
    exact ⟨x, y, hns, hy_eq, hx_int, hy_int⟩
  · obtain ⟨x₀, y₀, hns₀, hyK, hx₀, hy₀⟩ := B.hyK_int
    refine ⟨algebraMap K L x₀, algebraMap K L y₀,
      (((curve11a2⁄ℚ)⁄K).toAffine.map_nonsingular (algebraMap K L).injective x₀ y₀).mpr hns₀, ?_,
      isIntegral_int_map (algebraMap K L) hx₀, isIntegral_int_map (algebraMap K L) hy₀⟩
    simp only [yAtLevel, hs, ↓reduceDIte, hyK, Affine.Point.mapAlong_some]
    rfl

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem inertiaDeg_ringClassFieldOf_mul_eq_one (hK : Module.finrank ℚ K = 2)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (W : HeightOneSpectrum (𝓞 (ringClassFieldOf K (f * ℓ))))
    [W.asIdeal.LiesOver w.asIdeal] :
    W.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  let L := ringClassFieldOf K (f * ℓ)
  let L₀ := ringClassFieldOf K f
  let L₀' : IntermediateField K L := L₀.comap L.val
  have hle : L₀ ≤ L := ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K W.asIdeal W.ne_bot
  rw [Ideal.inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt W.asIdeal hσ,
    inertia_ringClassFieldOf_mul_eq hK f hℓ hndvd hw W]
  have hsplit : (w.asIdeal.primesOver (𝓞 L₀')).ncard = Module.finrank K L₀' := by
    let e : L₀ ≃ₐ[K] L₀' :=
      { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hfin : Module.finrank K L₀' = Module.finrank K L₀ := e.symm.toLinearEquiv.finrank_eq
    rw [hfin, ← ncard_primesOver_ringClassFieldOf_of_inert hK f hndvd hw]
    let eO : 𝓞 L₀ ≃+* 𝓞 L₀' :=
      { toFun := fun a => ⟨e a.1, isIntegral_int_map e.toRingHom a.2⟩
        invFun := fun b => ⟨e.symm b.1, isIntegral_int_map e.symm.toRingHom b.2⟩
        left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
        right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul e _ _)
        map_add' := fun _ _ => Subtype.ext (map_add e _ _) }
    have heO_comm : ∀ c : 𝓞 K, eO (algebraMap (𝓞 K) (𝓞 L₀) c) = algebraMap (𝓞 K) (𝓞 L₀') c :=
      fun c => Subtype.ext (by
        change e (algebraMap K L₀ (algebraMap (𝓞 K) K c)) =
          algebraMap K L₀' (algebraMap (𝓞 K) K c)
        exact e.commutes _)
    have heO_symm_comm : ∀ c : 𝓞 K,
        eO.symm (algebraMap (𝓞 K) (𝓞 L₀') c) = algebraMap (𝓞 K) (𝓞 L₀) c :=
      fun c => eO.injective (by rw [eO.apply_symm_apply, heO_comm])
    have heO_surj : Function.Surjective eO.toRingHom := fun y => ⟨eO.symm y, eO.apply_symm_apply y⟩
    have heO_symm_surj : Function.Surjective eO.symm.toRingHom :=
      fun x => ⟨eO x, eO.symm_apply_apply x⟩
    have hmem_map : ∀ (P : Ideal (𝓞 L₀)) (x : 𝓞 L₀), eO x ∈ P.map eO.toRingHom ↔ x ∈ P := by
      intro P x
      rw [Ideal.mem_map_iff_of_surjective eO.toRingHom heO_surj]
      exact ⟨fun ⟨y, hy, hyx⟩ => eO.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hmem_map_symm : ∀ (Q : Ideal (𝓞 L₀')) (y : 𝓞 L₀'),
        eO.symm y ∈ Q.map eO.symm.toRingHom ↔ y ∈ Q := by
      intro Q y
      rw [Ideal.mem_map_iff_of_surjective eO.symm.toRingHom heO_symm_surj]
      exact ⟨fun ⟨z, hz, hzy⟩ => eO.symm.injective hzy ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
    refine (Set.ncard_congr (fun P _ => P.map eO.toRingHom) ?_ ?_ ?_).symm
    · intro P hP
      have : P.IsPrime := hP.1
      have : P.LiesOver w.asIdeal := hP.2
      refine ⟨Ideal.map_isPrime_of_equiv eO, ⟨?_⟩⟩
      ext a
      change a ∈ w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 L₀') a ∈ P.map eO.toRingHom
      rw [← heO_comm a, hmem_map]
      exact SetLike.ext_iff.mp (Ideal.LiesOver.over (p := w.asIdeal) (P := P)) a
    · intro P₁ P₂ _ _ h
      ext x
      rw [← hmem_map P₁ x, h, hmem_map P₂ x]
    · intro Q hQ
      have : Q.IsPrime := hQ.1
      have : Q.LiesOver w.asIdeal := hQ.2
      refine ⟨Q.map eO.symm.toRingHom, ⟨Ideal.map_isPrime_of_equiv eO.symm, ⟨?_⟩⟩, ?_⟩
      · ext a
        change a ∈ w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 L₀) a ∈ Q.map eO.symm.toRingHom
        rw [← heO_symm_comm a, hmem_map_symm]
        exact SetLike.ext_iff.mp (Ideal.LiesOver.over (p := w.asIdeal) (P := Q)) a
      · ext y
        conv_lhs => rw [← eO.apply_symm_apply y]
        rw [hmem_map, hmem_map_symm]
  have hstab := (Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le w.asIdeal L₀').mp
    hsplit W.asIdeal ⟨W.isPrime, inferInstance⟩
  exact hstab hσ.mem_stabilizer

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem ringClassToLocal_residue_pow_sq (hK : Module.finrank ℚ K = 2)
    (f ℓ f_s : ℕ) [NeZero f] [NeZero ℓ] [NeZero f_s]
    (hf_eq : f_s = f * ℓ) (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (z : ringClassFieldOf K f_s) (hz : IsIntegral ℤ z) :
    let Kw := w.adicCompletion K
    let F := ringClassLocalField K w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    have hval : valuation F (ringClassToLocal K w f_s z) ≤ 1 :=
      valuation_le_one_of_isIntegral_int (valuation F)
        (isIntegral_int_map (ringClassToLocal K w f_s).toRingHom hz)
    (residue 𝒪[F] ⟨ringClassToLocal K w f_s z,
        (valuation F).mem_valuationSubring_iff _ |>.mpr hval⟩) ^ (ℓ ^ 2) =
      residue 𝒪[F] ⟨ringClassToLocal K w f_s z,
        (valuation F).mem_valuationSubring_iff _ |>.mpr hval⟩ := by
  subst hf_eq
  dsimp only
  let L := ringClassFieldOf K (f * ℓ)
  let Kw := w.adicCompletion K
  let F := ringClassLocalField K w (f * ℓ)
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  have hF_lt : valuation F (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z)) < 1 := by
    let _ := algebraicExtensionValuativeRel Kw (AlgebraicClosure Kw)
    have _ : ValuativeExtension Kw (AlgebraicClosure Kw) :=
      algebraicExtension_valuativeExtension Kw (AlgebraicClosure Kw)
    obtain ⟨W, hW_over, emb, hcomm⟩ :=
      exists_algHom_adicCompletion_eq L w ((localization w).comp L.val)
    have _ : W.asIdeal.LiesOver w.asIdeal := hW_over
    have hinertDeg : W.asIdeal.inertiaDeg (𝓞 K) = 1 :=
      inertiaDeg_ringClassFieldOf_mul_eq_one hK f ℓ hℓ hndvd w hw W
    have habs_W : Ideal.absNorm W.asIdeal = ℓ ^ 2 := by
      rw [HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one hinertDeg]
      have hunder : W.under (𝓞 K) = w :=
        HeightOneSpectrum.ext (Ideal.LiesOver.over (p := w.asIdeal) (P := W.asIdeal)).symm
      rw [hunder, hw, Ideal.absNorm_span_singleton, Algebra.norm_natCast]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        rw [NumberField.RingOfIntegers.rank, hK]
      rw [hfin]
      norm_cast
    have hcard_Q : Nat.card (𝓞 L ⧸ W.asIdeal) = ℓ ^ 2 := by
      simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using habs_W
    have _ : W.asIdeal.IsMaximal := W.isMaximal
    let _ : Field (𝓞 L ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
    have _ : Finite (𝓞 L ⧸ W.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_Q]; exact pow_ne_zero 2 hℓ.ne_zero)
    let _ : Fintype (𝓞 L ⧸ W.asIdeal) := Fintype.ofFinite _
    have hFcard : Fintype.card (𝓞 L ⧸ W.asIdeal) = ℓ ^ 2 := by
      rw [← Nat.card_eq_fintype_card, hcard_Q]
    let zO : 𝓞 L := ⟨z, hz⟩
    have hpow_mem : zO ^ (ℓ ^ 2) - zO ∈ W.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hFcard, FiniteField.pow_card,
        sub_self]
    have hW_lt : Valued.v (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) < 1 := by
      have hcast : z ^ (ℓ ^ 2) - z = algebraMap (𝓞 L) L (zO ^ (ℓ ^ 2) - zO) := rfl
      rw [hcast, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, W.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hpow_mem
    have hW_vlt : valuation (W.adicCompletion L)
        (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) < 1 :=
      (ValuativeRel.isEquiv (valuation (W.adicCompletion L)) Valued.v).lt_one_iff_lt_one.mpr hW_lt
    let iSep : SeparableClosure Kw →ₐ[Kw] AlgebraicClosure Kw :=
      (separableClosure Kw (AlgebraicClosure Kw)).val
    let jEmb : W.adicCompletion L →ₐ[Kw] AlgebraicClosure Kw := iSep.comp emb
    have hval_jEmb : letI := jEmb.toAlgebra
        ValuativeExtension (W.adicCompletion L) (AlgebraicClosure Kw) :=
      jEmb.valuativeExtension
    have hval_F : letI := F.val.toAlgebra
        ValuativeExtension F (AlgebraicClosure Kw) :=
      F.val.valuativeExtension
    have hEqAlg : F.val (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z)) =
        jEmb (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) := by
      change (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z) : AlgebraicClosure Kw) = _
      rw [ringClassToLocal_val, AlgHom.comp_apply, ← hcomm]
      rfl
    have hAlg_lt : valuation (AlgebraicClosure Kw)
        (F.val (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z))) < 1 := by
      rw [hEqAlg]
      let _ := jEmb.toAlgebra
      have _ := hval_jEmb
      by_contra hge
      push Not at hge
      have hvle : (algebraMap (W.adicCompletion L) (AlgebraicClosure Kw) 1) ≤ᵥ
          algebraMap (W.adicCompletion L) (AlgebraicClosure Kw)
            (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) := by
        rw [(valuation (AlgebraicClosure Kw)).vle_iff_le, map_one]
        exact hge
      have hvle' := (ValuativeExtension.vle_iff_vle (A := W.adicCompletion L)
        (B := AlgebraicClosure Kw)).mp hvle
      have hge' := (valuation (W.adicCompletion L)).vle_iff_le.mp hvle'
      rw [map_one] at hge'
      exact not_lt_of_ge hge' hW_vlt
    let _ := F.val.toAlgebra
    have _ := hval_F
    by_contra hge
    push Not at hge
    have hvle : (1 : F) ≤ᵥ ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z) := by
      rw [(valuation F).vle_iff_le, map_one]
      exact hge
    have hvle' := (ValuativeExtension.vle_iff_vle (A := F) (B := AlgebraicClosure Kw)).mpr hvle
    have hge' := (valuation (AlgebraicClosure Kw)).vle_iff_le.mp hvle'
    rw [map_one] at hge'
    exact not_lt_of_ge hge' hAlg_lt
  have hval : valuation F (ringClassToLocal K w (f * ℓ) z) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation F)
      (isIntegral_int_map (ringClassToLocal K w (f * ℓ)).toRingHom hz)
  let zOF : 𝒪[F] := ⟨ringClassToLocal K w (f * ℓ) z,
    ((valuation F).mem_valuationSubring_iff _).mpr hval⟩
  have hsub_zero : residue 𝒪[F] (zOF ^ (ℓ ^ 2) - zOF) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    have hcoe : ((zOF ^ (ℓ ^ 2) - zOF : 𝒪[F]) : F) =
        ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z) := by
      simp [zOF]
    change valuation F ((zOF ^ (ℓ ^ 2) - zOF : 𝒪[F]) : F) < 1
    rw [hcoe]
    exact hF_lt
  rw [(residue 𝒪[F]).map_sub, (residue 𝒪[F]).map_pow, sub_eq_zero] at hsub_zero
  exact hsub_zero

private theorem ringClassToLocal_inclusion (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (f f_s : ℕ) [NeZero f] [NeZero f_s]
    (hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s)
    (hsplit : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    (a : ringClassFieldOf K f) :
    ringClassToLocal K w f_s (IntermediateField.inclusion hle a) =
      algebraMap (w.adicCompletion K) (ringClassLocalField K w f_s)
        (ringClassSplitToLocal K w f hsplit a) := by
  apply (ringClassLocalField K w f_s).val.injective
  let iSep : SeparableClosure (w.adicCompletion K) →ₐ[w.adicCompletion K]
      AlgebraicClosure (w.adicCompletion K) :=
    (separableClosure (w.adicCompletion K) (AlgebraicClosure (w.adicCompletion K))).val
  have h1 : (ringClassLocalField K w f_s).val
      (ringClassToLocal K w f_s (IntermediateField.inclusion hle a)) =
      iSep ((localization w) ((ringClassFieldOf K f).val a)) :=
    ringClassToLocal_val K w f_s (IntermediateField.inclusion hle a)
  have h2 : (ringClassLocalField K w f_s).val
      (algebraMap (w.adicCompletion K) (ringClassLocalField K w f_s)
        (ringClassSplitToLocal K w f hsplit a)) =
      iSep (algebraMap (w.adicCompletion K) (SeparableClosure (w.adicCompletion K))
        (ringClassSplitToLocal K w f hsplit a)) := by
    rw [AlgHom.commutes, iSep.commutes]
  exact h1.trans ((congrArg iSep (algebraMap_ringClassSplitToLocal K w f hsplit a).symm).trans
    h2.symm)

private theorem frob_cong_global_psi (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] [DecidableEq (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11))
    (q : KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    {x₁ y₁ : ringClassFieldOf K (kolyvaginConductor s)} {hns₁ : _}
    (hy₁ : yAtLevel B σ₀ p s = .some x₁ y₁ hns₁)
    {x₀ y₀ : ringClassFieldOf K (kolyvaginConductor (s.erase q))} {hns₀ : _}
    (hy₀ : yAtLevel B σ₀ p (s.erase q) = .some x₀ y₀ hns₀) :
    let ℓ := kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q
    let hℓ : ℓ.Prime := kolyvaginPrime_prime q
    let hℓ13 : 13 ≤ ℓ := kolyvaginPrime_ge_thirteen q
    let L := ringClassFieldOf K (kolyvaginConductor s)
    let L₀ := ringClassFieldOf K (kolyvaginConductor (s.erase q))
    let hle : L₀ ≤ L :=
      ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
    let incl : L₀ →ₐ[K] L := IntermediateField.inclusion hle
    let φR30_L : R30 →+* L :=
      IsLocalization.Away.lift (30 : ℤ) (g := Int.castRingHom L)
        (isUnit_iff_ne_zero.mpr (by norm_num))
    evalPsi (psiX ℓ hℓ hℓ13) φR30_L (γ.val x₁) (incl ((abelianGalProj hle γ).val x₀))
        (incl ((abelianGalProj hle γ).val y₀)) = 0 ∧
      evalPsi (psiY ℓ hℓ hℓ13) φR30_L (γ.val y₁) (incl ((abelianGalProj hle γ).val x₀))
        (incl ((abelianGalProj hle γ).val y₀)) = 0 := by
  classical
  let ℓ := kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hℓ : ℓ.Prime := kolyvaginPrime_prime q
  have hℓ13 : 13 ≤ ℓ := kolyvaginPrime_ge_thirteen q
  have hf_eq : f_s = f * ℓ := by
    have hmul := Finset.mul_prod_erase s (kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11) hq
    exact hmul.symm.trans (mul_comm _ _)
  let L := ringClassFieldOf K f_s
  let L₀ := ringClassFieldOf K f
  have hle : L₀ ≤ L :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let incl : L₀ →ₐ[K] L := IntermediateField.inclusion hle
  let ψ := embK hK σ₀ B.ιK
  let φL : L →+* ℂ := ψ.comp L.val.toRingHom
  let φL₀ : L₀ →+* ℂ := ψ.comp L₀.val.toRingHom
  let φR30_L : R30 →+* L :=
    IsLocalization.Away.lift (30 : ℤ) (g := Int.castRingHom L)
      (isUnit_iff_ne_zero.mpr (by norm_num))
  have hφL_R30 : φL.comp φR30_L = ringHomToComplex := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (30 : ℤ)) ?_
    ext; simp [φR30_L, ringHomToComplex]
  have hγ_R30 : γ.val.toRingHom.comp φR30_L = φR30_L := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (30 : ℤ)) ?_
    ext; simp [φR30_L]
  have hXY_s : φL x₁ = X (scaleGL f_s • B.τ₁) ∧ φL y₁ = Y (scaleGL f_s • B.τ₁) := by
    have hmap := mapPointToC_yAtLevel B σ₀ p s
    rw [hy₁] at hmap
    obtain ⟨_, hms⟩ := mapPointToC_some K L φL hns₁
    rw [hms, point11C_eq_some] at hmap
    exact Affine.Point.some.injEq _ _ _ _ _ _ |>.mp hmap
  have hXY_er : φL (incl x₀) = X (scaleGL f • B.τ₁) ∧ φL (incl y₀) = Y (scaleGL f • B.τ₁) := by
    have hmap := mapPointToC_yAtLevel B σ₀ p (s.erase q)
    rw [hy₀] at hmap
    obtain ⟨_, hms⟩ := mapPointToC_some K L₀ φL₀ hns₀
    rw [hms, point11C_eq_some] at hmap
    have hcompat_φ : ∀ a : L₀, φL (incl a) = φL₀ a := fun _ => rfl
    rw [hcompat_φ, hcompat_φ]
    exact Affine.Point.some.injEq _ _ _ _ _ _ |>.mp hmap
  have hscale_τ : scaleGL f_s • B.τ₁ =
      (⟨(ℓ : ℝ), Nat.cast_pos.mpr hℓ.pos⟩ : {r : ℝ // 0 < r}) • (scaleGL f • B.τ₁) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, coe_scaleGL_smul, coe_scaleGL_smul,
      hf_eq]
    push_cast; ring
  have hpsiX_base : evalPsi (psiX ℓ hℓ hℓ13) φR30_L x₁ (incl x₀) (incl y₀) = 0 := by
    have h0 := evalPsi_psiX_scale_eq_zero ℓ hℓ hℓ13 (scaleGL f • B.τ₁)
    rw [← hscale_τ, ← hXY_s.1, ← hXY_er.1, ← hXY_er.2, ← hφL_R30, ← evalPsi_map] at h0
    exact φL.injective (h0.trans (map_zero φL).symm)
  have hpsiY_base : evalPsi (psiY ℓ hℓ hℓ13) φR30_L y₁ (incl x₀) (incl y₀) = 0 := by
    have h0 := evalPsi_psiY_scale_eq_zero ℓ hℓ hℓ13 (scaleGL f • B.τ₁)
    rw [← hscale_τ, ← hXY_s.2, ← hXY_er.1, ← hXY_er.2, ← hφL_R30, ← evalPsi_map] at h0
    exact φL.injective (h0.trans (map_zero φL).symm)
  have hγ_incl : ∀ a : L₀, γ.val.toRingHom (incl a) = incl ((abelianGalProj hle γ).val a) :=
    fun a => (AlgHom.restrictNormalHom_commutes incl γ.val a).symm
  refine ⟨?_, ?_⟩
  · have h := congrArg γ.val.toRingHom hpsiX_base
    rw [map_zero, evalPsi_map, hγ_R30, hγ_incl, hγ_incl] at h
    exact h
  · have h := congrArg γ.val.toRingHom hpsiY_base
    rw [map_zero, evalPsi_map, hγ_R30, hγ_incl, hγ_incl] at h
    exact h

set_option maxHeartbeats 1000000 in
private theorem frob_cong_coords_eq (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] [DecidableEq (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11))
    (q : KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    {x₁ y₁ : ringClassFieldOf K (kolyvaginConductor s)} {hns₁ : _}
    (hy₁ : yAtLevel B σ₀ p s = .some x₁ y₁ hns₁)
    (hx₁_int : IsIntegral ℤ x₁) (hy₁_int : IsIntegral ℤ y₁)
    {x₀ y₀ : ringClassFieldOf K (kolyvaginConductor (s.erase q))} {hns₀ : _}
    (hy₀ : yAtLevel B σ₀ p (s.erase q) = .some x₀ y₀ hns₀)
    (hx₀_int : IsIntegral ℤ x₀) (hy₀_int : IsIntegral ℤ y₀)
    [ValuativeRel (ringClassLocalField K q.1.w (kolyvaginConductor s))]
    [ValuativeExtension (q.1.w.adicCompletion K)
      (ringClassLocalField K q.1.w (kolyvaginConductor s))]
    (hvr : ‹ValuativeRel (ringClassLocalField K q.1.w (kolyvaginConductor s))› =
      finiteIntermediateFieldValuativeRel (q.1.w.adicCompletion K)
        (AlgebraicClosure (q.1.w.adicCompletion K))
        (ringClassLocalField K q.1.w (kolyvaginConductor s)))
    (hx' : valuation (ringClassLocalField K q.1.w (kolyvaginConductor s))
      (ringClassToLocal K q.1.w (kolyvaginConductor s) (γ.val x₁)) ≤ 1)
    (hy' : valuation (ringClassLocalField K q.1.w (kolyvaginConductor s))
      (ringClassToLocal K q.1.w (kolyvaginConductor s) (γ.val y₁)) ≤ 1)
    (hu₀ : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj (ringClassFieldOf_le hK
          (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val x₀)) ≤ 1)
    (hv₀ : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj (ringClassFieldOf_le hK
          (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val y₀)) ≤ 1) :
    residue 𝒪[ringClassLocalField K q.1.w (kolyvaginConductor s)]
        ⟨ringClassToLocal K q.1.w (kolyvaginConductor s) (γ.val x₁),
          ((valuation _).mem_valuationSubring_iff _).mpr hx'⟩ =
      algebraMap 𝓀[q.1.w.adicCompletion K]
          𝓀[ringClassLocalField K q.1.w (kolyvaginConductor s)]
        (residue 𝒪[q.1.w.adicCompletion K]
          ⟨ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
            (kolyvagin_localGalois_le_erase hK s q)
            ((abelianGalProj (ringClassFieldOf_le hK
              (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val x₀),
            ((valuation _).mem_valuationSubring_iff _).mpr hu₀⟩) ^
        (kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q) ∧
    residue 𝒪[ringClassLocalField K q.1.w (kolyvaginConductor s)]
        ⟨ringClassToLocal K q.1.w (kolyvaginConductor s) (γ.val y₁),
          ((valuation _).mem_valuationSubring_iff _).mpr hy'⟩ =
      algebraMap 𝓀[q.1.w.adicCompletion K]
          𝓀[ringClassLocalField K q.1.w (kolyvaginConductor s)]
        (residue 𝒪[q.1.w.adicCompletion K]
          ⟨ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
            (kolyvagin_localGalois_le_erase hK s q)
            ((abelianGalProj (ringClassFieldOf_le hK
              (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val y₀),
            ((valuation _).mem_valuationSubring_iff _).mpr hv₀⟩) ^
        (kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q) := by
  classical
  subst hvr
  let ℓ := kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q
  let f := kolyvaginConductor (s.erase q)
  have hℓ : ℓ.Prime := kolyvaginPrime_prime q
  have hℓ13 : 13 ≤ ℓ := kolyvaginPrime_ge_thirteen q
  have hndvd : ¬ ℓ ∣ f :=
    not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
  have hf_eq : kolyvaginConductor s = f * ℓ := by
    have hmul := Finset.mul_prod_erase s (kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11) hq
    exact hmul.symm.trans (mul_comm _ _)
  let L := ringClassFieldOf K (kolyvaginConductor s)
  let L₀ := ringClassFieldOf K f
  have hle : L₀ ≤ L :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let incl : L₀ →ₐ[K] L := IntermediateField.inclusion hle
  let x' : L := γ.val x₁
  let y' : L := γ.val y₁
  let u₀ : L₀ := (abelianGalProj hle γ).val x₀
  let v₀ : L₀ := (abelianGalProj hle γ).val y₀
  have hx'_int : IsIntegral ℤ x' := isIntegral_int_map γ.val.toRingHom hx₁_int
  have hy'_int : IsIntegral ℤ y' := isIntegral_int_map γ.val.toRingHom hy₁_int
  have hu₀_int : IsIntegral ℤ u₀ := isIntegral_int_map (abelianGalProj hle γ).val.toRingHom hx₀_int
  have hv₀_int : IsIntegral ℤ v₀ := isIntegral_int_map (abelianGalProj hle γ).val.toRingHom hy₀_int
  let φR30_L : R30 →+* L :=
    IsLocalization.Away.lift (30 : ℤ) (g := Int.castRingHom L)
      (isUnit_iff_ne_zero.mpr (by norm_num))
  obtain ⟨hpsiX_L, hpsiY_L⟩ := frob_cong_global_psi B σ₀ p s q hq γ hy₁ hy₀
  let Kw := q.1.w.adicCompletion K
  let F := ringClassLocalField K q.1.w (kolyvaginConductor s)
  let _ : ValuativeRel F := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let _ : ValuativeExtension Kw F :=
    ‹ValuativeExtension (q.1.w.adicCompletion K)
      (ringClassLocalField K q.1.w (kolyvaginConductor s))›
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let ιF : L →ₐ[K] F := ringClassToLocal K q.1.w (kolyvaginConductor s)
  let ιKw : L₀ →ₐ[K] Kw := ringClassSplitToLocal K q.1.w f hsplit
  have hcompat : ∀ a : L₀, ιF (incl a) = algebraMap Kw F (ιKw a) :=
    ringClassToLocal_inclusion K q.1.w f (kolyvaginConductor s) hle hsplit
  have huF_val : valuation F (ιF (incl u₀)) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation F)
      (isIntegral_int_map ιF.toRingHom (isIntegral_int_map incl.toRingHom hu₀_int))
  have hvF_val : valuation F (ιF (incl v₀)) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation F)
      (isIntegral_int_map ιF.toRingHom (isIntegral_int_map incl.toRingHom hv₀_int))
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h
    exact h
  have hchar_F : CharP 𝓀[F] ℓ :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F]) ℓ).mp hchar_Kw
  have h30_unit_OF : IsUnit ((Int.castRingHom 𝒪[F]) 30) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    rw [show residue 𝒪[F] ((Int.castRingHom 𝒪[F]) 30) = (30 : 𝓀[F]) from
      (map_intCast (residue 𝒪[F]) 30).trans (Int.cast_ofNat 30)]
    intro h0
    have hdvd : ℓ ∣ 30 := (CharP.cast_eq_zero_iff 𝓀[F] ℓ 30).mp h0
    have h30 : 30 = 2 * 3 * 5 := by norm_num
    rw [h30] at hdvd
    rcases hℓ.dvd_mul.mp hdvd with h23 | h5
    · rcases hℓ.dvd_mul.mp h23 with h2 | h3
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  let φR30_OF : R30 →+* 𝒪[F] :=
    IsLocalization.Away.lift (30 : ℤ) (g := Int.castRingHom 𝒪[F]) h30_unit_OF
  have hOF_F : (algebraMap 𝒪[F] F).comp φR30_OF = ιF.toRingHom.comp φR30_L := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (30 : ℤ)) ?_
    ext; simp [φR30_OF, φR30_L]
  have hOF_res : (residue 𝒪[F]).comp φR30_OF = ringHomToChar ℓ hℓ hℓ13 𝓀[F] := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (30 : ℤ)) ?_
    ext; simp [φR30_OF, ringHomToChar]
  let x'O : 𝒪[F] := ⟨ιF x', ((valuation F).mem_valuationSubring_iff _).mpr hx'⟩
  let y'O : 𝒪[F] := ⟨ιF y', ((valuation F).mem_valuationSubring_iff _).mpr hy'⟩
  let u₀O : 𝒪[Kw] := ⟨ιKw u₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hu₀⟩
  let v₀O : 𝒪[Kw] := ⟨ιKw v₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hv₀⟩
  let uFO : 𝒪[F] := ⟨ιF (incl u₀), ((valuation F).mem_valuationSubring_iff _).mpr huF_val⟩
  let vFO : 𝒪[F] := ⟨ιF (incl v₀), ((valuation F).mem_valuationSubring_iff _).mpr hvF_val⟩
  have huFO_eq : uFO = algebraMap 𝒪[Kw] 𝒪[F] u₀O := Subtype.ext (hcompat u₀)
  have hvFO_eq : vFO = algebraMap 𝒪[Kw] 𝒪[F] v₀O := Subtype.ext (hcompat v₀)
  have hpsiX_OF : evalPsi (psiX ℓ hℓ hℓ13) φR30_OF x'O uFO vFO = 0 := by
    apply Subtype.val_injective
    change algebraMap 𝒪[F] F (evalPsi (psiX ℓ hℓ hℓ13) φR30_OF x'O uFO vFO) = 0
    rw [evalPsi_map, hOF_F]
    exact (evalPsi_map (psiX ℓ hℓ hℓ13) φR30_L ιF.toRingHom x' (incl u₀) (incl v₀)).symm.trans
      ((congrArg ιF.toRingHom hpsiX_L).trans (map_zero ιF.toRingHom))
  have hpsiY_OF : evalPsi (psiY ℓ hℓ hℓ13) φR30_OF y'O uFO vFO = 0 := by
    apply Subtype.val_injective
    change algebraMap 𝒪[F] F (evalPsi (psiY ℓ hℓ hℓ13) φR30_OF y'O uFO vFO) = 0
    rw [evalPsi_map, hOF_F]
    exact (evalPsi_map (psiY ℓ hℓ hℓ13) φR30_L ιF.toRingHom y' (incl u₀) (incl v₀)).symm.trans
      ((congrArg ιF.toRingHom hpsiY_L).trans (map_zero ιF.toRingHom))
  let xF : 𝓀[F] := residue 𝒪[F] x'O
  let yF : 𝓀[F] := residue 𝒪[F] y'O
  let uK : 𝓀[Kw] := residue 𝒪[Kw] u₀O
  let vK : 𝓀[Kw] := residue 𝒪[Kw] v₀O
  let uF : 𝓀[F] := algebraMap 𝓀[Kw] 𝓀[F] uK
  let vF : 𝓀[F] := algebraMap 𝓀[Kw] 𝓀[F] vK
  have huF_res : residue 𝒪[F] uFO = uF := by
    rw [huFO_eq, ← ResidueField.algebraMap_residue]
  have hvF_res : residue 𝒪[F] vFO = vF := by
    rw [hvFO_eq, ← ResidueField.algebraMap_residue]
  have hkronX : (xF - uF ^ ℓ) * (xF ^ ℓ - uF) = 0 := by
    have h := congrArg (residue 𝒪[F]) hpsiX_OF
    rw [map_zero, evalPsi_map, hOF_res, huF_res, hvF_res, evalPsi_psiX_charP] at h
    exact h
  have hkronY : (yF - vF ^ ℓ) * (yF ^ ℓ - vF) = 0 := by
    have h := congrArg (residue 𝒪[F]) hpsiY_OF
    rw [map_zero, evalPsi_map, hOF_res, huF_res, hvF_res, evalPsi_psiY_charP] at h
    exact h
  have hxF_sq : xF ^ (ℓ ^ 2) = xF :=
    ringClassToLocal_residue_pow_sq hK f ℓ (kolyvaginConductor s) hf_eq hℓ hndvd q.1.w
      (kolyvaginPlace_asIdeal_eq hK q) x' hx'_int
  have hyF_sq : yF ^ (ℓ ^ 2) = yF :=
    ringClassToLocal_residue_pow_sq hK f ℓ (kolyvaginConductor s) hf_eq hℓ hndvd q.1.w
      (kolyvaginPlace_asIdeal_eq hK q) y' hy'_int
  refine ⟨?_, ?_⟩
  · change xF = uF ^ ℓ
    rcases mul_eq_zero.mp hkronX with h1 | h2
    · exact sub_eq_zero.mp h1
    · have hu : uF = xF ^ ℓ := (sub_eq_zero.mp h2).symm
      rw [hu, ← pow_mul, ← sq, hxF_sq]
  · change yF = vF ^ ℓ
    rcases mul_eq_zero.mp hkronY with h1 | h2
    · exact sub_eq_zero.mp h1
    · have hv : vF = yF ^ ℓ := (sub_eq_zero.mp h2).symm
      rw [hv, ← pow_mul, ← sq, hyF_sq]

private theorem isElliptic_integralModel_valExt_h2 {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

private theorem isElliptic_integralModel_eq_h2 {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) : (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

private theorem integralModel_map_residue_valExt_h2 {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) =
      ((integralModel 𝒪[L] E).map (residue 𝒪[L]))⁄𝓀[M] := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  change (integralModel 𝒪[M] (E⁄M)).map (residue 𝒪[M]) = _
  rw [h, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg _ (RingHom.ext fun x => (ResidueField.algebraMap_residue x).symm)

private theorem integralModel_map_residue_congr_h2 {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    (integralModel (valuation L).valuationSubring E₁.toAffine).map
        (residue (valuation L).valuationSubring) =
      (integralModel (valuation L).valuationSubring E₂.toAffine).map
        (residue (valuation L).valuationSubring) := by
  subst h; rfl

private theorem reductionHom_some_eq_mapAlong_quadFrob
    {kv Kw F : Type*} [Field kv] [ValuativeRel kv] [TopologicalSpace kv]
    [IsNonarchimedeanLocalField kv] [Fintype 𝓀[kv]]
    [Field Kw] [ValuativeRel Kw] [TopologicalSpace Kw] [IsNonarchimedeanLocalField Kw]
    [Algebra kv Kw] [ValuativeExtension kv Kw] [DecidableEq Kw] [Fintype 𝓀[Kw]] [DecidableEq 𝓀[Kw]]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra Kw F] [ValuativeExtension Kw F] [DecidableEq F] [DecidableEq 𝓀[F]]
    (E : WeierstrassCurve Kw) [IsIntegral 𝒪[Kw] E] [(integralModel 𝒪[Kw] E).IsElliptic]
    (C : WeierstrassCurve 𝓀[kv])
    (hKw_red : (integralModel (valuation Kw).valuationSubring E.toAffine).map
      (residue (valuation Kw).valuationSubring) = C⁄𝓀[Kw])
    {x₁ y₁ : F} {hns₁ : (E⁄F).toAffine.Nonsingular x₁ y₁}
    {x₀ y₀ : Kw} {hns₀ : E.toAffine.Nonsingular x₀ y₀}
    (hx₁ : valuation F x₁ ≤ 1) (hy₁ : valuation F y₁ ≤ 1)
    (hx₀ : valuation Kw x₀ ≤ 1) (hy₀ : valuation Kw y₀ ≤ 1)
    (n : ℕ) (hn : Fintype.card 𝓀[kv] = n)
    (hx_eq : residue 𝒪[F] ⟨x₁, (valuation F).mem_valuationSubring_iff _ |>.mpr hx₁⟩ =
      algebraMap 𝓀[Kw] 𝓀[F]
        (residue 𝒪[Kw] ⟨x₀, (valuation Kw).mem_valuationSubring_iff _ |>.mpr hx₀⟩) ^ n)
    (hy_eq : residue 𝒪[F] ⟨y₁, (valuation F).mem_valuationSubring_iff _ |>.mpr hy₁⟩ =
      algebraMap 𝓀[Kw] 𝓀[F]
        (residue 𝒪[Kw] ⟨y₀, (valuation Kw).mem_valuationSubring_iff _ |>.mpr hy₀⟩) ^ n) :
    haveI : IsIntegral 𝒪[F] (E⁄F) := isIntegral_valuationSubring_baseChange E
    haveI : (integralModel (valuation F).valuationSubring (E⁄F).toAffine).IsElliptic :=
      isElliptic_integralModel_valExt_h2 (M := F) E
    haveI : (integralModel (valuation Kw).valuationSubring E.toAffine).IsElliptic :=
      inferInstanceAs ((integralModel 𝒪[Kw] E).IsElliptic)
    have hCF : (integralModel (valuation F).valuationSubring (E⁄F).toAffine).map
        (residue (valuation F).valuationSubring) = (C⁄𝓀[Kw])⁄𝓀[F] := by
      rw [integralModel_map_residue_valExt_h2 (M := F) E]
      exact congrArg (·⁄𝓀[F]) hKw_red
    AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
        (Affine.Point.reductionHom (valuation F) (.some x₁ y₁ hns₁)) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
        (quadFrob C
          (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] => V.toAffine.Point) hKw_red
            (Affine.Point.reductionHom (valuation Kw) (.some x₀ y₀ hns₀)))) := by
  have : IsIntegral 𝒪[F] (E⁄F) := isIntegral_valuationSubring_baseChange E
  have : (integralModel (valuation F).valuationSubring (E⁄F).toAffine).IsElliptic :=
    isElliptic_integralModel_valExt_h2 (M := F) E
  have : (integralModel (valuation Kw).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] E).IsElliptic)
  intro hCF
  rw [Affine.Point.reductionHom_some_of_valuation_le_one (valuation F) hns₁ hx₁
        ((WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff (valuation F) hns₁ hx₁).mp
          ((WeierstrassCurve.Affine.mem_nonsingularReduction_iff (valuation F)).mpr
            (WeierstrassCurve.Affine.Point.nonsingularLift_reduction (valuation F) _))),
      Affine.Point.reductionHom_some_of_valuation_le_one (valuation Kw) hns₀ hx₀
        ((WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff (valuation Kw) hns₀ hx₀).mp
          ((WeierstrassCurve.Affine.mem_nonsingularReduction_iff (valuation Kw)).mpr
            (WeierstrassCurve.Affine.Point.nonsingularLift_reduction (valuation Kw) _))),
      AddEquiv.cast_apply, Affine.Point.cast_some hCF,
      AddEquiv.cast_apply, Affine.Point.cast_some hKw_red]
  simp only [quadFrob, Affine.Point.map_some, Affine.Point.mapAlong_some,
    FiniteField.frobeniusAlgHom_apply, map_pow]
  exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr
    ⟨by rw [hn]; exact hx_eq, by rw [hn]; exact hy_eq⟩

omit [IsTotallyComplex K] [DecidableEq K] in
open scoped Classical in
private theorem ringClassRedAt_eq_ringClassFrobRedAt_of_coords
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (f_s f : ℕ) [NeZero f_s] [NeZero f]
    (hsplit : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    {P : ((W⁄K)⁄(ringClassFieldOf K f_s)).toAffine.Point}
    {x₁ y₁ : ringClassFieldOf K f_s} {hns₁ : _} (hP : P = .some x₁ y₁ hns₁)
    {Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point}
    {x₀ y₀ : ringClassFieldOf K f} {hns₀ : _} (hQ : Q = .some x₀ y₀ hns₀)
    (n : ℕ) (hn : Nat.card 𝓀[place.v.adicCompletion ℚ] = n) :
    let Kw := place.w.adicCompletion K
    let F := ringClassLocalField K place.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    letI := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
    ∀ (hx₁ : valuation F (ringClassToLocal K place.w f_s x₁) ≤ 1)
      (hy₁ : valuation F (ringClassToLocal K place.w f_s y₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit x₀) ≤ 1)
      (hy₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit y₀) ≤ 1),
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s x₁,
          ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit x₀,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ n →
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s y₁,
          ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit y₀,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩) ^ n →
      ringClassRedAt W place hgood f_s P =
        ringClassFrobRedAt W place hgood f_s f hsplit Q := by
  let kv := place.v.adicCompletion ℚ
  intro Kw F hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let _ := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let ιF := ringClassToLocal K place.w f_s
  let ιKw := ringClassSplitToLocal K place.w f hsplit
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ place.v
  let _ : IsIntegral 𝒪[kv] (ratAdicBaseChange W place.v) := hgood.choose
  have _ : (integralModel 𝒪[kv] (ratAdicBaseChange W place.v)).IsElliptic := hgood.choose_spec
  have hW_sq : (ratAdicBaseChange W place.v)⁄Kw = (W⁄K)⁄Kw := by
    simp only [ratAdicBaseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1; exact RingHom.ext_rat _ _
  have _ : IsIntegral 𝒪[Kw] ((ratAdicBaseChange W place.v)⁄Kw) :=
    isIntegral_valuationSubring_baseChange _
  have _ : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW_sq ▸ inferInstance
  have _ : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_eq_h2 hW_sq (isElliptic_integralModel_valExt_h2 _)
  have _ : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
  have _ : IsIntegral 𝒪[F] (((W⁄K)⁄Kw)⁄F) := isIntegral_valuationSubring_baseChange _
  have _ : (integralModel (valuation F).valuationSubring (((W⁄K)⁄Kw)⁄F).toAffine).IsElliptic :=
    isElliptic_integralModel_valExt_h2 (M := F) ((W⁄K)⁄Kw)
  let _ : Fintype 𝓀[kv] := Fintype.ofFinite _
  let _ : Fintype 𝓀[Kw] := Fintype.ofFinite _
  have hcard_kv : Fintype.card 𝓀[kv] = n := by rw [← Nat.card_eq_fintype_card]; exact hn
  have hbcF : ((W⁄K)⁄Kw)⁄F = (W⁄K)⁄F :=
    (W⁄K).map_baseChange (IsScalarTower.toAlgHom K Kw F)
  have hP_loc : ringClassLocalPoint K W place.w f_s P =
      .some (ιF x₁) (ιF y₁)
        (hbcF.symm ▸ ((W⁄K).toAffine.baseChange_nonsingular
          (f := ιF) ιF.injective x₁ y₁).mpr hns₁) := by
    rw [hP, ringClassLocalPoint, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    change AddEquiv.cast (M := fun V : WeierstrassCurve F => V.toAffine.Point) hbcF.symm
        (Affine.Point.map (W' := (W⁄K).toAffine) ιF (.some x₁ y₁ hns₁)) = _
    rw [Affine.Point.map_some, AddEquiv.cast_apply, Affine.Point.cast_some hbcF.symm]
  have hQ_loc : ringClassSplitLocalPoint K W place.w f hsplit Q =
      .some (ιKw x₀) (ιKw y₀)
        (((W⁄K).toAffine.baseChange_nonsingular (f := ιKw) ιKw.injective x₀ y₀).mpr hns₀) := by
    rw [hQ, ringClassSplitLocalPoint]
    change Affine.Point.map (W' := (W⁄K).toAffine) ιKw (.some x₀ y₀ hns₀) = _
    rw [Affine.Point.map_some]
  have hKw_red : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).map
      (residue (valuation Kw).valuationSubring) =
      (reducedCurveAt W place.v hgood)⁄𝓀[Kw] :=
    (integralModel_map_residue_congr_h2 hW_sq.symm).trans
      (integralModel_map_residue_valExt_h2 (M := Kw) (ratAdicBaseChange W place.v))
  have hCF : (integralModel (valuation F).valuationSubring (((W⁄K)⁄Kw)⁄F).toAffine).map
      (residue (valuation F).valuationSubring) =
      ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F] := by
    rw [integralModel_map_residue_valExt_h2 (M := F) ((W⁄K)⁄Kw)]
    exact congrArg (·⁄𝓀[F]) hKw_red
  unfold ringClassRedAt ringClassFrobRedAt ringClassSplitRedAt RingClassRedPoint
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) (ringClassLocalPoint K W place.w f_s P)) =
    Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
      (quadFrob (reducedCurveAt W place.v hgood)
        (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] => V.toAffine.Point) hKw_red
          (Affine.Point.reductionHom (valuation Kw)
            (ringClassSplitLocalPoint K W place.w f hsplit Q))))
  rw [hP_loc, hQ_loc]
  exact reductionHom_some_eq_mapAlong_quadFrob ((W⁄K)⁄Kw)
    (reducedCurveAt W place.v hgood) hKw_red hx₁ hy₁ hx₀ hy₀ n hcard_kv hx_eq hy_eq

open scoped Classical in
/-- **(S3) Eichler–Shimura Frobenius congruence** for `yAtLevel` on `11a1`. -/
theorem frob_cong_yAtLevel (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) (_hs : s.card ≤ 2)
    (q : KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt (curve11a2⁄ℚ) q.1
        (hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 q.1.v q.2)
        (kolyvaginConductor s) (γ • yAtLevel B σ₀ p s) =
      ringClassFrobRedAt (curve11a2⁄ℚ) q.1
        (hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 q.1.v q.2)
        (kolyvaginConductor s) (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            yAtLevel B σ₀ p (s.erase q)) := by
  let ℓ := kolyvaginPrime K (curve11a2⁄ℚ) p badPrimes11 q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  obtain ⟨x₁, y₁, hns₁, hy₁, hx₁_int, hy₁_int⟩ := yAtLevel_coords_integral B σ₀ p s
  obtain ⟨x₀, y₀, hns₀, hy₀, hx₀_int, hy₀_int⟩ := yAtLevel_coords_integral B σ₀ p (s.erase q)
  let Kw := q.1.w.adicCompletion K
  let F := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let _ := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let ιF := ringClassToLocal K q.1.w f_s
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  have hx'_val : valuation F (ιF (γ.val x₁)) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation F)
      (isIntegral_int_map ιF.toRingHom (isIntegral_int_map γ.val.toRingHom hx₁_int))
  have hy'_val : valuation F (ιF (γ.val y₁)) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation F)
      (isIntegral_int_map ιF.toRingHom (isIntegral_int_map γ.val.toRingHom hy₁_int))
  have hu₀_val : valuation Kw (ιKw ((abelianGalProj hle γ).val x₀)) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation Kw)
      (isIntegral_int_map ιKw.toRingHom
        (isIntegral_int_map (abelianGalProj hle γ).val.toRingHom hx₀_int))
  have hv₀_val : valuation Kw (ιKw ((abelianGalProj hle γ).val y₀)) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation Kw)
      (isIntegral_int_map ιKw.toRingHom
        (isIntegral_int_map (abelianGalProj hle γ).val.toRingHom hy₀_int))
  obtain ⟨hxF_eq, hyF_eq⟩ := frob_cong_coords_eq B σ₀ p s q hq γ hy₁ hx₁_int hy₁_int
    hy₀ hx₀_int hy₀_int rfl hx'_val hy'_val hu₀_val hv₀_val
  have hnsP : (((curve11a2⁄ℚ)⁄K)⁄(ringClassFieldOf K f_s)).toAffine.Nonsingular
      (γ.val x₁) (γ.val y₁) :=
    (((curve11a2⁄ℚ)⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
      (show Function.Injective γ.val.toAlgHom from γ.val.injective) x₁ y₁).mpr hns₁
  have hnsQ : (((curve11a2⁄ℚ)⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
      ((abelianGalProj hle γ).val x₀) ((abelianGalProj hle γ).val y₀) :=
    (((curve11a2⁄ℚ)⁄K).toAffine.baseChange_nonsingular (f := (abelianGalProj hle γ).val.toAlgHom)
      (show Function.Injective (abelianGalProj hle γ).val.toAlgHom from
        (abelianGalProj hle γ).val.injective) x₀ y₀).mpr hns₀
  have hP_smul : γ • yAtLevel B σ₀ p s = .some (γ.val x₁) (γ.val y₁) hnsP := by
    rw [AbelianGal.smul_def, hy₁]
    change Affine.Point.map (W' := ((curve11a2⁄ℚ)⁄K).toAffine) γ.val.toAlgHom (.some x₁ y₁ hns₁) = _
    rw [Affine.Point.map_some]; rfl
  have hQ_smul : abelianGalProj hle γ • yAtLevel B σ₀ p (s.erase q) =
      .some ((abelianGalProj hle γ).val x₀) ((abelianGalProj hle γ).val y₀) hnsQ := by
    rw [AbelianGal.smul_def, hy₀]
    change Affine.Point.map (W' := ((curve11a2⁄ℚ)⁄K).toAffine)
        (abelianGalProj hle γ).val.toAlgHom (.some x₀ y₀ hns₀) = _
    rw [Affine.Point.map_some]; rfl
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  exact ringClassRedAt_eq_ringClassFrobRedAt_of_coords (curve11a2⁄ℚ) q.1
    (hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 q.1.v q.2) f_s f hsplit
    hP_smul hQ_smul ℓ hn hx'_val hy'_val hu₀_val hv₀_val hxF_eq hyF_eq

end FrobeniusCongruence

/-! ## Section 6: `(S4)` Complex Conjugation, `(S5)` Base Trace, and Generic Assembly -/

section ComplexConjugationAndAssembly

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [DecidableEq K] {hK : Module.finrank ℚ K = 2}

private theorem galConj_image_one (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f] :
    let O_f := intAddMulOrder K f
    B.galConj '' ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) =
      ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
  let O_f := intAddMulOrder K f
  have hmem : ∀ x : K,
      x ∈ ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) →
      B.galConj x ∈ ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    intro x hx
    rw [Units.val_one] at hx ⊢
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors O_f.toSubalgebra)).mp hx
    obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective a
    obtain ⟨m, y, hmy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp w.2
    have hgal_y_int : IsIntegral ℤ (B.galConj (y : K)) :=
      isIntegral_int_map B.galConj.toRingHom y.2
    let y' : 𝓞 K := ⟨B.galConj (y : K), hgal_y_int⟩
    have hmemO : (m : 𝓞 K) + (f : 𝓞 K) * y' ∈ O_f.toRingOfIntegers :=
      mem_toRingOfIntegers_intAddMulOrder.mpr ⟨m, y', rfl⟩
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨O_f.toRingOfIntegersEquiv ⟨_, hmemO⟩, ?_⟩
    have hax : (a : K) = x := ha
    have haw : (a : K) = (w.1 : K) := (congrArg Subtype.val hw).symm
    have hwx : x = (m : K) + (f : K) * (y : K) := by
      rw [← hax, haw, hmy]; push_cast; rfl
    change ((m : 𝓞 K) + (f : 𝓞 K) * y' : K) = B.galConj x
    rw [hwx, map_add, map_mul, map_intCast, map_natCast]
    push_cast; rfl
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact hmem y hy
  · intro hx; exact ⟨B.galConj x, hmem x hx, galConj_invol B x⟩

private theorem galConj_image_idealN11 (B : HeegnerBase11 K hK) (f : ℕ) [NeZero f]
    (hf11 : ¬ 11 ∣ f) :
    let O_f := intAddMulOrder K f
    B.galConj '' ((idealN11 B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) =
      ((idealN11_bar B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
  let O_f := intAddMulOrder K f
  have hfwd : ∀ x : K,
      x ∈ ((idealN11 B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) →
      B.galConj x ∈ ((idealN11_bar B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    intro x hx
    rw [idealN11, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective a
    have hwN : w.1 ∈ N11 B := by
      rw [← hw] at ha
      simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply, N11PrimeTo] using ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hwN
    obtain ⟨m, y, hmy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp w.2
    let y' : 𝓞 K := ⟨B.galConj (y : K), isIntegral_int_map B.galConj.toRingHom y.2⟩
    let c' : 𝓞 K := ⟨B.galConj (c : K), isIntegral_int_map B.galConj.toRingHom c.2⟩
    let w' : 𝓞 K := (m : 𝓞 K) + (f : 𝓞 K) * y'
    have hw'O : w' ∈ O_f.toRingOfIntegers :=
      mem_toRingOfIntegers_intAddMulOrder.mpr ⟨m, y', rfl⟩
    have hw'K : (w' : K) = B.galConj (w.1 : K) := by
      have h1 : (w.1 : K) = (m : K) + (f : K) * (y : K) := by rw [hmy]; push_cast; rfl
      rw [h1, map_add, map_mul, map_intCast, map_natCast]
      change (m : K) + (f : K) * B.galConj (y : K) = _; rfl
    have hw'Nb : w' ∈ N11_bar B := by
      rw [N11_bar, Ideal.mem_span_singleton]
      refine ⟨c', Subtype.ext ?_⟩
      change (w' : K) = (B.π11_bar : K) * (c' : K)
      rw [hw'K, hc, B.hπ11_bar_eq]
      change B.galConj ((B.π11 : K) * (c : K)) = B.galConj (B.π11 : K) * B.galConj (c : K)
      rw [map_mul]
    have ha_eq : B.galConj (algebraMap O_f.toSubalgebra K a) = (w' : K) := by
      rw [hw'K]; change B.galConj (a : K) = B.galConj (w.1 : K); rw [← hw]; rfl
    rw [ha_eq, idealN11_bar, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal]
    refine ⟨O_f.toRingOfIntegersEquiv ⟨w', hw'O⟩, ?_, rfl⟩
    simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
      N11BarPrimeTo] using hw'Nb
  have hbwd : ∀ x : K,
      x ∈ ((idealN11_bar B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) →
      B.galConj x ∈ ((idealN11 B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    intro x hx
    rw [idealN11_bar, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨w, hw⟩ := O_f.toRingOfIntegersEquiv.surjective a
    have hwNb : w.1 ∈ N11_bar B := by
      rw [← hw] at ha
      simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
        N11BarPrimeTo] using ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hwNb
    obtain ⟨m, y, hmy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp w.2
    let y' : 𝓞 K := ⟨B.galConj (y : K), isIntegral_int_map B.galConj.toRingHom y.2⟩
    let c' : 𝓞 K := ⟨B.galConj (c : K), isIntegral_int_map B.galConj.toRingHom c.2⟩
    let w' : 𝓞 K := (m : 𝓞 K) + (f : 𝓞 K) * y'
    have hw'O : w' ∈ O_f.toRingOfIntegers :=
      mem_toRingOfIntegers_intAddMulOrder.mpr ⟨m, y', rfl⟩
    have hw'K : (w' : K) = B.galConj (w.1 : K) := by
      have h1 : (w.1 : K) = (m : K) + (f : K) * (y : K) := by rw [hmy]; push_cast; rfl
      rw [h1, map_add, map_mul, map_intCast, map_natCast]
      change (m : K) + (f : K) * B.galConj (y : K) = _; rfl
    have hw'N : w' ∈ N11 B := by
      rw [N11, Ideal.mem_span_singleton]
      refine ⟨c', Subtype.ext ?_⟩
      change (w' : K) = (B.π11 : K) * (c' : K)
      rw [hw'K, hc]
      change B.galConj ((B.π11_bar : K) * (c : K)) = (B.π11 : K) * B.galConj (c : K)
      rw [map_mul, B.hπ11_bar_eq, galConj_invol]
    have ha_eq : B.galConj (algebraMap O_f.toSubalgebra K a) = (w' : K) := by
      rw [hw'K]; change B.galConj (a : K) = B.galConj (w.1 : K); rw [← hw]; rfl
    rw [ha_eq, idealN11, O_f.coe_integralIdealsAwayConductorToInvertible_apply,
      FractionalIdeal.mem_coeIdeal]
    refine ⟨O_f.toRingOfIntegersEquiv ⟨w', hw'O⟩, ?_, rfl⟩
    simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply, N11PrimeTo] using hw'N
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact hfwd y hy
  · intro hx; exact ⟨B.galConj x, hbwd x hx, galConj_invol B x⟩

private theorem point11C_negConj_scaleGL (B : HeegnerBase11 K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK)
    (f : ℕ) [NeZero f] (hf13 : 13 ≤ f) (hf11 : ¬ 11 ∣ f) :
    point11C (negConj (scaleGL f • B.τ₁)) =
      (-1 : ℤ) • point11C (heegnerTau B f hf11 (cN11 B f hf11)⁻¹) + T11 := by
  let O_f := intAddMulOrder K f
  let τ : ℍ := scaleGL f • B.τ₁
  let τ' : ℍ := heegnerTau B f hf11 (cN11 B f hf11)⁻¹
  have hlat_nc : ∀ z : ℍ,
      ((negConj z).periodPair.lattice : Set ℂ) =
        starRingEnd ℂ '' (z.periodPair.lattice : Set ℂ) := by
    intro z; ext w; constructor
    · intro hw
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
      refine ⟨((-m : ℤ) : ℂ) * (z : ℂ) + (n : ℂ) * 1,
        PeriodPair.mem_lattice.mpr ⟨-m, n, by simp⟩, ?_⟩
      simp [coe_negConj]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      refine PeriodPair.mem_lattice.mpr ⟨-m, n, ?_⟩
      simp [coe_negConj]
  have hsc_nc : scaleGL 11 • negConj τ = negConj (scaleGL 11 • τ) := by
    apply UpperHalfPlane.ext
    simp only [coe_scaleGL_smul, coe_negConj, map_mul, map_natCast]
    ring
  have hlat_bot : ((Units.mk0 (11 : ℂ) (by norm_num) • (negConj τ).periodPair).lattice : Set ℂ) =
      B.ιK '' ((idealN11_bar B f hf11 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    have h1 : ((Units.mk0 (11 : ℂ) (by norm_num) • (negConj τ).periodPair).lattice : Set ℂ) =
        starRingEnd ℂ '' ((Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice : Set ℂ) := by
      ext w; constructor
      · intro hw
        obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
        refine ⟨((-m : ℤ) : ℂ) * (11 * (τ : ℂ)) + (n : ℂ) * 11,
          PeriodPair.mem_lattice.mpr ⟨-m, n, by simp⟩, ?_⟩
        simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
          UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, coe_negConj,
          map_add, map_mul, map_neg, map_intCast, Complex.conj_ofNat, Int.cast_neg]
        ring
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
        refine PeriodPair.mem_lattice.mpr ⟨-m, n, ?_⟩
        simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
          UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, coe_negConj,
          map_add, map_mul, map_intCast, Complex.conj_ofNat, Int.cast_neg]
        ring
    have hspec1 : ((Units.mk0 (11 : ℂ) (by norm_num) • τ.periodPair).lattice : Set ℂ) =
        B.ιK '' ((idealN11 B f hf11 : O_f.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      simpa [τ, mul_one] using (heegnerTau_one_spec B f hf11).1
    rw [h1, hspec1, ← Set.image_comp,
      show (starRingEnd ℂ ∘ B.ιK : K → ℂ) = B.ιK ∘ B.galConj from
        funext fun x => (B.ιK_galConj x).symm,
      Set.image_comp, galConj_image_idealN11 B f hf11]
  have hlat_top : (((1 : ℂˣ) • (scaleGL 11 • negConj τ).periodPair).lattice : Set ℂ) =
      B.ιK '' ((1 : O_f.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
    rw [one_smul, hsc_nc, hlat_nc]
    have hspec2 : ((scaleGL 11 • τ).periodPair.lattice : Set ℂ) =
        B.ιK '' ((1 : O_f.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O_f.toSubalgebra) K) := by
      simpa [τ] using (heegnerTau_one_spec B f hf11).2
    rw [hspec2, ← Set.image_comp,
      show (starRingEnd ℂ ∘ B.ιK : K → ℂ) = B.ιK ∘ B.galConj from
        funext fun x => (B.ιK_galConj x).symm,
      Set.image_comp, galConj_image_one B f]
  obtain ⟨-, -, huniq_nc⟩ := unique_point11C_of_J1_J2 B ψ hψ f hf13 hf11
    (idealN11_bar B f hf11) (negConj τ) (Units.mk0 (11 : ℂ) (by norm_num)) hlat_bot
  obtain ⟨I', u₁', -, -, h1', -⟩ := heegnerTau_spec B f hf11 (cN11 B f hf11)⁻¹
  obtain ⟨hX16', hXw16', -⟩ := unique_point11C_of_J1_J2 B ψ hψ f hf13 hf11
    (idealN11 B f hf11 * I') τ' u₁' h1'
  have hw11_S : w11 τ' = ModularGroup.S • (scaleGL 11 • τ') := by
    apply UpperHalfPlane.ext
    rw [coe_w11, UpperHalfPlane.modular_S_smul]
    simp only [coe_scaleGL_smul]
    norm_num; ring
  have hsc_w11 : scaleGL 11 • w11 τ' = ModularGroup.S • τ' := by
    apply UpperHalfPlane.ext
    have hτ'0 : (τ' : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ'
    rw [coe_scaleGL_smul, coe_w11, UpperHalfPlane.modular_S_smul]
    field_simp; norm_num
  have hJ1_w11 : J1 (X (w11 τ')) (Y (w11 τ')) = TauCeti.ModularForm.j (negConj τ) := by
    rw [J1_XY_eq_j hXw16', hw11_S, TauCeti.ModularForm.j_smul_SL2Z,
      j_eleven_heegnerTau B ψ hψ f hf11 (cN11 B f hf11)⁻¹,
      j_eq_jPic_of_homothetic B ψ hψ f (idealN11_bar B f hf11) (negConj τ)
        (Units.mk0 (11 : ℂ) (by norm_num)) hlat_bot,
      mkPic_idealN11_bar]
  have hJ2_w11 : J2 (point11C (w11 τ')) = TauCeti.ModularForm.j (scaleGL 11 • negConj τ) := by
    have hXww : X (w11 (w11 τ')) ≠ 16 := by rw [w11_w11]; exact hX16'
    rw [J2_XY_eq_j_eleven hXww, hsc_w11, TauCeti.ModularForm.j_smul_SL2Z,
      j_heegnerTau B ψ hψ f hf11 (cN11 B f hf11)⁻¹, mul_inv_cancel,
      j_eq_jPic_of_homothetic B ψ hψ f 1 (scaleGL 11 • negConj τ) 1 hlat_top,
      map_one]
  have hpt_eq : point11C (w11 τ') = point11C (negConj τ) :=
    huniq_nc (point11C (w11 τ')) (X (w11 τ')) (Y (w11 τ')) (nonsingular_XY _) rfl hXw16'
      hJ1_w11 hJ2_w11
  rw [← hpt_eq, point11C_w11]
  abel

open scoped Classical in
noncomputable def tAtLevel (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) :
    (((curve11a2⁄ℚ)⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  (toCurve11 K (ringClassFieldOf K (kolyvaginConductor s))).symm T11

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
open scoped Classical in
theorem isOfFinAddOrder_tAtLevel (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) :
    IsOfFinAddOrder (tAtLevel (K := K) p s) := by
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨5, by norm_num, ?_⟩
  simp only [tAtLevel, ← map_nsmul, five_nsmul_T11, map_zero]

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
open scoped Classical in
private theorem mapPointToC_tAtLevel (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11))
    (φ : ringClassFieldOf K (kolyvaginConductor s) →+* ℂ) :
    mapPointToC K (ringClassFieldOf K (kolyvaginConductor s)) φ (tAtLevel (K := K) p s) =
      T11 := by
  simp only [tAtLevel, mapPointToC, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, T11_eq_some, Affine.Point.map_some, map_ofNat, map_neg]

noncomputable def σ'AtLevel (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) :
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)) :=
  if _hs : s.Nonempty then
    let f := kolyvaginConductor s
    let hf11 : ¬ 11 ∣ f := not_eleven_dvd_kolyvaginConductor s
    AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f)
      (if cmSign K hK (embK hK σ₀ B.ιK) f then (cN11 B f hf11)⁻¹ else cN11 B f hf11))
  else 1

open scoped Classical in
/-- **(S4) Complex conjugation relation** for `yAtLevel` on `11a1`. -/
theorem conj_yAtLevel (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime]
    (s : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)) :
    conjPoint ℚ K σ₀ (curve11a2⁄ℚ) (complexConjQ hK σ₀ B.ιK)
        ((abelianGaloisLevel ((curve11a2⁄ℚ)⁄K)
          (ringClassFieldOf K (kolyvaginConductor s))).incl (yAtLevel B σ₀ p s)) =
      (abelianGaloisLevel ((curve11a2⁄ℚ)⁄K)
        (ringClassFieldOf K (kolyvaginConductor s))).incl
        ((-1 : ℤ) • σ'AtLevel B σ₀ p s • yAtLevel B σ₀ p s + tAtLevel p s) := by
  let L := ringClassFieldOf K (kolyvaginConductor s)
  let ψ := embK hK σ₀ B.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = B.ιK := embK_comp_algebraMap hK σ₀ B.ιK
  let φ : L →+* ℂ := ψ.comp L.val.toRingHom
  apply mapPointCoeffToC_injective K ψ
  rw [mapPointCoeffToC_conjPoint, mapPointCoeffToC_incl, mapPointCoeffToC_incl,
    map_add, map_zsmul, mapPointToC_tAtLevel]
  dsimp only [ψ]
  rw [mapPointToC_yAtLevel B σ₀ p s, ← point11C_negConj_int]
  by_cases hs : s.Nonempty
  · have hf13 : 13 ≤ kolyvaginConductor s := thirteen_le_kolyvaginConductor_of_nonempty hs
    have hf11 : ¬ 11 ∣ kolyvaginConductor s := not_eleven_dvd_kolyvaginConductor s
    simp only [yAtLevel, σ'AtLevel, hs, ↓reduceDIte]
    rw [artin_smul_yHeegner, mapPointToC_yHeegner]
    have hc : (if cmSign K hK ψ (kolyvaginConductor s) then
        (if cmSign K hK ψ (kolyvaginConductor s) then
          (cN11 B (kolyvaginConductor s) hf11)⁻¹ else cN11 B (kolyvaginConductor s) hf11) * 1
      else
        (if cmSign K hK ψ (kolyvaginConductor s) then
          (cN11 B (kolyvaginConductor s) hf11)⁻¹ else cN11 B (kolyvaginConductor s) hf11)⁻¹ * 1) =
        (cN11 B (kolyvaginConductor s) hf11)⁻¹ := by
      cases cmSign K hK ψ (kolyvaginConductor s) <;> simp
    change point11C (negConj (scaleGL (kolyvaginConductor s) • B.τ₁)) =
      (-1 : ℤ) • point11C (heegnerTau B (kolyvaginConductor s) hf11 _) + T11
    rw [hc]
    exact point11C_negConj_scaleGL B ψ hψ (kolyvaginConductor s) hf13 hf11
  · simp only [σ'AtLevel, hs, ↓reduceDIte, one_smul]
    rw [mapPointToC_yAtLevel B σ₀ p s]
    have hs_emp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hcond : kolyvaginConductor s = 1 := by simp [hs_emp, kolyvaginConductor, conductorOf]
    have hsc1 : scaleGL (kolyvaginConductor s) • B.τ₁ = B.τ₁ := by
      apply UpperHalfPlane.ext; simp [hcond]
    rw [hsc1, B.hconj_τ₁]
    abel

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem natCard_abelianGal_one_of_eq (n : ℕ) [NeZero n] (hn : n = 1)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1) :
    Nat.card (AbelianGal K (ringClassFieldOf K n)) = 1 := by
  subst hn
  rw [Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv, hCl]

open scoped Classical in
/-- **(S5) Base-level trace relation** for `yAtLevel` on `11a1` when `h(K) = 1`. -/
theorem trace_y_empty_yAtLevel (B : HeegnerBase11 K hK) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    letI : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11))))) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11))))) :=
      Fintype.ofFinite _
    ((curve11a2⁄ℚ)⁄K).basePointCoeff B.yK =
      (abelianGaloisLevel ((curve11a2⁄ℚ)⁄K) (ringClassFieldOf K
        (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11))))).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K
          (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11)))),
          γ • yAtLevel B σ₀ p ∅) := by
  let s0 : Finset (KolyvaginPlaceAway K (curve11a2⁄ℚ) p badPrimes11) := ∅
  have hcond1 : kolyvaginConductor s0 = 1 := by simp [s0, kolyvaginConductor, conductorOf]
  have hcard1 : Nat.card (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) = 1 :=
    natCard_abelianGal_one_of_eq (kolyvaginConductor s0) hcond1 B.hCl
  have hsub : Subsingleton (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    (Nat.card_eq_one_iff_unique.mp hcard1).1
  let _ : Finite (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))) :=
    Fintype.ofFinite _
  have hsum : (∑ γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0)),
      γ • yAtLevel B σ₀ p s0) = yAtLevel B σ₀ p s0 := by
    rw [Fintype.sum_subsingleton _ (1 : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s0))),
      one_smul]
  rw [hsum]
  let ψ := embK hK σ₀ B.ιK
  apply mapPointCoeffToC_injective K ψ
  rw [mapPointCoeffToC_basePointCoeff, embK_comp_algebraMap, B.hyK_C, mapPointCoeffToC_incl]
  dsimp only [ψ]
  rw [mapPointToC_yAtLevel B σ₀ p ∅]
  congr 1
  apply UpperHalfPlane.ext
  simp

open scoped Classical in
/-- **Generic Level-11 Ring-Class Heegner Point System** for any class-number-one imaginary
quadratic field `K` satisfying `HeegnerBase11 K hK`. -/
noncomputable def mkRingClassHeegnerPoints (B : HeegnerBase11 K hK)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints hK B.hdiscr σ₀ (curve11a2⁄ℚ) p badPrimes11
      hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 (-1) B.yK where
  y s _ := yAtLevel B σ₀ p s
  trace_y_empty := trace_y_empty_yAtLevel B σ₀ p
  trace s hs q hq := trace_yAtLevel B σ₀ p s hs q hq
  frob_cong s hs q hq γ := frob_cong_yAtLevel B σ₀ p s hs q hq γ
  τ₀ := complexConjQ hK σ₀ B.ιK
  τ₀_not_mem := complexConjQ_not_mem_fixingSubgroup hK σ₀ B.ιK
  σ' s _ := σ'AtLevel B σ₀ p s
  t s _ := tAtLevel p s
  isOfFinAddOrder_t s _ := isOfFinAddOrder_tAtLevel p s
  conj_y s _ := conj_yAtLevel B σ₀ p s

end ComplexConjugationAndAssembly

/-! ## Section 7: Concrete `ℚ(√−7)` & `ℚ(√−2)` Systems and Unconditional `Ш(11a1/ℚ)[p] = 0` -/

section Concrete11a1Unconditional

open TauTrack.Index11

attribute [local instance] TauTrack.Index11.fact_neg7 TauTrack.Index11.fact_neg2
attribute [local instance] isGalois_Kneg7 isTotallyComplex_Kneg7
attribute [local instance] isGalois_Kneg2 isTotallyComplex_Kneg2

/-! ### 7.1 Concrete Heegner base for `Kneg7 = ℚ(√−7)` -/

noncomputable def ιKneg7 : Kneg7 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((1 - s7) / 2)
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * ((1 - s7) / 2) = 1
    norm_num
  map_mul' z w := by
    change ((z.re * w.re + (-2) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 1 * z.im * w.im : ℚ) : ℂ) * ((1 - s7) / 2) =
      ((z.re : ℂ) + (z.im : ℂ) * ((1 - s7) / 2)) * ((w.re : ℂ) + (w.im : ℂ) * ((1 - s7) / 2))
    push_cast
    linear_combination -(z.im : ℂ) * (w.im : ℂ) / 4 * s7_sq
  map_zero' := by simp
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * ((1 - s7) / 2) = _
    push_cast; ring

def galConjKneg7 : Kneg7 ≃ₐ[ℚ] Kneg7 where
  toFun z := ⟨z.re + z.im, -z.im⟩
  invFun z := ⟨z.re + z.im, -z.im⟩
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  map_mul' z w := by
    ext
    · change (z.re * w.re + (-2) * z.im * w.im) + (z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (w.re + w.im) + (-2) * (-z.im) * (-w.im)
      ring
    · change -(z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (-w.im) + (-z.im) * (w.re + w.im) + 1 * (-z.im) * (-w.im)
      ring
  map_add' z w := by ext <;> dsimp <;> ring
  commutes' r := by ext <;> simp

theorem ιKneg7_galConj (z : Kneg7) :
    ιKneg7 (galConjKneg7 z) = starRingEnd ℂ (ιKneg7 z) := by
  have hs7_conj : starRingEnd ℂ s7 = -s7 := by simp [s7]
  simp only [ιKneg7, galConjKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    AlgEquiv.coe_mk, Equiv.coe_fn_mk, Rat.cast_add, Rat.cast_neg, map_add, map_mul, map_div₀,
    map_sub, map_one, map_ofNat, map_ratCast, hs7_conj]
  ring

theorem isIntegral_omega_Kneg7 : _root_.IsIntegral ℤ (QuadraticAlgebra.omega : Kneg7) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 2, ?_, ?_⟩
  · have h1 : (Polynomial.X - Polynomial.C 2 : ℤ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    rw [Polynomial.Monic, show Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 : ℤ) =
      Polynomial.X ^ 2 + (-(Polynomial.X - Polynomial.C 2)) by ring]
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr h1)).trans_lt
        (by decide))]
    simp
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hω : (QuadraticAlgebra.omega : Kneg7) ^ 2 = QuadraticAlgebra.omega - 2 := omega_sq_neg7
    change (QuadraticAlgebra.omega : Kneg7) ^ 2 - QuadraticAlgebra.omega + 2 = 0
    linear_combination hω

theorem isIntegral_mk_int_Kneg7 (m n : ℤ) :
    _root_.IsIntegral ℤ (⟨(m : ℚ), (n : ℚ)⟩ : Kneg7) := by
  have heq : (⟨(m : ℚ), (n : ℚ)⟩ : Kneg7) = (m : Kneg7) + (n : Kneg7) * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [heq]
  exact _root_.IsIntegral.add (isIntegral_intCast m)
    (_root_.IsIntegral.mul (isIntegral_intCast n) isIntegral_omega_Kneg7)

private theorem exists_int_coords_Kneg7 (z : 𝓞 Kneg7) :
    ∃ m n : ℤ, (z : Kneg7) = ⟨(m : ℚ), (n : ℚ)⟩ := by
  have hz : _root_.IsIntegral ℤ (z : Kneg7) := z.2
  have htr_int : _root_.IsIntegral ℤ ((z : Kneg7) + galConjKneg7 (z : Kneg7)) :=
    hz.add (isIntegral_int_map galConjKneg7.toRingHom hz)
  have hnm_int : _root_.IsIntegral ℤ ((z : Kneg7) * galConjKneg7 (z : Kneg7)) :=
    hz.mul (isIntegral_int_map galConjKneg7.toRingHom hz)
  have htr_eq : (z : Kneg7) + galConjKneg7 (z : Kneg7) =
      algebraMap ℚ Kneg7 (2 * (z : Kneg7).re + (z : Kneg7).im) := by
    ext
    · change (z : Kneg7).re + ((z : Kneg7).re + (z : Kneg7).im) =
        2 * (z : Kneg7).re + (z : Kneg7).im
      ring
    · change (z : Kneg7).im + (-(z : Kneg7).im) = 0
      ring
  have hnm_eq : (z : Kneg7) * galConjKneg7 (z : Kneg7) =
      algebraMap ℚ Kneg7 ((z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
        2 * (z : Kneg7).im ^ 2) := by
    ext
    · change (z : Kneg7).re * ((z : Kneg7).re + (z : Kneg7).im) +
        (-2) * (z : Kneg7).im * (-(z : Kneg7).im) =
        (z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im + 2 * (z : Kneg7).im ^ 2
      ring
    · change (z : Kneg7).re * (-(z : Kneg7).im) +
        (z : Kneg7).im * ((z : Kneg7).re + (z : Kneg7).im) +
        1 * (z : Kneg7).im * (-(z : Kneg7).im) = 0
      ring
  have htr_Q : _root_.IsIntegral ℤ (2 * (z : Kneg7).re + (z : Kneg7).im) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg7)).mp (htr_eq ▸ htr_int)
  have hnm_Q : _root_.IsIntegral ℤ ((z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
      2 * (z : Kneg7).im ^ 2) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg7)).mp (hnm_eq ▸ hnm_int)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_Q
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnm_Q
  have ha' : (a : ℚ) = 2 * (z : Kneg7).re + (z : Kneg7).im := ha
  have hb' : (b : ℚ) = (z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
      2 * (z : Kneg7).im ^ 2 := hb
  have h7s : 7 * (z : Kneg7).im ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
    push_cast
    linear_combination 4 * hb'.symm - (a + (2 * (z : Kneg7).re + (z : Kneg7).im)) * ha'.symm
  let s : ℚ := (z : Kneg7).im
  have hs_den : s.den = 1 := by
    have hmul : (7 : ℤ) * s.num ^ 2 = (4 * b - a ^ 2) * (s.den : ℤ) ^ 2 := by
      have h1 : (7 : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
        simpa [s, Rat.num_div_den] using h7s
      have hd0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have h2 : (7 : ℚ) * (s.num : ℚ) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) * (s.den : ℚ) ^ 2 := by
        field_simp at h1; linarith
      exact_mod_cast h2
    have hdvdZ : (s.den : ℤ) ^ 2 ∣ 7 * s.num ^ 2 := ⟨4 * b - a ^ 2, by linarith⟩
    have hdvdN : s.den ^ 2 ∣ 7 * s.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (s.den ^ 2) (s.num.natAbs ^ 2) := s.reduced.symm.pow 2 2
    have hdvd7 : s.den ^ 2 ∣ 7 := hcop.dvd_of_dvd_mul_right hdvdN
    have hle7 : s.den ^ 2 ≤ 7 := Nat.le_of_dvd (by norm_num) hdvd7
    have hpos : 0 < s.den := s.den_pos
    have hlt3 : s.den < 3 := by nlinarith
    have : s.den = 1 ∨ s.den = 2 := by omega
    rcases this with h1 | h2
    · exact h1
    · rw [h2] at hdvd7; norm_num at hdvd7
  have hs_eq : (z : Kneg7).im = (s.num : ℚ) := by
    change s = (s.num : ℚ); rw [← Rat.num_div_den s, hs_den]; simp
  let n : ℤ := s.num
  have h4b : a ^ 2 + 7 * n ^ 2 = 4 * b := by
    have h1 : ((a ^ 2 + 7 * n ^ 2 : ℤ) : ℚ) = ((4 * b : ℤ) : ℚ) := by
      push_cast at h7s ⊢
      rw [hs_eq] at h7s
      change (a : ℚ) ^ 2 + 7 * (s.num : ℚ) ^ 2 = 4 * (b : ℚ)
      linarith
    exact_mod_cast h1
  have hpar : 2 ∣ (a - n) := by
    have hmod : (a * a + 7 * (n * n)) % 2 = 0 := by
      have hsq : a * a + 7 * (n * n) = 4 * b := by linarith
      omega
    have ha_sq := Int.mul_emod a a 2
    have hn_sq := Int.mul_emod n n 2
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
      rcases Int.emod_two_eq_zero_or_one n with hn2 | hn2
    · exact ⟨a / 2 - n / 2, by omega⟩
    · rw [ha2] at ha_sq; rw [hn2] at hn_sq; omega
    · rw [ha2] at ha_sq; rw [hn2] at hn_sq; omega
    · exact ⟨a / 2 - n / 2, by omega⟩
  obtain ⟨m, hm⟩ := hpar
  refine ⟨m, n, ?_⟩
  ext
  · change (z : Kneg7).re = (m : ℚ)
    have h1 : (2 : ℚ) * (z : Kneg7).re + (n : ℚ) = (a : ℚ) := by
      rw [← hs_eq]; exact ha'.symm
    have h2 : (a : ℚ) - (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
    linarith
  · exact hs_eq

noncomputable def heegnerBase_Kneg7 : HeegnerBase11 Kneg7 finrank_Kneg7 where
  hdiscr := by rw [discr_Kneg7]; norm_num
  hCl := by
    rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
    exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
      finrank_Kneg7 discr_Kneg7 (by simp)
  ιK := ιKneg7
  galConj := galConjKneg7
  ιK_galConj := ιKneg7_galConj
  hIm_lower y hy := by
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg7 y
    have hn0 : n ≠ 0 := by
      intro h0
      apply hy
      refine ⟨m, Subtype.ext ?_⟩
      change (m : Kneg7) = (y : Kneg7)
      rw [hmn, h0]; ext <;> simp
    have him : (ιKneg7 (y : Kneg7)).im = -(n : ℝ) * (Real.sqrt 7 / 2) := by
      rw [hmn]
      simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast]
      have hs7 : s7 = (Real.sqrt 7 : ℂ) * Complex.I := rfl
      rw [hs7]
      simp [Complex.add_im, Complex.mul_im, Complex.div_ofNat_im]
      ring
    have hpos : (0 : ℝ) < Real.sqrt 7 / 2 :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    rw [him, abs_mul, abs_neg, abs_of_pos hpos]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      exact_mod_cast this
    have hsqrt : (2 : ℝ) < Real.sqrt 7 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  π11 := ⟨⟨3, -2⟩, isIntegral_mk_int_Kneg7 3 (-2)⟩
  π11_bar := ⟨⟨1, 2⟩, isIntegral_mk_int_Kneg7 1 2⟩
  π11_mul_bar := by
    apply Subtype.ext
    change (⟨3, -2⟩ : Kneg7) * ⟨1, 2⟩ = 11
    ext
    · change (3 : ℚ) * 1 + (-2) * (-2) * 2 = 11; norm_num
    · change (3 : ℚ) * 2 + (-2) * 1 + 1 * (-2) * 2 = 0; norm_num
  hπ11_bar_eq := by
    change (⟨1, 2⟩ : Kneg7) = galConjKneg7 ⟨3, -2⟩
    ext
    · change (1 : ℚ) = 3 + (-2); norm_num
    · change (2 : ℚ) = -(-2); norm_num
  hπ11_cop := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    let π : 𝓞 Kneg7 := ⟨⟨3, -2⟩, isIntegral_mk_int_Kneg7 3 (-2)⟩
    let πb : 𝓞 Kneg7 := ⟨⟨1, 2⟩, isIntegral_mk_int_Kneg7 1 2⟩
    refine ⟨(3 - πb) * π, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      3 * πb, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    apply Subtype.ext
    change ((3 : Kneg7) - ⟨1, 2⟩) * ⟨3, -2⟩ + 3 * ⟨1, 2⟩ = 1
    have h3 : (3 : Kneg7) = ⟨3, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 3).symm
    have h1 : (1 : Kneg7) = ⟨1, 0⟩ := rfl
    rw [h3, h1]
    ext
    · change (3 - 1) * 3 + (-2) * (0 - 2) * (-2) + (3 * 1 + (-2) * 0 * 2) = (1 : ℚ); norm_num
    · change (3 - 1) * (-2) + (0 - 2) * 3 + 1 * (0 - 2) * (-2) + (3 * 2 + 0 * 1 + 1 * 0 * 2) =
        (0 : ℚ)
      norm_num
  τ₁ := tauQ
  yK := heegnerPoint omega_sq_neg7
  hyK_C := by
    simp only [heegnerPoint, AddEquiv.cast_apply,
      Affine.Point.cast_some (curve11a2_baseChange_K Kneg7), Affine.Point.map_some,
      point11C_eq_some, Affine.Point.some.injEq]
    have hx : ιKneg7 QuadraticAlgebra.omega = X tauQ := by
      rw [X_tauQ]; simp [ιKneg7]
    have hy : ιKneg7 (4 * QuadraticAlgebra.omega - 4) = Y tauQ := by
      rw [Y_tauQ, map_sub, map_mul, map_ofNat, hx, X_tauQ]
    exact ⟨hx, hy⟩
  hlat_top := by
    ext z; constructor
    · intro hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine ⟨(⟨((-4 * m + n : ℤ) : ℚ), ((-m : ℤ) : ℚ)⟩ : Kneg7),
        ⟨⟨⟨((-4 * m + n : ℤ) : ℚ), ((-m : ℤ) : ℚ)⟩, isIntegral_mk_int_Kneg7 _ _⟩, rfl⟩, ?_⟩
      simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tauQ]
      push_cast; ring
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 y
      refine PeriodPair.mem_lattice.mpr ⟨-b, a - 4 * b, ?_⟩
      change _ = ιKneg7 (y : Kneg7)
      rw [hab]
      simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tauQ]
      push_cast; ring
  hlat_bot := by
    let π : 𝓞 Kneg7 := ⟨⟨3, -2⟩, isIntegral_mk_int_Kneg7 3 (-2)⟩
    ext z; constructor
    · intro hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      let c : 𝓞 Kneg7 := ⟨⟨(n : ℚ), ((2 * n - m : ℤ) : ℚ)⟩, isIntegral_mk_int_Kneg7 _ _⟩
      refine ⟨(π * c : 𝓞 Kneg7), ⟨π * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
      have hpc : ((π * c : 𝓞 Kneg7) : Kneg7) =
          ⟨((11 * n - 4 * m : ℤ) : ℚ), ((-m : ℤ) : ℚ)⟩ := by
        change (⟨3, -2⟩ : Kneg7) * ⟨(n : ℚ), ((2 * n - m : ℤ) : ℚ)⟩ = _
        ext
        · change (3 : ℚ) * n + (-2) * (-2) * (2 * n - m : ℤ) = (11 * n - 4 * m : ℤ)
          push_cast; ring
        · change (3 : ℚ) * (2 * n - m : ℤ) + (-2) * n + 1 * (-2) * (2 * n - m : ℤ) = (-m : ℤ)
          push_cast; ring
      change ιKneg7 ((π * c : 𝓞 Kneg7) : Kneg7) = _
      rw [hpc]
      simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂, coe_tauQ]
      push_cast; ring
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
      obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 c
      refine PeriodPair.mem_lattice.mpr ⟨2 * a - b, a, ?_⟩
      have hpc : ((π * c : 𝓞 Kneg7) : Kneg7) =
          ⟨((3 * a + 4 * b : ℤ) : ℚ), ((-2 * a + b : ℤ) : ℚ)⟩ := by
        change (⟨3, -2⟩ : Kneg7) * (c : Kneg7) = _
        rw [hab]
        ext
        · change (3 : ℚ) * a + (-2) * (-2) * b = (3 * a + 4 * b : ℤ); push_cast; ring
        · change (3 : ℚ) * b + (-2) * a + 1 * (-2) * b = (-2 * a + b : ℤ); push_cast; ring
      change _ = ιKneg7 ((π * c : 𝓞 Kneg7) : Kneg7)
      rw [hpc]
      simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂, coe_tauQ]
      push_cast; ring
  hconj_τ₁ := by
    classical
    apply eq_sub_of_add_eq
    rw [point11C_negConj_int, point11C_eq_some, Affine.Point.map_some, T11_eq_some]
    have hs7_conj : starRingEnd ℂ s7 = -s7 := by simp [s7]
    have hXne : (starRingEnd ℂ) (X tauQ) ≠ X tauQ := by
      rw [X_tauQ]
      intro h
      have him := congrArg Complex.im h
      simp only [map_div₀, map_sub, map_one, map_ofNat, hs7_conj, sub_neg_eq_add,
        Complex.div_ofNat_im, Complex.add_im, Complex.sub_im, Complex.one_im, s7_im] at him
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
    have hxC : (starRingEnd ℂ) (X tauQ) = (1 + s7) / 2 := by
      rw [X_tauQ]; simp only [map_div₀, map_sub, map_one, map_ofNat, hs7_conj]; ring
    have hyC : (starRingEnd ℂ) (Y tauQ) = -2 + 2 * s7 := by
      rw [XY_tauQ.2]; simp only [map_sub, map_neg, map_mul, map_ofNat, hs7_conj]; ring
    have hsl : (curve11a2⁄ℂ).toAffine.slope ((starRingEnd ℂ) (X tauQ)) (X tauQ)
        ((starRingEnd ℂ) (Y tauQ)) (Y tauQ) = 4 := by
      rw [Affine.slope_of_X_ne hXne, hxC, hyC, X_tauQ, XY_tauQ.2]
      have hs70 : s7 ≠ 0 := by intro h; have := s7_sq; rw [h] at this; norm_num at this
      field_simp [hs70]; ring
    have ha1 : (curve11a2⁄ℂ).toAffine.a₁ = 0 := by simp [curve11a2]
    have ha2 : (curve11a2⁄ℂ).toAffine.a₂ = -1 := by simp [curve11a2]
    have ha3 : (curve11a2⁄ℂ).toAffine.a₃ = 1 := by simp [curve11a2]
    have htoInt : ∀ z : ℂ, (starRingEnd ℂ).toIntAlgHom z = starRingEnd ℂ z := fun _ => rfl
    refine (Affine.Point.add_of_X_ne (W := (curve11a2⁄ℂ).toAffine) hXne).trans ?_
    exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr
      ⟨by
        rw [htoInt, Affine.addX, hsl, hxC, X_tauQ, ha1, ha2]; ring,
       by
        rw [htoInt, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hsl, hxC, hyC, X_tauQ,
          ha1, ha2, ha3]
        ring⟩
  hyK_int :=
    ⟨QuadraticAlgebra.omega, 4 * QuadraticAlgebra.omega - 4, nonsingular_heegner_neg7 omega_sq_neg7,
      rfl, isIntegral_omega_Kneg7, by
        have h4 : _root_.IsIntegral ℤ (4 : Kneg7) := by
          simpa using isIntegral_intCast (R := ℤ) (B := Kneg7) 4
        exact _root_.IsIntegral.sub (_root_.IsIntegral.mul h4 isIntegral_omega_Kneg7) h4⟩

/-! ### 7.2 Concrete Heegner base for `Kneg2 = ℚ(√−2)` -/

noncomputable def s2C : ℂ := Complex.I * (Real.sqrt 2 : ℂ)

private theorem s2C_sq : s2C ^ 2 = -2 := by
  simp only [s2C, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

noncomputable def ιKneg2 : Kneg2 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * s2C
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * s2C = 1
    norm_num
  map_mul' z w := by
    change ((z.re * w.re + (-2) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 0 * z.im * w.im : ℚ) : ℂ) * s2C =
      ((z.re : ℂ) + (z.im : ℂ) * s2C) * ((w.re : ℂ) + (w.im : ℂ) * s2C)
    push_cast
    linear_combination -(z.im : ℂ) * (w.im : ℂ) * s2C_sq
  map_zero' := by simp
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * s2C = _
    push_cast; ring

def galConjKneg2 : Kneg2 ≃ₐ[ℚ] Kneg2 where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := by
    ext
    · change z.re * w.re + (-2) * z.im * w.im = z.re * w.re + (-2) * (-z.im) * (-w.im); ring
    · change -(z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
        z.re * (-w.im) + (-z.im) * w.re + 0 * (-z.im) * (-w.im); ring
  map_add' z w := by ext <;> simp; ring
  commutes' r := by ext <;> simp

theorem ιKneg2_galConj (z : Kneg2) :
    ιKneg2 (galConjKneg2 z) = starRingEnd ℂ (ιKneg2 z) := by
  have hs2_conj : starRingEnd ℂ s2C = -s2C := by simp [s2C]
  simp only [ιKneg2, galConjKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    AlgEquiv.coe_mk, Equiv.coe_fn_mk, Rat.cast_neg, map_add, map_mul, map_ratCast, hs2_conj]
  ring

private theorem isIntegral_omega_Kneg2 : _root_.IsIntegral ℤ (QuadraticAlgebra.omega : Kneg2) := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C 2, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_C_le).trans_lt (by decide))]
    simp
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hω : (QuadraticAlgebra.omega : Kneg2) ^ 2 = -2 := omega_sq_neg2
    change (QuadraticAlgebra.omega : Kneg2) ^ 2 + 2 = 0
    linear_combination hω

theorem isIntegral_mk_int_Kneg2 (m n : ℤ) :
    _root_.IsIntegral ℤ (⟨(m : ℚ), (n : ℚ)⟩ : Kneg2) := by
  have heq : (⟨(m : ℚ), (n : ℚ)⟩ : Kneg2) = (m : Kneg2) + (n : Kneg2) * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [heq]
  exact _root_.IsIntegral.add (isIntegral_intCast m)
    (_root_.IsIntegral.mul (isIntegral_intCast n) isIntegral_omega_Kneg2)

private theorem exists_int_coords_Kneg2 (z : 𝓞 Kneg2) :
    ∃ m n : ℤ, (z : Kneg2) = ⟨(m : ℚ), (n : ℚ)⟩ := by
  have hz : _root_.IsIntegral ℤ (z : Kneg2) := z.2
  have htr_int : _root_.IsIntegral ℤ ((z : Kneg2) + galConjKneg2 (z : Kneg2)) :=
    hz.add (isIntegral_int_map galConjKneg2.toRingHom hz)
  have hnm_int : _root_.IsIntegral ℤ ((z : Kneg2) * galConjKneg2 (z : Kneg2)) :=
    hz.mul (isIntegral_int_map galConjKneg2.toRingHom hz)
  have htr_eq : (z : Kneg2) + galConjKneg2 (z : Kneg2) =
      algebraMap ℚ Kneg2 (2 * (z : Kneg2).re) := by
    ext
    · change (z : Kneg2).re + (z : Kneg2).re = 2 * (z : Kneg2).re; ring
    · change (z : Kneg2).im + (-(z : Kneg2).im) = 0; ring
  have hnm_eq : (z : Kneg2) * galConjKneg2 (z : Kneg2) =
      algebraMap ℚ Kneg2 ((z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2) := by
    ext
    · change (z : Kneg2).re * (z : Kneg2).re + (-2) * (z : Kneg2).im * (-(z : Kneg2).im) =
        (z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2
      ring
    · change (z : Kneg2).re * (-(z : Kneg2).im) + (z : Kneg2).im * (z : Kneg2).re +
        0 * (z : Kneg2).im * (-(z : Kneg2).im) = 0
      ring
  have htr_Q : _root_.IsIntegral ℤ (2 * (z : Kneg2).re) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg2)).mp (htr_eq ▸ htr_int)
  have hnm_Q : _root_.IsIntegral ℤ ((z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg2)).mp (hnm_eq ▸ hnm_int)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_Q
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnm_Q
  have ha' : (a : ℚ) = 2 * (z : Kneg2).re := ha
  have hb' : (b : ℚ) = (z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2 := hb
  have h2s : 2 * (2 * (z : Kneg2).im) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
    push_cast; linear_combination 4 * hb'.symm - (a + 2 * (z : Kneg2).re) * ha'.symm
  let t : ℚ := 2 * (z : Kneg2).im
  have ht_den : t.den = 1 := by
    have hmul : (2 : ℤ) * t.num ^ 2 = (4 * b - a ^ 2) * (t.den : ℤ) ^ 2 := by
      have h1 : (2 : ℚ) * ((t.num : ℚ) / (t.den : ℚ)) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
        simpa [t, Rat.num_div_den] using h2s
      have hd0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
      have h2 : (2 : ℚ) * (t.num : ℚ) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) * (t.den : ℚ) ^ 2 := by
        field_simp at h1; linarith
      exact_mod_cast h2
    have hdvdZ : (t.den : ℤ) ^ 2 ∣ 2 * t.num ^ 2 := ⟨4 * b - a ^ 2, by linarith⟩
    have hdvdN : t.den ^ 2 ∣ 2 * t.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (t.den ^ 2) (t.num.natAbs ^ 2) := t.reduced.symm.pow 2 2
    have hdvd2 : t.den ^ 2 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvdN
    have hle2 : t.den ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    have hpos : 0 < t.den := t.den_pos
    nlinarith
  let v : ℤ := t.num
  have hv_eq : 2 * (z : Kneg2).im = (v : ℚ) := by
    change t = (t.num : ℚ); rw [← Rat.num_div_den t, ht_den]; simp
  have h4b : a ^ 2 + 2 * v ^ 2 = 4 * b := by
    have h1 : ((a ^ 2 + 2 * v ^ 2 : ℤ) : ℚ) = ((4 * b : ℤ) : ℚ) := by
      push_cast at h2s ⊢
      rw [hv_eq] at h2s
      change (a : ℚ) ^ 2 + 2 * (t.num : ℚ) ^ 2 = 4 * (b : ℚ)
      linarith
    exact_mod_cast h1
  have ha_even : 2 ∣ a := by
    have ha_sq := Int.mul_emod a a 2
    have hmod : (a * a) % 2 = 0 := by
      have : a * a = 2 * (2 * b - v ^ 2) := by linarith
      omega
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
    · exact ⟨a / 2, by omega⟩
    · rw [ha2] at ha_sq; omega
  obtain ⟨m, rfl⟩ := ha_even
  have hv_even : 2 ∣ v := by
    have hv_sq := Int.mul_emod v v 2
    have hmod : (v * v) % 2 = 0 := by
      have : v * v = 2 * (b - m ^ 2) := by linarith
      omega
    rcases Int.emod_two_eq_zero_or_one v with hv0 | hv1
    · exact ⟨v / 2, by omega⟩
    · rw [hv1] at hv_sq; omega
  obtain ⟨n, hn⟩ := hv_even
  refine ⟨m, n, ?_⟩
  ext
  · change (z : Kneg2).re = (m : ℚ)
    have : (2 : ℚ) * (z : Kneg2).re = ((2 * m : ℤ) : ℚ) := ha'.symm
    push_cast at this; linarith
  · change (z : Kneg2).im = (n : ℚ)
    have : (2 : ℚ) * (z : Kneg2).im = ((2 * n : ℤ) : ℚ) := by rw [hv_eq, hn]
    push_cast at this; linarith

noncomputable def heegnerBase_Kneg2 : HeegnerBase11 Kneg2 finrank_Kneg2 where
  hdiscr := by rw [discr_Kneg2]; norm_num
  hCl := by
    rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
    exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
      finrank_Kneg2 discr_Kneg2 (by simp)
  ιK := ιKneg2
  galConj := galConjKneg2
  ιK_galConj := ιKneg2_galConj
  hIm_lower y hy := by
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg2 y
    have hn0 : n ≠ 0 := by
      intro h0
      apply hy
      refine ⟨m, Subtype.ext ?_⟩
      change (m : Kneg2) = (y : Kneg2)
      rw [hmn, h0]; ext <;> simp
    have him : (ιKneg2 (y : Kneg2)).im = (n : ℝ) * Real.sqrt 2 := by
      rw [hmn]
      simp [ιKneg2, s2C]
    rw [him, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      exact_mod_cast this
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  π11 := ⟨⟨-3, 1⟩, isIntegral_mk_int_Kneg2 (-3) 1⟩
  π11_bar := ⟨⟨-3, -1⟩, isIntegral_mk_int_Kneg2 (-3) (-1)⟩
  π11_mul_bar := by
    apply Subtype.ext
    change (⟨-3, 1⟩ : Kneg2) * ⟨-3, -1⟩ = 11
    ext
    · change (-3 : ℚ) * (-3) + (-2) * 1 * (-1) = 11; norm_num
    · change (-3 : ℚ) * (-1) + 1 * (-3) + 0 * 1 * (-1) = 0; norm_num
  hπ11_bar_eq := by
    change (⟨-3, -1⟩ : Kneg2) = galConjKneg2 ⟨-3, 1⟩
    ext <;> simp [galConjKneg2]
  hπ11_cop := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    let π : 𝓞 Kneg2 := ⟨⟨-3, 1⟩, isIntegral_mk_int_Kneg2 (-3) 1⟩
    let πb : 𝓞 Kneg2 := ⟨⟨-3, -1⟩, isIntegral_mk_int_Kneg2 (-3) (-1)⟩
    refine ⟨(-2 - πb) * π, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      (-2) * πb, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    apply Subtype.ext
    change ((-2 : Kneg2) - ⟨-3, -1⟩) * ⟨-3, 1⟩ + (-2) * ⟨-3, -1⟩ = 1
    have h2 : (-2 : Kneg2) = ⟨-2, 0⟩ := by
      rw [← map_ofNat (algebraMap ℚ Kneg2) 2, ← map_neg]; rfl
    have h1 : (1 : Kneg2) = ⟨1, 0⟩ := rfl
    rw [h2, h1]
    ext
    · change (-2 - (-3)) * (-3) + (-2) * (0 - (-1)) * 1 + ((-2) * (-3) + (-2) * 0 * (-1)) =
        (1 : ℚ)
      norm_num
    · change (-2 - (-3)) * 1 + (0 - (-1)) * (-3) + 0 * (0 - (-1)) * 1 +
        ((-2) * (-1) + 0 * (-3) + 0 * 0 * (-1)) = (0 : ℚ)
      norm_num
  τ₁ := tauQNeg8
  yK := heegnerPointNeg8 omega_sq_neg2
  hyK_C := by
    simp only [heegnerPointNeg8, AddEquiv.cast_apply,
      Affine.Point.cast_some (curve11a2_baseChange_K Kneg2), Affine.Point.map_some,
      point11C_eq_some, Affine.Point.some.injEq]
    have hω : ιKneg2 QuadraticAlgebra.omega = s2C := by
      change ((0 : ℚ) : ℂ) + ((1 : ℚ) : ℂ) * s2C = s2C; simp
    have hx : ιKneg2 (-3 + QuadraticAlgebra.omega) = X tauQNeg8 := by
      rw [X_tauQNeg8, map_add, map_neg, map_ofNat, hω]; rfl
    have hy : ιKneg2 (3 + 3 * QuadraticAlgebra.omega) = Y tauQNeg8 := by
      rw [Y_tauQNeg8, map_add, map_mul, map_ofNat, hω]; simp only [s2C]; ring
    exact ⟨hx, hy⟩
  hlat_top := by
    ext z; constructor
    · intro hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine ⟨(⟨((n - 3 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
        ⟨⟨⟨((n - 3 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
      simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul,
        coe_tauQNeg8, s2C]
      push_cast; ring
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
      refine PeriodPair.mem_lattice.mpr ⟨b, a + 3 * b, ?_⟩
      change _ = ιKneg2 (y : Kneg2)
      rw [hab]
      simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul,
        coe_tauQNeg8, s2C]
      push_cast; ring
  hlat_bot := by
    let π : 𝓞 Kneg2 := ⟨⟨-3, 1⟩, isIntegral_mk_int_Kneg2 (-3) 1⟩
    ext z; constructor
    · intro hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      let c : 𝓞 Kneg2 := ⟨⟨((m - 3 * n : ℤ) : ℚ), ((-n : ℤ) : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩
      refine ⟨(π * c : 𝓞 Kneg2), ⟨π * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
      have hpc : ((π * c : 𝓞 Kneg2) : Kneg2) =
          ⟨((11 * n - 3 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
        change (⟨-3, 1⟩ : Kneg2) * ⟨((m - 3 * n : ℤ) : ℚ), ((-n : ℤ) : ℚ)⟩ = _
        ext
        · change (-3 : ℚ) * (m - 3 * n : ℤ) + (-2) * 1 * (-n : ℤ) = (11 * n - 3 * m : ℤ)
          push_cast; ring
        · change (-3 : ℚ) * (-n : ℤ) + 1 * (m - 3 * n : ℤ) + 0 * 1 * (-n : ℤ) = (m : ℤ)
          push_cast; ring
      change ιKneg2 ((π * c : 𝓞 Kneg2) : Kneg2) = _
      rw [hpc]
      simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂, coe_tauQNeg8, s2C]
      push_cast; ring
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
      obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
      refine PeriodPair.mem_lattice.mpr ⟨a - 3 * b, -b, ?_⟩
      have hpc : ((π * c : 𝓞 Kneg2) : Kneg2) =
          ⟨((-3 * a - 2 * b : ℤ) : ℚ), ((a - 3 * b : ℤ) : ℚ)⟩ := by
        change (⟨-3, 1⟩ : Kneg2) * (c : Kneg2) = _
        rw [hab]
        ext
        · change (-3 : ℚ) * a + (-2) * 1 * b = (-3 * a - 2 * b : ℤ); push_cast; ring
        · change (-3 : ℚ) * b + 1 * a + 0 * 1 * b = (a - 3 * b : ℤ); push_cast; ring
      change _ = ιKneg2 ((π * c : 𝓞 Kneg2) : Kneg2)
      rw [hpc]
      simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
        PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂, coe_tauQNeg8, s2C]
      push_cast; ring
  hconj_τ₁ := by
    classical
    apply eq_sub_of_add_eq
    rw [point11C_negConj_int, point11C_eq_some, Affine.Point.map_some, T11_eq_some]
    have hs2_conj : starRingEnd ℂ s2C = -s2C := by simp [s2C]
    have hs20 : s2C ≠ 0 := by intro h; have := s2C_sq; rw [h] at this; norm_num at this
    have hXne : (starRingEnd ℂ) (X tauQNeg8) ≠ X tauQNeg8 := by
      rw [X_tauQNeg8]
      change (starRingEnd ℂ) (-3 + s2C) ≠ -3 + s2C
      rw [map_add, map_neg, map_ofNat, hs2_conj]
      intro h
      apply hs20
      have h2 : (2 : ℂ) * s2C = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hXneg8 : X tauQNeg8 = -3 + s2C := X_tauQNeg8
    have hYneg8 : Y tauQNeg8 = 3 + 3 * s2C := by rw [Y_tauQNeg8]; simp only [s2C]; ring
    have hxC : (starRingEnd ℂ) (X tauQNeg8) = -3 - s2C := by
      rw [hXneg8]; simp only [map_add, map_neg, map_ofNat, hs2_conj]; ring
    have hyC : (starRingEnd ℂ) (Y tauQNeg8) = 3 - 3 * s2C := by
      rw [hYneg8]; simp only [map_add, map_mul, map_ofNat, hs2_conj]; ring
    have hsl : (curve11a2⁄ℂ).toAffine.slope ((starRingEnd ℂ) (X tauQNeg8)) (X tauQNeg8)
        ((starRingEnd ℂ) (Y tauQNeg8)) (Y tauQNeg8) = 3 := by
      rw [Affine.slope_of_X_ne hXne, hxC, hyC, hXneg8, hYneg8]
      have hden : (-3 - s2C) - (-3 + s2C) ≠ 0 := by
        intro h; apply hs20; linear_combination -h / 2
      rw [div_eq_iff hden]; ring
    have ha1 : (curve11a2⁄ℂ).toAffine.a₁ = 0 := by simp [curve11a2]
    have ha2 : (curve11a2⁄ℂ).toAffine.a₂ = -1 := by simp [curve11a2]
    have ha3 : (curve11a2⁄ℂ).toAffine.a₃ = 1 := by simp [curve11a2]
    have htoInt : ∀ z : ℂ, (starRingEnd ℂ).toIntAlgHom z = starRingEnd ℂ z := fun _ => rfl
    refine (Affine.Point.add_of_X_ne (W := (curve11a2⁄ℂ).toAffine) hXne).trans ?_
    exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr
      ⟨by
        rw [htoInt, Affine.addX, hsl, hxC, hXneg8, ha1, ha2]; ring,
       by
        rw [htoInt, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hsl, hxC, hyC, hXneg8,
          ha1, ha2, ha3]
        ring⟩
  hyK_int :=
    ⟨-3 + QuadraticAlgebra.omega, 3 + 3 * QuadraticAlgebra.omega,
      nonsingular_heegner_neg8 omega_sq_neg2, rfl, by
        have h3 : _root_.IsIntegral ℤ (3 : Kneg2) := by
          simpa using isIntegral_intCast (R := ℤ) (B := Kneg2) 3
        exact _root_.IsIntegral.add (_root_.IsIntegral.neg h3) isIntegral_omega_Kneg2, by
        have h3 : _root_.IsIntegral ℤ (3 : Kneg2) := by
          simpa using isIntegral_intCast (R := ℤ) (B := Kneg2) 3
        exact _root_.IsIntegral.add h3 (_root_.IsIntegral.mul h3 isIntegral_omega_Kneg2)⟩

/-! ### 7.3 Exported Ring-Class Heegner Systems and Unconditional Headline Theorems -/

/-- Unconditional ring-class Heegner point system for `11a1` over `K = ℚ(√−7)` with
`y_K = (ω, 4ω − 4)`. -/
noncomputable def heegnerPoints_11a1_Kneg7 (σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg7 (by rw [discr_Kneg7]; norm_num) σ₀ (curve11a2⁄ℚ) p
      badPrimes11 hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 (-1)
      (heegnerPoint omega_sq_neg7) :=
  mkRingClassHeegnerPoints heegnerBase_Kneg7 σ₀ p

/-- Unconditional ring-class Heegner point system for `11a1` over `K = ℚ(√−2)` with
`y_K = (−3 + √−2, 3 + 3√−2)`. -/
noncomputable def heegnerPoints_11a1_Kneg2 (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg2 (by rw [discr_Kneg2]; norm_num) σ₀ (curve11a2⁄ℚ) p
      badPrimes11 hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 (-1)
      (heegnerPointNeg8 omega_sq_neg2) :=
  mkRingClassHeegnerPoints heegnerBase_Kneg2 σ₀ p

/-- **Generic unconditional Kolyvagin theorem for `11a1` over `ℚ(√−7)`**: for any odd prime
`p ≠ 5, 11` inert in `ℚ(√−7)` such that `y_K = (ω, 4ω − 4) ∉ p · 11a1(ℚ(√−7))`, we have
`rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[p] = 0`. -/
theorem kolyvagin_11a1_Kneg7_unconditional {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) (hjac : jacobiSym (NumberField.discr Kneg7) p = -1)
    (h5 : ∀ Q : ((curve11a2⁄ℚ)⁄Kneg7).toAffine.Point, p • Q ≠ heegnerPoint omega_sq_neg7) :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ :=
  let σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_11a1_of_heegnerPoints finrank_Kneg7 (by rw [discr_Kneg7]; norm_num)
    (by rw [discr_Kneg7]; norm_num) σ₀ hp2 hp5 hp11 hjac finite_badPrimes11
    (heegnerPoints_11a1_Kneg7 σ₀ p) h5

/-- **Generic unconditional Kolyvagin theorem for `11a1` over `ℚ(√−2)`**: for any odd prime
`p ≠ 5, 11` inert in `ℚ(√−2)` such that `y_K = (−3 + √−2, 3 + 3√−2) ∉ p · 11a1(ℚ(√−2))`, we have
`rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[p] = 0`. -/
theorem kolyvagin_11a1_Kneg2_unconditional {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) (hjac : jacobiSym (NumberField.discr Kneg2) p = -1)
    (h5 : ∀ Q : ((curve11a2⁄ℚ)⁄Kneg2).toAffine.Point, p • Q ≠ heegnerPointNeg8 omega_sq_neg2) :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ :=
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_11a1_of_heegnerPoints finrank_Kneg2 (by rw [discr_Kneg2]; norm_num)
    (by rw [discr_Kneg2]; norm_num) σ₀ hp2 hp5 hp11 hjac finite_badPrimes11
    (heegnerPoints_11a1_Kneg2 σ₀ p) h5

/-- **Completely unconditional**: `rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[3] = 0`. -/
theorem sha_11a1_three_eq_bot :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha 3 = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  exact sha_11a1_three_eq_bot_of_heegnerPoints σ₀ finite_badPrimes11
    (heegnerPoints_11a1_Kneg7 σ₀ 3)

/-- **Completely unconditional**: `rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[7] = 0`. -/
theorem sha_11a1_seven_eq_bot :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha 7 = ⊥ := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  exact sha_11a1_seven_eq_bot_of_heegnerPoints σ₀ finite_badPrimes11
    (heegnerPoints_11a1_Kneg2 σ₀ 7)

/-- **Completely unconditional**: `rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[13] = 0`. -/
theorem sha_11a1_thirteen_eq_bot :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha 13 = ⊥ := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  let σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  exact sha_11a1_thirteen_eq_bot_of_heegnerPoints σ₀ finite_badPrimes11
    (heegnerPoints_11a1_Kneg7 σ₀ 13)

/-- **Completely unconditional**: `rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[17] = 0`. -/
theorem sha_11a1_seventeen_eq_bot :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha 17 = ⊥ := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  exact sha_11a1_seventeen_eq_bot_of_heegnerPoints σ₀ finite_badPrimes11
    (heegnerPoints_11a1_Kneg7 σ₀ 17)

/-- **Completely unconditional**: `rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[19] = 0`. -/
theorem sha_11a1_nineteen_eq_bot :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha 19 = ⊥ := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  let σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  exact sha_11a1_nineteen_eq_bot_of_heegnerPoints σ₀ finite_badPrimes11
    (heegnerPoints_11a1_Kneg7 σ₀ 19)

end Concrete11a1Unconditional

end TauTrack.Heegner.Level11HeegnerSystem
