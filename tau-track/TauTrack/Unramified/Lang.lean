module

public import TauTrack.Unramified.Approximation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.FiniteExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauTrack.Unramified.Approximation
import Aesop.Constants
import Aesop.Exception
import Aesop.Forward.State.ApplyGoalDiff
import Aesop.Forward.State.Initial
import Aesop.Script.OptimizeSyntax
import Aesop.Script.StructureDynamic
import Aesop.Script.StructureStatic
import Aesop.Script.UScriptToSScript
import Aesop.Script.Util
import Aesop.Search.Expansion.Basic
import Aesop.Search.Expansion.Simp
import Aesop.Search.Queue
import Aesop.Tree.Free
import Aesop.Tree.Stats
import Aesop.Util.EqualUpToIds
import Aesop.Util.Tactic
import Aesop.Util.Tactic.Unfold
import Aesop.Util.UnionFind
import Batteries.Control.ForInStep.Lemmas
import Batteries.Control.Lemmas
import Batteries.Data.List.Count
import Batteries.Data.UInt
import Batteries.Lean.HashSet
import Batteries.Lean.Meta.DiscrTree
import Batteries.Lean.PersistentHashSet
import ImportGraph.Lean.Environment
import ImportGraph.Lean.List
import ImportGraph.Lean.PHashSet
import ImportGraph.Lean.Syntax
import ImportGraph.Util.Modules
import ImportGraph.WorkspaceModel.Summary.Cache
import Mathlib.Algebra.Algebra.Subalgebra.Rank
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Basic.Real.Embedding
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Archimedean
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.MoveAdd
import Mathlib.Tactic.Ring.NamePolyVars
import Mathlib.Tactic.Ring.NamePowerVars
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.Group.Equiv.Pi
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.GroupAction.Equiv
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LocalizedModule.Lift
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Ring.TwoPowMulThreePow
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Derivative
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Torsion
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.Adjoin.Mobius
import TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Kummer.Character
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.PurelyInseparable.Embedding
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.FieldTheory.PurelyInseparable.PowerBasis
import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.RatFunc.FixedField
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Fin.Tuple
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.IntegralClosure.LinearSeparation
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.PurelyInseparable
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Expand
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Subsemiring.SpanSingleton
import TauCeti.RingTheory.Support.Basic
import TauCeti.RingTheory.TensorProduct.IsIntegral
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.EqMod
import TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Polynomial.Weighted
import TauCeti.RingTheory.Valuation.RootMonic
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
import TauCeti.RingTheory.Valuation.ValueGroupTransport
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Discrete

/-!
# Norm-zero points of an elliptic curve over a finite extension of a finite field

Let `C` be an elliptic curve over a finite field `F` with `q` elements, `k / F` a finite extension
of degree `n` and `π` the `q`-power map on `C(k)`. A point `a ∈ C(k)` with
`a + π a + ⋯ + π^(n-1) a = 0` is of the form `π c - c` with `c ∈ C(k)`.

Over an algebraic closure `Ω` of `k` the endomorphism `1 - π` is a nonzero isogeny, hence onto on
`C(Ω)` (Lang's theorem, here `TauCeti.Isogeny.Hom.pointMap_surjective`): `a = π c - c` with
`c ∈ C(Ω)`. Then `π^n c - c` is the norm of `a`, which is zero, so that `c` is fixed by `π^n` and
therefore lies in `C(k)`.

## Main result

* `TauTrack.Unramified.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero`.
-/

@[expose] public section

namespace TauTrack.Unramified

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny TauCeti.Isogeny.Hom

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
  [DecidableEq k]

/-- **Norm-zero points over a finite extension of a finite field.** For an elliptic curve `C`
over a finite field `F` and a finite extension `k / F` of degree `n`, a point `a` of `C(k)` whose
norm `∑ i < n, π^i a` under the `q`-power map `π` vanishes is `π c - c` for some `c ∈ C(k)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero (C : WeierstrassCurve.Affine F)
    [C.IsElliptic] {a : (C⁄k).toAffine.Point}
    (hN : cyclicNorm (Point.map (W' := C) (FiniteField.frobeniusAlgHom F k))
      (Module.finrank F k) a = 0) :
    ∃ c : (C⁄k).toAffine.Point, a = Point.map (W' := C) (FiniteField.frobeniusAlgHom F k) c - c := by
  classical
  set n := Module.finrank F k with hn
  let Ω := AlgebraicClosure k
  set ι : (C⁄k).toAffine.Point →+ (C⁄Ω).toAffine.Point :=
    Point.map (W' := C) (IsScalarTower.toAlgHom F k Ω) with hι
  have hιinj : Function.Injective ι := Point.map_injective _
  set πk : (C⁄k).toAffine.Point →+ (C⁄k).toAffine.Point :=
    Point.map (W' := C) (FiniteField.frobeniusAlgHom F k) with hπk
  set πΩ : (C⁄Ω).toAffine.Point →+ (C⁄Ω).toAffine.Point :=
    Point.map (W' := C) (FiniteField.frobeniusAlgHom F Ω) with hπΩ
  have hcomm : ∀ P, ι (πk P) = πΩ (ι P) := by
    intro P
    rw [hι, hπk, hπΩ, Point.map_map, Point.map_map]
    congr 1
    ext x
    simp
  have hcommi : ∀ (i : ℕ) P, ι ((πk^[i]) P) = (πΩ^[i]) (ι P) := by
    intro i
    induction i with
    | zero => intro P; rfl
    | succ i ih => intro P; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hcomm, ih]
  set Φ : Hom (C⁄Ω).toAffine (C⁄Ω).toAffine := ofIsogeny (baseChangeFrobenius Ω C) with hΦ
  have hΦpt : ∀ P, Φ.pointMap P = πΩ P := pointMap_ofIsogeny_baseChangeFrobenius (K := Ω) C
  have hne : (1 : Hom (C⁄Ω).toAffine (C⁄Ω).toAffine) - Φ ≠ 0 := by
    have h := one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero (K := Ω) C 1 one_pos
    rwa [pow_one] at h
  obtain ⟨c', hc'⟩ := pointMap_surjective hne (-ι a)
  have hc'' : ι a = πΩ c' - c' := by
    rw [sub_pointMap, hΦpt] at hc'
    have h1 : (1 : Hom (C⁄Ω).toAffine (C⁄Ω).toAffine).pointMap c' = c' := id_pointMap c'
    rw [h1] at hc'
    rw [← neg_sub, hc', neg_neg]
  -- `c'` is fixed by the `n`-th power of Frobenius
  have hfix : (πΩ^[n]) c' = c' := by
    have h1 : cyclicNorm πΩ n (ι a) = 0 := by
      have h2 : cyclicNorm πΩ n (ι a) = ι (cyclicNorm πk n a) := by
        rw [cyclicNorm, cyclicNorm, map_sum]
        exact Finset.sum_congr rfl fun i _ => (hcommi i a).symm
      rw [h2, hN, map_zero]
    rw [hc'', cyclicNorm_map_sub_self, sub_eq_zero] at h1
    exact h1
  have hfix' : (Φ ^ Module.finrank F k).pointMap c' = c' := by
    rw [pow_pointMap, show Φ.pointMap = πΩ from funext hΦpt]
    exact hfix
  obtain ⟨c, rfl⟩ :=
    (pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff_mem_range_map (E := k) (K := Ω) C
      c').1 hfix'
  refine ⟨c, hιinj ?_⟩
  rw [_root_.map_sub, hcomm]
  exact hc''

end TauTrack.Unramified
