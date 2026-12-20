/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Map.DegreeOne
public import TauTrack.BSDBridge.LocalApprox
public import TauTrack.BSDBridge.Statements
public import TauTrack.Unramified.H1Torsion
import all Mathlib.Algebra.Algebra.Equiv
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Algebra.GroupWithZero.Action.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.CategoryTheory.ConcreteCategory.Basic
import all Mathlib.FieldTheory.AbsoluteGaloisGroup
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all Mathlib.FieldTheory.IsAlgClosed.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.Logic.Function.Defs
import all Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import all Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import all Mathlib.Order.Defs.Unbundled
import all Mathlib.RepresentationTheory.Continuous.TopRep
import all Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import all Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Defs.Basic
import all Mathlib.Topology.Order
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Order.Archimedean.Class
import Mathlib.CategoryTheory.Bicategory.Free
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.Data.PNat.Prime
import Mathlib.Data.Seq.Computation
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.GroupTheory.Commensurable
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Corecursion
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.DuplicateDecls
import Mathlib.Tactic.Explode.Datatypes
import Mathlib.Tactic.ITauto
import Mathlib.Tactic.Inclusion.Core.Extensions
import Mathlib.Tactic.Inclusion.Core.ToSet
import Mathlib.Tactic.Inclusion.Core.Types
import Mathlib.Tactic.ProdAssoc
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Simproc.IsIndecomposable
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Path
import TauCeti.Algebra.Colimit.DirectLimit
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Tower
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.NumberTheory.Padics.InverseLimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.PadicInt
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.FreeRing
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Perfection
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Basic
import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.DirectLimit
import all Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Algebra.Module.Injective.SelfInjective
import TauCeti.Algebra.Module.Torsion.TateModule
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.Topology.Algebra.Star.Completion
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
import Batteries.Data.Fin.Fold
import Batteries.Data.List.Count
import Batteries.Data.UInt
import Batteries.Lean.HashSet
import Batteries.Lean.Meta.DiscrTree
import Batteries.Lean.PersistentHashSet
import ImportGraph.Lean.List
import ImportGraph.Lean.PHashSet
import ImportGraph.Lean.Syntax
import ImportGraph.Util.Modules
import ImportGraph.WorkspaceModel.Summary.Cache
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Rank
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.GroupWithZero.Bounds
import Mathlib.Algebra.Order.Hom.Lattice
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Basic.Real.Embedding
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Products.Bifunctor
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Order.Fin.SuccAboveOrderIso
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CubicDiscriminant
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Homology.Opposite
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.LocalizedModule.Lift
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Ring.TwoPowMulThreePow
import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Derivative
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.PoleOrder
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Four
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Three
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.QuadraticRelation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.LeadingTerm
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Separable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Invariance
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Int.Progression
import TauCeti.Data.Int.Round
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Nat.Carry
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.Two
import TauCeti.Data.ZMod.Units
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.SeparableResidueField
import TauCeti.FieldTheory.FunctionField.Different.Separating
import TauCeti.FieldTheory.FunctionField.Different.Tower
import TauCeti.FieldTheory.FunctionField.Differential.ConstantExtension
import TauCeti.FieldTheory.FunctionField.Differential.LocalNonvanishing
import TauCeti.FieldTheory.FunctionField.Differential.Pullback
import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Residue
import TauCeti.FieldTheory.FunctionField.Differential.TraceResidue
import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
import TauCeti.FieldTheory.FunctionField.Place.Extension.PrimeElement
import TauCeti.FieldTheory.FunctionField.Place.Extension.Trace
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.Mobius
import TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
import TauCeti.FieldTheory.Kummer.Character
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.PurelyInseparable.Embedding
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.FieldTheory.PurelyInseparable.PowerBasis
import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.RatFunc.FixedField
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.FieldTheory.Separable.FractionRing.Basic
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Comp
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.Index.PrimaryComponent
import TauCeti.GroupTheory.Index.Quotient
import TauCeti.GroupTheory.Index.Three
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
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
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Logic.Equiv.Set
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.DiscreteValuationRing
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.NumberTheory.LocalField.Unramified.Reduction
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Fin.Tuple
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.Frobenius
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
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
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.Multiplicity
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Expand
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.RealEtale
import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.Polynomial.Wronskian
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.InverseFunction
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.Congruence
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.Subsemiring.SpanSingleton
import TauCeti.RingTheory.Support.Basic
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.IsIntegral
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.RingTheory.Trace.Quotient
import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.EqMod
import TauCeti.RingTheory.Valuation.FrobeniusElement
import TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Orthogonality
import TauCeti.RingTheory.Valuation.Polynomial.Weighted
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Group.DirectedIntersection
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Coinvariants.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.UniformRing
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Separation.InvFunOn

/-!
# Bridging the Tate–Shafarevich group of `formal-conjectures` and Tau Ceti

This file constructs a canonical additive isomorphism

```text
tateShafarevichEquivSha :
  FormalConjectures.tateShafarevich E.toAffine ≃+ E.sha
```

for every elliptic curve `E` over any number field `K`.

## Mathematical structure

The two definitions of the Tate–Shafarevich group differ in two respects:
1. **Model of `H¹`**: `formal-conjectures` uses Mathlib's canonical homogeneous continuous
   cohomology `continuousCohomology 1 (galoisRepresentation E.toAffine)` of `Field.absoluteGaloisGroup K`
   acting on `E(K̄)`, whereas Tau Ceti's `E.sha` lives in the explicit inhomogeneous group
   `H1 (AbsoluteGaloisGroup K) E.PointCoeff` of `Gal(Kˢ/K)` acting on `E(Kˢ)`. Over a number field
   `K` (characteristic `0`), `Kˢ = K̄`, and Tau Ceti's comparison equivalences
   `TauCeti.absoluteGaloisGroupRestrictEquiv` and
   `TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete` supply a canonical global isomorphism
   `globalCohomologyEquiv`.
2. **Local coefficients**: `formal-conjectures` restricts classes via
   `H¹(G_K, E(K̄)) → H¹(G_{K_v}, E(K̄))` (keeping coefficients in `E(K̄)`), whereas Tau Ceti's
   `E.pointRes (τ v)` lands in `H¹(G_{K_v}, E(K_v̄))`. Choosing `τ v` compatible with the
   algebraic-closure embedding used by `Field.absoluteGaloisGroup.map (algebraMap K K_v)`, Tau Ceti's
   local restriction factors through the `formal-conjectures` local restriction followed by the
   coefficient map `H¹(G_{K_v}, E(K̄)) → H¹(G_{K_v}, E(K_v̄))`.

Injectivity of that coefficient map at every place `v` (Milne, *Arithmetic Duality Theorems*,
Remark I.3.10) is proved uniformly from the local algebraic approximation theorems in
`TauTrack.BSDBridge.LocalApprox`:
* Complex places: `G_ℂ` is trivial, so `H¹` vanishes.
* Real places: `#G_ℝ = 2` kills `H¹`, and `exists_approx_two_real` approximates every point of
  `E(ℝ)` modulo `2 E(ℝ)` by a `K`-algebraic point.
* Finite places: `H¹` of a compact group with discrete coefficients is torsion
  (`TauTrack.Unramified.exists_ne_zero_nsmul_H1_eq_zero`), and `exists_approx_nsmul_adicCompletion`
  approximates every point of `E(K_v)` modulo `n E(K_v)` by a `K`-algebraic point.

## Main results

* `TauTrack.BSDBridge.globalCohomologyEquiv`: canonical isomorphism
  `H1 (AbsoluteGaloisGroup K) E.PointCoeff ≃+ continuousCohomology 1 (galoisRepresentation E.toAffine)`.
* `TauTrack.BSDBridge.tateShafarevichEquivSha`: canonical isomorphism
  `FormalConjectures.tateShafarevich E.toAffine ≃+ E.sha`.
* `TauTrack.BSDBridge.finite_tateShafarevich_iff_finite_sha`:
  `Finite (FormalConjectures.tateShafarevich E.toAffine) ↔ Finite E.sha`.
* `TauTrack.BSDBridge.natCard_tateShafarevich_eq_natCard_sha`:
  `Nat.card (FormalConjectures.tateShafarevich E.toAffine) = Nat.card E.sha`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.BSDBridge

open CategoryTheory IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
  TauCeti.GlobalNumberFields
open scoped Classical NumberField

attribute [local instance] TopRep.distribMulAction

universe u

/-! ### Abstract continuous-cohomology transport helpers -/

/-- Underlying continuous monoid homomorphism of a `ContinuousMulEquiv`. -/
def continuousMulEquivToHom {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [TopologicalSpace H] (e : G ≃ₜ* H) : G →ₜ* H where
  toMonoidHom := e.toMulEquiv.toMonoidHom
  continuous_toFun := e.continuous

@[simp]
private theorem continuousMulEquivToHom_apply {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [TopologicalSpace H] (e : G ≃ₜ* H) (g : G) :
    continuousMulEquivToHom e g = e g := rfl

/-- Discreteness of a restricted `TopRep` (kept as a theorem, not a global instance, to avoid
typeclass search loops since `(TopRep.res ψ X).V` is definitionally `X.V`). -/
theorem discreteTopology_topRep_res {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (X : TopRep.{u} ℤ G) [DiscreteTopology X.V]
    (ψ : H →ₜ* G) :
    DiscreteTopology (TopRep.res (ψ : H →* G) X).V :=
  inferInstanceAs (DiscreteTopology X.V)

/-- Continuity of the restricted `TopRep` action along a continuous homomorphism `ψ : H →ₜ* G`. -/
theorem continuousSMul_topRep_res {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (X : TopRep.{u} ℤ G) [ContinuousSMul G X.V]
    (ψ : H →ₜ* G) :
    ContinuousSMul H (TopRep.res (ψ : H →* G) X).V := by
  constructor
  have hfun : (fun p : H × (TopRep.res (ψ : H →* G) X).V ↦ p.1 • p.2) =
      fun p ↦ (ψ p.1) • (p.2 : X.V) := rfl
  rw [hfun]
  exact continuous_smul.comp ((ψ.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Abstract comparison between an explicit `H1 G₁ M` and `continuousCohomology 1 X` for a discrete
`TopRep ℤ G₂`. -/
def abstractGlobalCohomologyEquiv
    {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G₁ M] [ContinuousSMul G₁ M]
    (X : TopRep.{u} ℤ G₂) [DiscreteTopology X.V] [ContinuousSMul G₂ X.V]
    (φ : G₂ ≃ₜ* G₁) (e : M ≃+ X.V) (he : ∀ (g : G₂) (m : M), e (φ g • m) = g • e m) :
    H1 G₁ M ≃+ continuousCohomology.{0, u, u} 1 X :=
  (explicitMap1Equiv G₁ M G₂ X.V φ e continuous_of_discreteTopology
    continuous_of_discreteTopology he).trans
    X.explicitH1AddEquivContinuousCohomologyOfDiscrete

/-- Abstract naturality of `abstractGlobalCohomologyEquiv` under restriction along `ψ : H →ₜ* G₂`. -/
private theorem abstractMapRes_eq_zero_iff
    {G₁ G₂ H : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G₁ M] [ContinuousSMul G₁ M]
    (X : TopRep.{u} ℤ G₂) [DiscreteTopology X.V] [ContinuousSMul G₂ X.V]
    (φ : G₂ ≃ₜ* G₁) (e : M ≃+ X.V) (he : ∀ (g : G₂) (m : M), e (φ g • m) = g • e m)
    (ψ : H →ₜ* G₂)
    [DiscreteTopology (TopRep.res (ψ : H →* G₂) X).V]
    [ContinuousSMul H (TopRep.res (ψ : H →* G₂) X).V]
    (x : H1 G₁ M) :
    (_root_.ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : H →* G₂) X)) 1).hom
        (abstractGlobalCohomologyEquiv X φ e he x) = 0 ↔
      explicitMap1 G₁ M H (TopRep.res (ψ : H →* G₂) X).V
        ((continuousMulEquivToHom φ).comp ψ) e.toAddMonoidHom
        continuous_of_discreteTopology (fun h m ↦ he (ψ h) m) x = 0 := by
  let Y := TopRep.res (ψ : H →* G₂) X
  let e₁ := explicitMap1Equiv G₁ M G₂ X.V φ e continuous_of_discreteTopology
    continuous_of_discreteTopology he
  have hnat := X.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y ψ (𝟙 Y)
    (AddMonoidHom.id X.V) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (e₁ x)
  have hcomp : explicitMap1 G₂ X.V H Y.V ψ (AddMonoidHom.id X.V) continuous_of_discreteTopology
      (fun _ _ ↦ rfl) (e₁ x) =
      explicitMap1 G₁ M H Y.V ((continuousMulEquivToHom φ).comp ψ) e.toAddMonoidHom
        continuous_of_discreteTopology (fun h m ↦ he (ψ h) m) x := by
    induction x using QuotientAddGroup.induction_on with
    | H c =>
      have he1 : e₁ (c : H1 G₁ M) =
          (cocyclesMap1 G₁ M G₂ X.V (continuousMulEquivToHom φ) e.toAddMonoidHom
            continuous_of_discreteTopology he c : H1 G₂ X.V) :=
        explicitMap1_mk G₁ M G₂ X.V (continuousMulEquivToHom φ) e.toAddMonoidHom
          continuous_of_discreteTopology he c
      have hL : explicitMap1 G₂ X.V H Y.V ψ (AddMonoidHom.id X.V) continuous_of_discreteTopology
          (fun _ _ ↦ rfl) (e₁ (c : H1 G₁ M)) =
          (cocyclesMap1 G₂ X.V H Y.V ψ (AddMonoidHom.id X.V) continuous_of_discreteTopology
            (fun _ _ ↦ rfl)
            (cocyclesMap1 G₁ M G₂ X.V (continuousMulEquivToHom φ) e.toAddMonoidHom
              continuous_of_discreteTopology he c) : H1 H Y.V) := by
        rw [he1]
        exact explicitMap1_mk G₂ X.V H Y.V ψ (AddMonoidHom.id X.V)
          continuous_of_discreteTopology (fun _ _ ↦ rfl) _
      have hR : explicitMap1 G₁ M H Y.V ((continuousMulEquivToHom φ).comp ψ) e.toAddMonoidHom
          continuous_of_discreteTopology (fun h m ↦ he (ψ h) m) (c : H1 G₁ M) =
          (cocyclesMap1 G₁ M H Y.V ((continuousMulEquivToHom φ).comp ψ) e.toAddMonoidHom
            continuous_of_discreteTopology (fun h m ↦ he (ψ h) m) c : H1 H Y.V) :=
        explicitMap1_mk G₁ M H Y.V ((continuousMulEquivToHom φ).comp ψ) e.toAddMonoidHom
          continuous_of_discreteTopology (fun h m ↦ he (ψ h) m) c
      rw [hL, hR]
      rfl
  change (_root_.ContinuousCohomology.map ψ (𝟙 Y) 1)
      (X.explicitH1AddEquivContinuousCohomologyOfDiscrete (e₁ x)) = 0 ↔ _
  rw [hnat, hcomp]
  exact Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.map_eq_zero_iff

/-! ### Characteristic-zero identification of `SeparableClosure` and `AlgebraicClosure` -/

/-- In characteristic `0`, the inclusion `SeparableClosure K → AlgebraicClosure K` is a
`K`-algebra isomorphism. -/
def separableClosureEquivAlgebraicClosure (K : Type u) [Field K] [CharZero K] :
    SeparableClosure K ≃ₐ[K] AlgebraicClosure K :=
  AlgEquiv.ofBijective (separableClosure K (AlgebraicClosure K)).val
    ⟨Subtype.val_injective, fun x ↦
      ⟨⟨x, mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable K x)⟩, rfl⟩⟩

@[simp]
theorem separableClosureEquivAlgebraicClosure_apply {K : Type u} [Field K] [CharZero K]
    (x : SeparableClosure K) :
    separableClosureEquivAlgebraicClosure K x = (x : AlgebraicClosure K) := rfl

@[simp]
theorem coe_separableClosureEquivAlgebraicClosure_symm_apply {K : Type u} [Field K] [CharZero K]
    (x : AlgebraicClosure K) :
    ((separableClosureEquivAlgebraicClosure K).symm x : AlgebraicClosure K) = x :=
  (separableClosureEquivAlgebraicClosure K).apply_symm_apply x

/-! ### Global identification of `E.PointCoeff` with `(galoisRepresentation E.toAffine).V` -/

/-- Additive equivalence between Tau Ceti's `E.PointCoeff` and the carrier of
`FormalConjectures.galoisRepresentation E.toAffine`. -/
def pointCoeffEquivGeometric {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) :
    E.PointCoeff ≃+ (FormalConjectures.galoisRepresentation E.toAffine).V :=
  let e := separableClosureEquivAlgebraicClosure K
  let fwd : (E.baseChange (SeparableClosure K)).toAffine.Point →+
      (E.toAffine.baseChange (AlgebraicClosure K)).Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) e.toAlgHom
  let inv : (E.toAffine.baseChange (AlgebraicClosure K)).Point →+
      (E.baseChange (SeparableClosure K)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) e.symm.toAlgHom
  let ePt : (E.baseChange (SeparableClosure K)).toAffine.Point ≃+
      (E.toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toFun := fwd
      invFun := inv
      left_inv := fun P ↦ by
        rcases P with _ | ⟨x, y, h⟩
        · rfl
        · dsimp only [fwd, inv]
          rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
          simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      right_inv := fun Q ↦ by
        rcases Q with _ | ⟨x, y, h⟩
        · rfl
        · dsimp only [fwd, inv]
          rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
          simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      map_add' := fwd.map_add }
  E.pointCoeffEquiv.symm.trans ePt

theorem pointCoeffEquivGeometric_pointCoeffEquiv {K : Type u} [Field K] [CharZero K]
    (E : WeierstrassCurve K) (P : (E.baseChange (SeparableClosure K)).toAffine.Point) :
    pointCoeffEquivGeometric E (E.pointCoeffEquiv P) =
      (WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
        (separableClosureEquivAlgebraicClosure K).toAlgHom P :
        (FormalConjectures.galoisRepresentation E.toAffine).V) := by
  simp only [pointCoeffEquivGeometric]
  rfl

/-- The `Field.absoluteGaloisGroup K`-action on `(galoisRepresentation E.toAffine).V` is
`Affine.Point.map σ.toAlgHom`. -/
theorem galoisRepresentation_smul_eq {K : Type u} [Field K] (E : WeierstrassCurve K)
    (σ : Field.absoluteGaloisGroup K)
    (P : (FormalConjectures.galoisRepresentation E.toAffine).V) :
    σ • P = WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom P := rfl

/-- `pointCoeffEquivGeometric E` is equivariant along `absoluteGaloisGroupRestrictEquiv K`. -/
theorem pointCoeffEquivGeometric_smul {K : Type u} [Field K] [CharZero K]
    (E : WeierstrassCurve K) (σ : Field.absoluteGaloisGroup K) (P : E.PointCoeff) :
    pointCoeffEquivGeometric E (absoluteGaloisGroupRestrictEquiv K σ • P) =
      σ • pointCoeffEquivGeometric E P := by
  obtain ⟨P, rfl⟩ := E.pointCoeffEquiv.surjective P
  rw [WeierstrassCurve.smul_pointCoeffEquiv, pointCoeffEquivGeometric_pointCoeffEquiv,
    pointCoeffEquivGeometric_pointCoeffEquiv]
  change WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
      (separableClosureEquivAlgebraicClosure K).toAlgHom
      (WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
        (absoluteGaloisGroupRestrictEquiv K σ).toAlgHom P) =
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom
      (WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
        (separableClosureEquivAlgebraicClosure K).toAlgHom P)
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [WeierstrassCurve.Affine.Point.map_some, AlgEquiv.coe_toAlgHom,
      separableClosureEquivAlgebraicClosure_apply]
    congr 1 <;> exact coe_absoluteGaloisGroupRestrictEquiv_apply K σ _

/-- The carrier `(galoisRepresentation E.toAffine).V` carries the discrete topology. -/
local instance instDiscreteTopologyGaloisRep {K : Type u} [Field K] (E : WeierstrassCurve K) :
    DiscreteTopology (FormalConjectures.galoisRepresentation E.toAffine).V :=
  ⟨rfl⟩

/-- The action of `Field.absoluteGaloisGroup K` on `(galoisRepresentation E.toAffine).V` is
continuous, transported from `E.PointCoeff` along `absoluteGaloisGroupRestrictEquiv K`. -/
local instance instContinuousSMulGaloisRep {K : Type u} [Field K] [CharZero K]
    (E : WeierstrassCurve K) :
    ContinuousSMul (Field.absoluteGaloisGroup K)
      (FormalConjectures.galoisRepresentation E.toAffine).V := by
  constructor
  have hfun : (fun p : Field.absoluteGaloisGroup K ×
        (FormalConjectures.galoisRepresentation E.toAffine).V ↦ p.1 • p.2) =
      fun p ↦ pointCoeffEquivGeometric E
        (absoluteGaloisGroupRestrictEquiv K p.1 • (pointCoeffEquivGeometric E).symm p.2) := by
    ext ⟨σ, Q⟩
    rw [pointCoeffEquivGeometric_smul, AddEquiv.apply_symm_apply]
  rw [hfun]
  have h1 : Continuous (fun p : Field.absoluteGaloisGroup K ×
      (FormalConjectures.galoisRepresentation E.toAffine).V ↦
      (absoluteGaloisGroupRestrictEquiv K p.1, (pointCoeffEquivGeometric E).symm p.2)) :=
    ((absoluteGaloisGroupRestrictEquiv K).continuous.comp continuous_fst).prodMk
      (continuous_of_discreteTopology.comp continuous_snd)
  exact continuous_of_discreteTopology.comp (continuous_smul.comp h1)

/-- Canonical global additive equivalence between Tau Ceti's explicit `H¹(G_K, E(Kˢ))` and
Mathlib's canonical `continuousCohomology 1 (FormalConjectures.galoisRepresentation E.toAffine)`. -/
def globalCohomologyEquiv {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) :
    H1 (AbsoluteGaloisGroup K) E.PointCoeff ≃+
      continuousCohomology.{0, u, u} 1 (FormalConjectures.galoisRepresentation E.toAffine) :=
  abstractGlobalCohomologyEquiv (FormalConjectures.galoisRepresentation E.toAffine)
    (absoluteGaloisGroupRestrictEquiv K) (pointCoeffEquivGeometric E)
    (pointCoeffEquivGeometric_smul E)

/-! ### Local embedding compatible with `Field.absoluteGaloisGroup.map` -/

/-- The raw ring homomorphism `AlgebraicClosure K →+* AlgebraicClosure L` chosen by
`Field.absoluteGaloisGroup.map f`. -/
def algClosureEmbedRingHom {K L : Type u} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

private theorem algClosureEmbedRingHom_algebraMap {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (x : K) :
    algClosureEmbedRingHom f (algebraMap K (AlgebraicClosure K) x) =
      algebraMap L (AlgebraicClosure L) (f x) := by
  let : Algebra K L := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

section LocalFactorization

variable {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]

/-- The algebraic-closure embedding `AlgebraicClosure K →ₐ[K] AlgebraicClosure L` used inside
`Field.absoluteGaloisGroup.map (algebraMap K L)`. -/
def algClosureEmbed (K L : Type u) [Field K] [Field L] [Algebra K L] :
    AlgebraicClosure K →ₐ[K] AlgebraicClosure L where
  toRingHom := algClosureEmbedRingHom (algebraMap K L)
  commutes' x := by
    change algClosureEmbedRingHom (algebraMap K L) (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure L) x
    rw [algClosureEmbedRingHom_algebraMap, ← IsScalarTower.algebraMap_apply]

omit [CharZero K] in
/-- `algClosureEmbed K L` intertwines `Field.absoluteGaloisGroup.map (algebraMap K L)` with the
Galois action on `AlgebraicClosure L`. -/
theorem algClosureEmbed_commutes (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algClosureEmbed K L (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map (algebraMap K L) g) x) =
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (algClosureEmbed K L x) := by
  let : Algebra K L := (algebraMap K L).toAlgebra
  let h_lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := h_lift.toAlgebra
  exact absoluteGaloisGroup_mapOfAlgebra_commutes K L g x

/-- The separable-closure embedding `SeparableClosure K →ₐ[K] SeparableClosure L` corresponding
to `algClosureEmbed K L` under `separableClosureEquivAlgebraicClosure`. -/
def sepClosureEmbed (K L : Type u) [Field K] [CharZero K] [Field L] [Algebra K L] :
    SeparableClosure K →ₐ[K] SeparableClosure L :=
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsScalarTower K L (SeparableClosure L) := .of_algebraMap_eq fun c ↦ by
    apply Subtype.ext
    change algebraMap K (AlgebraicClosure L) c =
      algebraMap L (AlgebraicClosure L) (algebraMap K L c)
    exact IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) c
  ((separableClosureEquivAlgebraicClosure L).symm.toAlgHom.restrictScalars K).comp
    ((algClosureEmbed K L).comp (separableClosureEquivAlgebraicClosure K).toAlgHom)

@[simp]
theorem coe_sepClosureEmbed_apply (x : SeparableClosure K) :
    (sepClosureEmbed K L x : AlgebraicClosure L) = algClosureEmbed K L (x : AlgebraicClosure K) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  simp [sepClosureEmbed]

/-- `absoluteGaloisGroupMap (sepClosureEmbed K L)` agrees with
`Field.absoluteGaloisGroup.map (algebraMap K L)` through `absoluteGaloisGroupRestrictEquiv`. -/
theorem absoluteGaloisGroupMap_sepClosureEmbed (g : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupMap (sepClosureEmbed K L) (absoluteGaloisGroupRestrictEquiv L g) =
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine (absoluteGaloisGroupMap_eq_iff (sepClosureEmbed K L)).mpr fun x ↦ Subtype.ext ?_
  have hL : (absoluteGaloisGroupRestrictEquiv L g (sepClosureEmbed K L x) : AlgebraicClosure L) =
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
        (sepClosureEmbed K L x : AlgebraicClosure L) :=
    coe_absoluteGaloisGroupRestrictEquiv_apply (K := L) g (sepClosureEmbed K L x)
  have hK : (absoluteGaloisGroupRestrictEquiv K
        (Field.absoluteGaloisGroup.map (algebraMap K L) g) x : AlgebraicClosure K) =
      DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map (algebraMap K L) g) (x : AlgebraicClosure K) :=
    coe_absoluteGaloisGroupRestrictEquiv_apply (K := K)
      (Field.absoluteGaloisGroup.map (algebraMap K L) g) x
  rw [hL, coe_sepClosureEmbed_apply, coe_sepClosureEmbed_apply, hK]
  exact (algClosureEmbed_commutes g (x : AlgebraicClosure K)).symm

/-- Local coefficient map `(galoisRepresentation E.toAffine).V →+ (E⁄L).PointCoeff` induced by
`algClosureEmbed K L`. -/
def localPointCoeffMap (E : WeierstrassCurve K) :
    (FormalConjectures.galoisRepresentation E.toAffine).V →+ (E.baseChange L).PointCoeff :=
  (E.pointCoeffBaseChange (sepClosureEmbed K L)).comp (pointCoeffEquivGeometric E).symm.toAddMonoidHom

theorem localPointCoeffMap_comp_pointCoeffEquivGeometric (E : WeierstrassCurve K)
    (P : E.PointCoeff) :
    localPointCoeffMap (L := L) E (pointCoeffEquivGeometric E P) =
      E.pointCoeffBaseChange (sepClosureEmbed K L) P := by
  simp [localPointCoeffMap]

theorem localPointCoeffMap_injective (E : WeierstrassCurve K) :
    Function.Injective (localPointCoeffMap (L := L) E) := by
  have h1 : Function.Injective (E.pointCoeffBaseChange (sepClosureEmbed K L)) := by
    intro P Q hPQ
    obtain ⟨P, rfl⟩ := E.pointCoeffEquiv.surjective P
    obtain ⟨Q, rfl⟩ := E.pointCoeffEquiv.surjective Q
    rw [E.pointCoeffBaseChange_pointCoeffEquiv, E.pointCoeffBaseChange_pointCoeffEquiv] at hPQ
    have h2 := (AddEquiv.cast _).injective ((E.baseChange L).pointCoeffEquiv.injective hPQ)
    exact congrArg E.pointCoeffEquiv
      (WeierstrassCurve.Affine.Point.map_injective (sepClosureEmbed K L) h2)
  exact h1.comp (pointCoeffEquivGeometric E).symm.injective

theorem localPointCoeffMap_smul (E : WeierstrassCurve K) (g : Field.absoluteGaloisGroup L)
    (P : (FormalConjectures.galoisRepresentation E.toAffine).V) :
    localPointCoeffMap (L := L) E (Field.absoluteGaloisGroup.map (algebraMap K L) g • P) =
      absoluteGaloisGroupRestrictEquiv L g • localPointCoeffMap (L := L) E P := by
  obtain ⟨P₀, rfl⟩ := (pointCoeffEquivGeometric E).surjective P
  rw [← pointCoeffEquivGeometric_smul E, localPointCoeffMap_comp_pointCoeffEquivGeometric,
    localPointCoeffMap_comp_pointCoeffEquivGeometric,
    ← absoluteGaloisGroupMap_sepClosureEmbed, E.pointCoeffBaseChange_smul]

/-- For `P ∈ (E⁄L)(L)` with `IsAlgebraicPoint K P`, `(E⁄L).basePointCoeff P` lies in the range of
`localPointCoeffMap E`. -/
theorem basePointCoeff_mem_range_localPointCoeffMap (E : WeierstrassCurve K)
    {P : (E.baseChange L).toAffine.Point} (hP : IsAlgebraicPoint K P) :
    (E.baseChange L).basePointCoeff P ∈ Set.range (localPointCoeffMap (L := L) E) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, by rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero]⟩
  · rw [isAlgebraicPoint_some] at hP
    obtain ⟨hx_alg, hy_alg⟩ := hP
    have hx_alg' : IsAlgebraic K (algebraMap L (AlgebraicClosure L) x) :=
      isAlgebraic_iff_isIntegral.mpr
        ((isAlgebraic_iff_isIntegral.mp hx_alg).map (IsScalarTower.toAlgHom K L (AlgebraicClosure L)))
    have hy_alg' : IsAlgebraic K (algebraMap L (AlgebraicClosure L) y) :=
      isAlgebraic_iff_isIntegral.mpr
        ((isAlgebraic_iff_isIntegral.mp hy_alg).map (IsScalarTower.toAlgHom K L (AlgebraicClosure L)))
    obtain ⟨xK, hxK⟩ := mem_range_algebraicClosure_of_isAlgebraic (algClosureEmbed K L) hx_alg'
    obtain ⟨yK, hyK⟩ := mem_range_algebraicClosure_of_isAlgebraic (algClosureEmbed K L) hy_alg'
    set xS : SeparableClosure K := (separableClosureEquivAlgebraicClosure K).symm xK
    set yS : SeparableClosure K := (separableClosureEquivAlgebraicClosure K).symm yK
    have hxS : sepClosureEmbed K L xS = algebraMap L (SeparableClosure L) x := by
      apply Subtype.ext
      rw [coe_sepClosureEmbed_apply]
      simpa [xS] using hxK
    have hyS : sepClosureEmbed K L yS = algebraMap L (SeparableClosure L) y := by
      apply Subtype.ext
      rw [coe_sepClosureEmbed_apply]
      simpa [yS] using hyK
    have hns_L : (E.baseChange (SeparableClosure L)).toAffine.Nonsingular
        (sepClosureEmbed K L xS) (sepClosureEmbed K L yS) := by
      rw [hxS, hyS]
      have h1 := ((E.baseChange L).toAffine.baseChange_nonsingular (S := L)
        (f := Algebra.ofId L (SeparableClosure L))
        (algebraMap L (SeparableClosure L)).injective x y).mpr h
      have hbc : (E.baseChange L).baseChange (SeparableClosure L) =
          E.baseChange (SeparableClosure L) :=
        E.map_baseChange (IsScalarTower.toAlgHom K L (SeparableClosure L))
      exact hbc ▸ h1
    have hns_S : (E.baseChange (SeparableClosure K)).toAffine.Nonsingular xS yS :=
      (E.toAffine.baseChange_nonsingular (S := K) (f := sepClosureEmbed K L)
        (sepClosureEmbed K L).injective xS yS).mp hns_L
    refine ⟨pointCoeffEquivGeometric E (E.pointCoeffEquiv (.some xS yS hns_S)), ?_⟩
    rw [localPointCoeffMap_comp_pointCoeffEquivGeometric,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some,
      WeierstrassCurve.basePointCoeff_some]
    congr 1
    simp only [hxS, hyS]

/-- Explicit restriction from `H¹(G_K, E(Kˢ))` to `H¹(G_L, E(K̄))` matching `formal-conjectures`'s
local restriction map. -/
def localResFC (E : WeierstrassCurve K) :
    H1 (AbsoluteGaloisGroup K) E.PointCoeff →+
      letI : ContinuousSMul (Field.absoluteGaloisGroup L)
          (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
            Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
            (FormalConjectures.galoisRepresentation E.toAffine)).V :=
        continuousSMul_topRep_res _ _
      H1 (Field.absoluteGaloisGroup L)
        (TopRep.res
          ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
            Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
          (FormalConjectures.galoisRepresentation E.toAffine)).V :=
  have : ContinuousSMul (Field.absoluteGaloisGroup L)
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    continuousSMul_topRep_res _ _
  explicitMap1 (AbsoluteGaloisGroup K) E.PointCoeff
    (Field.absoluteGaloisGroup L) _
    ((continuousMulEquivToHom (absoluteGaloisGroupRestrictEquiv K)).comp
      (Field.absoluteGaloisGroup.map (algebraMap K L)))
    (pointCoeffEquivGeometric E).toAddMonoidHom
    continuous_of_discreteTopology
    fun h m ↦ pointCoeffEquivGeometric_smul E (Field.absoluteGaloisGroup.map (algebraMap K L) h) m

/-- Local coefficient map `H¹(G_L, E(K̄)) → H¹(G_L, E(Lˢ))` induced by `algClosureEmbed K L`. -/
def localCoeffMap (E : WeierstrassCurve K) :
    (letI : ContinuousSMul (Field.absoluteGaloisGroup L)
        (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
          (FormalConjectures.galoisRepresentation E.toAffine)).V :=
      continuousSMul_topRep_res _ _
    H1 (Field.absoluteGaloisGroup L)
      (TopRep.res
        ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V) →+
    H1 (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff :=
  have : ContinuousSMul (Field.absoluteGaloisGroup L)
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    continuousSMul_topRep_res _ _
  have : DiscreteTopology
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    discreteTopology_topRep_res _ _
  explicitMap1 _ _ (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff
    (continuousMulEquivToHom (absoluteGaloisGroupRestrictEquiv L).symm)
    (localPointCoeffMap (L := L) E)
    continuous_of_discreteTopology
    fun h m ↦ by
      have := localPointCoeffMap_smul (L := L) E ((absoluteGaloisGroupRestrictEquiv L).symm h) m
      rwa [(absoluteGaloisGroupRestrictEquiv L).apply_symm_apply] at this

/-- Compatibility of `globalCohomologyEquiv` with Mathlib's `ContinuousCohomology.map` at `L`:
the canonical restriction vanishes on `globalCohomologyEquiv E x` iff `localResFC E x = 0`. -/
theorem continuousCohomology_map_globalCohomologyEquiv_eq_zero_iff (E : WeierstrassCurve K)
    (x : H1 (AbsoluteGaloisGroup K) E.PointCoeff) :
    (_root_.ContinuousCohomology.map
        (Field.absoluteGaloisGroup.map (algebraMap K L))
        (𝟙 (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
          (FormalConjectures.galoisRepresentation E.toAffine))) 1).hom
        (globalCohomologyEquiv E x) = 0 ↔
      localResFC (L := L) E x = 0 := by
  have : DiscreteTopology
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    discreteTopology_topRep_res _ _
  have : ContinuousSMul (Field.absoluteGaloisGroup L)
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K L)) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    continuousSMul_topRep_res _ _
  exact abstractMapRes_eq_zero_iff (FormalConjectures.galoisRepresentation E.toAffine)
    (absoluteGaloisGroupRestrictEquiv K) (pointCoeffEquivGeometric E)
    (pointCoeffEquivGeometric_smul E) (Field.absoluteGaloisGroup.map (algebraMap K L)) x

/-- **Factorization of Tau Ceti's `pointRes`**: along `sepClosureEmbed K L`, Tau Ceti's local
restriction map `E.pointRes (sepClosureEmbed K L)` factors as `localCoeffMap E ∘ localResFC E`. -/
theorem pointRes_sepClosureEmbed_eq (E : WeierstrassCurve K)
    (x : H1 (AbsoluteGaloisGroup K) E.PointCoeff) :
    E.pointRes (sepClosureEmbed K L) x = localCoeffMap (L := L) E (localResFC (L := L) E x) := by
  let ψ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K :=
    Field.absoluteGaloisGroup.map (algebraMap K L)
  let Y := TopRep.res (ψ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
    (FormalConjectures.galoisRepresentation E.toAffine)
  have : DiscreteTopology Y.V := discreteTopology_topRep_res _ _
  have : ContinuousSMul (Field.absoluteGaloisGroup L) Y.V := continuousSMul_topRep_res _ _
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    have h1 : E.pointRes (sepClosureEmbed K L) (c : H1 (AbsoluteGaloisGroup K) E.PointCoeff) =
        (cocyclesMap1 (AbsoluteGaloisGroup K) E.PointCoeff (AbsoluteGaloisGroup L)
          (E.baseChange L).PointCoeff (absoluteGaloisGroupMap (sepClosureEmbed K L))
          (E.pointCoeffBaseChange (sepClosureEmbed K L)) continuous_of_discreteTopology
          (E.pointCoeffBaseChange_smul (sepClosureEmbed K L)) c :
          H1 (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff) :=
      explicitMap1_mk _ _ _ _ _ _ _ _ c
    let c' : Z1 (Field.absoluteGaloisGroup L) Y.V :=
      cocyclesMap1 (AbsoluteGaloisGroup K) E.PointCoeff (Field.absoluteGaloisGroup L) Y.V
        ((continuousMulEquivToHom (absoluteGaloisGroupRestrictEquiv K)).comp ψ)
        (pointCoeffEquivGeometric E).toAddMonoidHom continuous_of_discreteTopology
        (fun h m ↦ pointCoeffEquivGeometric_smul E (ψ h) m) c
    have h2 : localResFC (L := L) E (c : H1 (AbsoluteGaloisGroup K) E.PointCoeff) =
        (c' : H1 (Field.absoluteGaloisGroup L) Y.V) :=
      explicitMap1_mk _ _ _ _ _ _ _ _ c
    rw [h1, h2]
    have h3 : localCoeffMap (L := L) E (c' : H1 (Field.absoluteGaloisGroup L) Y.V) =
        (cocyclesMap1 (Field.absoluteGaloisGroup L) Y.V (AbsoluteGaloisGroup L)
          (E.baseChange L).PointCoeff
          (continuousMulEquivToHom (absoluteGaloisGroupRestrictEquiv L).symm)
          (localPointCoeffMap (L := L) E) continuous_of_discreteTopology
          (fun h m ↦ by
            have := localPointCoeffMap_smul (L := L) E
              ((absoluteGaloisGroupRestrictEquiv L).symm h) m
            rwa [(absoluteGaloisGroupRestrictEquiv L).apply_symm_apply] at this) c' :
          H1 (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff) :=
      explicitMap1_mk _ _ _ _ _ _ _ _ c'
    rw [h3]
    congr 1
    refine Subtype.ext (funext fun h ↦ ?_)
    change E.pointCoeffBaseChange (sepClosureEmbed K L)
        (c.val (absoluteGaloisGroupMap (sepClosureEmbed K L) h)) =
      localPointCoeffMap (L := L) E (pointCoeffEquivGeometric E
        (c.val (absoluteGaloisGroupRestrictEquiv K
          (Field.absoluteGaloisGroup.map (algebraMap K L)
            ((absoluteGaloisGroupRestrictEquiv L).symm h)))))
    have hφ : absoluteGaloisGroupRestrictEquiv K
        (Field.absoluteGaloisGroup.map (algebraMap K L)
          ((absoluteGaloisGroupRestrictEquiv L).symm h)) =
        absoluteGaloisGroupMap (sepClosureEmbed K L) h := by
      have := (absoluteGaloisGroupMap_sepClosureEmbed (K := K) (L := L)
        ((absoluteGaloisGroupRestrictEquiv L).symm h)).symm
      rwa [(absoluteGaloisGroupRestrictEquiv L).apply_symm_apply] at this
    rw [hφ, localPointCoeffMap_comp_pointCoeffEquivGeometric (L := L)]

/-- **Universal injectivity criterion** (Milne, Remark I.3.10): if a class `x ∈ H¹(G_L, E(K̄))`
is killed by some `n ≠ 0` for which every point `T ∈ E(L)` differs by `n • R` (`R ∈ E(L)`) from a
`K`-algebraic point, and `localCoeffMap E x = 0`, then `x = 0`. -/
theorem ker_localCoeffMap_eq_bot_of_approx (E : WeierstrassCurve K) [E.IsElliptic]
    {x} (hx0 : localCoeffMap (L := L) E x = 0)
    (happrox : ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧
      ∀ T : (E.baseChange L).toAffine.Point,
        ∃ T₀ : (E.baseChange L).toAffine.Point,
          IsAlgebraicPoint K T₀ ∧ ∃ R : (E.baseChange L).toAffine.Point, T - T₀ = n • R) :
    x = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let ψ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K :=
    Field.absoluteGaloisGroup.map (algebraMap K L)
  let Y := TopRep.res (ψ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
    (FormalConjectures.galoisRepresentation E.toAffine)
  have : DiscreteTopology Y.V := discreteTopology_topRep_res _ _
  have : ContinuousSMul (Field.absoluteGaloisGroup L) Y.V := continuousSMul_topRep_res _ _
  obtain ⟨n, hn0, hnx, hTapprox⟩ := happrox
  have : NeZero n := ⟨hn0⟩
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    have hcoeff_c : localCoeffMap (L := L) E (c : H1 (Field.absoluteGaloisGroup L) Y.V) =
        (cocyclesMap1 (Field.absoluteGaloisGroup L) Y.V (AbsoluteGaloisGroup L)
          (E.baseChange L).PointCoeff
          (continuousMulEquivToHom (absoluteGaloisGroupRestrictEquiv L).symm)
          (localPointCoeffMap (L := L) E) continuous_of_discreteTopology
          (fun h m ↦ by
            have := localPointCoeffMap_smul (L := L) E
              ((absoluteGaloisGroupRestrictEquiv L).symm h) m
            rwa [(absoluteGaloisGroupRestrictEquiv L).apply_symm_apply] at this) c :
          H1 (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff) :=
      explicitMap1_mk _ _ _ _ _ _ _ _ c
    rw [hcoeff_c, H1pi_eq_zero_iff, mem_B1_iff] at hx0
    obtain ⟨Q, hQ⟩ := hx0
    have hQ_apply : ∀ g : Field.absoluteGaloisGroup L,
        localPointCoeffMap (L := L) E (c.val g) =
          absoluteGaloisGroupRestrictEquiv L g • Q - Q := fun g ↦ by
      have hg : absoluteGaloisGroupRestrictEquiv L g • Q - Q =
          localPointCoeffMap (L := L) E
            (c.val ((absoluteGaloisGroupRestrictEquiv L).symm
              (absoluteGaloisGroupRestrictEquiv L g))) :=
        hQ (absoluteGaloisGroupRestrictEquiv L g)
      rw [ContinuousMulEquiv.symm_apply_apply] at hg
      exact hg.symm
    have hnc : ((n • c : Z1 (Field.absoluteGaloisGroup L) Y.V) :
        H1 (Field.absoluteGaloisGroup L) Y.V) = 0 := by
      have hmap : (((n • c : Z1 (Field.absoluteGaloisGroup L) Y.V) :
          H1 (Field.absoluteGaloisGroup L) Y.V)) =
          n • (c : H1 (Field.absoluteGaloisGroup L) Y.V) :=
        map_nsmul (H1pi (Field.absoluteGaloisGroup L) Y.V) n c
      rw [hmap]
      exact hnx
    rw [H1pi_eq_zero_iff, mem_B1_iff] at hnc
    obtain ⟨A, hA⟩ := hnc
    have hA_apply : ∀ g : Field.absoluteGaloisGroup L, n • c.val g = ψ g • A - A := fun g ↦ by
      have hg := hA g
      simpa using hg.symm
    set T_bar : (E.baseChange L).PointCoeff := n • Q - localPointCoeffMap (L := L) E A
    have hT_inv : T_bar ∈ H0 (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff := by
      rw [FixedPoints.mem_addSubgroup]
      intro h
      obtain ⟨g, rfl⟩ := (absoluteGaloisGroupRestrictEquiv L).surjective h
      apply sub_eq_zero.mp
      have hsmul_n : absoluteGaloisGroupRestrictEquiv L g • (n • Q) =
          n • (absoluteGaloisGroupRestrictEquiv L g • Q) :=
        smul_comm (absoluteGaloisGroupRestrictEquiv L g) n Q
      have h1 : absoluteGaloisGroupRestrictEquiv L g • T_bar - T_bar =
          n • (absoluteGaloisGroupRestrictEquiv L g • Q - Q) -
            (absoluteGaloisGroupRestrictEquiv L g • localPointCoeffMap (L := L) E A -
              localPointCoeffMap (L := L) E A) := by
        simp only [T_bar, smul_sub, hsmul_n]
        abel
      rw [h1, ← hQ_apply g, ← localPointCoeffMap_smul (L := L) E g A, ← map_nsmul, ← map_sub,
        hA_apply g, sub_self]
    obtain ⟨T, hT⟩ := ((E.baseChange L).mem_H0_pointCoeff_iff).mp hT_inv
    obtain ⟨T₀, hT₀_alg, R, hR⟩ := hTapprox T
    obtain ⟨A₀, hA₀⟩ := basePointCoeff_mem_range_localPointCoeffMap (L := L) E hT₀_alg
    set R_bar : (E.baseChange L).PointCoeff := (E.baseChange L).basePointCoeff R
    have hR_fix : ∀ h : AbsoluteGaloisGroup L, h • R_bar = R_bar := fun h ↦ by
      have hmem : R_bar ∈ H0 (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff :=
        ((E.baseChange L).mem_H0_pointCoeff_iff).mpr ⟨R, rfl⟩
      exact (FixedPoints.mem_addSubgroup (AbsoluteGaloisGroup L)
        (E.baseChange L).PointCoeff R_bar).mp hmem h
    set Q' : (E.baseChange L).PointCoeff := Q - R_bar
    have hnQ' : n • Q' = localPointCoeffMap (L := L) E (A + A₀) := by
      have hTR : (E.baseChange L).basePointCoeff T - (E.baseChange L).basePointCoeff T₀ =
          n • R_bar := by
        rw [← map_sub, hR, map_nsmul]
      rw [hT, ← hA₀] at hTR
      rw [map_add, nsmul_sub]
      calc n • Q - n • R_bar
          = n • Q - (T_bar - localPointCoeffMap (L := L) E A₀) := by rw [hTR]
        _ = localPointCoeffMap (L := L) E A + localPointCoeffMap (L := L) E A₀ := by
            dsimp only [T_bar]; abel
    have hnK : (n : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    obtain ⟨P₀_raw, hP₀⟩ :=
      (E.toAffine.baseChange (AlgebraicClosure K)).nsmul_surjective hnK (A + A₀)
    let P₀ : Y.V := P₀_raw
    have htor_Q' : Q' - localPointCoeffMap (L := L) E P₀ ∈
        AddSubgroup.torsionBy (E.baseChange L).PointCoeff n := by
      rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, hnQ', ← map_nsmul]
      have hP₀' : n • P₀ = A + A₀ := hP₀
      rw [hP₀', sub_self]
    have htor_bij : Function.Bijective (E.torsionCoeffBaseChange (sepClosureEmbed K L) n) := by
      have hnK_unit : IsUnit (n : K) := (Nat.cast_ne_zero.mpr hn0).isUnit
      have hnL_unit : IsUnit (n : L) := (Nat.cast_ne_zero.mpr hn0).isUnit
      let : Fintype (E.TorsionCoeff n) := Fintype.ofFinite _
      let : Fintype ((E.baseChange L).TorsionCoeff n) := Fintype.ofFinite _
      have hinj : Function.Injective (E.torsionCoeffBaseChange (sepClosureEmbed K L) n) := by
        intro u v huv
        apply Subtype.ext
        have h1 : E.pointCoeffBaseChange (sepClosureEmbed K L) u.val =
            E.pointCoeffBaseChange (sepClosureEmbed K L) v.val := congrArg Subtype.val huv
        have h2 : localPointCoeffMap (L := L) E (pointCoeffEquivGeometric E u.val) =
            localPointCoeffMap (L := L) E (pointCoeffEquivGeometric E v.val) := by
          simpa [localPointCoeffMap_comp_pointCoeffEquivGeometric] using h1
        exact (pointCoeffEquivGeometric E).injective (localPointCoeffMap_injective (L := L) E h2)
      have hcard : Fintype.card (E.TorsionCoeff n) =
          Fintype.card ((E.baseChange L).TorsionCoeff n) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          E.natCard_torsionCoeff hnK_unit, (E.baseChange L).natCard_torsionCoeff hnL_unit]
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
    obtain ⟨P₁_tor, hP₁_tor⟩ := htor_bij.2 ⟨Q' - localPointCoeffMap (L := L) E P₀, htor_Q'⟩
    let P₁ : Y.V := pointCoeffEquivGeometric E P₁_tor.val
    have hP₁ : localPointCoeffMap (L := L) E P₁ = Q' - localPointCoeffMap (L := L) E P₀ := by
      rw [localPointCoeffMap_comp_pointCoeffEquivGeometric]
      exact congrArg Subtype.val hP₁_tor
    let P : Y.V := P₀ + P₁
    have hP_eq : localPointCoeffMap (L := L) E P = Q' := by
      dsimp only [P]
      rw [map_add, hP₁, add_sub_cancel]
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨P, fun g ↦ ?_⟩
    apply localPointCoeffMap_injective (L := L) E
    change localPointCoeffMap (L := L) E (ψ g • P - P) = localPointCoeffMap (L := L) E (c.val g)
    rw [map_sub, localPointCoeffMap_smul (L := L) E g P, hP_eq, hQ_apply g]
    simp only [Q', smul_sub, hR_fix]
    abel

end LocalFactorization

/-! ### Local injectivity at every place of a number field -/

section AllPlaces

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
/-- For a complex infinite place `w`, `Field.absoluteGaloisGroup w.Completion` is a subsingleton. -/
private theorem subsingleton_absoluteGaloisGroup_of_isComplex (w : InfinitePlace K)
    (hw : w.IsComplex) :
    Subsingleton (Field.absoluteGaloisGroup w.Completion) := by
  let eC : w.Completion ≃+* ℂ := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  let φ : Field.absoluteGaloisGroup ℂ ≃ₜ* Field.absoluteGaloisGroup w.Completion :=
    absoluteGaloisGroupMapEquiv eC
  have : Subsingleton (Field.absoluteGaloisGroup ℂ) :=
    (absoluteGaloisGroupRestrictEquiv ℂ).toEquiv.subsingleton
  exact φ.symm.toEquiv.subsingleton

omit [NumberField K] in
/-- For a real infinite place `w`, `Nat.card (Field.absoluteGaloisGroup w.Completion) = 2`. -/
private theorem natCard_absoluteGaloisGroup_of_isReal (w : InfinitePlace K) (hw : w.IsReal) :
    Nat.card (Field.absoluteGaloisGroup w.Completion) = 2 := by
  let eR : w.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let φ : Field.absoluteGaloisGroup ℝ ≃ₜ* Field.absoluteGaloisGroup w.Completion :=
    absoluteGaloisGroupMapEquiv eR
  rw [← Nat.card_congr φ.toEquiv]
  let ι : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hι_bij : Function.Bijective ι := by
    let : Algebra (AlgebraicClosure ℝ) ℂ := ι.toAlgebra
    have : IsScalarTower ℝ (AlgebraicClosure ℝ) ℂ := IsScalarTower.of_algebraMap_eq fun r ↦
      (ι.commutes r).symm
    have : Algebra.IsIntegral ℝ ℂ := Algebra.IsIntegral.of_finite ℝ ℂ
    have : Algebra.IsIntegral (AlgebraicClosure ℝ) ℂ := Algebra.IsIntegral.tower_top ℝ
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eAC : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ := AlgEquiv.ofBijective ι hι_bij
  let eGal : Field.absoluteGaloisGroup ℝ ≃ (ℂ ≃ₐ[ℝ] ℂ) :=
    { toFun := fun σ ↦ eAC.symm.trans ((σ : Gal(AlgebraicClosure ℝ/ℝ)).trans eAC)
      invFun := fun τ ↦ eAC.trans (τ.trans eAC.symm)
      left_inv := fun σ ↦ AlgEquiv.ext fun x ↦ by
        change eAC.symm (eAC (DFunLike.coe (F := Gal(AlgebraicClosure ℝ/ℝ)) σ
          (eAC.symm (eAC x)))) = DFunLike.coe (F := Gal(AlgebraicClosure ℝ/ℝ)) σ x
        simp
      right_inv := fun τ ↦ AlgEquiv.ext fun x ↦ by
        change eAC (eAC.symm (τ (eAC (eAC.symm x)))) = τ x
        simp }
  rw [Nat.card_congr eGal, IsGalois.card_aut_eq_finrank ℝ ℂ, Complex.finrank_real_complex]

/-- Local algebraic approximation for a real infinite place `w`: every point of `(E⁄w.Completion)`
differs by `2 • R` from a `K`-algebraic point. -/
private theorem exists_approx_two_real_completion (E : WeierstrassCurve K) [E.IsElliptic]
    (w : InfinitePlace K) (hw : w.IsReal) (T : (E.baseChange w.Completion).toAffine.Point) :
    ∃ T₀ : (E.baseChange w.Completion).toAffine.Point,
      IsAlgebraicPoint K T₀ ∧ ∃ R : (E.baseChange w.Completion).toAffine.Point, T - T₀ = 2 • R := by
  let eR : w.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let : Algebra K ℝ := (eR.toRingHom.comp (algebraMap K w.Completion)).toAlgebra
  let eR_alg : w.Completion ≃ₐ[K] ℝ := AlgEquiv.ofRingEquiv (f := eR) fun _ ↦ rfl
  let fwd : (E.baseChange w.Completion).toAffine.Point →+ (E.baseChange ℝ).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) eR_alg.toAlgHom
  let inv : (E.baseChange ℝ).toAffine.Point →+ (E.baseChange w.Completion).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) eR_alg.symm.toAlgHom
  let ePt : (E.baseChange w.Completion).toAffine.Point ≃+ (E.baseChange ℝ).toAffine.Point :=
    { toFun := fwd
      invFun := inv
      left_inv := fun P ↦ by
        rcases P with _ | ⟨x, y, h⟩
        · rfl
        · dsimp only [fwd, inv]
          rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
          simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      right_inv := fun Q ↦ by
        rcases Q with _ | ⟨x, y, h⟩
        · rfl
        · dsimp only [fwd, inv]
          rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
          simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      map_add' := fwd.map_add }
  obtain ⟨T₀R, hT₀R_alg, RR, hRR⟩ := exists_approx_two_real E (ePt T)
  have hT₀_alg : IsAlgebraicPoint K (ePt.symm T₀R) := by
    change IsAlgebraicPoint K (inv T₀R)
    rcases T₀R with _ | ⟨x, y, h⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero]
      exact isAlgebraicPoint_zero
    · dsimp only [inv]
      rw [WeierstrassCurve.Affine.Point.map_some, isAlgebraicPoint_some]
      rw [isAlgebraicPoint_some] at hT₀R_alg
      exact ⟨isAlgebraic_iff_isIntegral.mpr
          ((isAlgebraic_iff_isIntegral.mp hT₀R_alg.1).map eR_alg.symm.toAlgHom),
        isAlgebraic_iff_isIntegral.mpr
          ((isAlgebraic_iff_isIntegral.mp hT₀R_alg.2).map eR_alg.symm.toAlgHom)⟩
  refine ⟨ePt.symm T₀R, hT₀_alg, ePt.symm RR, ?_⟩
  apply ePt.injective
  rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact hRR

/-- Local injectivity at an infinite place `w : InfinitePlace K`. -/
theorem ker_localCoeffMap_infinitePlace_eq_bot (E : WeierstrassCurve K) [E.IsElliptic]
    (w : InfinitePlace K) :
    ∀ x, localCoeffMap (L := w.Completion) E x = 0 → x = 0 := by
  have : DiscreteTopology
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K w.Completion)) :
        Field.absoluteGaloisGroup w.Completion →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    discreteTopology_topRep_res _ _
  have : ContinuousSMul (Field.absoluteGaloisGroup w.Completion)
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K w.Completion)) :
        Field.absoluteGaloisGroup w.Completion →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    continuousSMul_topRep_res _ _
  by_cases hw : w.IsReal
  · intro x hx0
    refine ker_localCoeffMap_eq_bot_of_approx (L := w.Completion) E hx0 ?_
    have hcard : Nat.card (Field.absoluteGaloisGroup w.Completion) = 2 :=
      natCard_absoluteGaloisGroup_of_isReal w hw
    have hfin : Finite (Field.absoluteGaloisGroup w.Completion) :=
      Nat.finite_of_card_ne_zero (by omega)
    have h2x : 2 • x = 0 := by
      induction x using QuotientAddGroup.induction_on with
      | H c =>
        rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, AddSubgroup.coe_nsmul]
        have : (⊥ : Subgroup (Field.absoluteGaloisGroup w.Completion)).FiniteIndex :=
          Subgroup.finiteIndex_of_finite_quotient
        have hidx : (⊥ : Subgroup (Field.absoluteGaloisGroup w.Completion)).index = 2 := by
          rw [Subgroup.index_bot, hcard]
        rw [← hidx]
        exact TauTrack.Unramified.index_nsmul_mem_B1_of_forall_mem_eq_zero ⊥
          (mem_Z1_iff.mp c.property).2 fun u hu ↦ by
            rw [Subgroup.mem_bot.mp hu]
            exact map_one_of_mem_Z1 c.property
    exact ⟨2, by decide, h2x, exists_approx_two_real_completion E w hw⟩
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have hsub : Subsingleton (Field.absoluteGaloisGroup w.Completion) :=
      subsingleton_absoluteGaloisGroup_of_isComplex w hwc
    intro x _
    induction x using QuotientAddGroup.induction_on with
    | H c =>
      rw [H1pi_eq_zero_iff, mem_B1_iff]
      refine ⟨0, fun g ↦ ?_⟩
      rw [Subsingleton.elim g 1, map_one_of_mem_Z1 c.property]
      simp

/-- Local injectivity at a finite place `v : HeightOneSpectrum (𝓞 K)`. -/
theorem ker_localCoeffMap_finitePlace_eq_bot (E : WeierstrassCurve K) [E.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∀ x, localCoeffMap (L := v.adicCompletion K) E x = 0 → x = 0 := by
  have : DiscreteTopology
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K))) :
        Field.absoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    discreteTopology_topRep_res _ _
  have : ContinuousSMul (Field.absoluteGaloisGroup (v.adicCompletion K))
      (TopRep.res ((Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K))) :
        Field.absoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K)
        (FormalConjectures.galoisRepresentation E.toAffine)).V :=
    continuousSMul_topRep_res _ _
  intro x hx0
  refine ker_localCoeffMap_eq_bot_of_approx (L := v.adicCompletion K) E hx0 ?_
  obtain ⟨n, hn0, hnx⟩ := TauTrack.Unramified.exists_ne_zero_nsmul_H1_eq_zero x
  exact ⟨n, hn0, hnx, exists_approx_nsmul_adicCompletion v E hn0⟩

/-- **Membership equivalence**: a class in `H¹(G_K, E(Kˢ))` lies in Tau Ceti's `E.sha` if and only
if its image under `globalCohomologyEquiv E` lies in `FormalConjectures.tateShafarevich E.toAffine`. -/
theorem globalCohomologyEquiv_mem_tateShafarevich_iff (E : WeierstrassCurve K) [E.IsElliptic]
    (x : H1 (AbsoluteGaloisGroup K) E.PointCoeff) :
    globalCohomologyEquiv E x ∈ FormalConjectures.tateShafarevich E.toAffine ↔ x ∈ E.sha := by
  rw [FormalConjectures.tateShafarevich, AddSubgroup.mem_inf,
    ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich,
    E.mem_sha_iff (fun v : Place K ↦ sepClosureEmbed K v.Completion)]
  constructor
  · rintro ⟨hinf, hfin⟩ v
    cases v with
    | inl u =>
      rw [pointRes_sepClosureEmbed_eq (L := u.adicCompletion K)]
      have h0 := (continuousCohomology_map_globalCohomologyEquiv_eq_zero_iff
        (L := u.adicCompletion K) E x).mp (hfin u)
      rw [h0, map_zero]
    | inr w =>
      rw [pointRes_sepClosureEmbed_eq (L := w.Completion)]
      have h0 := (continuousCohomology_map_globalCohomologyEquiv_eq_zero_iff
        (L := w.Completion) E x).mp (hinf w)
      rw [h0, map_zero]
  · intro hsha
    constructor
    · intro w
      rw [continuousCohomology_map_globalCohomologyEquiv_eq_zero_iff (L := w.Completion)]
      have h0 := hsha (.inr w)
      rw [pointRes_sepClosureEmbed_eq (L := w.Completion)] at h0
      exact ker_localCoeffMap_infinitePlace_eq_bot E w _ h0
    · intro u
      rw [continuousCohomology_map_globalCohomologyEquiv_eq_zero_iff (L := u.adicCompletion K)]
      have h0 := hsha (.inl u)
      rw [pointRes_sepClosureEmbed_eq (L := u.adicCompletion K)] at h0
      exact ker_localCoeffMap_finitePlace_eq_bot E u _ h0

/-- **Canonical Tate–Shafarevich isomorphism**: for every elliptic curve `E` over any number field
`K`, the Tate–Shafarevich group of `formal-conjectures` is canonically isomorphic to Tau Ceti's
`E.sha`. -/
def tateShafarevichEquivSha (E : WeierstrassCurve K) [E.IsElliptic] :
    FormalConjectures.tateShafarevich E.toAffine ≃+ E.sha :=
  let e := (globalCohomologyEquiv E).symm
  { toFun := fun x ↦ ⟨e x.val, (globalCohomologyEquiv_mem_tateShafarevich_iff E (e x.val)).mp
      (by simp [e])⟩
    invFun := fun y ↦ ⟨globalCohomologyEquiv E y.val,
      (globalCohomologyEquiv_mem_tateShafarevich_iff E y.val).mpr y.property⟩
    left_inv := fun x ↦ Subtype.ext (by simp [e])
    right_inv := fun y ↦ Subtype.ext (by simp [e])
    map_add' := fun x₁ x₂ ↦ Subtype.ext (by simp [e]) }

/-- **Finiteness bridge for `Ш`**: `FormalConjectures.tateShafarevich E.toAffine` is finite if and
only if Tau Ceti's `E.sha` is finite. -/
theorem finite_tateShafarevich_iff_finite_sha (E : WeierstrassCurve K) [E.IsElliptic] :
    Finite (FormalConjectures.tateShafarevich E.toAffine) ↔ Finite E.sha :=
  Equiv.finite_iff (tateShafarevichEquivSha E).toEquiv

/-- **Cardinality bridge for `Ш`**: `Nat.card (FormalConjectures.tateShafarevich E.toAffine)` equals
`Nat.card E.sha`. -/
theorem natCard_tateShafarevich_eq_natCard_sha (E : WeierstrassCurve K) [E.IsElliptic] :
    Nat.card (FormalConjectures.tateShafarevich E.toAffine) = Nat.card E.sha :=
  Nat.card_congr (tateShafarevichEquivSha E).toEquiv

end AllPlaces

end TauTrack.BSDBridge
