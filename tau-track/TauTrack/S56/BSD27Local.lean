module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import TauTrack.S48.BSD11
public import TauTrack.S52.Rank27
import all Mathlib.Algebra.Group.Irreducible.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Finite.Defs
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.ZMod.Defs
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all Mathlib.RingTheory.Henselian
import all Mathlib.RingTheory.Ideal.Span
import all Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import all Mathlib.RingTheory.LocalRing.ResidueField.Defs
import all Mathlib.RingTheory.Valuation.ValuationSubring
import all Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.Tactic.Hint
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.WorkedExamples
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.S52.Rank27
import Aesop.Search.Queue
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Invariance
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.RootsOfUnity.ZMod
import TauCeti.RingTheory.Subring.Torsion
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel.ValuativeExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
import TauCeti.Data.Set.Finite
import TauCeti.Data.ZMod.ExactDivisor
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.Two
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.MvPolynomial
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
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Floor.Extended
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
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecificLimits.RCLike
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
import Mathlib.Combinatorics.Enumerative.Pentagonal.Ring
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import Mathlib.GroupTheory.Perm.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Fin.SuccAboveOrderIso
import Mathlib.Order.Monotone.Extension
import Mathlib.Order.Monotone.Odd
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.DivisionRing
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.ExtrClosure
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Group.Finset.Attach
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.CubicDiscriminant
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Homology.Opposite
import TauCeti.Algebra.LinearRecurrence.OrderTwo
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.LocalizedModule.Lift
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
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Invertible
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Four
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Three
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Finite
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.RelativeApproximation
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Real.Sign
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.ENNReal
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.Int.LinearCongruence
import TauCeti.Data.Int.Progression
import TauCeti.Data.Int.Round
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Multiset.Filter
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Nat.Carry
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Prime.IntCast
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.OnePoint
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
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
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
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Split
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Hausdorff.FiberCardinality
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.NumberTheory.HeckeRing.GL2.AntiInvolution
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CoprimeRepresentative
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.MeanSquare
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.DiscreteValuationRing
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.NumberTheory.LocalField.Unramified.Reduction
import TauCeti.NumberTheory.ModularForms.AtkinLehner.DoubleCoset
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.Fricke.Hecke
import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Conjugation
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
import TauCeti.NumberTheory.ModularForms.Petersson.Conjugate
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Northcott.Comparison
import TauCeti.Order.Preorder.Finite
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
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
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Norm.RelNorm
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.IntegralClosure.LinearSeparation
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.PurelyInseparable
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.Multiplicity
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Expand
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.RealEtale
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.Polynomial.Wronskian
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.InverseFunction
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.Congruence
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.Subsemiring.SpanSingleton
import TauCeti.RingTheory.Support.Basic
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.IsIntegral
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps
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
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Coinvariants.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Topology.Algebra.InfiniteSum.Extend
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.UniformRing
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Antilipschitz
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.PiNat
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Algebra.Ring.Subgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.RatFuncDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Frobenius
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
import all Mathlib.Algebra.Field.ZMod

/-!
# The local data of `y² + y = x³` (Cremona 27a3, LMFDB 27.a4): Tamagawa product 1, torsion of order 3

`E : y² + y = x³` over `ℚ` (`curve27a3` of S52; TauCeti's `curve27a4` is the same equation).

* `tamagawaNumberAt_curve27_of_notMem`: `c_v = 1` at every prime not containing 3 (the discriminant
  `−27` is a unit there).
* `isTateTerminal_curve27_integer`: over the integers of `ℚ₃`, Tate's algorithm stops at `II` on the
  equation obtained by the change of variables `(1, −1, 0, 1)`, which is
  `y² + 3y = x³ − 3x² + 3x − 3`.
* `tamagawaNumberAt_curve27_primeThree`: **`c₃ = 1`** (TauCeti's `tamagawaNumber_eq_tateLocalIndex`;
  the local index at `II` is 1).
* `tamagawaProduct_curve27`: **`∏_v c_v = 1`.**
* `card_point_curve27_zmod_five`, `card_point_curve27_zmod_seven`: 6 points over `𝔽₅`, 9 over `𝔽₇`.
* `card_torsion_curve27`: **`#E(ℚ)_tors = 3`**: the order divides `gcd(6, 9)` because reduction at 5
  and at 7 is injective on torsion (TauCeti's `card_torsion_dvd_card_reduction`), and it is not 1
  because `(0, 0)` is a point and `E(ℚ)` has rank 0 (S52 `finrank_point_curve27a3`), so every point
  is torsion.

The method is that of S48 stages 12(b)–12(d) for 11a1 (`Torsion11.lean`, `Tamagawa11.lean`).
Tate's algorithm, the Tamagawa numbers and the reduction of torsion are TauCeti's.
S56 stage 6 (`docs/S56-PLAN.md`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.WorkedExamples
open scoped WithZero

namespace TauTrack.S56

open TauTrack.S52

/-- **27a3 over `ℚ`**: `y² + y = x³`. -/
noncomputable abbrev E27Q : WeierstrassCurve ℚ := curve27a3.baseChange ℚ

theorem Δ_curve27a3 : curve27a3.Δ = -27 := Δ_curve27a4

/-- The algebra structure `ℚ → ℚ_v` of the completion (as in S48 `Tamagawa11.lean`). -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion27 (v : HeightOneSpectrum ℤ) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-! ### The Tamagawa numbers -/

/-- **`c_p = 1` for `p ≠ 3`.** -/
theorem tamagawaNumberAt_curve27_of_notMem (v : HeightOneSpectrum ℤ) (hv : (3 : ℤ) ∉ v.asIdeal) :
    E27Q.tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ] (E27Q.baseChange (v.adicCompletion ℚ)) :=
    isIntegral_of_exists_lift _ (by simp) (by simp) (by simp) (by simp) (by simp)
  have hΔ' : v.valuation ℚ E27Q.Δ = 1 := by
    have h1 : E27Q.Δ = algebraMap ℤ ℚ (-3 ^ 3) := by
      show (curve27a3.map (algebraMap ℤ ℚ)).Δ = _
      rw [map_Δ, Δ_curve27a3]
      norm_num
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    have hp : v.asIdeal.IsPrime := v.isPrime
    rw [neg_mem_iff] at h
    exact hv (hp.mem_of_pow_mem 3 h)
  have hE : (integralModel 𝒪[v.adicCompletion ℚ] (E27Q.baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'
  have : (E27Q.baseChange (v.adicCompletion ℚ)).HasGoodReduction 𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact E27Q.tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- **The prime `(3)` of `ℤ`.** -/
noncomputable def primeThree : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))

theorem primeThree_asIdeal : primeThree.asIdeal = Ideal.span {(3 : ℤ)} :=
  rfl

theorem eq_primeThree_of_mem (v : HeightOneSpectrum ℤ) (hv : (3 : ℤ) ∈ v.asIdeal) :
    v = primeThree := by
  apply HeightOneSpectrum.ext
  have hle : primeThree.asIdeal ≤ v.asIdeal := by
    rw [primeThree_asIdeal, Ideal.span_singleton_le_iff_mem]
    exact hv
  exact (primeThree.isMaximal.eq_of_le v.isPrime.ne_top hle).symm

/-- The Tamagawa product is the local factor at 3. -/
theorem tamagawaProduct_curve27_eq_at_three :
    E27Q.tamagawaProduct (R := ℤ) = E27Q.tamagawaNumberAt primeThree := by
  rw [tamagawaProduct_eq_prod _ {primeThree} fun v hv =>
    tamagawaNumberAt_curve27_of_notMem v fun h =>
      hv (Finset.mem_singleton.2 (eq_primeThree_of_mem v h)), Finset.prod_singleton]

theorem valued_three :
    Valued.v (algebraMap ℚ (primeThree.adicCompletion ℚ) 3) = WithZero.exp (-1 : ℤ) := by
  refine (primeThree.valuedAdicCompletion_eq_valuation' (K := ℚ) (3 : ℚ)).trans ?_
  have h : (3 : ℚ) = algebraMap ℤ ℚ 3 := by norm_num
  rw [h, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton primeThree (by norm_num) primeThree_asIdeal]

/-- **3 is a uniformiser of the integers of `ℚ₃`.** -/
theorem irreducible_three_integer : Irreducible (3 : 𝒪[primeThree.adicCompletion ℚ]) := by
  have hcoe : (((3 : 𝒪[primeThree.adicCompletion ℚ]) : primeThree.adicCompletion ℚ)) =
      algebraMap ℚ (primeThree.adicCompletion ℚ) 3 := by
    rw [map_ofNat]
    rfl
  have h1 : (3 : 𝒪[primeThree.adicCompletion ℚ]) ∈
      IsLocalRing.maximalIdeal 𝒪[primeThree.adicCompletion ℚ] := by
    have := (primeThree.mem_maximalIdeal_integer_pow_iff (K := ℚ)
      (x := (3 : 𝒪[primeThree.adicCompletion ℚ])) (n := 1)).2 (by rw [hcoe, valued_three]; simp)
    simpa using this
  have h2 : (3 : 𝒪[primeThree.adicCompletion ℚ]) ∉
      IsLocalRing.maximalIdeal 𝒪[primeThree.adicCompletion ℚ] ^ 2 := by
    rw [primeThree.mem_maximalIdeal_integer_pow_iff (K := ℚ), hcoe, valued_three, WithZero.exp_le_exp]
    norm_num
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[primeThree.adicCompletion ℚ]
  have hm := hϖ.maximalIdeal_eq
  rw [hm, Ideal.mem_span_singleton'] at h1
  obtain ⟨y, hy⟩ := h1
  have hyu : IsUnit y := by
    by_contra hy'
    have hy2 : y ∈ IsLocalRing.maximalIdeal 𝒪[primeThree.adicCompletion ℚ] := hy'
    rw [hm, Ideal.mem_span_singleton'] at hy2
    obtain ⟨z, hz⟩ := hy2
    apply h2
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨z, by rw [← hy, ← hz]; ring⟩
  rw [← hy]
  exact (irreducible_isUnit_mul hyu).2 hϖ

/-- **Tate's algorithm stops at `II` over the integers of `ℚ₃`**, on the equation
`y² + 3y = x³ − 3x² + 3x − 3` obtained from `y² + y = x³` by the change of variables
`(1, −1, 0, 1)`. -/
theorem isTateTerminal_curve27_integer :
    (((⟨1, -1, 0, 1⟩ : VariableChange ℤ) • curve27a3).map
      (Int.castRingHom 𝒪[primeThree.adicCompletion ℚ])).IsTateTerminal 3 .II := by
  have hirr := irreducible_three_integer
  have hdvd := Nat.prime_three.pow_dvd_intCast_iff
    (R := 𝒪[primeThree.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast hirr.ne_zero))
    (by exact_mod_cast hirr.not_isUnit)
  have h := (isTateTerminal_map_iff (W := (⟨1, -1, 0, 1⟩ : VariableChange ℤ) • curve27a3) (ϖ := (3 : ℤ))
    (Int.castRingHom 𝒪[primeThree.adicCompletion ℚ]) (s := .II)
    (fun n x => by simpa using hdvd n x)).2
    (by
      simp only [IsTateTerminal, variableChange_def, b₂]
      norm_num)
  simpa using h

local instance finiteQuotientInt27 (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- **The Tamagawa number of `y² + y = x³` at 3 is 1.** -/
theorem tamagawaNumberAt_curve27_primeThree : E27Q.tamagawaNumberAt primeThree = 1 := by
  classical
  let Kv := primeThree.adicCompletion ℚ
  let O := 𝒪[primeThree.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := ⟨1, -1, 0, 1⟩
  let W₀ : WeierstrassCurve O := (C₀ • curve27a3).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(3 : O)} :=
    irreducible_three_integer.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C₀.map (algebraMap ℤ Kv)) • (E27Q.baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, E27Q, WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (primeThree.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[primeThree.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (primeThree.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[primeThree.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 3 .II := by
    rw [hint]
    exact isTateTerminal_curve27_integer
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (primeThree.adicCompletion ℚ)) hϖ
    (s := .II) hterm]
  rfl

/-- **The Tamagawa product of `y² + y = x³` is 1.** -/
theorem tamagawaProduct_curve27 : E27Q.tamagawaProduct (R := ℤ) = 1 := by
  rw [tamagawaProduct_curve27_eq_at_three, tamagawaNumberAt_curve27_primeThree]

/-! ### The torsion -/

open Affine IsLocalRing in
/-- `y² + y = x³` over `𝔽_p`. -/
theorem equation_curve27_zmod (p : ℕ) (x y : ZMod p) :
    (curve27a3.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [Affine.equation_iff]
  simp

instance isElliptic_curve27_zmod_five : (curve27a3.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]
  decide

instance isElliptic_curve27_zmod_seven : (curve27a3.map (Int.castRingHom (ZMod 7))).IsElliptic := by
  rw [isElliptic_iff]
  decide

/-- **`y² + y = x³` has 6 points over `𝔽₅`**, with the point at infinity. -/
theorem card_point_curve27_zmod_five :
    Nat.card (curve27a3.map (Int.castRingHom (ZMod 5))).toAffine.Point = 6 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod 5 × ZMod 5 ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3)
      fun xy ↦ equation_curve27_zmod 5 xy.1 xy.2),
    Nat.card_eq_fintype_card]
  decide

/-- **`y² + y = x³` has 9 points over `𝔽₇`**, with the point at infinity. -/
theorem card_point_curve27_zmod_seven :
    Nat.card (curve27a3.map (Int.castRingHom (ZMod 7))).toAffine.Point = 9 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod 7 × ZMod 7 ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3)
      fun xy ↦ equation_curve27_zmod 7 xy.1 xy.2),
    Nat.card_eq_fintype_card]
  decide

/-- For `q ≥ 3` and every prime `p`, `p ∉ (q)^{p−1}`: the ramification condition under which
reduction modulo `q` is injective on the torsion subgroup. -/
theorem natCast_notMem_span_pow (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∉ Ideal.span {(q : ℤ)} ^ (p - 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  have h1 : (q : ℤ) ^ (p - 1) ≤ p := Int.le_of_dvd (by exact_mod_cast hp.pos) h
  have h2 : p < q ^ (p - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
    have hk : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one hp
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    have h4 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) hk
    have h5 : 3 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq k
    simp only [Nat.add_sub_cancel]
    omega
  have h2' : (p : ℤ) < (q : ℤ) ^ (p - 1) := by exact_mod_cast h2
  omega

open Affine in
/-- At a prime `q ≥ 5`, the order of the torsion subgroup divides the number of points over `𝔽_q`. -/
theorem card_torsion_dvd_card_zmod (q : ℕ) [hq : Fact q.Prime] (h3 : 3 ≤ q) (hq3 : q ≠ 3) :
    Nat.card (AddCommGroup.torsion E27Q.toAffine.Point) ∣
      Nat.card (curve27a3.map (Int.castRingHom (ZMod q))).toAffine.Point := by
  classical
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hq.out))
  have hv : v.asIdeal = Ideal.span {(q : ℤ)} := rfl
  have := curve27a3.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [Δ_curve27a3, hv, Ideal.mem_span_singleton, dvd_neg]
    intro h
    have h27 : q ∣ 3 ^ 3 := by exact_mod_cast h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three).mp (hq.out.dvd_of_dvd_pow h27)))
  have hdvd := Point.card_torsion_dvd_card_reduction (W := E27Q.toAffine) v
    (fun p hp => by rw [hv]; exact natCast_notMem_span_pow q h3 p hp)
  rwa [curve27a3.card_point_reduction_baseChange v q hv] at hdvd

/-- The order of the torsion subgroup divides 3. -/
theorem card_torsion_curve27_dvd_three :
    Nat.card (AddCommGroup.torsion E27Q.toAffine.Point) ∣ 3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h5 := card_torsion_dvd_card_zmod 5 (by norm_num) (by norm_num)
  have h7 := card_torsion_dvd_card_zmod 7 (by norm_num) (by norm_num)
  rw [card_point_curve27_zmod_five] at h5
  rw [card_point_curve27_zmod_seven] at h7
  exact Nat.dvd_gcd h5 h7

open Affine in
/-- `(0, 0)` is a nonsingular point of `y² + y = x³`. -/
theorem nonsingular_zero_zero : E27Q.toAffine.Nonsingular 0 0 := by
  show (curve27a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 0 0
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp

open Affine in
/-- **Every rational point of `y² + y = x³` is a torsion point**: the rank is 0 (S52). -/
theorem mem_torsion_curve27 (P : E27Q.toAffine.Point) :
    P ∈ AddCommGroup.torsion E27Q.toAffine.Point := by
  classical
  have hfg : AddGroup.FG E27Q.toAffine.Point := fg_point_of_numberField (W := E27Q.toAffine)
  have : Module.Finite ℤ E27Q.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ E27Q.toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_curve27a3
  obtain ⟨a, ha⟩ := @htors P
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero]
  exact ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩

open Affine in
/-- **The torsion subgroup of `E(ℚ)` has order 3**, for `E : y² + y = x³`. -/
theorem card_torsion_curve27 :
    Nat.card (AddCommGroup.torsion E27Q.toAffine.Point) = 3 := by
  classical
  rcases (Nat.dvd_prime Nat.prime_three).mp card_torsion_curve27_dvd_three with h | h
  · exfalso
    obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp h
    have h0 := @Subsingleton.elim _ hsub
      (⟨Point.some 0 0 nonsingular_zero_zero, mem_torsion_curve27 _⟩ :
        AddCommGroup.torsion E27Q.toAffine.Point) 0
    exact Point.some_ne_zero _ (congrArg Subtype.val h0)
  · exact h

end TauTrack.S56
