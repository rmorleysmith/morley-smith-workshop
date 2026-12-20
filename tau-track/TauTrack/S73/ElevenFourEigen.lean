module

public import TauTrack.S73.ElevenFourCongruence
public import TauTrack.LevelEleven.Hecke
public import TauTrack.S52.EtaPairEigen
import all Mathlib.NumberTheory.ModularForms.OrderAtInfty
import all TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient
import all Mathlib.Analysis.Asymptotics.Defs
import all Mathlib.Basic.Complex.Basic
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
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.DirectSum.AddChar
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ModEq
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Antidiag.Tendsto
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.Hom.Lattice
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.Regular.Pi
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Basic.Real.Embedding
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Products.Bifunctor
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Enumerative.Pentagonal.Ring
import Mathlib.Control.Lawful
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.FieldTheory.PrimeField
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import Mathlib.GroupTheory.Perm.ConjAct
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.FiniteSpan
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.ModularForms.QExpansionInjective
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Order.Monotone.Extension
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Valuation.Archimedean
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.ExtrClosure
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Semicontinuity.Lindelof
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Group.Finset.Attach
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.LinearRecurrence.OrderTwo
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.Submodule.Invariant
import TauCeti.Algebra.Module.Submodule.Ker
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.OneSidedDerivLimit
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive
import TauCeti.Analysis.Complex.UpperHalfPlane.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.Cauchy.Goursat
import TauCeti.Analysis.Contour.Cauchy.IntegralFormula
import TauCeti.Analysis.Contour.Chord.QuotientAsymptotics
import TauCeti.Analysis.Contour.ConditionDischarge
import TauCeti.Analysis.Contour.Crossing.Finiteness
import TauCeti.Analysis.Contour.Crossing.Monotonicity
import TauCeti.Analysis.Contour.Crossing.PVAggregation
import TauCeti.Analysis.Contour.Crossing.Windows
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.Curve.IntegralBound
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import TauCeti.Analysis.Contour.Dixon.H1Diff
import TauCeti.Analysis.Contour.Dixon.H2.Bound
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.Dixon.Liouville
import TauCeti.Analysis.Contour.ExitTime
import TauCeti.Analysis.Contour.FlatnessOne
import TauCeti.Analysis.Contour.HigherOrder.Asymptotics
import TauCeti.Analysis.Contour.HigherOrder.CPV
import TauCeti.Analysis.Contour.InvSubCPVExistence
import TauCeti.Analysis.Contour.PerWindow.CPV
import TauCeti.Analysis.Contour.PerWindow.HigherOrder
import TauCeti.Analysis.Contour.PolarPart.CPV
import TauCeti.Analysis.Contour.Residue.Assembly
import TauCeti.Analysis.Contour.Residue.RegularPart
import TauCeti.Analysis.Contour.SectorCancellation
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Analysis.Contour.Winding.Continuity
import TauCeti.Analysis.Contour.Winding.Number.Partition
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Analysis.Contour.WindowSplitting
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.Fourier.Poisson.Periodic
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Analysis.Normed.Module.Multilinear.Basis
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.SpecialFunctions.Exp.Summable
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Complex.ConjZPow
import TauCeti.Basic.Real.Sign
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Fin.Rev
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Range
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.Int.CongrAllPrimes
import TauCeti.Data.Int.GCD
import TauCeti.Data.Int.LinearCongruence
import TauCeti.Data.Int.Progression
import TauCeti.Data.Int.Round
import TauCeti.Data.Int.Sign
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Matrix.ZMod
import TauCeti.Data.Multiset.Filter
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Nat.Carry
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Set.Lattice
import TauCeti.Data.Set.PowersetCard
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OnePoint
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Sqrt
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.JorgensenSequence
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.QuotientGroup.ThirdIso
import TauCeti.GroupTheory.Rank
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Antitranspose
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Split
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.LinearAlgebra.QuadraticForm.Even
import TauCeti.LinearAlgebra.QuadraticForm.FourSquares
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Equality
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Real
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.Bernoulli.Basic
import TauCeti.NumberTheory.FloorSum
import TauCeti.NumberTheory.GCDMatrix
import TauCeti.NumberTheory.HeckeRing.GL2.AntiInvolution
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CoprimeRepresentative
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.MeanSquare
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.Modular.Acyclicity
import TauCeti.NumberTheory.ModularForms.AtkinLehner.DoubleCoset
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.DedekindEta.Scaled.Kronecker
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Squarefree
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.FiniteZeros
import TauCeti.NumberTheory.ModularForms.Fricke.Hecke
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Conjugation
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientCriterion
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.BoundaryPairing
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Decomposition
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.ExcisionSeparation
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Interior
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.OnCurveCapture
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.PieceLog
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.ValencePV
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.NonCorner.Arc
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.NonCorner.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.NonCorner.Vertical
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Rho.AddOne.Geometry
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Rho.AddOne.Value
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Rho.Value
import TauCeti.NumberTheory.ModularForms.LevelOne.LFunction
import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.LValue
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.Acyclicity
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.TraceReduction
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Injective
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
import TauCeti.NumberTheory.ModularForms.Petersson.Conjugate
import TauCeti.NumberTheory.ModularForms.Primitive
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.Order.Filter.AtTopBot.Finset
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Order.Preorder.Finite
import TauCeti.Order.WithBot
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Span
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.Valuation.Discrete.Normalize
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValueGroupTransport
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Closure
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Frontier
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Antilipschitz
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.Pi
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite
import all TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import all TauCeti.NumberTheory.ModularForms.DiamondOperators
import all TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import all TauTrack.LevelEleven.CuspForm
import all TauTrack.S52.EtaPairForm
import Mathlib.Tactic.Explode.Datatypes
import Mathlib.Tactic.Inclusion.Core.Extensions
import Mathlib.Tactic.Inclusion.Core.Types
import Mathlib.Tactic.ProdAssoc

/-!
# `f = h + √3·g²` is a Hecke eigenform: it is 11.4.a.a

S73 round 3, target 3, continued (`ElevenFourCongruence.lean` has the congruence). Here:

* `ratio`, `cuspForm_span`: **`S₄(Γ₀(11)) = ℂg² ⊕ ℂgE₂*`.** A cusp form `F` of weight 4 divided by
  `g = η(z)²η(11z)²` is a modular form of weight 2: `g` has no zeros in `ℍ` and vanishes to
  exactly one step of the local parameter at each cusp (`etaPairOrder_of_dvd`,
  `etaPairOrder_of_not_dvd`, S52), while `F` vanishes to at least one step. And
  `M₂(Γ₀(11)) = ℂE₂* ⊕ ℂg` (`M2_span`: TauCeti's constant-term criterion and
  `cuspForm_eq_coeff_one_smul`). This is the S52 `EtaPairEigen` argument with weights `4 − 2`.
* `hk`, `coeff_hk`, `hk_comm`: the Hecke operators `Tₙ` on `S₄(Γ₀(11))`, the coefficient formula
  `a_m(Tₙ F) = ∑_{d ∣ (m, n), 11 ∤ d} d³ a_{mn/d²}(F)`, and commutativity (TauCeti's Atkin–Lehner
  anti-involution).
* `hk_two_fS`: `T₂ f_s = (1 + s) f_s` for `f_s = (6/10 + s)g² − (1/10)gE₂*` and `s² = 3`, by Sturm.
* `hk_fS`: **`Tₙ f_s = a_n(f_s) f_s` for every `n ≥ 1`.** `Tₙ f_s` lies in the `(1 + s)`-eigenspace
  of `T₂` (commutativity), which is the line `ℂf_s` because `f_s, f_{−s}` span `S₄(Γ₀(11))` and
  `1 + s ≠ 1 − s`.
-/

@[expose] public section

open UpperHalfPlane ModularForm TauCeti.EisensteinSeries TauCeti TauCeti.ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ConjAct Filter Asymptotics HeckeRing.GL2
open scoped MatrixGroups Real Pointwise Topology

namespace TauTrack.S73.ElevenFour

open TauTrack TauTrack.ElevenFive TauTrack.S52

/-! ## `M₂(Γ₀(11)) = ℂE₂* ⊕ ℂg` -/

theorem M2_span (m : ModularForm Γ₁₁ 2) : ∃ a c : ℂ, m = a • eF + c • gF := by
  have hmem : m - (constantTermAt 1 m / (1 - ((11 : ℕ) : ℂ))) • correctedE2 11 ∈
      cuspFormSubmodule Γ₁₁ 2 :=
    (sub_smul_correctedE2_mem_cuspFormSubmodule_iff m _).mpr rfl
  obtain ⟨g, hg⟩ := hmem
  refine ⟨constantTermAt 1 m / (1 - ((11 : ℕ) : ℂ)), (qExpansion 1 g).coeff 1, ?_⟩
  rw [← map_smul, ← cuspForm_eq_coeff_one_smul g, hg]
  abel

/-! ## Dividing a weight-4 cusp form by `g` -/

theorem h112 : 2 * (11 + 1) = 24 := by norm_num

/-- `g` is S52's `η(z)²η(11z)²` on `Γ₁(11)`, pointwise. -/
theorem eta11Form_eq_etaPair (τ : ℍ) : eta11Form τ = etaPairCuspForm 11 2 h112 τ := by
  rw [etaPairCuspForm_apply, coe_eta11Form, eta11, etaSq, etaSq, coe_scaleGL_smul]

theorem eta11Form_ne_zero' (τ : ℍ) : eta11Form τ ≠ 0 := by
  rw [eta11Form_eq_etaPair]
  exact etaPairCuspForm_ne_zero 11 2 h112 τ

/-- The slash of a quotient in weight 2 is the quotient of the slashes in weights 4 and 2. -/
theorem div_slash_two (g f : ℍ → ℂ) (σ : SL(2, ℤ)) :
    (fun τ ↦ g τ / f τ) ∣[(2 : ℤ)] σ = fun τ ↦ (g ∣[(4 : ℤ)] σ) τ / (f ∣[(2 : ℤ)] σ) τ := by
  ext τ
  simp only [ModularForm.SL_slash_apply]
  have hd : denom σ τ ≠ 0 := UpperHalfPlane.denom_ne_zero σ τ
  rw [mul_div_mul_comm, show (-4 : ℤ) = -2 + -2 by norm_num, zpow_add₀ hd,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ hd)]

/-- **The quotient is bounded at a cusp** (the S52 argument with a weight-4 numerator). -/
theorem isBoundedAtImInfty_div_slash4 (F : CuspForm ((Gamma1 11).map (mapGL ℝ)) 4)
    (σ : SL(2, ℤ)) {w : ℝ} (hw : 0 < w)
    (hper : w ∈ (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 11).map (mapGL ℝ)).strictPeriods)
    (hL : ((etaQuotientOrder 11 (fun _ ↦ ((2 : ℕ) : ℤ)) (σ 1 0) : ℚ) : ℝ) = 1 / w) :
    IsBoundedAtImInfty ((fun τ ↦ F τ / etaPairCuspForm 11 2 h112 τ) ∣[(2 : ℤ)] σ) := by
  have h1p : (1 : ℕ) ≠ 11 := by norm_num
  have hk : ∑ δ ∈ (11 : ℕ).divisors, (fun _ ↦ ((2 : ℕ) : ℤ)) δ = 2 * ((2 : ℕ) : ℤ) := by
    rw [(Fact.out : Nat.Prime 11).divisors, Finset.sum_pair h1p]; ring
  set G := CuspForm.translate F (mapGL ℝ σ) with hGdef
  set Φ := CuspForm.translate (etaPairCuspForm 11 2 h112) (mapGL ℝ σ) with hΦdef
  have hcusp : Fact (IsCusp OnePoint.infty
      (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 11).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hw hper⟩
  have hGcoe : (G : ℍ → ℂ) = (F : ℍ → ℂ) ∣[(4 : ℤ)] σ := rfl
  have hΦcoe : (Φ : ℍ → ℂ) = (etaPairCuspForm 11 2 h112 : ℍ → ℂ) ∣[((2 : ℕ) : ℤ)] σ := rfl
  have hG : (G : ℍ → ℂ) =O[atImInfty] fun τ ↦ Real.exp (-2 * π * τ.im / w) :=
    CuspFormClass.exp_decay_atImInfty G hw hper
  have hΦτ : ∀ τ : ℍ, Φ τ ≠ 0 := by
    intro τ
    have e : Φ τ = ((etaPairCuspForm 11 2 h112 : ℍ → ℂ) ∣[((2 : ℕ) : ℤ)] σ) τ := rfl
    rw [e, ModularForm.SL_slash_apply]
    exact mul_ne_zero (etaPairCuspForm_ne_zero 11 2 h112 _)
      (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero σ τ))
  have hΦne : (Φ : ℍ → ℂ) ≠ 0 := fun h0 ↦ hΦτ UpperHalfPlane.I (congrFun h0 _)
  have hord : orderAtInfty (Φ : ℍ → ℂ) =
      (((etaQuotientOrder 11 (fun _ ↦ ((2 : ℕ) : ℤ)) (σ 1 0) : ℚ) : ℝ) : EReal) := by
    rw [hΦcoe]
    exact orderAtInfty_etaQuotient_slash 11 (fun _ ↦ ((2 : ℕ) : ℤ)) hk σ
  have hΦ := UpperHalfPlane.isTheta_orderAtInfty hw
    (SlashInvariantFormClass.periodic_comp_ofComplex Φ hper) (ModularFormClass.holo Φ)
    (ModularFormClass.bdd_at_infty Φ) hΦne
  rw [hord, EReal.toReal_coe, hL] at hΦ
  have hexp : (fun τ : ℍ ↦ Real.exp (-2 * π * τ.im / w)) =
      fun τ : ℍ ↦ Real.exp (-(2 * π * τ.im * (1 / w))) := by
    funext τ
    congr 1
    ring
  rw [hexp] at hG
  have hGΦ : (G : ℍ → ℂ) =O[atImInfty] (Φ : ℍ → ℂ) := hG.trans hΦ.isBigO_symm
  rw [div_slash_two, ← hGcoe, show ((etaPairCuspForm 11 2 h112 : ℍ → ℂ) ∣[(2 : ℤ)] σ) =
    (Φ : ℍ → ℂ) from hΦcoe.symm]
  obtain ⟨C, hC⟩ := hGΦ.bound
  refine IsBigO.of_bound C (hC.mono fun τ hτ ↦ ?_)
  rw [norm_div, Pi.one_apply, norm_one, mul_one]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hΦτ τ))).mpr hτ

theorem isBoundedAtImInfty_div_slash4_all (F : CuspForm ((Gamma1 11).map (mapGL ℝ)) 4)
    (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun τ ↦ F τ / etaPairCuspForm 11 2 h112 τ) ∣[(2 : ℤ)] σ) := by
  have hp0 : (0 : ℝ) < (11 : ℕ) := by norm_num
  by_cases hc : ((11 : ℕ) : ℤ) ∣ σ 1 0
  · refine isBoundedAtImInfty_div_slash4 F σ one_pos (one_mem_strictPeriods_conj 11 σ hc) ?_
    rw [etaPairOrder_of_dvd 11 2 h112 hc]
    norm_num
  · refine isBoundedAtImInfty_div_slash4 F σ hp0
      (natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (Subgroup.map_mono (Gamma_le_Gamma1 11)) σ) ?_
    rw [etaPairOrder_of_not_dvd 11 2 h112 hc]
    push_cast
    rfl

theorem gamma1_le : ((Gamma1 11).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ₁₁ :=
  Subgroup.map_mono (Gamma1_le_Gamma0 11)

/-- `F/g` as a modular form of weight 2 on `Γ₀(11)`, for a cusp form `F` of weight 4. -/
noncomputable def ratio (F : CuspForm Γ₁₁ 4) : ModularForm Γ₁₁ 2 where
  toFun τ := F τ / eta11Form τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    have hg : (F : ℍ → ℂ) ∣[(4 : ℤ)] A = F :=
      SlashInvariantForm.slash_action_eqn F _ (Subgroup.mem_map_of_mem _ hA)
    have hf : (eta11Form : ℍ → ℂ) ∣[(2 : ℤ)] A = eta11Form :=
      SlashInvariantForm.slash_action_eqn eta11Form _ (Subgroup.mem_map_of_mem _ hA)
    change (fun τ ↦ F τ / eta11Form τ) ∣[(2 : ℤ)] A = _
    rw [div_slash_two, hg, hf]
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hg := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo F)
    have hf := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo eta11Form)
    exact hg.div hf fun z _ ↦ eta11Form_ne_zero' _
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    intro γ _
    have h := isBoundedAtImInfty_div_slash4_all (CuspForm.restrict gamma1_le F) γ
    have e : (fun τ ↦ F τ / eta11Form τ) =
        fun τ ↦ (CuspForm.restrict gamma1_le F) τ / etaPairCuspForm 11 2 h112 τ := by
      funext τ
      rw [eta11Form_eq_etaPair]
      rfl
    rw [e]
    exact h

theorem ratio_apply (F : CuspForm Γ₁₁ 4) (τ : ℍ) : ratio F τ = F τ / eta11Form τ := rfl

/-- `g²` as a cusp form. -/
noncomputable def ggC : CuspForm Γ₁₁ 4 := eta11Form.mulModularForm gF

/-- `g·E₂*` as a cusp form. -/
noncomputable def geC : CuspForm Γ₁₁ 4 := eta11Form.mulModularForm eF

theorem ggC_apply (τ : ℍ) : ggC τ = eta11Form τ * eta11Form τ := rfl

theorem geC_apply (τ : ℍ) : geC τ = eta11Form τ * correctedE2 11 τ := rfl

/-- **`S₄(Γ₀(11)) = ℂg² + ℂgE₂*`.** -/
theorem cuspForm_span (F : CuspForm Γ₁₁ 4) : ∃ c a : ℂ, F = c • ggC + a • geC := by
  obtain ⟨a, c, h⟩ := M2_span (ratio F)
  refine ⟨c, a, ?_⟩
  ext τ
  have h1 := congrArg (fun m : ModularForm Γ₁₁ 2 ↦ m τ) h
  simp only [ratio_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1
  have hg := eta11Form_ne_zero' τ
  have hF : F τ = (F τ / eta11Form τ) * eta11Form τ := (div_mul_cancel₀ _ hg).symm
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, ggC_apply, geC_apply,
    smul_eq_mul, smul_eq_mul, hF, h1]
  have : (gF : ℍ → ℂ) τ = eta11Form τ := rfl
  rw [this]
  ring


/-! ## Hecke operators on `S₄(Γ₀(11))` -/

/-- The Hecke operator `Tₙ` on `S₄(Γ₀(11))`. -/
noncomputable def hk (n : ℕ) : Module.End ℂ (CuspForm Γ₁₁ 4) :=
  (cuspFormCharSpaceOneEquiv 11 4).conj
    (heckeRingHomCuspCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ) (heckeTCompositeGamma0 11 n))

/-- **The coefficient formula** `a_m(Tₙ F) = ∑_{d ∣ (m, n), 11 ∤ d} d³ a_{mn/d²}(F)`. -/
theorem coeff_hk {n : ℕ} (hn : n ≠ 0) (g : CuspForm Γ₁₁ 4) (m : ℕ) :
    (qExpansion 1 (hk n g)).coeff m = ∑ d ∈ (Nat.gcd m n).divisors,
      (if 11 ∣ d then 0 else (d : ℂ) ^ 3) * (qExpansion 1 g).coeff (m * n / d ^ 2) := by
  have h := qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 (N := 11) (k := 4)
    (χ := 1) hn ((cuspFormCharSpaceOneEquiv 11 4).symm g) m
  have e1 : ⇑(hk n g) = ⇑((heckeRingHomCuspCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)
      (heckeTCompositeGamma0 11 n) ((cuspFormCharSpaceOneEquiv 11 4).symm g) :
        cuspFormCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)) :
        CuspForm ((Gamma1 11).map (mapGL ℝ)) 4) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have e2 : ⇑(((cuspFormCharSpaceOneEquiv 11 4).symm g :
      cuspFormCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)) : CuspForm ((Gamma1 11).map (mapGL ℝ)) 4) =
        ⇑g := by
    rw [coe_cuspFormCharSpaceOneEquiv_symm_apply]
    rfl
  rw [e1, h]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [trivChar_apply, e2]
  split_ifs <;> simp

/-- **The Hecke operators on `S₄(Γ₀(11))` commute** (the Hecke ring of `Γ₀(11)` is commutative,
by TauCeti's Atkin–Lehner anti-involution). -/
theorem hk_comm (m n : ℕ) : hk m * hk n = hk n * hk m := by
  have h : heckeTCompositeGamma0 11 m * heckeTCompositeGamma0 11 n =
      heckeTCompositeGamma0 11 n * heckeTCompositeGamma0 11 m :=
    HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution 11)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self 11) _ _
  have hφ := congrArg (heckeRingHomCuspCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)) h
  rw [map_mul, map_mul] at hφ
  simp only [hk, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp]
  rw [← Module.End.mul_eq_comp, hφ, Module.End.mul_eq_comp]

/-! ## The eigenforms `f_{±√3}` -/

/-- `f_s = (6/10 + s)·g² − (1/10)·gE₂*`; `f_{√3}` is `fPlus` as a cusp form. -/
noncomputable def fS (s : ℂ) : CuspForm Γ₁₁ 4 := ((6 / 10 : ℂ) + s) • ggC - (1 / 10 : ℂ) • geC

/-- The coefficient functional on `S₄(Γ₀(11))`. -/
noncomputable def cc (m : ℕ) : CuspForm Γ₁₁ 4 →ₗ[ℂ] ℂ :=
  CuspForm.qExpansionCoeffₗ (Γ := Γ₁₁) zero_lt_one one_mem_strictPeriods_Γ₁₁ 4 m

theorem cc_apply (m : ℕ) (f : CuspForm Γ₁₁ 4) : cc m f = (qExpansion 1 f).coeff m :=
  CuspForm.qExpansionCoeffₗ_apply _ _ _ _

theorem coeff_ggC (n : ℕ) : (qExpansion 1 ggC).coeff n = (G2 n : ℂ) := by
  have e : (⇑ggC : ℍ → ℂ) = ⇑gg := rfl
  rw [e, coeff_gg]

theorem coeff_geC (n : ℕ) : (qExpansion 1 geC).coeff n = (GE n : ℂ) := by
  have e : (⇑geC : ℍ → ℂ) = ⇑ge := rfl
  rw [e, coeff_ge]

/-- `a_n(f_s) = h(n) + s·G₂(n)`. -/
theorem coeff_fS (s : ℂ) (n : ℕ) :
    (qExpansion 1 (fS s)).coeff n = (hI n : ℂ) + s * (G2 n : ℂ) := by
  rw [← cc_apply, fS]
  simp only [map_sub, map_smul, smul_eq_mul, cc_apply, coeff_ggC, coeff_geC]
  have hc : (10 : ℂ) * (hI n : ℂ) = 6 * (G2 n : ℂ) - (GE n : ℂ) := by exact_mod_cast hI_spec n
  linear_combination (-1 / 10 : ℂ) * hc

theorem coe_fS_sqrt : (⇑(fS (Real.sqrt 3 : ℂ)) : ℍ → ℂ) = ⇑fPlus := rfl

/-- `h(n)` and `G₂(n)` for `n ≤ 8`. -/
theorem hG_vals :
    (hI 0 = 0 ∧ G2 0 = 0) ∧ (hI 1 = 1 ∧ G2 1 = 0) ∧ (hI 2 = 1 ∧ G2 2 = 1) ∧
      (hI 3 = -1 ∧ G2 3 = -4) ∧ (hI 4 = -4 ∧ G2 4 = 2) ∧ (hI 6 = -13 ∧ G2 6 = -5) ∧
      (hI 8 = -6 ∧ G2 8 = -10) := by
  obtain ⟨n3, n4, n5, n6, n7, n8, n9, n10⟩ := newform11_vals
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sigmaStar_vals
  simp [hI, G2, GE, conv, eI, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, newform11_zero, newform11_one, newform11_two, n3, n4, n5, n6, n7, n8,
    s1, s2, s3, s4, s5, s6, s7, s8]

theorem toModularForm_injective {F G : CuspForm Γ₁₁ 4}
    (h : CuspForm.toModularFormₗ F = CuspForm.toModularFormₗ G) : F = G :=
  CuspForm.ext fun τ ↦ congrFun (congrArg DFunLike.coe h) τ

/-- **`T₂ f_s = (1 + s) f_s`** when `s² = 3`, by Sturm's bound (coefficients up to `q⁸`). -/
theorem hk_two_fS {s : ℂ} (hs : s ^ 2 = 3) : hk 2 (fS s) = (1 + s) • fS s := by
  refine toModularForm_injective ?_
  have hw : Γ₁₁.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 11
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₁₁] at hi
  have hi4 : i ≤ 4 := by simpa using hi
  rw [hw]
  have e1 : ∀ X : CuspForm Γ₁₁ 4,
      (qExpansion 1 (CuspForm.toModularFormₗ X)).coeff i = cc i X := fun X ↦ by
    rw [cc_apply]
    rfl
  rw [e1, e1, map_smul, cc_apply, cc_apply, coeff_hk two_ne_zero, smul_eq_mul]
  obtain ⟨⟨h0, g0⟩, ⟨h1, g1⟩, ⟨h2, g2⟩, ⟨h3, g3⟩, ⟨h4, g4⟩, ⟨h6, g6⟩, ⟨h8, g8⟩⟩ := hG_vals
  have d1 : Nat.divisors 1 = {1} := by decide
  have d2 : Nat.divisors 2 = {1, 2} := by decide
  interval_cases i
  · simp [d2, coeff_fS, h0, g0]
  · simp [d1, coeff_fS, h1, g1, h2, g2]
  · simp [d2, coeff_fS, h1, g1, h2, g2, h4, g4]
    linear_combination (-1 : ℂ) * hs
  · simp [d1, coeff_fS, h3, g3, h6, g6]
    linear_combination (4 : ℂ) * hs
  · simp [d2, coeff_fS, h2, g2, h4, g4, h8, g8]
    linear_combination (-2 : ℂ) * hs


theorem fS_ne_zero (s : ℂ) : fS s ≠ 0 := by
  intro h
  have h1 := congrArg (cc 1) h
  rw [map_zero, cc_apply, coeff_fS] at h1
  obtain ⟨-, ⟨h1', g1'⟩, -⟩ := hG_vals
  simp [h1', g1'] at h1

/-- `f_s` and `f_{−s}` span `S₄(Γ₀(11))` when `s ≠ 0`. -/
theorem exists_eq_fS_add {s : ℂ} (hs0 : s ≠ 0) (F : CuspForm Γ₁₁ 4) :
    ∃ x y : ℂ, F = x • fS s + y • fS (-s) := by
  obtain ⟨c, a, h⟩ := cuspForm_span F
  refine ⟨(c + 6 * a) / (2 * s) - 5 * a, -((c + 6 * a) / (2 * s)) - 5 * a, ?_⟩
  rw [h, fS, fS]
  match_scalars <;> field_simp <;> ring

/-- **`f_s` is an eigenform of every Hecke operator**: `Tₙ f_s = a_n(f_s) f_s` for `n ≥ 1` and
`s² = 3`. So `f_{√3} = fPlus` is the newform 11.4.a.a. -/
theorem hk_fS {s : ℂ} (hs : s ^ 2 = 3) {n : ℕ} (hn : n ≠ 0) :
    hk n (fS s) = (qExpansion 1 (fS s)).coeff n • fS s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hs' : (-s) ^ 2 = 3 := by rw [neg_sq]; exact hs
  have hT2 : hk 2 (hk n (fS s)) = (1 + s) • hk n (fS s) := by
    have e := congrArg (fun T : Module.End ℂ (CuspForm Γ₁₁ 4) ↦ T (fS s)) (hk_comm 2 n)
    simp only [mul_apply_eq_comp] at e
    rw [e, hk_two_fS hs, map_smul]
  obtain ⟨x, y, hxy⟩ := exists_eq_fS_add hs0 (hk n (fS s))
  have hy : y = 0 := by
    have h1 := hT2
    rw [hxy, map_add, map_smul, map_smul, hk_two_fS hs, hk_two_fS hs'] at h1
    have h2 : (y * (-2 * s)) • fS (-s) = 0 := by
      rw [← sub_eq_zero] at h1
      rw [← h1]
      module
    rcases smul_eq_zero.mp h2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h (mul_ne_zero (by norm_num) hs0)
    · exact absurd h (fS_ne_zero _)
  rw [hy, zero_smul, add_zero] at hxy
  have hx : x = (qExpansion 1 (fS s)).coeff n := by
    have h1 := congrArg (cc 1) hxy
    rw [map_smul, cc_apply, cc_apply, smul_eq_mul, coeff_fS s 1, coeff_hk hn] at h1
    obtain ⟨-, ⟨h1', g1'⟩, -⟩ := hG_vals
    simpa [h1', g1'] using h1.symm
  rw [hxy, hx]

/-- **`fPlus` is a Hecke eigenform**: `Tₙ f = a_n(f) f` for every `n ≥ 1`, for
`f = h + √3·g²` (as the cusp form `fS √3`). -/
theorem hk_fPlus {n : ℕ} (hn : n ≠ 0) :
    hk n (fS (Real.sqrt 3 : ℂ)) =
      (qExpansion 1 (fS (Real.sqrt 3 : ℂ))).coeff n • fS (Real.sqrt 3 : ℂ) := by
  refine hk_fS ?_ hn
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num


/-- **S73 target 3, headline.** The cusp form `f = fS √3 ∈ S₄(Γ₀(11))` is a Hecke eigenform with
`a_n(f) = h(n) + √3·G₂(n)`, `h, G₂` integer valued, and
`h(n) + 8G₂(n) ≡ σ₃(n) − σ₃(n/11) (mod 61)`: under `ℤ[√3] → 𝔽₆₁`, `√3 ↦ 8`, the newform 11.4.a.a
reduces to the Eisenstein series `E₄(z) − E₄(11z)`. -/
theorem eleven_four_eisenstein_61 {n : ℕ} (hn : n ≠ 0) :
    hk n (fS (Real.sqrt 3 : ℂ)) =
        (qExpansion 1 (fS (Real.sqrt 3 : ℂ))).coeff n • fS (Real.sqrt 3 : ℂ) ∧
      (qExpansion 1 (fS (Real.sqrt 3 : ℂ))).coeff n = (hI n : ℂ) + (Real.sqrt 3 : ℂ) * (G2 n : ℂ) ∧
      hI n + 8 * G2 n ≡ (ArithmeticFunction.sigma 3 n : ℤ) - s3b n [ZMOD 61] :=
  ⟨hk_fPlus hn, coeff_fS _ n, congruence61 hn⟩

end TauTrack.S73.ElevenFour
