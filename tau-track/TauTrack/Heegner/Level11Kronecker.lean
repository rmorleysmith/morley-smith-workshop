module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.Polynomial.Roots
public import TauTrack.Szpiro.X0ElevenCurve
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Coordinate
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Laurent
import all TauCeti.Analysis.Meromorphic.Germ
import all TauCeti.Geometry.Hodge.Morphism
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import all TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import all TauCeti.RingTheory.HahnSeries.Map
import all TauCeti.RingTheory.LaurentSeries.Ramified
import all TauCeti.RingTheory.LaurentSeries.Rescale
import all TauCeti.Topology.PathComponent
import all TauTrack.CauchyDirichlet.Bell
import all TauTrack.LevelEleven.Basic
import all TauTrack.SerreDerivative.QExpansion
import all TauTrack.Szpiro.X0ElevenCurve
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
import all Mathlib.Algebra.MvPolynomial.Eval
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Two
import all Mathlib.Algebra.MonoidAlgebra.Defs
import all Mathlib.Algebra.Polynomial.Eval.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Finsupp.Defs
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Analysis.Complex.Periodic
import all Mathlib.Analysis.Meromorphic.Basic
import all Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Level-11 Hecke Kronecker Congruence `Ψ_ℓ, Ψ_ℓ^Y ∈ ℤ[1/30][X, Y][T]`

For every prime `ℓ ≥ 13`, we construct monic polynomials `psiX ℓ hℓ hℓ13` and
`psiY ℓ hℓ hℓ13` of degree `ℓ + 1` over `MvPolynomial (Fin 2) R30` (`R30 = ℤ[1/30]`) such that:

1. For every `τ : ℍ`, specializing at `(X τ, Y τ)` via `ringHomToComplex` yields the cyclic
   `ℓ`-isogeny polynomial `∏_{A ∈ primitiveReps ℓ} (T - f(A • τ))` for `f = X` and `Y`,
   so both vanish at every Hecke translate `A ∈ primitiveReps ℓ`.
2. Over any commutative ring `S` of characteristic `ℓ` (`30` is invertible since `ℓ ≥ 13`),
   both satisfy the Kronecker congruence modulo `ℓ`:
   `Ψ_ℓ(T, x, y) = (T - x ^ ℓ) * (T ^ ℓ - x)` and
   `Ψ_ℓ^Y(T, x, y) = (T - y ^ ℓ) * (T ^ ℓ - y)`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm TauCeti.UpperHalfPlane
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup Complex Filter Topology
open scoped MatrixGroups Real ArithmeticFunction.sigma Manifold LaurentSeries

namespace TauTrack.Heegner.Level11Kronecker

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour TauTrack.Szpiro

/-! ## Section 1: The ring `ℤ[1/30]` and evaluation interface -/

/-- The base ring `ℤ[1/30] = Localization.Away (30 : ℤ)`. -/
abbrev R30 : Type := Localization.Away (30 : ℤ)

noncomputable def inv30 : R30 := IsLocalization.Away.invSelf (30 : ℤ)

private theorem thirty_mul_inv30 : (30 : R30) * inv30 = 1 := by
  simpa [inv30] using IsLocalization.Away.mul_invSelf (S := R30) (30 : ℤ)

/-- Canonical ring homomorphism `ℤ[1/30] →+* ℂ`. -/
noncomputable def ringHomToComplex : R30 →+* ℂ :=
  IsLocalization.Away.lift (30 : ℤ) (g := Int.castRingHom ℂ)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private theorem ringHomToComplex_intCast (n : ℤ) : ringHomToComplex (n : R30) = (n : ℂ) := by
  simp [ringHomToComplex]

private theorem ringHomToComplex_inv30 : ringHomToComplex inv30 = (30 : ℂ)⁻¹ := by
  have h := congrArg ringHomToComplex thirty_mul_inv30
  rw [map_mul, map_ofNat, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

private theorem ringHomToComplex_injective : Function.Injective ringHomToComplex := by
  intro x y hxy
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (30 : ℤ) x
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (30 : ℤ) y
  have hx : ringHomToComplex x * (30 : ℂ) ^ m = a := by
    have := congrArg ringHomToComplex ha
    simpa [map_mul, map_pow, map_ofNat] using this
  have hy : ringHomToComplex y * (30 : ℂ) ^ n = b := by
    have := congrArg ringHomToComplex hb
    simpa [map_mul, map_pow, map_ofNat] using this
  have habC : ((a : ℂ) * (30 : ℂ) ^ n) = (b : ℂ) * (30 : ℂ) ^ m := by
    rw [← hx, ← hy, hxy]
    ring
  have hab : a * (30 : ℤ) ^ n = b * (30 : ℤ) ^ m := by
    exact_mod_cast habC
  have hunit : IsUnit ((30 : R30) ^ (m + n)) := by
    simpa [map_pow] using IsLocalization.Away.algebraMap_pow_isUnit (S := R30) (30 : ℤ) (m + n)
  apply hunit.mul_right_cancel
  calc x * (30 : R30) ^ (m + n)
      = (x * (30 : R30) ^ m) * (30 : R30) ^ n := by ring
    _ = algebraMap ℤ R30 (a * (30 : ℤ) ^ n) := by
        simpa [map_mul, map_pow] using congrArg (· * (30 : R30) ^ n) ha
    _ = algebraMap ℤ R30 (b * (30 : ℤ) ^ m) := by rw [hab]
    _ = (y * (30 : R30) ^ n) * (30 : R30) ^ m := by
        simpa [map_mul, map_pow] using (congrArg (· * (30 : R30) ^ m) hb).symm
    _ = y * (30 : R30) ^ (m + n) := by ring

private local instance nontrivial_R30 : Nontrivial R30 :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℂ) (by simpa using congrArg ringHomToComplex h)⟩⟩

theorem isUnit_thirty_of_charP (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (S : Type*) [CommRing S] [CharP S ℓ] : IsUnit ((Int.castRingHom S) 30) := by
  have hcop : Nat.Coprime 30 ℓ := by
    refine (hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have h30 : 30 = 2 * 3 * 5 := by norm_num
    rw [h30] at hdvd
    rcases hℓ.dvd_mul.mp hdvd with h23 | h5
    · rcases hℓ.dvd_mul.mp h23 with h2 | h3
      · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
      · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) h5) (by omega)
  have hbez := Nat.gcd_eq_gcd_ab 30 ℓ
  rw [hcop.gcd_eq_one] at hbez
  have hS : ((30 : ℤ) : S) * (Nat.gcdA 30 ℓ : S) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → S) hbez
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
      CharP.cast_eq_zero, zero_mul, add_zero] at hcast
    simpa using hcast.symm
  exact isUnit_iff_exists_inv.mpr ⟨(Nat.gcdA 30 ℓ : S), by simpa using hS⟩

/-- Canonical ring homomorphism `ℤ[1/30] →+* S` for any ring `S` of prime char `ℓ ≥ 13`. -/
noncomputable def ringHomToChar (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (S : Type*) [CommRing S] [CharP S ℓ] : R30 →+* S :=
  IsLocalization.Away.lift (30 : ℤ) (g := Int.castRingHom S)
    (isUnit_thirty_of_charP ℓ hℓ hℓ13 S)

private theorem ringHomToChar_eq_comp_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (S : Type*) [CommRing S] [CharP S ℓ] :
    ringHomToChar ℓ hℓ hℓ13 S =
      (ZMod.castHom (dvd_refl ℓ) S).comp (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (30 : ℤ)) ?_
  ext
  simp [ringHomToChar]

/-- Specialize a polynomial `P ∈ R30[X, Y][T]` at `(x, y)` via `φ : R30 →+* S`, yielding a
univariate polynomial in `S[T]`. -/
noncomputable def specializePsi (P : Polynomial (MvPolynomial (Fin 2) R30))
    {S : Type*} [CommRing S] (φ : R30 →+* S) (x y : S) : Polynomial S :=
  P.map (MvPolynomial.eval₂Hom φ ![x, y])

/-- Evaluate a polynomial `P ∈ R30[X, Y][T]` at `(t, x, y)` via `φ : R30 →+* S`. -/
noncomputable def evalPsi (P : Polynomial (MvPolynomial (Fin 2) R30))
    {S : Type*} [CommRing S] (φ : R30 →+* S) (t x y : S) : S :=
  (specializePsi P φ x y).eval t

/-! ## Section 2: `q`-expansions of `X` and `Y` in `R30⸨q⸩` -/

noncomputable def gF_PS : PowerSeries R30 :=
  PowerSeries.mk fun n ↦ (newform11 n : R30)

private noncomputable def g0_PS : PowerSeries R30 :=
  PowerSeries.mk fun n ↦ (newform11 (n + 1) : R30)

private theorem g0_PS_coeff_zero : g0_PS.coeff 0 = 1 := by
  simp [g0_PS, newform11_one]

private theorem isUnit_g0_PS : IsUnit g0_PS := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    g0_PS_coeff_zero]
  exact isUnit_one

noncomputable def g0Inv_PS : PowerSeries R30 :=
  (isUnit_g0_PS.unit⁻¹ : (PowerSeries R30)ˣ)

private theorem g0_PS_mul_g0Inv_PS : g0_PS * g0Inv_PS = 1 :=
  isUnit_g0_PS.unit.mul_inv

private theorem g0Inv_PS_coeff_zero : g0Inv_PS.coeff 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) g0_PS_mul_g0Inv_PS
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, g0_PS_coeff_zero, one_mul,
    PowerSeries.coeff_one] at h
  simpa using h

private theorem gF_PS_eq_X_mul_g0 : gF_PS = PowerSeries.X * g0_PS := by
  ext n
  cases n with
  | zero => simp [gF_PS, newform11_zero]
  | succ m => simp [gF_PS, g0_PS, PowerSeries.coeff_succ_X_mul]

private theorem map_gF_PS : PowerSeries.map ringHomToComplex gF_PS = qExpansion 1 gF := by
  ext n
  simp [gF_PS, coeff_gF]

private noncomputable def gSeries : LaurentSeries R30 := (gF_PS : LaurentSeries R30)

noncomputable def gSeriesInv : LaurentSeries R30 :=
  HahnSeries.single (-1) 1 * (g0Inv_PS : LaurentSeries R30)

private theorem powerSeries_X_coe :
    ((PowerSeries.X : PowerSeries R30) : LaurentSeries R30) = HahnSeries.single 1 1 := by
  ext n
  simp [HahnSeries.coeff_single]

private theorem gSeries_mul_gSeriesInv : gSeries * gSeriesInv = 1 := by
  rw [gSeries, gF_PS_eq_X_mul_g0, PowerSeries.coe_mul, powerSeries_X_coe, gSeriesInv]
  calc HahnSeries.single 1 (1 : R30) * (g0_PS : LaurentSeries R30) *
        (HahnSeries.single (-1) 1 * (g0Inv_PS : LaurentSeries R30))
      = (HahnSeries.single 1 (1 : R30) * HahnSeries.single (-1) 1) *
        ((g0_PS * g0Inv_PS : PowerSeries R30) : LaurentSeries R30) := by
          rw [PowerSeries.coe_mul]; ring
    _ = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul, g0_PS_mul_g0Inv_PS,
            PowerSeries.coe_one, mul_one, HahnSeries.single_zero_one]

noncomputable def thetaPS (f : PowerSeries R30) : PowerSeries R30 :=
  PowerSeries.mk fun n ↦ (n : R30) * f.coeff n

private theorem map_thetaPS (f : PowerSeries R30) :
    PowerSeries.map ringHomToComplex (thetaPS f) =
      TauTrack.theta (PowerSeries.map ringHomToComplex f) := by
  ext n
  simp [thetaPS, TauTrack.coeff_theta]

noncomputable def F4_PS : PowerSeries R30 :=
  (-225 * inv30 ^ 3) • (PowerSeries.mk fun n ↦ (X0Eleven.e4T n : R30)) +
    (-299 * 216 * inv30 ^ 3) • (PowerSeries.mk fun n ↦ (G2 n : R30)) +
    (121 * 108 * inv30 ^ 3) • (PowerSeries.mk fun n ↦ (GE n : R30)) +
    (121 * 2025 * inv30 ^ 5) • (PowerSeries.mk fun n ↦ (EE n : R30))

private theorem map_F4_PS : PowerSeries.map ringHomToComplex F4_PS = qExpansion 1 X0Eleven.F4 := by
  ext n
  have hq : qExpansion 1 X0Eleven.F4 =
      (-1 / 120 : ℂ) • qExpansion 1 e4 + (-299 / 125 : ℂ) • qExpansion 1 gg +
        (121 / 250 : ℂ) • qExpansion 1 ge + (121 / 12000 : ℂ) • qExpansion 1 ee := by
    have hqAt : ∀ f : ModularForm Γ₁₁ 4, qExpansionAt 1 f = qExpansion 1 f := fun f ↦ by
      rw [qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]
    rw [← hqAt, ← hqAt, ← hqAt, ← hqAt, ← hqAt, X0Eleven.F4]
    simp only [map_add, map_smul]
  have he4 : (qExpansion 1 e4).coeff n = (X0Eleven.e4T n : ℂ) := by
    rw [coeff_e4, X0Eleven.e4T]
    split_ifs <;> push_cast <;> rfl
  rw [hq]
  simp only [F4_PS, map_add, map_smul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    smul_eq_mul, map_mul, map_pow, map_neg, map_ofNat,
    ringHomToComplex_inv30, ringHomToComplex_intCast, he4, coeff_gg, coeff_ge, coeff_ee]
  ring

private theorem F4_PS_coeff_zero : F4_PS.coeff 0 = 1 := by
  apply ringHomToComplex_injective
  have h := congrArg (PowerSeries.coeff 0) map_F4_PS
  rw [PowerSeries.coeff_map, X0Eleven.coeff_F4_le 0 (by norm_num)] at h
  simpa [X0Eleven.F4T] using h

noncomputable def G8_PS : PowerSeries R30 :=
  gF_PS * thetaPS F4_PS - 2 * (F4_PS * thetaPS gF_PS)

private theorem map_G8_PS : PowerSeries.map ringHomToComplex G8_PS = qExpansion 1 X0Eleven.G8 := by
  rw [X0Eleven.qExpansion_G8, G8_PS, map_sub, map_mul, map_mul, map_ofNat, map_mul, map_gF_PS,
    map_F4_PS, map_thetaPS, map_thetaPS, map_gF_PS, map_F4_PS]
  ext n
  simp

private theorem G8_PS_coeff_zero : G8_PS.coeff 0 = 0 := by
  apply ringHomToComplex_injective
  have h := congrArg (PowerSeries.coeff 0) map_G8_PS
  rw [PowerSeries.coeff_map, X0Eleven.coeff_G8_le 0 (by norm_num)] at h
  have h0 : X0Eleven.G8T 0 = 0 := by decide
  simpa [h0] using h

private theorem G8_PS_coeff_one : G8_PS.coeff 1 = -2 := by
  apply ringHomToComplex_injective
  have h := congrArg (PowerSeries.coeff 1) map_G8_PS
  rw [PowerSeries.coeff_map, X0Eleven.coeff_G8_le 1 (by norm_num)] at h
  have h1 : X0Eleven.G8T 1 = -2 := by decide
  rw [map_neg, map_ofNat]
  simpa [h1] using h

private noncomputable def G8_shift_PS : PowerSeries R30 :=
  PowerSeries.mk fun n ↦ G8_PS.coeff (n + 1)

private theorem G8_PS_eq_X_mul_shift : G8_PS = PowerSeries.X * G8_shift_PS := by
  ext n
  cases n with
  | zero => simp [G8_PS_coeff_zero]
  | succ m => simp [G8_shift_PS, PowerSeries.coeff_succ_X_mul]

noncomputable def XSeries : LaurentSeries R30 :=
  (F4_PS : LaurentSeries R30) * gSeriesInv ^ 2

noncomputable def YSeries : LaurentSeries R30 :=
  (15 * inv30) • ((G8_PS : LaurentSeries R30) * gSeriesInv ^ 4 - 1)

private theorem XSeries_eq :
    XSeries = HahnSeries.single (-2) 1 *
      ((F4_PS * g0Inv_PS ^ 2 : PowerSeries R30) : LaurentSeries R30) := by
  have hs2 : (HahnSeries.single (-1) (1 : R30)) ^ 2 = HahnSeries.single (-2) 1 := by
    rw [HahnSeries.single_pow]
    norm_num
  rw [XSeries, gSeriesInv, PowerSeries.coe_mul, PowerSeries.coe_pow]
  calc (F4_PS : LaurentSeries R30) *
        (HahnSeries.single (-1) 1 * (g0Inv_PS : LaurentSeries R30)) ^ 2
      = (HahnSeries.single (-1) (1 : R30)) ^ 2 *
        ((F4_PS : LaurentSeries R30) * (g0Inv_PS : LaurentSeries R30) ^ 2) := by ring
    _ = HahnSeries.single (-2) 1 *
        ((F4_PS : LaurentSeries R30) * (g0Inv_PS : LaurentSeries R30) ^ 2) := by rw [hs2]

private theorem XSeries_coeff_of_lt {n : ℤ} (hn : n < -2) : XSeries.coeff n = 0 := by
  rw [XSeries_eq, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · omega

private theorem XSeries_coeff_neg_two : XSeries.coeff (-2) = 1 := by
  rw [XSeries_eq, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  simp only [sub_self, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, F4_PS_coeff_zero, g0Inv_PS_coeff_zero]
  ring

set_option maxHeartbeats 1000000 in
private theorem YSeries_eq :
    YSeries = HahnSeries.single (-3) 1 *
      (((15 * inv30) • (G8_shift_PS * g0Inv_PS ^ 4 - PowerSeries.X ^ 3) :
        PowerSeries R30) : LaurentSeries R30) := by
  have hX3 : HahnSeries.single (-3) (1 : R30) *
      ((PowerSeries.X ^ 3 : PowerSeries R30) : LaurentSeries R30) = 1 := by
    rw [PowerSeries.coe_pow, powerSeries_X_coe, HahnSeries.single_pow, HahnSeries.single_mul_single]
    norm_num [HahnSeries.single_zero_one]
  have hsmul : ∀ (a : R30) (p : PowerSeries R30),
      ((a • p : PowerSeries R30) : LaurentSeries R30) =
        HahnSeries.C a * (p : LaurentSeries R30) := by
    intro a p
    ext n
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe]
    split_ifs <;> simp
  have h14 : HahnSeries.single (1 : ℤ) (1 : R30) * (HahnSeries.single (-1) (1 : R30)) ^ 4 =
      HahnSeries.single (-3) 1 := by
    rw [HahnSeries.single_pow, HahnSeries.single_mul_single]
    norm_num
  rw [YSeries, G8_PS_eq_X_mul_shift, gSeriesInv, PowerSeries.coe_mul, powerSeries_X_coe, hsmul,
    PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_pow, ← HahnSeries.C_mul_eq_smul]
  calc HahnSeries.C (15 * inv30) *
        (HahnSeries.single 1 1 * (G8_shift_PS : LaurentSeries R30) *
          (HahnSeries.single (-1) 1 * (g0Inv_PS : LaurentSeries R30)) ^ 4 - 1)
      = HahnSeries.C (15 * inv30) *
        ((HahnSeries.single 1 1 * (HahnSeries.single (-1) (1 : R30)) ^ 4) *
          ((G8_shift_PS : LaurentSeries R30) * (g0Inv_PS : LaurentSeries R30) ^ 4) - 1) := by
          ring
    _ = HahnSeries.C (15 * inv30) *
        (HahnSeries.single (-3) 1 *
          ((G8_shift_PS : LaurentSeries R30) * (g0Inv_PS : LaurentSeries R30) ^ 4) -
          HahnSeries.single (-3) 1 *
            ((PowerSeries.X ^ 3 : PowerSeries R30) : LaurentSeries R30)) := by
          rw [h14, hX3]
    _ = HahnSeries.single (-3) 1 *
        (HahnSeries.C (15 * inv30) *
          ((G8_shift_PS : LaurentSeries R30) * (g0Inv_PS : LaurentSeries R30) ^ 4 -
            ((PowerSeries.X ^ 3 : PowerSeries R30) : LaurentSeries R30))) := by ring

private theorem YSeries_coeff_of_lt {n : ℤ} (hn : n < -3) : YSeries.coeff n = 0 := by
  rw [YSeries_eq, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · omega

private theorem YSeries_coeff_neg_three : YSeries.coeff (-3) = -1 := by
  rw [YSeries_eq, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  have hX30 : (PowerSeries.X ^ 3 : PowerSeries R30).coeff 0 = 0 := by
    simp [PowerSeries.coeff_X_pow]
  have hG0 : G8_shift_PS.coeff 0 = -2 := by
    simp [G8_shift_PS, G8_PS_coeff_one]
  have hcalc : (15 * inv30) * (-2 : R30) = -1 := by
    calc (15 * inv30) * (-2 : R30) = -((30 : R30) * inv30) := by ring
      _ = -1 := by rw [thirty_mul_inv30]
  simp only [sub_self, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero, map_smul, map_sub,
    smul_eq_mul, hX30, sub_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, g0Inv_PS_coeff_zero, one_pow, mul_one,
    hcalc]

/-! ### Linking `XSeries`, `YSeries` to `laurentQExpansion 1 X` and `laurentQExpansion 1 Y` -/

private theorem analyticAt_cuspFunction_mf {k : ℤ} (f : ModularForm Γ₁₁ k) :
    AnalyticAt ℂ (cuspFunction 1 (⇑f)) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_Γ₁₁

private theorem X_eq_div :
    X0Eleven.X = (⇑X0Eleven.F4 : ℍ → ℂ) / (⇑gF : ℍ → ℂ) ^ 2 := by
  funext τ; rfl

private theorem Y_eq_div :
    X0Eleven.Y =
      (((⇑X0Eleven.G8 : ℍ → ℂ) / (⇑gF : ℍ → ℂ) ^ 4) - (1 : ℍ → ℂ)) /
        (2 : ℍ → ℂ) := by
  funext τ; rfl

theorem meromorphicAt_cuspFunction_X : MeromorphicAt (cuspFunction 1 X0Eleven.X) 0 := by
  have hF := (analyticAt_cuspFunction_mf X0Eleven.F4).meromorphicAt
  have hg := (analyticAt_cuspFunction_mf gF).meromorphicAt
  rw [X_eq_div]
  exact meromorphicAt_cuspFunction_div hF (meromorphicAt_cuspFunction_pow hg 2)

theorem meromorphicAt_cuspFunction_Y : MeromorphicAt (cuspFunction 1 X0Eleven.Y) 0 := by
  have hG := (analyticAt_cuspFunction_mf X0Eleven.G8).meromorphicAt
  have hg := (analyticAt_cuspFunction_mf gF).meromorphicAt
  rw [Y_eq_div]
  exact meromorphicAt_cuspFunction_div
    (meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_div hG
      (meromorphicAt_cuspFunction_pow hg 4)) (meromorphicAt_cuspFunction_const 1))
    (meromorphicAt_cuspFunction_const 2)

private theorem map_gSeries :
    HahnSeries.mapRingHom ringHomToComplex gSeries = laurentQExpansion 1 (⇑gF) := by
  rw [gSeries, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries, map_gF_PS,
    laurentQExpansion_of_analyticAt (analyticAt_cuspFunction_mf gF)]

private theorem map_gSeriesInv :
    HahnSeries.mapRingHom ringHomToComplex gSeriesInv = (laurentQExpansion 1 (⇑gF))⁻¹ := by
  have hmul : laurentQExpansion 1 (⇑gF) *
      HahnSeries.mapRingHom ringHomToComplex gSeriesInv = 1 := by
    rw [← map_gSeries, ← map_mul, gSeries_mul_gSeriesInv, map_one]
  exact eq_inv_of_mul_eq_one_right hmul

theorem map_XSeries :
    HahnSeries.mapRingHom ringHomToComplex XSeries = laurentQExpansion 1 X0Eleven.X := by
  have hF := (analyticAt_cuspFunction_mf X0Eleven.F4).meromorphicAt
  have hg := (analyticAt_cuspFunction_mf gF).meromorphicAt
  rw [X_eq_div, laurentQExpansion_div hF (meromorphicAt_cuspFunction_pow hg 2),
    laurentQExpansion_pow hg 2, div_eq_mul_inv, ← inv_pow, ← map_gSeriesInv,
    laurentQExpansion_of_analyticAt (analyticAt_cuspFunction_mf X0Eleven.F4),
    ← map_F4_PS, ← HahnSeries.map_ofPowerSeries, ← HahnSeries.mapRingHom_apply,
    XSeries, map_mul, map_pow]

theorem map_YSeries :
    HahnSeries.mapRingHom ringHomToComplex YSeries = laurentQExpansion 1 X0Eleven.Y := by
  have hG := (analyticAt_cuspFunction_mf X0Eleven.G8).meromorphicAt
  have hg := (analyticAt_cuspFunction_mf gF).meromorphicAt
  have hnum := meromorphicAt_cuspFunction_sub
    (meromorphicAt_cuspFunction_div hG (meromorphicAt_cuspFunction_pow hg 4))
    (meromorphicAt_cuspFunction_const 1)
  have h1 : (1 : ℍ → ℂ) = fun _ ↦ 1 := rfl
  have h2 : (2 : ℍ → ℂ) = fun _ ↦ 2 := rfl
  rw [Y_eq_div, h1, h2, laurentQExpansion_div hnum (meromorphicAt_cuspFunction_const 2),
    laurentQExpansion_sub (meromorphicAt_cuspFunction_div hG (meromorphicAt_cuspFunction_pow hg 4))
      (meromorphicAt_cuspFunction_const 1),
    laurentQExpansion_div hG (meromorphicAt_cuspFunction_pow hg 4),
    laurentQExpansion_pow hg 4, laurentQExpansion_const, laurentQExpansion_const,
    div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← map_gSeriesInv,
    laurentQExpansion_of_analyticAt (analyticAt_cuspFunction_mf X0Eleven.G8),
    ← map_G8_PS, ← HahnSeries.map_ofPowerSeries, ← HahnSeries.mapRingHom_apply,
    YSeries, ← HahnSeries.C_mul_eq_smul]
  have hhalf : HahnSeries.mapRingHom ringHomToComplex
      (HahnSeries.C (15 * inv30) : LaurentSeries R30) = (HahnSeries.C (2 : ℂ))⁻¹ := by
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C, map_mul, map_ofNat,
      ringHomToComplex_inv30]
    have h2' : ((15 : ℂ) * (30 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2', ← map_inv₀]
  rw [map_mul, hhalf, mul_comm]
  congr 1
  rw [← map_pow, ← map_mul]
  ext n
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_sub, map_sub, HahnSeries.coeff_sub,
    HahnSeries.coeff_mapRingHom, map_one]
  simp

/-! ## Section 3: Level-11 Hecke polynomial, `Γ₀(11)`-invariance, and cusp-0 boundedness -/

theorem X_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (τ : ℍ) :
    X0Eleven.X (γ • τ) = X0Eleven.X τ := by
  have h := X0Eleven.P_smul hγ τ
  simp only [X0Eleven.P, X0Eleven.X] at h ⊢
  linear_combination h

theorem Y_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (τ : ℍ) :
    X0Eleven.Y (γ • τ) = X0Eleven.Y τ := by
  have h := X0Eleven.Q_smul hγ τ
  simp only [X0Eleven.Q, X0Eleven.Y] at h ⊢
  rw [h]

theorem mdiff_X : MDiff X0Eleven.X := by
  have hX : X0Eleven.X = fun τ ↦ X0Eleven.P τ + 1 / 3 := by
    funext τ; simp only [X0Eleven.P, X0Eleven.X]; ring
  rw [hX]
  exact X0Eleven.mdiff_P.add mdifferentiable_const

theorem mdiff_Y : MDiff X0Eleven.Y := by
  have hY : X0Eleven.Y = fun τ ↦ (X0Eleven.Q τ - 1) * (2 : ℂ)⁻¹ := by
    funext τ; simp only [X0Eleven.Q, X0Eleven.Y, div_eq_mul_inv]
  rw [hY]
  exact (X0Eleven.mdiff_Q.sub mdifferentiable_const).mul mdifferentiable_const

private theorem T_mem_Gamma0 (N : ℕ) : (ModularGroup.T : SL(2, ℤ)) ∈ Gamma0 N := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  simp [ModularGroup.coe_T]

private theorem periodic_of_Gamma0_inv {f : ℍ → ℂ}
    (hinv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, f (γ • τ) = f τ) :
    Function.Periodic (f ∘ ofComplex) 1 :=
  periodic_comp_ofComplex_iff.mpr fun τ ↦ by
    rw [← modular_T_smul]
    exact hinv ModularGroup.T (T_mem_Gamma0 11) τ

theorem isBoundedAtImInfty_Y_fricke :
    IsBoundedAtImInfty (fun z ↦ X0Eleven.Y (frickeGL ℝ 11 • z)) := by
  have hX := X0Eleven.isBoundedAtImInfty_X_fricke
  have hpoly : IsBoundedAtImInfty (fun z ↦
      X0Eleven.X (frickeGL ℝ 11 • z) ^ 3 - X0Eleven.X (frickeGL ℝ 11 • z) ^ 2 -
        10 * X0Eleven.X (frickeGL ℝ 11 • z) - 20) := by
    obtain ⟨C, hC⟩ := hX.bound
    refine Asymptotics.IsBigO.of_bound (C ^ 3 + C ^ 2 + 10 * C + 20) (hC.mono fun z hz ↦ ?_)
    simp only [Pi.one_apply, norm_one, mul_one] at hz ⊢
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hz
    set x := X0Eleven.X (frickeGL ℝ 11 • z)
    calc ‖x ^ 3 - x ^ 2 - 10 * x - 20‖
        ≤ ‖x ^ 3 - x ^ 2 - 10 * x‖ + ‖(20 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖x ^ 3 - x ^ 2‖ + ‖10 * x‖) + 20 := by
            gcongr
            · exact norm_sub_le _ _
            · norm_num
      _ ≤ (‖x ^ 3‖ + ‖x ^ 2‖) + 10 * ‖x‖ + 20 := by
            gcongr
            · exact norm_sub_le _ _
            · rw [norm_mul]; norm_num
      _ = ‖x‖ ^ 3 + ‖x‖ ^ 2 + 10 * ‖x‖ + 20 := by simp [norm_pow]
      _ ≤ C ^ 3 + C ^ 2 + 10 * C + 20 := by gcongr
  obtain ⟨M, hM⟩ := hpoly.bound
  refine Asymptotics.IsBigO.of_bound (max 2 M) (hM.mono fun z hz ↦ ?_)
  simp only [Pi.one_apply, norm_one, mul_one] at hz ⊢
  set y := X0Eleven.Y (frickeGL ℝ 11 • z)
  by_cases hy : ‖y‖ ≤ 2
  · exact hy.trans (le_max_left 2 M)
  · push Not at hy
    have h1 : ‖y‖ ≤ ‖y ^ 2 + y‖ := by
      have htri := norm_sub_norm_le (y ^ 2) (-y)
      rw [sub_neg_eq_add, norm_pow, norm_neg] at htri
      nlinarith
    rw [X0Eleven.curve_identity] at h1
    exact (h1.trans hz).trans (le_max_right 2 M)

/-! ### Explicit prime-determinant primitive representatives -/

private def matInf (ℓ : ℕ) : FixedDetMatrix (Fin 2) ℤ ℓ :=
  ⟨!![(ℓ : ℤ), 0; 0, 1], by simp [Matrix.det_fin_two_of]⟩

private def matFin (ℓ : ℕ) (k : Fin ℓ) : FixedDetMatrix (Fin 2) ℤ ℓ :=
  ⟨!![1, (k : ℤ); 0, (ℓ : ℤ)], by simp [Matrix.det_fin_two_of]⟩

private theorem matInf_mem_primitiveReps {ℓ : ℕ} (hℓ : ℓ.Prime) :
    matInf ℓ ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ) := by
  refine FixedDetMatrices.mem_primitiveReps.mpr ⟨?_, ?_⟩
  · refine ⟨rfl, by simpa [matInf] using (by exact_mod_cast hℓ.pos : (0 : ℤ) < ℓ),
      le_rfl, ?_⟩
    simp [matInf]
  · refine TauCeti.isPrimitive_def.mpr
      ⟨(Matrix.entryAddMonoidHom ℤ (1 : Fin 2) 1).toIntLinearMap, by simp [matInf]⟩

private theorem matFin_mem_primitiveReps {ℓ : ℕ} (k : Fin ℓ) :
    matFin ℓ k ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ) := by
  refine FixedDetMatrices.mem_primitiveReps.mpr ⟨?_, ?_⟩
  · refine ⟨rfl, by simp [matFin], by simp [matFin], ?_⟩
    have hk : (k : ℤ) < ℓ := by exact_mod_cast k.isLt
    simp only [matFin, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.abs_cast]
    exact hk
  · refine TauCeti.isPrimitive_def.mpr
      ⟨(Matrix.entryAddMonoidHom ℤ (0 : Fin 2) 0).toIntLinearMap, by simp [matFin]⟩

private theorem matFin_injective {ℓ : ℕ} : Function.Injective (matFin ℓ) := by
  intro k₁ k₂ h
  have h01 := congrArg (fun A : FixedDetMatrix (Fin 2) ℤ ℓ ↦ A.val 0 1) h
  simp only [matFin, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  exact Fin.ext (by exact_mod_cast h01)

section PrimeReps
open scoped Classical

private theorem matInf_notMem_image_matFin {ℓ : ℕ} (hℓ : ℓ.Prime) :
    matInf ℓ ∉ Finset.univ.image (matFin ℓ) := by
  intro hmem
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
  have h00 := congrArg (fun A : FixedDetMatrix (Fin 2) ℤ ℓ ↦ A.val 0 0) hk
  simp only [matFin, matInf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero] at h00
  have hne : (1 : ℤ) ≠ ℓ := by exact_mod_cast hℓ.ne_one.symm
  exact hne h00

private theorem primitiveReps_prime_eq {ℓ : ℕ} (hℓ : ℓ.Prime) :
    FixedDetMatrices.primitiveReps (ℓ : ℤ) =
      insert (matInf ℓ) (Finset.univ.image (matFin ℓ)) := by
  ext A
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hA
    obtain ⟨hA10, hA00, hA01, hA11⟩ := (FixedDetMatrices.mem_primitiveReps.mp hA).1
    have hdet : A.val 0 0 * A.val 1 1 = ℓ :=
      FixedDetMatrices.apply_zero_zero_mul_apply_one_one hA10
    have hdpos : 0 < A.val 1 1 := FixedDetMatrices.pos_val_one_one_of_mem_reps
      (by exact_mod_cast hℓ.pos) (FixedDetMatrices.mem_primitiveReps.mp hA).1
    have hnat : (A.val 0 0).toNat * (A.val 1 1).toNat = ℓ := by
      zify [Int.toNat_of_nonneg hA00.le, Int.toNat_of_nonneg hdpos.le]
      exact hdet
    have hdvd : (A.val 0 0).toNat ∣ ℓ := ⟨(A.val 1 1).toNat, hnat.symm⟩
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | hl
    · right
      have ha : A.val 0 0 = 1 := by omega
      have hd : A.val 1 1 = ℓ := by nlinarith
      have hb_lt : (A.val 0 1).toNat < ℓ := by
        rw [hd, abs_of_nonneg (Int.natCast_nonneg ℓ), abs_of_nonneg hA01] at hA11
        omega
      refine ⟨⟨(A.val 0 1).toNat, hb_lt⟩, ?_⟩
      apply FixedDetMatrices.ext'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matFin, ha, hd, hA10]
      omega
    · left
      have ha : A.val 0 0 = ℓ := by omega
      have hd : A.val 1 1 = 1 := by nlinarith
      have hb : A.val 0 1 = 0 := by
        rw [hd, abs_of_nonneg hA01] at hA11
        norm_num at hA11
        omega
      apply FixedDetMatrices.ext'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matInf, ha, hb, hd, hA10]
  · rintro (rfl | ⟨k, rfl⟩)
    · exact matInf_mem_primitiveReps hℓ
    · exact matFin_mem_primitiveReps k

private theorem card_primitiveReps_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (FixedDetMatrices.primitiveReps (ℓ : ℤ)).card = ℓ + 1 := by
  rw [primitiveReps_prime_eq hℓ, Finset.card_insert_of_notMem (matInf_notMem_image_matFin hℓ),
    Finset.card_image_of_injective _ matFin_injective, Finset.card_univ, Fintype.card_fin]

end PrimeReps

/-! ### `Γ₀(11)`-invariance, holomorphy, and cusp-0 boundedness of `heckePoly` -/

private noncomputable def heckePoly (ℓ : ℕ) (hℓ : ℓ.Prime) (f : ℍ → ℂ) (τ : ℍ) :
    Polynomial ℂ :=
  ∏ A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ),
    (Polynomial.X - Polynomial.C
      (f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ)))

private theorem heckePoly_eq_mul_prod (ℓ : ℕ) (hℓ : ℓ.Prime) (f : ℍ → ℂ) (τ : ℍ) :
    heckePoly ℓ hℓ f τ =
      (Polynomial.X - Polynomial.C
        (f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matInf ℓ) • τ))) *
      ∏ k : Fin ℓ, (Polynomial.X - Polynomial.C
        (f (FixedDetMatrices.toGLReal
          (by exact_mod_cast hℓ.ne_zero) (matFin ℓ k) • τ))) := by
  classical
  rw [heckePoly, primitiveReps_prime_eq hℓ,
    Finset.prod_insert (matInf_notMem_image_matFin hℓ),
    Finset.prod_image (fun a _ b _ h ↦ matFin_injective h)]

private theorem repsRightMulFactor_mem_Gamma0 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) {A : FixedDetMatrix (Fin 2) ℤ ℓ}
    (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
    repsRightMulFactor (by exact_mod_cast hℓ.ne_zero) γ⁻¹ A ∈ Gamma0 11 := by
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  set g := repsRightMulFactor hℓne γ⁻¹ A
  set B := repsRightMul hℓne γ⁻¹ A
  have hB : B ∈ FixedDetMatrices.reps (ℓ : ℤ) := repsRightMul_mem_reps hℓne γ⁻¹ A
  have hArep : A ∈ FixedDetMatrices.reps (ℓ : ℤ) :=
    (FixedDetMatrices.mem_primitiveReps.mp hA).1
  -- `g • (A * γ) = B`, hence `(g * A) = B * γ⁻¹`
  have hmat : (g : Matrix (Fin 2) (Fin 2) ℤ) * A.val =
      B.val * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℤ) * (A.val * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
        B.val := by
      have h1 : B.val = (g • traceFormulaMatrixRight γ⁻¹ A).val := rfl
      simpa [FixedDetMatrices.smul_coe, val_traceFormulaMatrixRight] using h1.symm
    calc (g : Matrix (Fin 2) (Fin 2) ℤ) * A.val
        = ((g : Matrix (Fin 2) (Fin 2) ℤ) * A.val) *
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) *
              ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
            have : (γ : Matrix (Fin 2) (Fin 2) ℤ) *
                ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.SpecialLinearGroup.coe_one]
            rw [this, Matrix.mul_one]
      _ = ((g : Matrix (Fin 2) (Fin 2) ℤ) * (A.val * (γ : Matrix (Fin 2) (Fin 2) ℤ))) *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
            simp only [Matrix.mul_assoc]
      _ = B.val * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by rw [hmul]
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hmat
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hArep.1, hB.1, mul_zero, add_zero,
    zero_mul, zero_add] at h10
  have hγinv : (11 : ℤ) ∣ (γ⁻¹ : SL(2, ℤ)) 1 0 :=
    (CongruenceSubgroup.mem_Gamma0_iff_dvd).mp (Subgroup.inv_mem _ hγ)
  have hdvd : (11 : ℤ) ∣ g 1 0 * A.val 0 0 := by
    rw [h10]
    exact dvd_mul_of_dvd_right hγinv _
  have h11p : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hnot : ¬ ((11 : ℤ) ∣ A.val 0 0) := by
    intro h11a
    have h11l : (11 : ℤ) ∣ (ℓ : ℤ) := by
      have hdet := FixedDetMatrices.apply_zero_zero_mul_apply_one_one hArep.1
      rw [← hdet]
      exact dvd_mul_of_dvd_left h11a _
    have h11nat : 11 ∣ ℓ := by exact_mod_cast h11l
    rcases hℓ.eq_one_or_self_of_dvd 11 h11nat with h1 | h11eq <;> omega
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  exact (h11p.dvd_or_dvd hdvd).resolve_right hnot

private theorem heckePoly_smul {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {f : ℍ → ℂ} (hf : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, f (γ • τ) = f τ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (τ : ℍ) :
    heckePoly ℓ hℓ f (γ • τ) = heckePoly ℓ hℓ f τ := by
  classical
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hSL : ∀ (g : SL(2, ℤ)) (z : ℍ),
      Matrix.SpecialLinearGroup.mapGL ℝ g • z = g • z :=
    fun _ _ ↦ (MulAction.compHom_smul_def _ _ _).symm
  have hperm (A : FixedDetMatrix (Fin 2) ℤ ℓ)
      (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
      Polynomial.X - Polynomial.C (f (FixedDetMatrices.toGLReal hℓne A • (γ • τ))) =
        Polynomial.X - Polynomial.C
          (f (FixedDetMatrices.toGLReal hℓne (repsRightMul hℓne γ⁻¹ A) • τ)) := by
    rw [toGLReal_repsRightMul, inv_inv, mul_smul, mul_smul, hSL, hSL,
      hf _ (repsRightMulFactor_mem_Gamma0 hℓ hℓ13 hγ hA)]
  rw [heckePoly, heckePoly, Finset.prod_congr rfl hperm,
    ← Finset.prod_image (f := fun A ↦
      Polynomial.X - Polynomial.C (f (FixedDetMatrices.toGLReal hℓne A • τ)))
      (repsRightMul_injOn_primitiveReps hℓne γ⁻¹),
    image_repsRightMul_primitiveReps]

private theorem mdifferentiable_toGLReal_smul_pos {n : ℤ} (hn : 0 < n)
    (A : FixedDetMatrix (Fin 2) ℤ n) :
    MDiff fun τ : ℍ ↦ FixedDetMatrices.toGLReal hn.ne' A • τ :=
  mdifferentiable_smul (by rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hn)

private theorem mdiff_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι) (a : ι → ℍ → ℂ)
    (ha : ∀ i ∈ s, MDiff (a i)) (k : ℕ) :
    MDiff (fun τ : ℍ ↦
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i τ))).coeff k : ℍ → ℂ) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact mdifferentiable_const
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, MDiff (a j) := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    cases k with
    | zero =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j τ))).coeff 0) =
          fun τ : ℍ ↦
            -(a i τ * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff 0) := by
        funext τ
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, zero_sub, Polynomial.coeff_C_mul]
      rw [heq]
      exact ((ha i (Finset.mem_insert_self i s)).mul (ih hs 0)).neg
    | succ k =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j τ))).coeff (k + 1)) =
          fun τ : ℍ ↦
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff k -
            a i τ * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff (k + 1) := by
        funext τ
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul]
      rw [heq]
      exact (ih hs k).sub ((ha i (Finset.mem_insert_self i s)).mul (ih hs (k + 1)))

private theorem mdiff_coeff_heckePoly {ℓ : ℕ} (hℓ : ℓ.Prime)
    {f : ℍ → ℂ} (hf : MDiff f) (k : ℕ) :
    MDiff fun τ : ℍ ↦ (heckePoly ℓ hℓ f τ).coeff k := by
  refine mdiff_coeff_prod_X_sub_C _ _ (fun A _ ↦ ?_) k
  exact hf.comp (mdifferentiable_toGLReal_smul_pos (by exact_mod_cast hℓ.pos) A)

/-! ### Boundedness at cusp `0` along every Hecke representative -/

private theorem tendsto_vadd_pos_real_smul_atImInfty (x : ℝ) (c : {r : ℝ // 0 < r}) :
    Tendsto (fun τ : ℍ ↦ x +ᵥ (c • τ)) atImInfty atImInfty := by
  rw [atImInfty, Filter.tendsto_comap_iff]
  have h : (UpperHalfPlane.im ∘ fun τ : ℍ ↦ x +ᵥ (c • τ)) =
      fun τ : ℍ ↦ (c : ℝ) * τ.im := by
    funext τ
    simp
  rw [h]
  exact Filter.Tendsto.const_mul_atTop c.property Filter.tendsto_comap

private theorem toGLReal_matInf_smul_fricke (ℓ : ℕ) (hℓ : ℓ.Prime) (τ : ℍ) :
    FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matInf ℓ) •
        (frickeGL ℝ 11 • τ) =
      frickeGL ℝ 11 •
        ((⟨((ℓ : ℝ))⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hℓ.pos)⟩ :
          {r : ℝ // 0 < r}) • τ) := by
  have hdetA : 0 < ((FixedDetMatrices.toGLReal
      (by exact_mod_cast hℓ.ne_zero) (matInf ℓ)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ.pos
  have hdetW : 0 < ((frickeGL ℝ 11).det : ℝ) := val_det_frickeGL_pos
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hdetA, UpperHalfPlane.coe_smul_of_det_pos hdetW,
    UpperHalfPlane.coe_smul_of_det_pos hdetW, UpperHalfPlane.coe_pos_real_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [matInf, frickeGL, Complex.real_smul]
  field_simp

private theorem toGLReal_matFin_zero_smul_fricke (ℓ : ℕ) (hℓ : ℓ.Prime) (τ : ℍ) :
    FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matFin ℓ ⟨0, hℓ.pos⟩) •
        (frickeGL ℝ 11 • τ) =
      frickeGL ℝ 11 •
        ((⟨(ℓ : ℝ), Nat.cast_pos.mpr hℓ.pos⟩ : {r : ℝ // 0 < r}) • τ) := by
  have hdetA : 0 < ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
      (matFin ℓ ⟨0, hℓ.pos⟩)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ.pos
  have hdetW : 0 < ((frickeGL ℝ 11).det : ℝ) := val_det_frickeGL_pos
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hdetA, UpperHalfPlane.coe_smul_of_det_pos hdetW,
    UpperHalfPlane.coe_smul_of_det_pos hdetW, UpperHalfPlane.coe_pos_real_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [matFin, frickeGL, Complex.real_smul]
  field_simp

private theorem isBoundedAtImInfty_matFin_pos_fricke {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ13 : 13 ≤ ℓ) {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hbdd : IsBoundedAtImInfty (fun z ↦ f (frickeGL ℝ 11 • z)))
    (k : Fin ℓ) (hk0 : 0 < (k : ℕ)) :
    IsBoundedAtImInfty (fun τ ↦ f (FixedDetMatrices.toGLReal
      (by exact_mod_cast hℓ.ne_zero) (matFin ℓ k) • (frickeGL ℝ 11 • τ))) := by
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hcop11 : Nat.Coprime ℓ 11 := hℓ.coprime_iff_not_dvd.mpr fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) h; omega
  have hcopk : Nat.Coprime ℓ (k : ℕ) := hℓ.coprime_iff_not_dvd.mpr fun h ↦ by
    have := Nat.le_of_dvd hk0 h; have := k.isLt; omega
  have hcop : Nat.Coprime ℓ (11 * (k : ℕ)) := hcop11.mul_right hcopk
  have hbez := Nat.gcd_eq_gcd_ab ℓ (11 * (k : ℕ))
  rw [hcop.gcd_eq_one] at hbez
  set d : ℤ := Nat.gcdA ℓ (11 * (k : ℕ))
  set c₀ : ℤ := Nat.gcdB ℓ (11 * (k : ℕ))
  have hdet : (ℓ : ℤ) * d - (-(k : ℤ)) * (11 * c₀) = 1 := by
    push_cast at hbez
    linarith
  let γ : SL(2, ℤ) := ⟨!![(ℓ : ℤ), -(k : ℤ); 11 * c₀, d], by
    simp only [Matrix.det_fin_two_of]
    exact hdet⟩
  have hγ : γ ∈ Gamma0 11 := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    exact ⟨c₀, rfl⟩
  let Bmat : FixedDetMatrix (Fin 2) ℤ ℓ := ⟨!![1, -c₀; 0, (ℓ : ℤ)], by
    simp [Matrix.det_fin_two_of]⟩
  let scaleInv : {r : ℝ // 0 < r} :=
    ⟨((ℓ : ℝ))⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hℓ.pos)⟩
  let shift : ℝ := -(c₀ : ℝ) / (ℓ : ℝ)
  have heq : ∀ τ : ℍ,
      γ • (FixedDetMatrices.toGLReal hℓne (matFin ℓ k) • (frickeGL ℝ 11 • τ)) =
        frickeGL ℝ 11 • (shift +ᵥ (scaleInv • τ)) := by
    intro τ
    have hmapGL : ∀ (i j : Fin 2),
        ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) i j =
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := fun i j ↦ by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      simp
    have hGL_eq :
        Matrix.SpecialLinearGroup.mapGL ℝ γ *
          FixedDetMatrices.toGLReal hℓne (matFin ℓ k) * frickeGL ℝ 11 =
        frickeGL ℝ 11 * FixedDetMatrices.toGLReal hℓne Bmat := by
      apply Units.ext
      ext i j
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmapGL,
        FixedDetMatrices.toGLReal_apply]
      have hdetR : (11 : ℝ) * (c₀ : ℝ) * (k : ℝ) + (d : ℝ) * (ℓ : ℝ) = 1 := by
        have : (11 : ℤ) * c₀ * (k : ℤ) + d * (ℓ : ℤ) = 1 := by linarith
        exact_mod_cast this
      fin_cases i <;> fin_cases j <;> simp [frickeGL, γ, matFin, Bmat] <;> linarith
    have hB_smul :
        FixedDetMatrices.toGLReal hℓne Bmat • τ = shift +ᵥ (scaleInv • τ) := by
      have hdetB : 0 < ((FixedDetMatrices.toGLReal hℓne Bmat).det : ℝ) := by
        rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ.pos
      have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hdetB, UpperHalfPlane.coe_vadd,
        UpperHalfPlane.coe_pos_real_smul]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
      simp [Bmat, Complex.real_smul, shift, scaleInv]
      field_simp
      ring
    have hSL : ∀ (z : ℍ), γ • z = Matrix.SpecialLinearGroup.mapGL ℝ γ • z :=
      fun _ ↦ MulAction.compHom_smul_def _ _ _
    rw [hSL, ← mul_smul, ← mul_smul, hGL_eq, mul_smul, hB_smul]
  have hfun : (fun τ : ℍ ↦ f (FixedDetMatrices.toGLReal hℓne (matFin ℓ k) •
      (frickeGL ℝ 11 • τ))) =
      (fun z : ℍ ↦ f (frickeGL ℝ 11 • z)) ∘
        (fun τ : ℍ ↦ shift +ᵥ (scaleInv • τ)) := by
    funext τ
    simp only [Function.comp_apply, ← heq τ, hf γ hγ]
  rw [hfun]
  exact hbdd.comp_tendsto (tendsto_vadd_pos_real_smul_atImInfty shift scaleInv)

private theorem isBoundedAtImInfty_hecke_fricke {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {f : ℍ → ℂ} (hf : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hbdd : IsBoundedAtImInfty (fun z ↦ f (frickeGL ℝ 11 • z)))
    {A : FixedDetMatrix (Fin 2) ℤ ℓ} (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
    IsBoundedAtImInfty (fun τ ↦ f (FixedDetMatrices.toGLReal
      (by exact_mod_cast hℓ.ne_zero) A • (frickeGL ℝ 11 • τ))) := by
  classical
  rw [primitiveReps_prime_eq hℓ, Finset.mem_insert, Finset.mem_image] at hA
  rcases hA with rfl | ⟨k, -, rfl⟩
  · let scaleInv : {r : ℝ // 0 < r} :=
      ⟨((ℓ : ℝ))⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hℓ.pos)⟩
    have hfun : (fun τ : ℍ ↦ f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
        (matInf ℓ) • (frickeGL ℝ 11 • τ))) =
        (fun z : ℍ ↦ f (frickeGL ℝ 11 • z)) ∘
          (fun τ : ℍ ↦ (0 : ℝ) +ᵥ (scaleInv • τ)) := by
      funext τ
      rw [Function.comp_apply, zero_vadd]
      exact congrArg f (toGLReal_matInf_smul_fricke ℓ hℓ τ)
    rw [hfun]
    exact hbdd.comp_tendsto (tendsto_vadd_pos_real_smul_atImInfty 0 scaleInv)
  · rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · have hk : k = ⟨0, hℓ.pos⟩ := Fin.ext hk0
      subst hk
      let scalePos : {r : ℝ // 0 < r} := ⟨(ℓ : ℝ), Nat.cast_pos.mpr hℓ.pos⟩
      have hfun : (fun τ : ℍ ↦ f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (matFin ℓ ⟨0, hℓ.pos⟩) • (frickeGL ℝ 11 • τ))) =
          (fun z : ℍ ↦ f (frickeGL ℝ 11 • z)) ∘
            (fun τ : ℍ ↦ (0 : ℝ) +ᵥ (scalePos • τ)) := by
        funext τ
        rw [Function.comp_apply, zero_vadd]
        exact congrArg f (toGLReal_matFin_zero_smul_fricke ℓ hℓ τ)
      rw [hfun]
      exact hbdd.comp_tendsto (tendsto_vadd_pos_real_smul_atImInfty 0 scalePos)
    · exact isBoundedAtImInfty_matFin_pos_fricke hℓ hℓ13 hf hbdd k hkpos

private theorem isBoundedAtImInfty_const_c (c : ℂ) :
    IsBoundedAtImInfty (fun _ : ℍ ↦ c) := by
  refine Asymptotics.IsBigO.of_bound ‖c‖ (Eventually.of_forall fun _ ↦ ?_)
  simp

private theorem isBoundedAtImInfty_mul_fn {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f)
    (hg : IsBoundedAtImInfty g) : IsBoundedAtImInfty (fun τ ↦ f τ * g τ) :=
  hf.mul hg

private theorem isBoundedAtImInfty_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (a : ι → ℍ → ℂ) (ha : ∀ i ∈ s, IsBoundedAtImInfty (a i)) (k : ℕ) :
    IsBoundedAtImInfty
      (fun τ : ℍ ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i τ))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact isBoundedAtImInfty_const_c _
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsBoundedAtImInfty (a j) :=
      fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    cases k with
    | zero =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j τ))).coeff 0) =
          fun τ : ℍ ↦
            -(a i τ * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff 0) := by
        funext τ
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, zero_sub, Polynomial.coeff_C_mul]
      rw [heq]
      exact (isBoundedAtImInfty_mul_fn (ha i (Finset.mem_insert_self i s)) (ih hs 0)).neg_left
    | succ k =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j τ))).coeff (k + 1)) =
          fun τ : ℍ ↦
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff k -
            a i τ * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff (k + 1) := by
        funext τ
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul]
      rw [heq]
      exact (ih hs k).sub
        (isBoundedAtImInfty_mul_fn (ha i (Finset.mem_insert_self i s)) (ih hs (k + 1)))

private theorem isBoundedAtImInfty_coeff_heckePoly_fricke {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ13 : 13 ≤ ℓ) {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hbdd : IsBoundedAtImInfty (fun z ↦ f (frickeGL ℝ 11 • z))) (k : ℕ) :
    IsBoundedAtImInfty (fun τ ↦ (heckePoly ℓ hℓ f (frickeGL ℝ 11 • τ)).coeff k) :=
  isBoundedAtImInfty_coeff_prod_X_sub_C _
    (fun A τ ↦ f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A •
      (frickeGL ℝ 11 • τ)))
    (fun A hA ↦ isBoundedAtImInfty_hecke_fricke hℓ hℓ13 hf hbdd hA) k

/-! ## Section 4: Affine Laurent `q`-expansions, cyclotomic descent, and mod-`ℓ` congruence -/

local notation "𝕢" => Function.Periodic.qParam

/-! ### Affine Laurent `q`-expansions along `matInf` and `matFin` -/

private theorem qParam_vadd_eq (h x : ℝ) (τ : ℍ) :
    𝕢 h ↑(x +ᵥ τ) = 𝕢 h x * 𝕢 h τ := by
  simp only [coe_vadd, Function.Periodic.qParam, mul_add, add_div, Complex.exp_add]

private theorem cuspFunction_vadd_eq (h : ℝ) (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) (x : ℝ) :
    cuspFunction h (fun τ ↦ f (x +ᵥ τ)) =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction h f (𝕢 h x * q) := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
  have hq0 : q ≠ 0 := hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hq1) hq0
  have hτ : 𝕢 h (⟨_, him⟩ : ℍ) = q := Function.Periodic.qParam_right_inv hh.ne' hq0
  rw [cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him]
  conv_rhs => rw [← hτ]
  rw [← qParam_vadd_eq, eq_cuspFunction _ hh.ne' hfper]

private theorem periodic_vadd_ofComplex {h : ℝ} {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) (x : ℝ) :
    Function.Periodic ((fun τ ↦ f (x +ᵥ τ)) ∘ ofComplex) h :=
  periodic_comp_ofComplex_iff.mpr fun τ ↦ by
    rw [vadd_vadd, add_comm, ← vadd_vadd]
    exact periodic_comp_ofComplex_iff.mp hfper _

private theorem analyticAt_cuspFunction_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (x : ℝ) :
    AnalyticAt ℂ (cuspFunction h fun τ ↦ f (x +ᵥ τ)) 0 ∧
      cuspFunction h (fun τ ↦ f (x +ᵥ τ)) =ᶠ[𝓝 0]
        fun q ↦ cuspFunction h f (𝕢 h x * q) := by
  have heq : cuspFunction h (fun τ ↦ f (x +ᵥ τ)) =ᶠ[𝓝 0]
      fun q ↦ cuspFunction h f (𝕢 h x * q) :=
    cuspFunction_eventuallyEq_nhds_of_continuousAt (cuspFunction_vadd_eq h hh hfper x)
      (hf.continuousAt.comp_of_eq (by fun_prop) (mul_zero _))
  exact ⟨(hf.comp_of_eq (by fun_prop) (mul_zero _)).congr heq.symm, heq⟩

private theorem qExpansion_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (x : ℝ) :
    qExpansion h (fun τ ↦ f (x +ᵥ τ)) = PowerSeries.rescale (𝕢 h x) (qExpansion h f) := by
  set L : ℂ →L[ℂ] ℂ := 𝕢 h x • ContinuousLinearMap.id ℂ ℂ
  have hL : (fun q ↦ cuspFunction h f (𝕢 h x * q)) = cuspFunction h f ∘ L := by
    funext q; simp [L]
  obtain ⟨han, heq⟩ := analyticAt_cuspFunction_vadd' hh hfper hf x
  rw [hL] at heq
  have hcomp : HasFPowerSeriesAt (cuspFunction h f ∘ L)
      ((FormalMultilinearSeries.ofScalars ℂ fun m ↦
        (qExpansion h f).coeff m).compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := L) (x := 0)
      (by simpa using hasFPowerSeriesAt_cuspFunction hf)
  have huniq := (hasFPowerSeriesAt_cuspFunction han).eq_formalMultilinearSeries
    (hcomp.congr heq.symm)
  ext m
  have hm := congrArg (FormalMultilinearSeries.coeff · m) huniq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  rw [hm, PowerSeries.coeff_rescale, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.compContinuousLinearMap_apply]
  simp [L]

private theorem meromorphicAt_cuspFunction_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ) :
    MeromorphicAt (cuspFunction h fun τ ↦ f (x +ᵥ τ)) 0 :=
  (MeromorphicAt.comp_analyticAt (g := (𝕢 h x * ·)) (by rwa [mul_zero]) (by fun_prop)).congr
    (cuspFunction_vadd_eq h hh hfper x).symm

private theorem laurentQExpansion_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ) :
    laurentQExpansion h (fun τ ↦ f (x +ᵥ τ)) =
      TauCeti.LaurentSeries.rescale (Units.mk0 (𝕢 h x) (Function.Periodic.qParam_ne_zero _))
        (laurentQExpansion h f) := by
  set u := Units.mk0 (𝕢 h x) (Function.Periodic.qParam_ne_zero _)
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction h f
  set F : ℍ → ℂ := fun τ ↦ 𝕢 h τ ^ k * f τ
  have hFper : Function.Periodic (F ∘ ofComplex) h :=
    periodic_qParam_pow_mul_comp_ofComplex hfper k
  have hF : AnalyticAt ℂ (cuspFunction h F) 0 := analyticAt_cuspFunction_qParam_pow_mul hf hk
  have htw : (fun τ : ℍ ↦ 𝕢 h τ ^ k * f (x +ᵥ τ)) =
      ((u ^ k)⁻¹ : ℂˣ).val • fun τ : ℍ ↦ F (x +ᵥ τ) := by
    funext τ
    simp only [F, qParam_vadd_eq, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_mk0, u, mul_pow]
    field_simp [Function.Periodic.qParam_ne_zero]
  have hFT := (analyticAt_cuspFunction_vadd' hh hFper hF x).1
  have hFT' : AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ 𝕢 h τ ^ k * f (x +ᵥ τ)) 0 := by
    rw [htw, cuspFunction_smul hFT.continuousAt]
    exact hFT.const_smul
  rw [laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hh hFT', laurentQExpansion_eq hh hf hk,
    htw, qExpansion_smul hFT, qExpansion_vadd' hh hFper hF, map_mul,
    TauCeti.LaurentSeries.rescale_single, TauCeti.LaurentSeries.rescale_coe]
  ext n
  simp [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, u, F]

private theorem qParam_div_pos_real' (h : ℝ) (c : {r : ℝ // 0 < r}) (τ : ℍ) :
    𝕢 (h / c) τ = 𝕢 h ↑(c • τ) := by
  simp only [Function.Periodic.qParam, coe_pos_real_smul, Complex.real_smul, Complex.ofReal_div]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr c.property.ne']

private theorem cuspFunction_pos_real_smul_eq {h : ℝ} (hh : 0 < h) (c : {r : ℝ // 0 < r})
    (f : ℍ → ℂ) :
    cuspFunction (h / c) (fun τ ↦ f (c • τ)) =ᶠ[𝓝[≠] 0] cuspFunction h f := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
  have hq0 : q ≠ 0 := hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hq1) hq0
  have him' := Function.Periodic.im_invQParam_pos_of_norm_lt_one (div_pos hh c.property)
    (mem_ball_zero_iff.mp hq1) hq0
  rw [cuspFunction_of_ne_zero hq0, cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him,
    ofComplex_apply_of_im_pos him']
  congr 1
  ext
  simp only [coe_pos_real_smul, Function.Periodic.invQParam, Complex.real_smul, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr c.property.ne']

private theorem meromorphicAt_cuspFunction_pos_real_smul' {h : ℝ} (hh : 0 < h)
    (c : {r : ℝ // 0 < r}) {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction (h / c) fun τ ↦ f (c • τ)) 0 :=
  hf.congr (cuspFunction_pos_real_smul_eq hh c f).symm

private theorem periodic_pos_real_smul_ofComplex {h : ℝ} {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) (c : {r : ℝ // 0 < r}) :
    Function.Periodic ((fun τ ↦ f (c • τ)) ∘ ofComplex) ((h / c : ℝ) : ℂ) :=
  periodic_comp_ofComplex_iff.mpr fun τ ↦ by
    have hc : c • ((h / c : ℝ) +ᵥ τ) = h +ᵥ c • τ := by
      ext
      simp only [coe_pos_real_smul, coe_vadd, Complex.real_smul, Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr c.property.ne']
    rw [hc]
    exact periodic_comp_ofComplex_iff.mp hfper _

private theorem laurentQExpansion_pos_real_smul' {h : ℝ} (hh : 0 < h) (c : {r : ℝ // 0 < r})
    {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentQExpansion (h / c) (fun τ ↦ f (c • τ)) = laurentQExpansion h f := by
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction h f
  set F : ℍ → ℂ := fun τ ↦ 𝕢 h τ ^ k * f τ
  have hF : AnalyticAt ℂ (cuspFunction h F) 0 := analyticAt_cuspFunction_qParam_pow_mul hf hk
  have htw : (fun τ : ℍ ↦ 𝕢 (h / c) τ ^ k * f (c • τ)) = fun τ ↦ F (c • τ) := by
    funext τ; rw [qParam_div_pos_real']
  have heq : cuspFunction (h / c) (fun τ : ℍ ↦ 𝕢 (h / c) τ ^ k * f (c • τ)) =ᶠ[𝓝 0]
      cuspFunction h F := by
    rw [htw]
    exact cuspFunction_eventuallyEq_nhds_of_continuousAt
      (cuspFunction_pos_real_smul_eq hh c F) hF.continuousAt
  have hqeq : qExpansion (h / c) (fun τ : ℍ ↦ 𝕢 (h / c) τ ^ k * f (c • τ)) =
      qExpansion h F := by
    ext m
    rw [qExpansion_coeff, qExpansion_coeff, heq.iteratedDeriv_eq]
  rw [laurentQExpansion_eq_of_analyticAt_qParam_pow_mul (div_pos hh c.property) (hF.congr heq.symm),
    laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hh hF, hqeq]

private def pnatOfPrime {ℓ : ℕ} (hℓ : ℓ.Prime) : ℕ+ := ⟨ℓ, hℓ.pos⟩

private noncomputable def zetaC (ℓ : ℕ) : ℂ := 𝕢 1 ((1 / (ℓ : ℝ) : ℝ) : ℂ)

private noncomputable def zetaUnitC (ℓ : ℕ) : ℂˣ :=
  Units.mk0 (zetaC ℓ) (Function.Periodic.qParam_ne_zero _)

private theorem coe_zetaUnitC (ℓ : ℕ) : (zetaUnitC ℓ : ℂ) = zetaC ℓ := rfl

private theorem zetaC_pow (ℓ : ℕ) (k : ℕ) :
    zetaC ℓ ^ k = 𝕢 1 (((k : ℝ) / (ℓ : ℝ) : ℝ) : ℂ) := by
  simp only [zetaC, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem zetaC_pow_self {ℓ : ℕ} (hℓ : ℓ.Prime) : zetaC ℓ ^ ℓ = 1 := by
  rw [zetaC_pow, div_self (Nat.cast_ne_zero.mpr hℓ.ne_zero)]
  simp [Function.Periodic.qParam, Complex.exp_two_pi_mul_I]

private theorem zetaC_ne_one {ℓ : ℕ} (hℓ : ℓ.Prime) : zetaC ℓ ≠ 1 := by
  intro h
  simp only [zetaC, Function.Periodic.qParam, div_one, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hn1 : (n : ℂ) * (ℓ : ℂ) = 1 := by
    have hmul : (2 * π * Complex.I : ℂ) * ((1 : ℂ) / ℓ) =
        (2 * π * Complex.I : ℂ) * n := by
      linear_combination hn
    have hdiv := mul_left_cancel₀ hpi hmul
    field_simp [hℓC] at hdiv
    linear_combination -hdiv
  have hnZ : n * (ℓ : ℤ) = 1 := by exact_mod_cast hn1
  have hdvd : (ℓ : ℤ) ∣ 1 := ⟨n, by linarith⟩
  have h1 : ℓ ∣ 1 := by exact_mod_cast hdvd
  exact hℓ.ne_one (Nat.dvd_one.mp h1)

private theorem toGLReal_matInf_smul {ℓ : ℕ} (hℓ : ℓ.Prime) (τ : ℍ) :
    FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matInf ℓ) • τ =
      (⟨(ℓ : ℝ), Nat.cast_pos.mpr hℓ.pos⟩ : {r : ℝ // 0 < r}) • τ := by
  have hdetA : 0 < ((FixedDetMatrices.toGLReal
      (by exact_mod_cast hℓ.ne_zero) (matInf ℓ)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ.pos
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hdetA, UpperHalfPlane.coe_pos_real_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [matInf, Complex.real_smul]

private theorem toGLReal_matFin_smul {ℓ : ℕ} (hℓ : ℓ.Prime) (k : Fin ℓ) (τ : ℍ) :
    FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matFin ℓ k) • τ =
      ((k : ℝ) / (ℓ : ℝ)) +ᵥ
        ((⟨((ℓ : ℝ))⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hℓ.pos)⟩ :
          {r : ℝ // 0 < r}) • τ) := by
  have hdetA : 0 < ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
      (matFin ℓ k)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ.pos
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hdetA, UpperHalfPlane.coe_vadd,
    UpperHalfPlane.coe_pos_real_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [matFin, Complex.real_smul]
  field_simp
  ring

private theorem meromorphicAt_and_laurent_matInf {ℓ : ℕ} (hℓ : ℓ.Prime) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hf : MeromorphicAt (cuspFunction 1 f) 0) :
    MeromorphicAt (cuspFunction ℓ fun τ ↦
        f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matInf ℓ) • τ)) 0 ∧
      laurentQExpansion ℓ (fun τ ↦
        f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matInf ℓ) • τ)) =
        LaurentSeries.expand ℂ (pnatOfPrime hℓ * pnatOfPrime hℓ) (laurentQExpansion 1 f) := by
  let c : {r : ℝ // 0 < r} := ⟨(ℓ : ℝ), Nat.cast_pos.mpr hℓ.pos⟩
  have hfun : (fun τ : ℍ ↦
      f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matInf ℓ) • τ)) =
      fun τ ↦ f (c • τ) := funext fun τ ↦ congrArg f (toGLReal_matInf_smul hℓ τ)
  have hmer1 := meromorphicAt_cuspFunction_pos_real_smul' one_pos c hf
  have hper1 := periodic_pos_real_smul_ofComplex hfper c
  have hmul : (((pnatOfPrime hℓ * pnatOfPrime hℓ : ℕ+) : ℕ) : ℝ) * (1 / (c : ℝ)) =
      (ℓ : ℝ) := by
    have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    have hdd : ((pnatOfPrime hℓ * pnatOfPrime hℓ : ℕ+) : ℕ) = ℓ * ℓ := rfl
    rw [hdd, Nat.cast_mul]
    simp only [c]
    field_simp
  rw [hfun, ← hmul]
  refine ⟨meromorphicAt_cuspFunction_pnat_mul (div_pos one_pos c.property) hper1 hmer1 _, ?_⟩
  rw [laurentQExpansion_pnat_mul hper1 hmer1, laurentQExpansion_pos_real_smul' one_pos c hf]

private theorem meromorphicAt_and_laurent_matFin {ℓ : ℕ} (hℓ : ℓ.Prime) (k : Fin ℓ)
    {f : ℍ → ℂ} (hfper : Function.Periodic (f ∘ ofComplex) 1)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) :
    MeromorphicAt (cuspFunction ℓ fun τ ↦
        f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matFin ℓ k) • τ)) 0 ∧
      laurentQExpansion ℓ (fun τ ↦
        f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matFin ℓ k) • τ)) =
        TauCeti.LaurentSeries.rescale (zetaUnitC ℓ ^ (k : ℕ)) (laurentQExpansion 1 f) := by
  let c : {r : ℝ // 0 < r} := ⟨((ℓ : ℝ))⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hℓ.pos)⟩
  let x : ℝ := (k : ℝ) / (ℓ : ℝ)
  have hfun : (fun τ : ℍ ↦
      f (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) (matFin ℓ k) • τ)) =
      fun τ ↦ (fun τ' ↦ f (x +ᵥ τ')) (c • τ) :=
    funext fun τ ↦ congrArg f (toGLReal_matFin_smul hℓ k τ)
  have hmer1 := meromorphicAt_cuspFunction_vadd' one_pos hfper hf x
  have hdiv : (1 : ℝ) / (c : ℝ) = (ℓ : ℝ) := by simp [c]
  have hu : Units.mk0 (𝕢 1 (x : ℂ)) (Function.Periodic.qParam_ne_zero _) =
      zetaUnitC ℓ ^ (k : ℕ) := by
    apply Units.ext
    rw [Units.val_mk0, Units.val_pow_eq_pow_val, coe_zetaUnitC, zetaC_pow]
  have hmer2 := meromorphicAt_cuspFunction_pos_real_smul' one_pos c hmer1
  have hlau2 := laurentQExpansion_pos_real_smul' one_pos c hmer1
  rw [hdiv] at hmer2 hlau2
  rw [hfun]
  exact ⟨hmer2, hlau2.trans (by rw [laurentQExpansion_vadd' one_pos hfper hf x, hu])⟩

private theorem meromorphicAt_and_laurent_coeff_prod {ι : Type*} (h : ℝ) (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) (k : ℕ) :
    MeromorphicAt (cuspFunction h fun τ ↦
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (F i τ))).coeff k) 0 ∧
      laurentQExpansion h (fun τ ↦
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (F i τ))).coeff k) =
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F i)))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨meromorphicAt_cuspFunction_const _, ?_⟩
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, MeromorphicAt (cuspFunction h (F j)) 0 :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hFi := hF i (Finset.mem_insert_self i s)
    cases k with
    | zero =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (F j τ))).coeff 0) =
          -(F i * fun τ : ℍ ↦
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (F j τ))).coeff 0) := by
        funext τ
        simp only [Pi.neg_apply, Pi.mul_apply]
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, zero_sub, Polynomial.coeff_C_mul]
      rw [heq]
      refine ⟨meromorphicAt_cuspFunction_neg
        (meromorphicAt_cuspFunction_mul hFi (ih hs 0).1), ?_⟩
      rw [laurentQExpansion_neg (meromorphicAt_cuspFunction_mul hFi (ih hs 0).1),
        laurentQExpansion_mul hFi (ih hs 0).1, (ih hs 0).2]
      have hrhs :
          (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) =
          Polynomial.X * (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) -
          Polynomial.C (laurentQExpansion h (F i)) *
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) := by
        rw [Finset.prod_insert hi]; ring
      rw [hrhs, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        zero_sub, Polynomial.coeff_C_mul]
    | succ k =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (F j τ))).coeff (k + 1)) =
          (fun τ : ℍ ↦ (∏ j ∈ s, (Polynomial.X - Polynomial.C (F j τ))).coeff k) -
          (F i * fun τ : ℍ ↦
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (F j τ))).coeff (k + 1)) := by
        funext τ
        simp only [Pi.sub_apply, Pi.mul_apply]
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul]
      rw [heq]
      have hmul := meromorphicAt_cuspFunction_mul hFi (ih hs (k + 1)).1
      refine ⟨meromorphicAt_cuspFunction_sub (ih hs k).1 hmul, ?_⟩
      rw [laurentQExpansion_sub (ih hs k).1 hmul, laurentQExpansion_mul hFi (ih hs (k + 1)).1,
        (ih hs k).2, (ih hs (k + 1)).2]
      have hrhs :
          (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) =
          Polynomial.X * (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) -
          Polynomial.C (laurentQExpansion h (F i)) *
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) := by
        rw [Finset.prod_insert hi]; ring
      rw [hrhs, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

/-! ### Cyclotomic ring `R30[ζ_ℓ] = AdjoinRoot (∑_{i < ℓ} X^i)` and Galois descent -/

private noncomputable def cycloPoly (ℓ : ℕ) : Polynomial R30 :=
  ∑ i ∈ Finset.range ℓ, Polynomial.X ^ i

private theorem coeff_cycloPoly (ℓ n : ℕ) :
    (cycloPoly ℓ).coeff n = if n < ℓ then 1 else 0 := by
  rw [cycloPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp [Polynomial.coeff_X_pow]

private theorem natDegree_cycloPoly {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (cycloPoly ℓ).natDegree = ℓ - 1 := by
  have hpos : 0 < ℓ := hℓ.pos
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_cycloPoly]
    simp [show ¬ n < ℓ by omega]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_cycloPoly]
    simp [show ℓ - 1 < ℓ by omega]

private theorem monic_cycloPoly {ℓ : ℕ} (hℓ : ℓ.Prime) : (cycloPoly ℓ).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_cycloPoly hℓ, coeff_cycloPoly]
  simp [Nat.sub_lt hℓ.pos one_pos]

private abbrev CycR (ℓ : ℕ) : Type := AdjoinRoot (cycloPoly ℓ)

private noncomputable def zRoot (ℓ : ℕ) : CycR ℓ := AdjoinRoot.root (cycloPoly ℓ)

private theorem eval₂_cycloPoly {S : Type*} [CommRing S] (φ : R30 →+* S) (x : S) (ℓ : ℕ) :
    Polynomial.eval₂ φ x (cycloPoly ℓ) = ∑ i ∈ Finset.range ℓ, x ^ i := by
  rw [cycloPoly, show Polynomial.eval₂ φ x (∑ i ∈ Finset.range ℓ, Polynomial.X ^ i) =
    Polynomial.eval₂RingHom φ x (∑ i ∈ Finset.range ℓ, Polynomial.X ^ i) from rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem sum_zRoot_pow (ℓ : ℕ) : ∑ i ∈ Finset.range ℓ, zRoot ℓ ^ i = 0 := by
  have h := AdjoinRoot.eval₂_root (cycloPoly ℓ)
  rw [eval₂_cycloPoly] at h
  exact h

private theorem zRoot_pow_self (ℓ : ℕ) : zRoot ℓ ^ ℓ = 1 := by
  have hgeom :
      (zRoot ℓ - 1) * ∑ i ∈ Finset.range ℓ, zRoot ℓ ^ i = zRoot ℓ ^ ℓ - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [sum_zRoot_pow, mul_zero] at hgeom
  exact sub_eq_zero.mp hgeom.symm

private noncomputable def zUnit (ℓ : ℕ) (hℓ : ℓ.Prime) : (CycR ℓ)ˣ :=
  Units.ofPowEqOne (zRoot ℓ) ℓ (zRoot_pow_self ℓ) hℓ.ne_zero

private theorem coe_zUnit (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (zUnit ℓ hℓ : CycR ℓ) = zRoot ℓ := rfl

private theorem zRoot_pow_mod (ℓ n : ℕ) :
    zRoot ℓ ^ n = zRoot ℓ ^ (n % ℓ) := by
  conv_lhs => rw [← Nat.div_add_mod n ℓ, pow_add, pow_mul, zRoot_pow_self ℓ, one_pow, one_mul]

private theorem zUnit_zpow_eq_mod {ℓ : ℕ} (hℓ : ℓ.Prime) (n : ℤ) :
    ((zUnit ℓ hℓ ^ n : (CycR ℓ)ˣ) : CycR ℓ) = zRoot ℓ ^ (n % (ℓ : ℤ)).toNat := by
  have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hmod_nn : 0 ≤ n % (ℓ : ℤ) := Int.emod_nonneg n hℓpos.ne'
  have hdiv : n = (ℓ : ℤ) * (n / (ℓ : ℤ)) + ((n % (ℓ : ℤ)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hmod_nn, Int.mul_ediv_add_emod]
  have hzpow : zUnit ℓ hℓ ^ (ℓ : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Units.ext (by simp [coe_zUnit, zRoot_pow_self ℓ])
  conv_lhs =>
    rw [hdiv, zpow_add, zpow_mul, hzpow, one_zpow, one_mul, zpow_natCast]
  simp [coe_zUnit]

private noncomputable def cycToComplex (ℓ : ℕ) (hℓ : ℓ.Prime) : CycR ℓ →+* ℂ :=
  AdjoinRoot.lift ringHomToComplex (zetaC ℓ) (by
    rw [eval₂_cycloPoly]
    have hgeom :
        (zetaC ℓ - 1) * ∑ i ∈ Finset.range ℓ, zetaC ℓ ^ i = zetaC ℓ ^ ℓ - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [zetaC_pow_self hℓ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr (zetaC_ne_one hℓ)))

private theorem cycToComplex_comp (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (cycToComplex ℓ hℓ).comp (algebraMap R30 (CycR ℓ)) = ringHomToComplex := by
  ext r
  simp [cycToComplex, AdjoinRoot.algebraMap_eq]

private theorem cycToComplex_zRoot (ℓ : ℕ) (hℓ : ℓ.Prime) :
    cycToComplex ℓ hℓ (zRoot ℓ) = zetaC ℓ :=
  AdjoinRoot.lift_root _

private noncomputable def cycToZMod (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    CycR ℓ →+* ZMod ℓ :=
  AdjoinRoot.lift (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)) (1 : ZMod ℓ) (by
    rw [eval₂_cycloPoly]
    simp)

private theorem cycToZMod_comp (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    (cycToZMod ℓ hℓ hℓ13).comp (algebraMap R30 (CycR ℓ)) =
      ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ) := by
  ext r
  simp [cycToZMod, AdjoinRoot.algebraMap_eq]

private theorem cycToZMod_zRoot (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    cycToZMod ℓ hℓ hℓ13 (zRoot ℓ) = 1 :=
  AdjoinRoot.lift_root _

private theorem mul_mod_bijOn {ℓ a : ℕ} (hℓ : ℓ.Prime) (ha1 : 1 ≤ a) (ha2 : a < ℓ) :
    Set.BijOn (fun i ↦ (a * i) % ℓ)
      (Finset.range ℓ : Set ℕ) (Finset.range ℓ : Set ℕ) := by
  have hcop : Nat.Coprime a ℓ := (hℓ.coprime_iff_not_dvd.mpr fun h ↦ by
    have := Nat.le_of_dvd (by omega) h; omega).symm
  refine ⟨fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hℓ.pos)), ?_, ?_⟩
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hcong : a * i ≡ a * j [MOD ℓ] := hij
    have hij' : i ≡ j [MOD ℓ] := hcong.cancel_left_of_coprime hcop.symm
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij'
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    have hbez := Nat.gcd_eq_gcd_ab a ℓ
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let i : ℕ := ((Nat.gcdA a ℓ * (j : ℤ)) % (ℓ : ℤ)).toNat
    have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
    have hi_lt : i < ℓ := by
      have hlt := Int.emod_lt_of_pos (Nat.gcdA a ℓ * (j : ℤ)) hℓpos
      have hnn := Int.emod_nonneg (Nat.gcdA a ℓ * (j : ℤ)) hℓpos.ne'
      omega
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr hi_lt), ?_⟩
    have hmodZ : ((a * i : ℕ) : ℤ) % (ℓ : ℤ) = (j : ℤ) := by
      have hiZ : (i : ℤ) = (Nat.gcdA a ℓ * (j : ℤ)) % (ℓ : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hℓpos.ne')
      have h1 : ((a : ℤ) * (i : ℤ)) % (ℓ : ℤ) =
          ((a : ℤ) * Nat.gcdA a ℓ * (j : ℤ)) % (ℓ : ℤ) := by
        rw [hiZ, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
      have h2 : (a : ℤ) * Nat.gcdA a ℓ = 1 - (ℓ : ℤ) * Nat.gcdB a ℓ := by linarith
      rw [Nat.cast_mul, h1, h2, sub_mul, one_mul, mul_assoc, Int.sub_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj)]
    exact_mod_cast hmodZ

private noncomputable def galoisEnd (ℓ : ℕ) (hℓ : ℓ.Prime) (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a < ℓ) : CycR ℓ →+* CycR ℓ :=
  AdjoinRoot.lift (algebraMap R30 (CycR ℓ)) (zRoot ℓ ^ a) (by
    rw [eval₂_cycloPoly]
    have hb := mul_mod_bijOn hℓ ha1 ha2
    calc ∑ i ∈ Finset.range ℓ, (zRoot ℓ ^ a) ^ i
        = ∑ i ∈ Finset.range ℓ, zRoot ℓ ^ ((a * i) % ℓ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← pow_mul, zRoot_pow_mod ℓ]
      _ = ∑ j ∈ Finset.range ℓ, zRoot ℓ ^ j :=
            Finset.sum_bij' (fun i _ ↦ (a * i) % ℓ)
              (fun j hj ↦ (hb.2.2 hj).choose)
              (fun i hi ↦ hb.1 hi)
              (fun j hj ↦ (hb.2.2 hj).choose_spec.1)
              (fun i hi ↦ hb.2.1 (hb.2.2 (hb.1 hi)).choose_spec.1 hi
                (hb.2.2 (hb.1 hi)).choose_spec.2)
              (fun j hj ↦ (hb.2.2 hj).choose_spec.2)
              (fun _ _ ↦ rfl)
      _ = 0 := sum_zRoot_pow ℓ)

private theorem galoisEnd_algebraMap {ℓ a : ℕ} (hℓ : ℓ.Prime)
    (ha1 : 1 ≤ a) (ha2 : a < ℓ) (r : R30) :
    galoisEnd ℓ hℓ a ha1 ha2 (algebraMap R30 (CycR ℓ) r) =
      algebraMap R30 (CycR ℓ) r :=
  AdjoinRoot.lift_of _

private theorem galoisEnd_zRoot {ℓ a : ℕ} (hℓ : ℓ.Prime) (ha1 : 1 ≤ a) (ha2 : a < ℓ) :
    galoisEnd ℓ hℓ a ha1 ha2 (zRoot ℓ) = zRoot ℓ ^ a :=
  AdjoinRoot.lift_root _

private noncomputable def cycPB (ℓ : ℕ) (hℓ : ℓ.Prime) : PowerBasis R30 (CycR ℓ) :=
  AdjoinRoot.powerBasis' (monic_cycloPoly hℓ)

private theorem cycPB_dim {ℓ : ℕ} (hℓ : ℓ.Prime) : (cycPB ℓ hℓ).dim = ℓ - 1 := by
  simp [cycPB, AdjoinRoot.powerBasis'_dim, natDegree_cycloPoly hℓ]

private theorem cycPB_gen {ℓ : ℕ} (hℓ : ℓ.Prime) : (cycPB ℓ hℓ).gen = zRoot ℓ := by
  simp [cycPB, AdjoinRoot.powerBasis'_gen, zRoot]

private theorem cycPB_repr_algebraMap {ℓ : ℕ} (hℓ : ℓ.Prime) (r : R30)
    (i : Fin (cycPB ℓ hℓ).dim) :
    (cycPB ℓ hℓ).basis.repr (algebraMap R30 (CycR ℓ) r) i =
      if (i : ℕ) = 0 then r else 0 := by
  have h1 : algebraMap R30 (CycR ℓ) r = r • (1 : CycR ℓ) := by
    rw [Algebra.algebraMap_eq_smul_one]
  have h0lt : 0 < (cycPB ℓ hℓ).dim := by rw [cycPB_dim hℓ]; have := hℓ.two_le; omega
  have h1eq : (1 : CycR ℓ) = (cycPB ℓ hℓ).basis ⟨0, h0lt⟩ := by simp
  rw [h1, h1eq, map_smul, (cycPB ℓ hℓ).basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply]
  split_ifs with h1' h2' h2'
  · simp
  · exact absurd (congrArg Fin.val h1').symm h2'
  · exact absurd (Fin.ext h2'.symm) h1'
  · simp

private theorem cycPB_repr_zRoot_pow {ℓ : ℕ} (hℓ : ℓ.Prime) {j : ℕ} (hj : j < ℓ - 1)
    (i : Fin (cycPB ℓ hℓ).dim) :
    (cycPB ℓ hℓ).basis.repr (zRoot ℓ ^ j) i = if (i : ℕ) = j then 1 else 0 := by
  have hj' : j < (cycPB ℓ hℓ).dim := by rw [cycPB_dim hℓ]; exact hj
  have heq : zRoot ℓ ^ j = (cycPB ℓ hℓ).basis ⟨j, hj'⟩ := by simp [cycPB_gen]
  rw [heq, (cycPB ℓ hℓ).basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Fin.val h1).symm h2
  · exact absurd (Fin.ext h2.symm) h1
  · rfl

private theorem zRoot_pow_pred {ℓ : ℕ} (hℓ : ℓ.Prime) :
    zRoot ℓ ^ (ℓ - 1) = -∑ i ∈ Finset.range (ℓ - 1), zRoot ℓ ^ i := by
  have h := sum_zRoot_pow ℓ
  have h1 : Finset.range ℓ = insert (ℓ - 1) (Finset.range (ℓ - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert]; have := hℓ.pos; omega
  rw [h1, Finset.sum_insert (by simp)] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem cycPB_repr_zRoot_pred {ℓ : ℕ} (hℓ : ℓ.Prime)
    (i : Fin (cycPB ℓ hℓ).dim) :
    (cycPB ℓ hℓ).basis.repr (zRoot ℓ ^ (ℓ - 1)) i = -1 := by
  rw [zRoot_pow_pred hℓ, map_neg, map_sum, Finsupp.neg_apply]
  have hsum_apply :
      (∑ x ∈ Finset.range (ℓ - 1), (cycPB ℓ hℓ).basis.repr (zRoot ℓ ^ x)) i =
      ∑ x ∈ Finset.range (ℓ - 1), (cycPB ℓ hℓ).basis.repr (zRoot ℓ ^ x) i :=
    map_sum (Finsupp.applyAddHom i) _ _
  rw [hsum_apply]
  have hi : (i : ℕ) < ℓ - 1 := cycPB_dim hℓ ▸ i.isLt
  have hsum :
      ∑ j ∈ Finset.range (ℓ - 1), (cycPB ℓ hℓ).basis.repr (zRoot ℓ ^ j) i = 1 := by
    rw [Finset.sum_eq_single (i : ℕ)]
    · rw [cycPB_repr_zRoot_pow hℓ hi i]; simp
    · intro j hj hne
      rw [cycPB_repr_zRoot_pow hℓ (Finset.mem_range.mp hj) i]; simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  rw [hsum]

private theorem cycPB_repr_algebraMap_mul {ℓ : ℕ} (hℓ : ℓ.Prime) (r : R30) (y : CycR ℓ)
    (i : Fin (cycPB ℓ hℓ).dim) :
    (cycPB ℓ hℓ).basis.repr (algebraMap R30 (CycR ℓ) r * y) i =
      r * (cycPB ℓ hℓ).basis.repr y i := by
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem eq_zero_of_zRoot_pow_mul_eq {ℓ j : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hj1 : 1 ≤ j) (hj2 : j < ℓ) {r : R30}
    (h : zRoot ℓ ^ j * algebraMap R30 (CycR ℓ) r = algebraMap R30 (CycR ℓ) r) : r = 0 := by
  rw [mul_comm] at h
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj2) with hjlt | rfl
  · have h0lt : 0 < (cycPB ℓ hℓ).dim := by rw [cycPB_dim hℓ]; omega
    have hrepr := congrArg (fun x ↦ (cycPB ℓ hℓ).basis.repr x ⟨0, h0lt⟩) h
    rw [cycPB_repr_algebraMap_mul hℓ, cycPB_repr_zRoot_pow hℓ hjlt, cycPB_repr_algebraMap hℓ]
      at hrepr
    have h0ne : (0 : ℕ) ≠ j := by omega
    simpa [h0ne] using hrepr.symm
  · have h1lt : 1 < (cycPB ℓ hℓ).dim := by rw [cycPB_dim hℓ]; omega
    have hrepr := congrArg (fun x ↦ (cycPB ℓ hℓ).basis.repr x ⟨1, h1lt⟩) h
    rw [cycPB_repr_algebraMap_mul hℓ, cycPB_repr_zRoot_pred hℓ,
      cycPB_repr_algebraMap hℓ] at hrepr
    have h1ne : (1 : ℕ) ≠ 0 := one_ne_zero
    simp only [h1ne, ↓reduceIte] at hrepr
    exact neg_eq_zero.mp (by simpa using hrepr)

private theorem exists_algebraMap_of_galoisEnd_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {x : CycR ℓ}
    (hx : ∀ a (ha1 : 1 ≤ a) (ha2 : a < ℓ), galoisEnd ℓ hℓ a ha1 ha2 x = x) :
    ∃ r : R30, algebraMap R30 (CycR ℓ) r = x := by
  let iA : R30 →+* CycR ℓ := algebraMap R30 (CycR ℓ)
  have hdim : (cycPB ℓ hℓ).dim = ℓ - 1 := cycPB_dim hℓ
  have h0lt : 0 < (cycPB ℓ hℓ).dim := by rw [hdim]; have := hℓ.two_le; omega
  let c : ℕ → R30 := fun j ↦
    if hj : j < (cycPB ℓ hℓ).dim then (cycPB ℓ hℓ).basis.repr x ⟨j, hj⟩ else 0
  have hx_sum : x = ∑ j ∈ Finset.range (ℓ - 1), iA (c j) * zRoot ℓ ^ j := by
    have hbas := (cycPB ℓ hℓ).basis.sum_repr x
    rw [← hbas]
    have hfin :
        ∑ i : Fin (cycPB ℓ hℓ).dim,
          (cycPB ℓ hℓ).basis.repr x i • (cycPB ℓ hℓ).basis i =
        ∑ j ∈ Finset.range (cycPB ℓ hℓ).dim, iA (c j) * zRoot ℓ ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ iA (c j) * zRoot ℓ ^ j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, i.isLt, ↓reduceDIte, iA]
      rw [PowerBasis.coe_basis, cycPB_gen, ← Algebra.smul_def]
    rw [hfin, hdim]
  let d : ℕ → R30 := fun j ↦ if j = ℓ - 1 then -c 0 else c j - c 0
  have hsum_d : ∑ j ∈ Finset.Ico 1 ℓ, iA (d j) * zRoot ℓ ^ j = x := by
    have hsplit : Finset.Ico 1 ℓ = insert (ℓ - 1) (Finset.Ico 1 (ℓ - 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hℓ.two_le; omega
    have hnotmem : ℓ - 1 ∉ Finset.Ico 1 (ℓ - 1) := by simp
    have hzero_split : Finset.range (ℓ - 1) = insert 0 (Finset.Ico 1 (ℓ - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hℓ.two_le; omega
    have h0not : 0 ∉ Finset.Ico 1 (ℓ - 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, hx_sum, hzero_split, Finset.sum_insert h0not]
    have hd_pred : d (ℓ - 1) = -c 0 := by simp [d]
    have hsum_mid : ∑ j ∈ Finset.Ico 1 (ℓ - 1), iA (d j) * zRoot ℓ ^ j =
        ∑ j ∈ Finset.Ico 1 (ℓ - 1), iA (c j) * zRoot ℓ ^ j -
          iA (c 0) * ∑ j ∈ Finset.Ico 1 (ℓ - 1), zRoot ℓ ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ ℓ - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
      simp only [d, hne, ↓reduceIte, map_sub, sub_mul]
    rw [hd_pred, hsum_mid, zRoot_pow_pred hℓ, hzero_split, Finset.sum_insert h0not, pow_zero]
    simp only [map_neg, neg_mul, mul_neg, mul_add, mul_one]
    abel
  have huniq : ∀ (u v : ℕ → R30),
      ∑ j ∈ Finset.Ico 1 ℓ, iA (u j) * zRoot ℓ ^ j =
        ∑ j ∈ Finset.Ico 1 ℓ, iA (v j) * zRoot ℓ ^ j →
      ∀ j ∈ Finset.Ico 1 ℓ, u j = v j := by
    intro u v huv
    have hdiff : ∑ j ∈ Finset.Ico 1 ℓ, iA (u j - v j) * zRoot ℓ ^ j = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, huv, sub_self]
    have hsplit : Finset.Ico 1 ℓ = insert (ℓ - 1) (Finset.Ico 1 (ℓ - 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hℓ.two_le; omega
    have hnotmem : ℓ - 1 ∉ Finset.Ico 1 (ℓ - 1) := by simp
    have hrepr0 := congrArg (fun y ↦ (cycPB ℓ hℓ).basis.repr y ⟨0, h0lt⟩) hdiff
    have hsum0 : (∑ x ∈ Finset.Ico 1 (ℓ - 1),
        (cycPB ℓ hℓ).basis.repr (iA (u x - v x) * zRoot ℓ ^ x)) ⟨0, h0lt⟩ =
        ∑ x ∈ Finset.Ico 1 (ℓ - 1),
          (cycPB ℓ hℓ).basis.repr (iA (u x - v x) * zRoot ℓ ^ x) ⟨0, h0lt⟩ :=
      map_sum (Finsupp.applyAddHom (⟨0, h0lt⟩ : Fin (cycPB ℓ hℓ).dim)) _ _
    rw [hsplit, Finset.sum_insert hnotmem, map_add, map_sum, map_zero,
      Finsupp.add_apply, hsum0, cycPB_repr_algebraMap_mul hℓ,
      cycPB_repr_zRoot_pred hℓ] at hrepr0
    have hmid0 : ∑ j ∈ Finset.Ico 1 (ℓ - 1),
        (cycPB ℓ hℓ).basis.repr (iA (u j - v j) * zRoot ℓ ^ j) ⟨0, h0lt⟩ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hj2 := (Finset.mem_Ico.mp hj).2
      rw [cycPB_repr_algebraMap_mul hℓ, cycPB_repr_zRoot_pow hℓ hj2]
      have h0ne : (0 : ℕ) ≠ j := by omega
      simp [h0ne]
    rw [hmid0, add_zero] at hrepr0
    have hpred0 : u (ℓ - 1) - v (ℓ - 1) = 0 := by simpa using hrepr0
    have hpred : u (ℓ - 1) = v (ℓ - 1) := sub_eq_zero.mp hpred0
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt (Finset.mem_Ico.mp hj).2) with hjlt | rfl
    · have hjdim : j < (cycPB ℓ hℓ).dim := by rwa [hdim]
      have hreprj := congrArg (fun y ↦ (cycPB ℓ hℓ).basis.repr y ⟨j, hjdim⟩) hdiff
      have hsumj : (∑ x ∈ Finset.Ico 1 (ℓ - 1),
          (cycPB ℓ hℓ).basis.repr (iA (u x - v x) * zRoot ℓ ^ x)) ⟨j, hjdim⟩ =
          ∑ x ∈ Finset.Ico 1 (ℓ - 1),
            (cycPB ℓ hℓ).basis.repr (iA (u x - v x) * zRoot ℓ ^ x) ⟨j, hjdim⟩ :=
        map_sum (Finsupp.applyAddHom (⟨j, hjdim⟩ : Fin (cycPB ℓ hℓ).dim)) _ _
      rw [hsplit, Finset.sum_insert hnotmem, hpred0, map_zero, zero_mul, zero_add, map_sum,
        map_zero, hsumj, Finset.sum_eq_single j] at hreprj
      · rw [cycPB_repr_algebraMap_mul hℓ, cycPB_repr_zRoot_pow hℓ hjlt] at hreprj
        exact sub_eq_zero.mp (by simpa using hreprj)
      · intro k hk hkj
        rw [cycPB_repr_algebraMap_mul hℓ, cycPB_repr_zRoot_pow hℓ (Finset.mem_Ico.mp hk).2]
        simp [hkj.symm]
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hjlt⟩) hnot
    · exact hpred
  have hd_const : ∀ a ∈ Finset.Ico 1 ℓ, d a = d 1 := by
    intro a ha
    have ha1 := (Finset.mem_Ico.mp ha).1
    have ha2 := (Finset.mem_Ico.mp ha).2
    have hgal := hx a ha1 ha2
    have hbij : Set.BijOn (fun j ↦ (a * j) % ℓ) (Finset.Ico 1 ℓ : Set ℕ)
        (Finset.Ico 1 ℓ : Set ℕ) := by
      have hb := mul_mod_bijOn hℓ ha1 ha2
      have h0 : (a * 0) % ℓ = 0 := by simp
      refine ⟨fun j hj ↦ ?_, fun i hi j hj hij ↦ hb.2.1
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)) hij,
        fun k hk ↦ ?_⟩
      · have hj1 := (Finset.mem_Ico.mp hj).1
        have hj2 := (Finset.mem_Ico.mp hj).2
        have hlt := Nat.mod_lt (a * j) hℓ.pos
        have hne0 : (a * j) % ℓ ≠ 0 := fun hzero ↦ by
          have hj0 : j = 0 := hb.2.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr hj2))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hℓ.pos)) (hzero.trans h0.symm)
          omega
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne0, hlt⟩)
      · obtain ⟨j, hj, hjk⟩ := hb.2.2
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
        have hjlt := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        have hjne0 : j ≠ 0 := fun hj0 ↦ by
          subst hj0
          change (a * 0) % ℓ = k at hjk
          rw [h0] at hjk
          have := (Finset.mem_Ico.mp hk).1
          omega
        exact ⟨j,
          Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hjne0, hjlt⟩), hjk⟩
    let invF : ℕ → ℕ := fun k ↦
      if hk : k ∈ Finset.Ico 1 ℓ then (hbij.2.2 (Finset.mem_coe.mpr hk)).choose else 0
    have hinv_spec : ∀ k (hk : k ∈ Finset.Ico 1 ℓ),
        invF k ∈ Finset.Ico 1 ℓ ∧ (a * invF k) % ℓ = k := by
      intro k hk
      simp only [invF, hk, ↓reduceDIte]
      exact (hbij.2.2 (Finset.mem_coe.mpr hk)).choose_spec
    have hinv_left : ∀ j ∈ Finset.Ico 1 ℓ, invF ((a * j) % ℓ) = j := by
      intro j hj
      have h1 : (a * j) % ℓ ∈ Finset.Ico 1 ℓ := hbij.1 (Finset.mem_coe.mpr hj)
      exact hbij.2.1 (Finset.mem_coe.mpr (hinv_spec _ h1).1) (Finset.mem_coe.mpr hj)
        (hinv_spec _ h1).2
    have hgal_sum : galoisEnd ℓ hℓ a ha1 ha2 x =
        ∑ k ∈ Finset.Ico 1 ℓ, iA (d (invF k)) * zRoot ℓ ^ k := by
      conv_lhs => rw [← hsum_d]
      rw [map_sum]
      calc ∑ j ∈ Finset.Ico 1 ℓ, galoisEnd ℓ hℓ a ha1 ha2 (iA (d j) * zRoot ℓ ^ j)
          = ∑ j ∈ Finset.Ico 1 ℓ, iA (d j) * zRoot ℓ ^ ((a * j) % ℓ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_mul, galoisEnd_algebraMap, map_pow, galoisEnd_zRoot,
                ← pow_mul, zRoot_pow_mod ℓ]
        _ = ∑ k ∈ Finset.Ico 1 ℓ, iA (d (invF k)) * zRoot ℓ ^ k := by
              refine Finset.sum_bij' (fun j _ ↦ (a * j) % ℓ) (fun k _ ↦ invF k)
                (fun j hj ↦ hbij.1 (Finset.mem_coe.mpr hj))
                (fun k hk ↦ (hinv_spec k hk).1)
                (fun j hj ↦ hinv_left j hj)
                (fun k hk ↦ (hinv_spec k hk).2)
                (fun j hj ↦ by rw [hinv_left j hj])
    rw [hgal_sum, ← hsum_d] at hgal
    have heqa := huniq _ _ hgal a ha
    have hinv_a : invF a = 1 := by
      have h1 : (a * 1) % ℓ = a := by rw [mul_one, Nat.mod_eq_of_lt ha2]
      rw [← h1]
      exact hinv_left 1 (Finset.mem_Ico.mpr ⟨le_rfl, hℓ.one_lt⟩)
    rw [hinv_a] at heqa
    exact heqa.symm
  refine ⟨-d 1, ?_⟩
  rw [← hsum_d, Finset.sum_congr rfl fun j hj ↦ by rw [hd_const j hj], ← Finset.mul_sum]
  have hsum_ico : ∑ j ∈ Finset.Ico 1 ℓ, zRoot ℓ ^ j = -1 := by
    have h0 : Finset.range ℓ = insert 0 (Finset.Ico 1 ℓ) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hℓ.pos; omega
    have hsum0 := sum_zRoot_pow ℓ
    rw [h0, Finset.sum_insert (by simp), pow_zero] at hsum0
    exact eq_neg_of_add_eq_zero_right hsum0
  rw [hsum_ico]
  simp [iA]

/-! ### Cyclotomic lifting, `R30⸨q⸩` descent, and mod-`ℓ` Kronecker on Laurent series -/

private theorem mapRingHom_rescale {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Rˣ) (f : LaurentSeries R) :
    HahnSeries.mapRingHom φ (TauCeti.LaurentSeries.rescale u f) =
      TauCeti.LaurentSeries.rescale (Units.map φ.toMonoidHom u) (HahnSeries.mapRingHom φ f) := by
  ext n
  simp only [HahnSeries.coeff_mapRingHom, TauCeti.LaurentSeries.coeff_rescale, map_mul]
  congr 1
  rw [← map_zpow (Units.map φ.toMonoidHom) u n, Units.coe_map]
  rfl

private theorem hecke_laurent_descent_and_kronecker {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ13 : 13 ≤ ℓ) {f : ℍ → ℂ} (hf_hol : MDiff f)
    (hf_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hf_mer : MeromorphicAt (cuspFunction 1 f) 0) (FSeries : LaurentSeries R30)
    (hFser : HahnSeries.mapRingHom ringHomToComplex FSeries = laurentQExpansion 1 f) :
    (∀ i, MeromorphicAt (cuspFunction 1 fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i) 0) ∧
    ∃ cR30 : ℕ → LaurentSeries R30,
      (∀ i, HahnSeries.mapRingHom ringHomToComplex (cR30 i) =
        laurentQExpansion 1 (fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i)) ∧
      (∀ i, HahnSeries.mapRingHom (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)) (cR30 i) =
        ((Polynomial.X -
            Polynomial.C
              (HahnSeries.mapRingHom (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)) FSeries ^ ℓ)) *
          (Polynomial.X ^ ℓ -
            Polynomial.C
              (HahnSeries.mapRingHom (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)) FSeries))).coeff
          i) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hfper : Function.Periodic (f ∘ ofComplex) 1 := periodic_of_Gamma0_inv hf_inv
  let dℓ : ℕ+ := pnatOfPrime hℓ
  have hmer_rep : ∀ A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ),
      MeromorphicAt
        (cuspFunction ℓ fun τ ↦ f (FixedDetMatrices.toGLReal hℓne A • τ)) 0 := by
    classical
    intro A hA
    rw [primitiveReps_prime_eq hℓ, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with rfl | ⟨k, -, rfl⟩
    · exact (meromorphicAt_and_laurent_matInf hℓ hfper hf_mer).1
    · exact (meromorphicAt_and_laurent_matFin hℓ k hfper hf_mer).1
  have hmer_coeff_ℓ (i : ℕ) :
      MeromorphicAt (cuspFunction ℓ fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i) 0 :=
    (meromorphicAt_and_laurent_coeff_prod ℓ _ _ hmer_rep i).1
  have hper_coeff (i : ℕ) :
      Function.Periodic ((fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i) ∘ ofComplex) 1 :=
    periodic_of_Gamma0_inv fun γ hγ τ ↦ by rw [heckePoly_smul hℓ hℓ13 hf_inv hγ τ]
  have hmer_coeff_1 (i : ℕ) :
      MeromorphicAt (cuspFunction 1 fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i) 0 := by
    refine meromorphicAt_cuspFunction_of_pnat_mul one_pos (hper_coeff i)
      (mdiff_coeff_heckePoly hℓ hf_hol i) dℓ ?_
    simpa [dℓ, pnatOfPrime] using hmer_coeff_ℓ i
  have hexpand_coeff (i : ℕ) :
      laurentQExpansion ℓ (fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i) =
        LaurentSeries.expand ℂ dℓ
          (laurentQExpansion 1 (fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i)) := by
    simpa [dℓ, pnatOfPrime] using laurentQExpansion_pnat_mul (hper_coeff i) (hmer_coeff_1 i) dℓ
  let iA : R30 →+* CycR ℓ := algebraMap R30 (CycR ℓ)
  let F_A : LaurentSeries (CycR ℓ) := HahnSeries.mapRingHom iA FSeries
  let P_A : Polynomial (LaurentSeries (CycR ℓ)) :=
    (Polynomial.X - Polynomial.C (LaurentSeries.expand (CycR ℓ) (dℓ * dℓ) F_A)) *
      ∏ k : Fin ℓ, (Polynomial.X -
        Polynomial.C (TauCeti.LaurentSeries.rescale (zUnit ℓ hℓ ^ (k : ℕ)) F_A))
  have hmap_toC : ∀ i, HahnSeries.mapRingHom (cycToComplex ℓ hℓ) (P_A.coeff i) =
      laurentQExpansion ℓ (fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i) := by
    intro i
    have hFA_toC : HahnSeries.mapRingHom (cycToComplex ℓ hℓ) F_A = laurentQExpansion 1 f := by
      rw [← hFser]
      change (HahnSeries.mapRingHom (cycToComplex ℓ hℓ)).comp
        (HahnSeries.mapRingHom iA) FSeries = _
      rw [← HahnSeries.mapRingHom_comp, cycToComplex_comp]
    have hz_toC :
        Units.map (cycToComplex ℓ hℓ).toMonoidHom (zUnit ℓ hℓ) = zetaUnitC ℓ := by
      apply Units.ext
      rw [Units.coe_map]
      exact (cycToComplex_zRoot ℓ hℓ).trans (coe_zetaUnitC ℓ).symm
    have hpoly_toC : P_A.map (HahnSeries.mapRingHom (cycToComplex ℓ hℓ)) =
        ∏ A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ),
          (Polynomial.X - Polynomial.C
            (laurentQExpansion ℓ fun τ ↦ f (FixedDetMatrices.toGLReal hℓne A • τ))) := by
      classical
      rw [primitiveReps_prime_eq hℓ, Finset.prod_insert (matInf_notMem_image_matFin hℓ),
        Finset.prod_image (fun a _ b _ h ↦ matFin_injective h)]
      simp only [P_A, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_prod, LaurentSeries.mapRingHom_expand, mapRingHom_rescale, hFA_toC]
      rw [(meromorphicAt_and_laurent_matInf hℓ hfper hf_mer).2]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [(meromorphicAt_and_laurent_matFin hℓ k hfper hf_mer).2, map_pow, hz_toC]
    rw [← Polynomial.coeff_map, hpoly_toC,
      ← (meromorphicAt_and_laurent_coeff_prod ℓ _ _ hmer_rep i).2]
    rfl
  have hgal_PA : ∀ a (ha1 : 1 ≤ a) (ha2 : a < ℓ),
      P_A.map (HahnSeries.mapRingHom (galoisEnd ℓ hℓ a ha1 ha2)) = P_A := by
    intro a ha1 ha2
    have hFA_fix : HahnSeries.mapRingHom (galoisEnd ℓ hℓ a ha1 ha2) F_A = F_A := by
      ext n
      simp only [F_A, HahnSeries.coeff_mapRingHom, iA]
      exact galoisEnd_algebraMap hℓ ha1 ha2 _
    have hz_map : Units.map (galoisEnd ℓ hℓ a ha1 ha2).toMonoidHom (zUnit ℓ hℓ) =
        zUnit ℓ hℓ ^ a := by
      apply Units.ext
      simp [coe_zUnit, galoisEnd_zRoot]
    simp only [P_A, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, LaurentSeries.mapRingHom_expand, mapRingHom_rescale, hFA_fix]
    congr 1
    have hbij := mul_mod_bijOn hℓ ha1 ha2
    refine Finset.prod_bij'
      (fun k _ ↦ ⟨(a * (k : ℕ)) % ℓ, Nat.mod_lt _ hℓ.pos⟩)
      (fun j _ ↦ ⟨(hbij.2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))).choose,
        Finset.mem_range.mp (Finset.mem_coe.mp
          (hbij.2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))).choose_spec.1)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by
        apply Fin.ext
        have hk := Finset.mem_coe.mpr (Finset.mem_range.mpr k.isLt)
        have h1 := hbij.1 hk
        exact hbij.2.1 (hbij.2.2 h1).choose_spec.1 hk (hbij.2.2 h1).choose_spec.2)
      (fun j _ ↦ by
        apply Fin.ext
        exact (hbij.2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))).choose_spec.2)
      (fun k _ ↦ by
        have hu : (zUnit ℓ hℓ ^ a) ^ (k : ℕ) = zUnit ℓ hℓ ^ ((a * (k : ℕ)) % ℓ) := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
            coe_zUnit, ← pow_mul, zRoot_pow_mod ℓ]
        rw [map_pow, hz_map, hu])
  let rescaleZ : LaurentSeries (CycR ℓ) →+* LaurentSeries (CycR ℓ) :=
    (TauCeti.LaurentSeries.rescale (zUnit ℓ hℓ)).toRingHom
  have htrans_PA : P_A.map rescaleZ = P_A := by
    have hdd : ((dℓ * dℓ : ℕ+) : ℕ) = ℓ * ℓ := rfl
    have hpow_dd : zUnit ℓ hℓ ^ ((dℓ * dℓ : ℕ+) : ℕ) = 1 := by
      apply Units.ext
      rw [hdd, Units.val_pow_eq_pow_val, coe_zUnit, Units.val_one, pow_mul,
        zRoot_pow_self ℓ, one_pow]
    simp only [P_A, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod]
    rw [show rescaleZ (LaurentSeries.expand (CycR ℓ) (dℓ * dℓ) F_A) =
        LaurentSeries.expand (CycR ℓ) (dℓ * dℓ) F_A from
      TauCeti.LaurentSeries.rescale_expand_of_pow_eq_one hpow_dd F_A]
    congr 1
    refine Finset.prod_bij'
      (fun k _ ↦ ⟨((k : ℕ) + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩)
      (fun j _ ↦ ⟨((j : ℕ) + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ.pos⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by
        apply Fin.ext
        have hk := k.isLt
        have hpos := hℓ.pos
        dsimp only
        rw [Nat.mod_add_mod, show (k : ℕ) + 1 + (ℓ - 1) = (k : ℕ) + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk])
      (fun j _ ↦ by
        apply Fin.ext
        have hj := j.isLt
        have hpos := hℓ.pos
        dsimp only
        rw [Nat.mod_add_mod, show (j : ℕ) + (ℓ - 1) + 1 = (j : ℕ) + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj])
      (fun k _ ↦ by
        change Polynomial.X - Polynomial.C (TauCeti.LaurentSeries.rescale (zUnit ℓ hℓ)
            (TauCeti.LaurentSeries.rescale (zUnit ℓ hℓ ^ (k : ℕ)) F_A)) = _
        have hcomp : TauCeti.LaurentSeries.rescale (zUnit ℓ hℓ)
            (TauCeti.LaurentSeries.rescale (zUnit ℓ hℓ ^ (k : ℕ)) F_A) =
            TauCeti.LaurentSeries.rescale (zUnit ℓ hℓ ^ (((k : ℕ) + 1) % ℓ)) F_A := by
          rw [← AlgEquiv.mul_apply, ← map_mul]
          have hu : zUnit ℓ hℓ * zUnit ℓ hℓ ^ (k : ℕ) =
              zUnit ℓ hℓ ^ (((k : ℕ) + 1) % ℓ) := by
            apply Units.ext
            rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_zUnit,
              ← pow_succ', zRoot_pow_mod ℓ]
          rw [hu]
        rw [hcomp])
  have hcoeff_mem : ∀ i n, ∃ r : R30, iA r = (P_A.coeff i).coeff n := by
    intro i n
    refine exists_algebraMap_of_galoisEnd_eq hℓ fun a ha1 ha2 ↦ ?_
    have h1 := congrArg (fun Q : Polynomial (LaurentSeries (CycR ℓ)) ↦ (Q.coeff i).coeff n)
      (hgal_PA a ha1 ha2)
    simpa [Polynomial.coeff_map, HahnSeries.coeff_mapRingHom] using h1
  have hcoeff_zero_of_not_dvd : ∀ i n, ¬ ((ℓ : ℤ) ∣ n) → (P_A.coeff i).coeff n = 0 := by
    intro i n hndvd
    obtain ⟨r, hr⟩ := hcoeff_mem i n
    have ht := congrArg (fun Q : Polynomial (LaurentSeries (CycR ℓ)) ↦ (Q.coeff i).coeff n)
      htrans_PA
    rw [Polynomial.coeff_map] at ht
    have hcoeff_t : (rescaleZ (P_A.coeff i)).coeff n =
        ((zUnit ℓ hℓ ^ n : (CycR ℓ)ˣ) : CycR ℓ) * (P_A.coeff i).coeff n :=
      TauCeti.LaurentSeries.coeff_rescale (zUnit ℓ hℓ) (P_A.coeff i) n
    rw [hcoeff_t, zUnit_zpow_eq_mod hℓ n, ← hr] at ht
    have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
    have hmod_ne : n % (ℓ : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    have hmod_nn := Int.emod_nonneg n hℓpos.ne'
    have hmod_lt := Int.emod_lt_of_pos n hℓpos
    have hr0 : r = 0 := eq_zero_of_zRoot_pow_mul_eq hℓ (by omega) (by omega) (by omega) ht
    rw [← hr, hr0, map_zero]
  have h0lt : 0 < (cycPB ℓ hℓ).dim := by rw [cycPB_dim hℓ]; omega
  let coord0 : ZeroHom (CycR ℓ) R30 :=
    ⟨fun x ↦ (cycPB ℓ hℓ).basis.repr x ⟨0, h0lt⟩, by simp⟩
  let cR30 : ℕ → LaurentSeries R30 := fun i ↦
    (LaurentSeries.contract dℓ (P_A.coeff i) ⟨0, hℓ.pos⟩).map coord0
  have hPA_eq_expand : ∀ i,
      P_A.coeff i = LaurentSeries.expand (CycR ℓ) dℓ (HahnSeries.mapRingHom iA (cR30 i)) := by
    intro i
    ext n
    by_cases hdvd : ((dℓ : ℕ) : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      rw [LaurentSeries.coeff_expand_mul, HahnSeries.coeff_mapRingHom]
      obtain ⟨r, hr⟩ := hcoeff_mem i ((dℓ : ℕ) * m)
      have hcoord : (cR30 i).coeff m = r := by
        change coord0 ((LaurentSeries.contract dℓ (P_A.coeff i) ⟨0, hℓ.pos⟩).coeff m) = r
        rw [LaurentSeries.coeff_contract]
        simp only [Nat.cast_zero, add_zero, coord0, ZeroHom.coe_mk, ← hr, iA,
          cycPB_repr_algebraMap hℓ]
        simp
      rw [hcoord, hr]
    · rw [LaurentSeries.coeff_expand_of_not_dvd dℓ _ hdvd]
      exact hcoeff_zero_of_not_dvd i n (by simpa [dℓ, pnatOfPrime] using hdvd)
  refine ⟨hmer_coeff_1, cR30, ?_, ?_⟩
  · intro i
    apply LaurentSeries.expand_injective dℓ
    rw [← hexpand_coeff i, ← hmap_toC i, hPA_eq_expand i, LaurentSeries.mapRingHom_expand]
    congr 1
    symm
    change (HahnSeries.mapRingHom (cycToComplex ℓ hℓ)).comp
      (HahnSeries.mapRingHom iA) (cR30 i) = _
    rw [← HahnSeries.mapRingHom_comp, cycToComplex_comp]
  · intro i
    let φZ : R30 →+* ZMod ℓ := ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)
    let F_mod : LaurentSeries (ZMod ℓ) := HahnSeries.mapRingHom φZ FSeries
    have hFA_toZ : HahnSeries.mapRingHom (cycToZMod ℓ hℓ hℓ13) F_A = F_mod := by
      change (HahnSeries.mapRingHom (cycToZMod ℓ hℓ hℓ13)).comp
        (HahnSeries.mapRingHom iA) FSeries = _
      rw [← HahnSeries.mapRingHom_comp, cycToZMod_comp]
    have hz_toZ : Units.map (cycToZMod ℓ hℓ hℓ13).toMonoidHom (zUnit ℓ hℓ) = 1 := by
      apply Units.ext
      simp [coe_zUnit, cycToZMod_zRoot]
    have hexp_card : LaurentSeries.expand (ZMod ℓ) dℓ F_mod = F_mod ^ ℓ := by
      simpa [dℓ, pnatOfPrime, ZMod.card] using
        FiniteField.LaurentSeries.expand_card dℓ (by simp [dℓ, pnatOfPrime, ZMod.card]) F_mod
    have hcharLS : CharP (LaurentSeries (ZMod ℓ)) ℓ := ⟨fun n ↦ by
      rw [← CharP.cast_eq_zero_iff (ZMod ℓ) ℓ n]
      constructor
      · intro hn
        have h0 := congrArg (fun x : LaurentSeries (ZMod ℓ) ↦ x.coeff 0) hn
        rw [← map_natCast (HahnSeries.C : ZMod ℓ →+* LaurentSeries (ZMod ℓ)),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
        exact h0
      · intro hn
        rw [← map_natCast (HahnSeries.C : ZMod ℓ →+* LaurentSeries (ZMod ℓ)),
          hn, map_zero]⟩
    have hcharPoly : CharP (Polynomial (LaurentSeries (ZMod ℓ))) ℓ := ⟨fun n ↦ by
      rw [← CharP.cast_eq_zero_iff (LaurentSeries (ZMod ℓ)) ℓ n,
        ← map_natCast (Polynomial.C : LaurentSeries (ZMod ℓ) →+* _)]
      exact Polynomial.C_eq_zero⟩
    have hpoly_toZ : P_A.map (HahnSeries.mapRingHom (cycToZMod ℓ hℓ hℓ13)) =
        ((Polynomial.X - Polynomial.C (F_mod ^ ℓ)) *
          (Polynomial.X ^ ℓ - Polynomial.C F_mod)).map
          (LaurentSeries.expand (ZMod ℓ) dℓ : LaurentSeries (ZMod ℓ) →+* _) := by
      simp only [P_A, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_prod, Polynomial.map_pow, LaurentSeries.mapRingHom_expand,
        mapRingHom_rescale, hFA_toZ]
      have hprod1 : ∏ k : Fin ℓ, (Polynomial.X -
          Polynomial.C (TauCeti.LaurentSeries.rescale
            (Units.map (cycToZMod ℓ hℓ hℓ13).toMonoidHom
              (zUnit ℓ hℓ ^ (k : ℕ))) F_mod)) =
          (Polynomial.X - Polynomial.C F_mod) ^ ℓ := by
        have h1 : ∀ k : Fin ℓ,
            Units.map (cycToZMod ℓ hℓ hℓ13).toMonoidHom (zUnit ℓ hℓ ^ (k : ℕ)) = 1 :=
          fun k ↦ by rw [map_pow, hz_toZ, one_pow]
        calc ∏ k : Fin ℓ, (Polynomial.X -
              Polynomial.C (TauCeti.LaurentSeries.rescale
                (Units.map (cycToZMod ℓ hℓ hℓ13).toMonoidHom
                  (zUnit ℓ hℓ ^ (k : ℕ))) F_mod))
            = ∏ _k : Fin ℓ, (Polynomial.X - Polynomial.C F_mod) :=
              Finset.prod_congr rfl fun k _ ↦ by rw [h1 k, map_one, AlgEquiv.one_apply]
          _ = (Polynomial.X - Polynomial.C F_mod) ^ ℓ := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod1]
      have hsub_pow : (Polynomial.X - Polynomial.C F_mod) ^ ℓ =
          Polynomial.X ^ ℓ - Polynomial.C (F_mod ^ ℓ) := by
        rw [sub_pow_char, map_pow]
      rw [hsub_pow, ← LaurentSeries.expand_expand, hexp_card]
      change (Polynomial.X - Polynomial.C ((LaurentSeries.expand (ZMod ℓ) dℓ) (F_mod ^ ℓ))) *
          (Polynomial.X ^ ℓ - Polynomial.C (F_mod ^ ℓ)) =
        (Polynomial.X - Polynomial.C ((LaurentSeries.expand (ZMod ℓ) dℓ) (F_mod ^ ℓ))) *
          (Polynomial.X ^ ℓ - Polynomial.C ((LaurentSeries.expand (ZMod ℓ) dℓ) F_mod))
      rw [hexp_card]
    apply LaurentSeries.expand_injective dℓ
    have h1 := congrArg (fun Q ↦ Q.coeff i) hpoly_toZ
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hPA_eq_expand i,
      LaurentSeries.mapRingHom_expand] at h1
    have hcompZ :
        HahnSeries.mapRingHom (cycToZMod ℓ hℓ hℓ13) (HahnSeries.mapRingHom iA (cR30 i)) =
        HahnSeries.mapRingHom φZ (cR30 i) := by
      change (HahnSeries.mapRingHom (cycToZMod ℓ hℓ hℓ13)).comp
        (HahnSeries.mapRingHom iA) (cR30 i) = _
      rw [← HahnSeries.mapRingHom_comp, cycToZMod_comp]
    rw [hcompZ] at h1
    exact h1

/-! ## Section 5: Normal-form representation `A(X) + B(X) * Y` on `X₀(11)` -/

private theorem coeff_mul_lower_bound {R : Type*} [CommRing R] {f g : LaurentSeries R} {p q : ℤ}
    (hf : ∀ a < p, f.coeff a = 0) (hg : ∀ b < q, g.coeff b = 0) :
    (∀ n < p + q, (f * g).coeff n = 0) ∧ (f * g).coeff (p + q) = f.coeff p * g.coeff q := by
  constructor
  · intro n hn
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hadd : x.1 + x.2 = n := (Finset.mem_antidiagonal.mp hx).2.2
    by_cases ha : x.1 < p
    · rw [hf x.1 ha, zero_mul]
    · have hb : x.2 < q := by omega
      rw [hg x.2 hb, mul_zero]
  · rw [HahnSeries.coeff_mul]
    by_cases hmem : (p, q) ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support (p + q)
    · rw [Finset.sum_eq_single (p, q)]
      · intro x hx hne
        have hadd : x.1 + x.2 = p + q := (Finset.mem_antidiagonal.mp hx).2.2
        rcases lt_trichotomy x.1 p with hlt | heq | hgt
        · rw [hf x.1 hlt, zero_mul]
        · have hx2 : x.2 = q := by omega
          exact absurd (Prod.ext heq hx2) hne
        · have hb : x.2 < q := by omega
          rw [hg x.2 hb, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · have hzero : f.coeff p * g.coeff q = 0 := by
        by_contra hne
        have hp : p ∈ f.support := Function.mem_support.mpr (left_ne_zero_of_mul hne)
        have hq : q ∈ g.support := Function.mem_support.mpr (right_ne_zero_of_mul hne)
        exact hmem (Finset.mem_antidiagonal.mpr ⟨hp, hq, rfl⟩)
      rw [hzero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd : x.1 + x.2 = p + q := (Finset.mem_antidiagonal.mp hx).2.2
      rcases lt_trichotomy x.1 p with hlt | heq | hgt
      · rw [hf x.1 hlt, zero_mul]
      · have hx2 : x.2 = q := by omega
        rw [heq, hx2, hzero]
      · have hb : x.2 < q := by omega
        rw [hg x.2 hb, mul_zero]

private theorem pow_coeff_lower_bound {R : Type*} [CommRing R] {x_s : LaurentSeries R}
    (hx_lt : ∀ n < -2, x_s.coeff n = 0) (hx_lead : x_s.coeff (-2) = 1) (k : ℕ) :
    (∀ n < -(2 * (k : ℤ)), (x_s ^ k).coeff n = 0) ∧
      (x_s ^ k).coeff (-(2 * (k : ℤ))) = 1 := by
  induction k with
  | zero =>
    refine ⟨fun n hn ↦ ?_, by simp⟩
    have hne : n ≠ 0 := by omega
    simp [HahnSeries.coeff_one, hne]
  | succ k ih =>
    rw [pow_succ]
    have hmul := coeff_mul_lower_bound ih.1 hx_lt
    have heq : -(2 * ((k + 1 : ℕ) : ℤ)) = -(2 * (k : ℤ)) + (-2) := by push_cast; ring
    rw [heq]
    refine ⟨hmul.1, ?_⟩
    rw [hmul.2, ih.2, hx_lead, mul_one]

private theorem pow_mul_coeff_lower_bound {R : Type*} [CommRing R] {x_s y_s : LaurentSeries R}
    (hx_lt : ∀ n < -2, x_s.coeff n = 0) (hx_lead : x_s.coeff (-2) = 1)
    (hy_lt : ∀ n < -3, y_s.coeff n = 0) (hy_lead : y_s.coeff (-3) = -1) (k : ℕ) :
    (∀ n < -(2 * (k : ℤ) + 3), (x_s ^ k * y_s).coeff n = 0) ∧
      (x_s ^ k * y_s).coeff (-(2 * (k : ℤ) + 3)) = -1 := by
  have hk := pow_coeff_lower_bound hx_lt hx_lead k
  have hmul := coeff_mul_lower_bound hk.1 hy_lt
  have heq : -(2 * (k : ℤ) + 3) = -(2 * (k : ℤ)) + (-3) := by ring
  rw [heq]
  refine ⟨hmul.1, ?_⟩
  rw [hmul.2, hk.2, hy_lead, one_mul]

private theorem eval₂_poly_coeff_lower_bound {R : Type*} [CommRing R] {x_s : LaurentSeries R}
    (hx_lt : ∀ n < -2, x_s.coeff n = 0) (hx_lead : x_s.coeff (-2) = 1) (A : Polynomial R) :
    (∀ n < -(2 * (A.natDegree : ℤ)), (A.eval₂ HahnSeries.C x_s).coeff n = 0) ∧
      (A.eval₂ HahnSeries.C x_s).coeff (-(2 * (A.natDegree : ℤ))) = A.leadingCoeff := by
  have heval : A.eval₂ HahnSeries.C x_s =
      ∑ i ∈ Finset.range (A.natDegree + 1), HahnSeries.C (A.coeff i) * x_s ^ i := by
    rw [Polynomial.eval₂_eq_sum_range]
  have hterm : ∀ i (n : ℤ), (HahnSeries.C (A.coeff i) * x_s ^ i).coeff n =
      A.coeff i * (x_s ^ i).coeff n := fun i n ↦ by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  constructor
  · intro n hn
    rw [heval, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ A.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hterm, (pow_coeff_lower_bound hx_lt hx_lead i).1 n (by omega), mul_zero]
  · rw [heval, HahnSeries.coeff_sum, Finset.sum_eq_single A.natDegree]
    · rw [hterm, (pow_coeff_lower_bound hx_lt hx_lead A.natDegree).2, mul_one,
        Polynomial.leadingCoeff]
    · intro i hi hne
      have hi_lt : i < A.natDegree :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      rw [hterm, (pow_coeff_lower_bound hx_lt hx_lead i).1 _ (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

private theorem normalForm_eq_zero_of_eval_laurent_eq_zero {R : Type*} [CommRing R]
    {x_s y_s : LaurentSeries R}
    (hx_lt : ∀ n < -2, x_s.coeff n = 0) (hx_lead : x_s.coeff (-2) = 1)
    (hy_lt : ∀ n < -3, y_s.coeff n = 0) (hy_lead : y_s.coeff (-3) = -1)
    {A B : Polynomial R}
    (h : A.eval₂ HahnSeries.C x_s + B.eval₂ HahnSeries.C x_s * y_s = 0) :
    A = 0 ∧ B = 0 := by
  have hA := eval₂_poly_coeff_lower_bound hx_lt hx_lead A
  have hB0 := eval₂_poly_coeff_lower_bound hx_lt hx_lead B
  have hB := coeff_mul_lower_bound hB0.1 hy_lt
  have hB_ord : -(2 * (B.natDegree : ℤ)) + (-3) = -(2 * (B.natDegree : ℤ) + 3) := by ring
  rw [hB_ord] at hB
  by_cases hA0 : A = 0
  · refine ⟨hA0, ?_⟩
    by_contra hBne
    have hcoeff := congrArg (fun f : LaurentSeries R ↦ f.coeff (-(2 * (B.natDegree : ℤ) + 3))) h
    rw [hA0, Polynomial.eval₂_zero, zero_add, hB.2, hB0.2, hy_lead, mul_neg_one,
      HahnSeries.coeff_zero, neg_eq_zero] at hcoeff
    exact hBne (Polynomial.leadingCoeff_eq_zero.mp hcoeff)
  · by_cases hBne : B = 0
    · exfalso
      have hcoeff := congrArg (fun f : LaurentSeries R ↦ f.coeff (-(2 * (A.natDegree : ℤ)))) h
      rw [hBne, Polynomial.eval₂_zero, zero_mul, add_zero, hA.2, HahnSeries.coeff_zero] at hcoeff
      exact hA0 (Polynomial.leadingCoeff_eq_zero.mp hcoeff)
    · exfalso
      have hne_ord : -(2 * (A.natDegree : ℤ)) ≠ -(2 * (B.natDegree : ℤ) + 3) := by omega
      rcases lt_or_gt_of_ne hne_ord with hlt | hgt
      · have hcoeff := congrArg
          (fun f : LaurentSeries R ↦ f.coeff (-(2 * (A.natDegree : ℤ)))) h
        rw [HahnSeries.coeff_add, hA.2, hB.1 _ hlt, add_zero, HahnSeries.coeff_zero] at hcoeff
        exact hA0 (Polynomial.leadingCoeff_eq_zero.mp hcoeff)
      · have hcoeff := congrArg
          (fun f : LaurentSeries R ↦ f.coeff (-(2 * (B.natDegree : ℤ) + 3))) h
        rw [HahnSeries.coeff_add, hA.1 _ hgt, zero_add, hB.2, hB0.2, hy_lead, mul_neg_one,
          HahnSeries.coeff_zero, neg_eq_zero] at hcoeff
        exact hBne (Polynomial.leadingCoeff_eq_zero.mp hcoeff)

/-! ### Normal-form polynomials in `MvPolynomial (Fin 2) R` -/

noncomputable def normalToMv {R : Type*} [CommRing R] (A B : Polynomial R) :
    MvPolynomial (Fin 2) R :=
  A.eval₂ MvPolynomial.C (MvPolynomial.X 0) +
    B.eval₂ MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.X 1

private theorem eval₂_normalToMv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : S) (A B : Polynomial R) :
    MvPolynomial.eval₂ φ ![x, y] (normalToMv A B) =
      A.eval₂ φ x + B.eval₂ φ x * y := by
  have hpoly : ∀ (P : Polynomial R),
      MvPolynomial.eval₂ φ ![x, y] (P.eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
        P.eval₂ φ x := by
    intro P
    change (MvPolynomial.eval₂Hom φ ![x, y]) (P.eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
      P.eval₂ φ x
    rw [Polynomial.hom_eval₂]
    have hC : (MvPolynomial.eval₂Hom φ ![x, y]).comp MvPolynomial.C = φ := by
      ext r; simp
    rw [hC]
    simp
  simp only [normalToMv, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, hpoly,
    MvPolynomial.eval₂_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem map_normalToMv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : Polynomial R) :
    MvPolynomial.map φ (normalToMv A B) = normalToMv (A.map φ) (B.map φ) := by
  have hpoly : ∀ (P : Polynomial R),
      MvPolynomial.map φ (P.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) =
        (P.map φ).eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) := by
    intro P
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
    have hC : (MvPolynomial.map φ : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) S).comp
        MvPolynomial.C = MvPolynomial.C.comp φ := by
      ext r; simp
    rw [hC, MvPolynomial.map_X]
  rw [normalToMv, normalToMv, map_add, map_mul, hpoly A, hpoly B, MvPolynomial.map_X]

private theorem eval₂_normalToMv_laurent (A B : Polynomial R30) :
    MeromorphicAt (cuspFunction 1 fun τ ↦
      MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ] (normalToMv A B)) 0 ∧
    laurentQExpansion 1 (fun τ ↦
      MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ] (normalToMv A B)) =
      HahnSeries.mapRingHom ringHomToComplex
        (A.eval₂ HahnSeries.C XSeries + B.eval₂ HahnSeries.C XSeries * YSeries) := by
  have hpoly : ∀ (P : Polynomial R30),
      MeromorphicAt (cuspFunction 1 fun τ ↦ P.eval₂ ringHomToComplex (X0Eleven.X τ)) 0 ∧
      laurentQExpansion 1 (fun τ ↦ P.eval₂ ringHomToComplex (X0Eleven.X τ)) =
        HahnSeries.mapRingHom ringHomToComplex (P.eval₂ HahnSeries.C XSeries) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      have hfun : (fun τ ↦ (p + q).eval₂ ringHomToComplex (X0Eleven.X τ)) =
          (fun τ ↦ p.eval₂ ringHomToComplex (X0Eleven.X τ)) +
          (fun τ ↦ q.eval₂ ringHomToComplex (X0Eleven.X τ)) := by
        funext τ; simp [Polynomial.eval₂_add]
      rw [hfun]
      refine ⟨meromorphicAt_cuspFunction_add hp.1 hq.1, ?_⟩
      rw [laurentQExpansion_add hp.1 hq.1, hp.2, hq.2, Polynomial.eval₂_add, map_add]
    | monomial k a =>
      have hfun : (fun τ ↦ (Polynomial.monomial k a).eval₂ ringHomToComplex (X0Eleven.X τ)) =
          (fun _ ↦ ringHomToComplex a) * X0Eleven.X ^ k := by
        funext τ; simp [Polynomial.eval₂_monomial]
      rw [hfun]
      have hm := meromorphicAt_cuspFunction_mul
        (meromorphicAt_cuspFunction_const (ringHomToComplex a))
        (meromorphicAt_cuspFunction_pow meromorphicAt_cuspFunction_X k)
      refine ⟨hm, ?_⟩
      rw [laurentQExpansion_mul (meromorphicAt_cuspFunction_const _)
          (meromorphicAt_cuspFunction_pow meromorphicAt_cuspFunction_X k),
        laurentQExpansion_const, laurentQExpansion_pow meromorphicAt_cuspFunction_X k,
        ← map_XSeries, Polynomial.eval₂_monomial, map_mul, map_pow]
      congr 1
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C]
  have hfun : (fun τ ↦
      MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ] (normalToMv A B)) =
      (fun τ ↦ A.eval₂ ringHomToComplex (X0Eleven.X τ)) +
      (fun τ ↦ B.eval₂ ringHomToComplex (X0Eleven.X τ)) * X0Eleven.Y := by
    funext τ
    simp [eval₂_normalToMv]
  rw [hfun]
  have hA := hpoly A
  have hB := hpoly B
  have hBY := meromorphicAt_cuspFunction_mul hB.1 meromorphicAt_cuspFunction_Y
  refine ⟨meromorphicAt_cuspFunction_add hA.1 hBY, ?_⟩
  rw [laurentQExpansion_add hA.1 hBY, laurentQExpansion_mul hB.1 meromorphicAt_cuspFunction_Y,
    hA.2, hB.2, ← map_YSeries, map_add, map_mul]

/-! ### Base case `N ≤ 1`: via `M₂(Γ₀(11)) = ℂ E₂* ⊕ ℂ g` -/

private theorem sl2z_decomp_of_not_dvd_eleven (M : SL(2, ℤ)) (hc : ¬ ((11 : ℤ) ∣ M 1 0)) :
    ∃ (γ : SL(2, ℤ)) (k : ℤ), γ ∈ Gamma0 11 ∧
      M = γ * ⟨!![0, -1; 1, k], by simp [Matrix.det_fin_two_of]⟩ := by
  set a : ℤ := M 0 0
  set b : ℤ := M 0 1
  set c : ℤ := M 1 0
  set d : ℤ := M 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := M.det_coe
    rw [Matrix.det_fin_two] at hd
    exact hd
  have h11p : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hcop : IsCoprime (11 : ℤ) c := h11p.coprime_iff_not_dvd.mpr hc
  obtain ⟨u, v, huv⟩ := hcop
  set k : ℤ := v * d
  set r : ℤ := -(u * d)
  set p : ℤ := a * k - b
  have hγdet : p * c - a * (11 * r) = 1 := by
    have hck : c * k - 11 * r = d := by
      calc c * k - 11 * r = (u * 11 + v * c) * d := by simp only [k, r]; ring
        _ = d := by rw [huv, one_mul]
    calc p * c - a * (11 * r) = a * (c * k - 11 * r) - b * c := by simp only [p]; ring
      _ = a * d - b * c := by rw [hck]
      _ = 1 := hdet
  let γ : SL(2, ℤ) :=
    ⟨!![p, a; 11 * r, c], by simp only [Matrix.det_fin_two_of]; exact hγdet⟩
  let Mk : SL(2, ℤ) := ⟨!![0, -1; 1, k], by simp [Matrix.det_fin_two_of]⟩
  refine ⟨γ, k, ?_, ?_⟩
  · rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    exact ⟨r, rfl⟩
  · ext i j
    change (M : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) * (Mk : Matrix (Fin 2) (Fin 2) ℤ)) i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, γ, Mk]
    have hck : -11 * r + c * k = d := by
      calc -11 * r + c * k = (u * 11 + v * c) * d := by simp only [k, r]; ring
        _ = d := by rw [huv, one_mul]
    fin_cases i <;> fin_cases j <;> simp [a, b, c, p]
    linear_combination -hck

private theorem isZeroAtImInfty_mul_isBounded {f g : ℍ → ℂ}
    (hf : Tendsto f atImInfty (𝓝 0)) (hg : IsBoundedAtImInfty g) :
    Tendsto (fun τ ↦ f τ * g τ) atImInfty (𝓝 0) := by
  have hbig : (fun τ ↦ f τ * g τ) =O[atImInfty] f := by
    obtain ⟨C, hC⟩ := hg.bound
    refine Asymptotics.IsBigO.of_bound C (hC.mono fun τ hτ ↦ ?_)
    simp only [Pi.one_apply, norm_one, mul_one] at hτ
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hτ (norm_nonneg _)
  exact hbig.trans_tendsto hf

private theorem isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {c : ℂ}
    (hf : Tendsto f atImInfty (𝓝 c)) : IsBoundedAtImInfty f := by
  have hball : ∀ᶠ τ in atImInfty, ‖f τ‖ ≤ ‖c‖ + 1 := by
    filter_upwards [hf.eventually (Metric.ball_mem_nhds c one_pos)] with τ hτ
    rw [dist_eq_norm] at hτ
    have htri := norm_sub_norm_le (f τ) c
    linarith
  refine Asymptotics.IsBigO.of_bound (‖c‖ + 1) (hball.mono fun τ hτ ↦ ?_)
  simpa using hτ

private theorem eq_const_of_pole_order_le_one {h : ℍ → ℂ}
    (hh_hol : MDiff h) (hh_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, h (γ • τ) = h τ)
    (hh_mer : MeromorphicAt (cuspFunction 1 h) 0)
    (hh_bdd0 : IsBoundedAtImInfty (fun τ ↦ h (frickeGL ℝ 11 • τ)))
    (hh_ord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 h) 0) :
    ∀ τ : ℍ, h τ = (laurentQExpansion 1 h).coeff 0 := by
  let Ffun : ℍ → ℂ := fun τ ↦ gF τ * h τ
  have hF_slash : ∀ γ ∈ Gamma0 11, Ffun ∣[(2 : ℤ)] γ = Ffun := by
    intro γ hγ
    ext τ
    have hg := congrFun (X0Eleven.slash_eq_of_mem gF hγ) τ
    simp only [ModularForm.SL_slash_apply, Ffun, hh_inv γ hγ τ] at hg ⊢
    calc gF (γ • τ) * h τ * denom γ τ ^ (-2 : ℤ)
        = (gF (γ • τ) * denom γ τ ^ (-2 : ℤ)) * h τ := by ring
      _ = gF τ * h τ := by rw [hg]
  have hF_bdd_inf : IsBoundedAtImInfty Ffun := by
    have hg_an := analyticAt_cuspFunction_mf gF
    have hg_lt : ∀ a < 1, (laurentQExpansion 1 (⇑gF)).coeff a = 0 := by
      intro a ha
      rw [laurentQExpansion_of_analyticAt hg_an, PowerSeries.coeff_coe]
      split_ifs with hlt
      · rfl
      · have ha0 : a.natAbs = 0 := by omega
        rw [ha0, coeff_gF, newform11_zero, Int.cast_zero]
    have hh_lt : ∀ b < -1, (laurentQExpansion 1 h).coeff b = 0 := fun b hb ↦
      HahnSeries.le_orderTop_iff_forall.mp
        ((orderTop_laurentQExpansion hh_mer).symm ▸ hh_ord) b (WithTop.coe_lt_coe.mpr hb)
    have hF_mer : MeromorphicAt (cuspFunction 1 Ffun) 0 :=
      meromorphicAt_cuspFunction_mul hg_an.meromorphicAt hh_mer
    have hF_ord : (0 : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 Ffun) 0 := by
      rw [← orderTop_laurentQExpansion hF_mer, HahnSeries.le_orderTop_iff_forall]
      intro n hn
      have hn' : n < 1 + (-1 : ℤ) := by
        have := WithTop.coe_lt_coe.mp hn
        omega
      change (laurentQExpansion 1 ((⇑gF : ℍ → ℂ) * h)).coeff n = 0
      rw [laurentQExpansion_mul hg_an.meromorphicAt hh_mer]
      exact (coeff_mul_lower_bound hg_lt hh_lt).1 n hn'
    have hF_an : AnalyticAt ℂ (cuspFunction 1 Ffun) 0 := by
      simpa using analyticAt_cuspFunction_qParam_pow_mul (k := 0) hF_mer (by simpa using hF_ord)
    have hF_per : Function.Periodic (Ffun ∘ ofComplex) 1 := by
      refine periodic_comp_ofComplex_iff.mpr fun τ ↦ ?_
      have hT := congrFun (hF_slash ModularGroup.T (T_mem_Gamma0 11)) τ
      have hdenT : denom ModularGroup.T τ = 1 := by
        simp [UpperHalfPlane.denom, ModularGroup.T]
      rw [ModularForm.SL_slash_apply, hdenT, one_zpow, mul_one, modular_T_smul] at hT
      exact hT
    have hF_tend : Tendsto Ffun atImInfty (𝓝 (cuspFunction 1 Ffun 0)) :=
      (hF_an.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
        fun τ ↦ eq_cuspFunction τ one_ne_zero hF_per
    exact isBoundedAtImInfty_of_tendsto hF_tend
  let F_mf : ModularForm Γ₁₁ 2 := {
    toFun := Ffun
    slash_action_eq' := fun A hA ↦ by
      obtain ⟨γ, hγ, rfl⟩ := hA
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
      exact hF_slash γ hγ
    holo' := gF.holo'.mul hh_hol
    bdd_at_cusps' := fun hc ↦ by
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
      intro M _
      by_cases h11 : (11 : ℤ) ∣ M 1 0
      · have hM : M ∈ Gamma0 11 := (CongruenceSubgroup.mem_Gamma0_iff_dvd).mpr h11
        rw [hF_slash M hM]
        exact hF_bdd_inf
      · obtain ⟨γ, k, hγ, rfl⟩ := sl2z_decomp_of_not_dvd_eleven M h11
        let Mk : SL(2, ℤ) := ⟨!![0, -1; 1, k], by simp [Matrix.det_fin_two_of]⟩
        change IsBoundedAtImInfty (Ffun ∣[(2 : ℤ)] (γ * Mk))
        rw [SlashAction.slash_mul, hF_slash γ hγ]
        let c11 : {r : ℝ // 0 < r} := ⟨(11 : ℝ)⁻¹, by positivity⟩
        let xk : ℝ := (k : ℝ) / 11
        let w : ℍ → ℍ := fun τ ↦ xk +ᵥ (c11 • τ)
        have hw_smul : ∀ τ : ℍ, Mk • τ = frickeGL ℝ 11 • w τ := by
          intro τ
          have hdetW : 0 < ((frickeGL ℝ 11).det : ℝ) := val_det_frickeGL_pos
          have hw_coe : ((w τ : ℍ) : ℂ) = ((τ : ℂ) + (k : ℂ)) / 11 := by
            simp only [w, xk, c11, coe_vadd, coe_pos_real_smul, Complex.real_smul,
              Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_inv,
              Complex.ofReal_ofNat]
            ring
          apply UpperHalfPlane.ext
          rw [UpperHalfPlane.coe_specialLinearGroup_apply Mk τ,
            UpperHalfPlane.coe_smul_of_det_pos hdetW]
          simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Mk, frickeGL, hw_coe]
          simp
          have h11ne : (11 : ℂ) ≠ 0 := by norm_num
          field_simp
        have hden : ∀ τ : ℍ, denom Mk τ = 11 * ((w τ : ℍ) : ℂ) := by
          intro τ
          have h10 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) Mk :
              Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 1 := by
            change ((Mk 1 0 : ℤ) : ℝ) = 1
            simp [Mk]
          have h11 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) Mk :
              Matrix (Fin 2) (Fin 2) ℝ) 1 1) = (k : ℝ) := by
            change ((Mk 1 1 : ℤ) : ℝ) = (k : ℝ)
            simp [Mk]
          change (((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) Mk :
            Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
            (((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) Mk :
              Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = 11 * ((w τ : ℍ) : ℂ)
          rw [h10, h11]
          simp only [w, xk, c11, coe_vadd, coe_pos_real_smul, Complex.real_smul,
            Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_inv,
            Complex.ofReal_ofNat, Complex.ofReal_one, one_mul]
          ring
        have hEq : (Ffun ∣[(2 : ℤ)] Mk) =
            fun τ ↦ ((-1 / 11 : ℂ) * gF (w τ)) * h (frickeGL ℝ 11 • w τ) := by
          funext τ
          rw [ModularForm.SL_slash_apply]
          simp only [Ffun, hw_smul τ, hden τ, X0Eleven.gF_fricke (w τ)]
          have hw0 : ((w τ : ℍ) : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (w τ)
          rw [zpow_neg, zpow_two]
          field_simp
        rw [hEq]
        have hw_tend : Tendsto w atImInfty atImInfty :=
          tendsto_vadd_pos_real_smul_atImInfty xk c11
        have hg_tend : Tendsto (fun τ ↦ (-1 / 11 : ℂ) * gF (w τ)) atImInfty (𝓝 0) := by
          simpa using (X0Eleven.tendsto_gF.comp hw_tend).const_mul (-1 / 11 : ℂ)
        have hh_bdd : IsBoundedAtImInfty (fun τ ↦ h (frickeGL ℝ 11 • w τ)) :=
          hh_bdd0.comp_tendsto hw_tend
        exact isBoundedAtImInfty_of_tendsto (isZeroAtImInfty_mul_isBounded hg_tend hh_bdd)
  }
  obtain ⟨a, c, hFac⟩ := M2_span F_mf
  have ha0 : a = 0 := by
    have hfricke : ∀ τ : ℍ,
        gF τ * h (frickeGL ℝ 11 • τ) = a * eF τ + c * gF τ := by
      intro τ
      have hval := congrArg (fun m : ModularForm Γ₁₁ 2 ↦ m (frickeGL ℝ 11 • τ)) hFac
      change gF (frickeGL ℝ 11 • τ) * h (frickeGL ℝ 11 • τ) =
        a * eF (frickeGL ℝ 11 • τ) + c * gF (frickeGL ℝ 11 • τ) at hval
      rw [X0Eleven.gF_fricke τ, X0Eleven.eF_fricke τ] at hval
      have hfac_ne : -(11 * (τ : ℂ) ^ 2) ≠ 0 := by
        have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hτ0))
      exact mul_left_cancel₀ hfac_ne (by linear_combination hval)
    have hLHS : Tendsto (fun τ ↦ gF τ * h (frickeGL ℝ 11 • τ)) atImInfty (𝓝 0) :=
      isZeroAtImInfty_mul_isBounded X0Eleven.tendsto_gF hh_bdd0
    have heF_tend : Tendsto eF atImInfty (𝓝 (-10 : ℂ)) := by
      have h1 := ModularFormClass.tendsto_atImInfty (f := eF) one_pos one_mem_strictPeriods_Γ₁₁
      rw [coeff_eF 0] at h1
      simpa [eI] using h1
    have hRHS : Tendsto (fun τ ↦ a * eF τ + c * gF τ) atImInfty (𝓝 (a * (-10) + c * 0)) :=
      (heF_tend.const_mul a).add (X0Eleven.tendsto_gF.const_mul c)
    have huniq := tendsto_nhds_unique (hLHS.congr hfricke) hRHS
    have : a * (-10 : ℂ) = 0 := by simpa using huniq.symm
    exact (mul_eq_zero.mp this).resolve_right (by norm_num)
  have hh_const : ∀ τ : ℍ, h τ = c := by
    intro τ
    have hval := congrArg (fun m : ModularForm Γ₁₁ 2 ↦ m τ) hFac
    change gF τ * h τ = a * eF τ + c * gF τ at hval
    rw [ha0, zero_mul, zero_add, mul_comm c] at hval
    exact mul_left_cancel₀ (X0Eleven.gF_ne_zero τ) hval
  have hcoeff0 : (laurentQExpansion 1 h).coeff 0 = c := by
    have hfun : h = fun _ ↦ c := funext hh_const
    rw [hfun, laurentQExpansion_const]
    simp
  intro τ
  rw [hh_const τ, hcoeff0]

/-! ### Strong induction on the pole order `N` -/

private theorem exists_normalForm_of_weaklyHolomorphic_bdd {N : ℕ} {h : ℍ → ℂ}
    (hh_hol : MDiff h) (hh_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, h (γ • τ) = h τ)
    (hh_mer : MeromorphicAt (cuspFunction 1 h) 0)
    (hh_bdd0 : IsBoundedAtImInfty (fun τ ↦ h (frickeGL ℝ 11 • τ)))
    (hh_ord : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 h) 0)
    (hh_R30 : ∀ n ≤ 0, (laurentQExpansion 1 h).coeff n ∈ Set.range ringHomToComplex) :
    ∃ A B : Polynomial R30, ∀ τ : ℍ,
      MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ] (normalToMv A B) =
        h τ := by
  induction N using Nat.strong_induction_on generalizing h with
  | ind N ih =>
    by_cases hN1 : N ≤ 1
    · have hh_ord1 : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 h) 0 :=
        le_trans (WithTop.coe_le_coe.mpr (by omega)) hh_ord
      obtain ⟨r, hr⟩ := hh_R30 0 le_rfl
      refine ⟨Polynomial.C r, 0, fun τ ↦ ?_⟩
      rw [eval₂_normalToMv, Polynomial.eval₂_C, Polynomial.eval₂_zero, zero_mul, add_zero, hr,
        eq_const_of_pole_order_le_one hh_hol hh_inv hh_mer hh_bdd0 hh_ord1 τ]
    · have hN2 : 2 ≤ N := by omega
      obtain ⟨r, hr⟩ := hh_R30 (-(N : ℤ)) (by omega)
      have hX_lt : ∀ n < -2, (laurentQExpansion 1 X0Eleven.X).coeff n = 0 := fun n hn ↦ by
        rw [← map_XSeries, HahnSeries.coeff_mapRingHom, XSeries_coeff_of_lt hn, map_zero]
      have hX_lead : (laurentQExpansion 1 X0Eleven.X).coeff (-2) = 1 := by
        rw [← map_XSeries, HahnSeries.coeff_mapRingHom, XSeries_coeff_neg_two, map_one]
      have hY_lt : ∀ n < -3, (laurentQExpansion 1 X0Eleven.Y).coeff n = 0 := fun n hn ↦ by
        rw [← map_YSeries, HahnSeries.coeff_mapRingHom, YSeries_coeff_of_lt hn, map_zero]
      have hY_lead : (laurentQExpansion 1 X0Eleven.Y).coeff (-3) = -1 := by
        rw [← map_YSeries, HahnSeries.coeff_mapRingHom, YSeries_coeff_neg_three, map_neg, map_one]
      have hfN := HahnSeries.le_orderTop_iff_forall.mp
        ((orderTop_laurentQExpansion hh_mer).symm ▸ hh_ord)
      rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k0, hk0⟩
      · -- Even case `N = 2k` (`k ≥ 1`): subtract `r * X^k`
        have hN_eq : N = 2 * k := by omega
        let A0 : Polynomial R30 := Polynomial.C r * Polynomial.X ^ k
        let h' : ℍ → ℂ := fun τ ↦ h τ - ringHomToComplex r * X0Eleven.X τ ^ k
        have hsub_eq : h' = h - fun τ ↦
            MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ]
              (normalToMv A0 0) := by
          funext τ
          simp [h', eval₂_normalToMv, A0]
        have hA0_mer := (eval₂_normalToMv_laurent A0 0).1
        have hA0_lau := (eval₂_normalToMv_laurent A0 0).2
        have hh'_mer : MeromorphicAt (cuspFunction 1 h') 0 := by
          rw [hsub_eq]; exact meromorphicAt_cuspFunction_sub hh_mer hA0_mer
        have hh'_lau : laurentQExpansion 1 h' =
            laurentQExpansion 1 h -
              HahnSeries.C (ringHomToComplex r) * laurentQExpansion 1 X0Eleven.X ^ k := by
          rw [hsub_eq, laurentQExpansion_sub hh_mer hA0_mer, hA0_lau]
          have hA0_ev :
              A0.eval₂ HahnSeries.C XSeries +
                (0 : Polynomial R30).eval₂ HahnSeries.C XSeries * YSeries =
                HahnSeries.C r * XSeries ^ k := by
            have h1 : A0.eval₂ HahnSeries.C XSeries = HahnSeries.C r * XSeries ^ k := by
              change (Polynomial.eval₂RingHom HahnSeries.C XSeries)
                (Polynomial.C r * Polynomial.X ^ k) = _
              rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
                Polynomial.eval₂_X]
            have h2 : (0 : Polynomial R30).eval₂ HahnSeries.C XSeries = 0 :=
              Polynomial.eval₂_zero _ _
            rw [h1, h2]
            show (HahnSeries.C r : HahnSeries ℤ R30) * XSeries ^ k +
              (0 : HahnSeries ℤ R30) * YSeries = _
            ring
          rw [hA0_ev, map_mul, map_pow, map_XSeries]
          have hC : HahnSeries.mapRingHom ringHomToComplex (HahnSeries.C r : LaurentSeries R30) =
              HahnSeries.C (ringHomToComplex r) := by
            rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C]
          rw [hC]
        have hh'_ord : ((-(N - 1 : ℕ) : ℤ) : WithTop ℤ) ≤
            meromorphicOrderAt (cuspFunction 1 h') 0 := by
          rw [← orderTop_laurentQExpansion hh'_mer, HahnSeries.le_orderTop_iff_forall]
          intro n hn
          have hn_lt : n < -((N - 1 : ℕ) : ℤ) := WithTop.coe_lt_coe.mp hn
          rw [hh'_lau, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
            smul_eq_mul]
          have hpow := pow_coeff_lower_bound hX_lt hX_lead k
          rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | rfl
          · rw [hfN n (WithTop.coe_lt_coe.mpr hlt), hpow.1 n (by omega), mul_zero, sub_zero]
          · have h2k : -(N : ℤ) = -(2 * (k : ℤ)) := by omega
            rw [h2k, hpow.2, mul_one, ← h2k, hr, sub_self]
        have hh'_hol : MDiff h' :=
          hh_hol.sub (mdifferentiable_const.mul (mdiff_X.pow k))
        have hh'_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, h' (γ • τ) = h' τ :=
          fun γ hγ τ ↦ by simp only [h', hh_inv γ hγ τ, X_smul hγ τ]
        have hh'_bdd0 : IsBoundedAtImInfty (fun τ ↦ h' (frickeGL ℝ 11 • τ)) := by
          refine hh_bdd0.sub (isBoundedAtImInfty_mul_fn (isBoundedAtImInfty_const_c _) ?_)
          have hpow_bdd : ∀ m : ℕ,
              IsBoundedAtImInfty (fun τ ↦ X0Eleven.X (frickeGL ℝ 11 • τ) ^ m) := by
            intro m
            induction m with
            | zero => simpa using isBoundedAtImInfty_const_c 1
            | succ m ihm =>
              simpa [pow_succ] using
                isBoundedAtImInfty_mul_fn ihm X0Eleven.isBoundedAtImInfty_X_fricke
          exact hpow_bdd k
        have hh'_R30 : ∀ n ≤ 0,
            (laurentQExpansion 1 h').coeff n ∈ Set.range ringHomToComplex := by
          intro n hn
          obtain ⟨a, ha⟩ := hh_R30 n hn
          refine ⟨a - r * (XSeries ^ k).coeff n, ?_⟩
          rw [hh'_lau, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
            smul_eq_mul, ← map_XSeries, ← map_pow, HahnSeries.coeff_mapRingHom, map_sub,
            map_mul, ha]
        obtain ⟨A, B, hAB⟩ :=
          ih (N - 1) (by omega) hh'_hol hh'_inv hh'_mer hh'_bdd0 hh'_ord hh'_R30
        refine ⟨A + A0, B, fun τ ↦ ?_⟩
        have hτ := hAB τ
        rw [eval₂_normalToMv] at hτ ⊢
        simp only [Polynomial.eval₂_add, A0, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X_pow]
        simp only [h'] at hτ
        linear_combination hτ
      · -- Odd case `N = 2k + 3` (`k = k0 - 1`): add `r * X^k * Y` (subtract `(-r) * X^k * Y`)
        have hk1 : 1 ≤ k0 := by omega
        set k : ℕ := k0 - 1
        have hN_eq : N = 2 * k + 3 := by omega
        let B0 : Polynomial R30 := Polynomial.C (-r) * Polynomial.X ^ k
        let h' : ℍ → ℂ :=
          fun τ ↦ h τ - ringHomToComplex (-r) * X0Eleven.X τ ^ k * X0Eleven.Y τ
        have hsub_eq : h' = h - fun τ ↦
            MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ]
              (normalToMv 0 B0) := by
          funext τ
          simp [h', eval₂_normalToMv, B0]
        have hB0_mer := (eval₂_normalToMv_laurent 0 B0).1
        have hB0_lau := (eval₂_normalToMv_laurent 0 B0).2
        have hh'_mer : MeromorphicAt (cuspFunction 1 h') 0 := by
          rw [hsub_eq]; exact meromorphicAt_cuspFunction_sub hh_mer hB0_mer
        have hh'_lau : laurentQExpansion 1 h' =
            laurentQExpansion 1 h -
              HahnSeries.C (ringHomToComplex (-r)) *
                (laurentQExpansion 1 X0Eleven.X ^ k * laurentQExpansion 1 X0Eleven.Y) := by
          rw [hsub_eq, laurentQExpansion_sub hh_mer hB0_mer, hB0_lau]
          have hB0_ev :
              (0 : Polynomial R30).eval₂ HahnSeries.C XSeries +
                B0.eval₂ HahnSeries.C XSeries * YSeries =
                HahnSeries.C (-r) * (XSeries ^ k * YSeries) := by
            have h1 : B0.eval₂ HahnSeries.C XSeries = HahnSeries.C (-r) * XSeries ^ k := by
              change (Polynomial.eval₂RingHom HahnSeries.C XSeries)
                (Polynomial.C (-r) * Polynomial.X ^ k) = _
              rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
                Polynomial.eval₂_X]
            have h2 : (0 : Polynomial R30).eval₂ HahnSeries.C XSeries = 0 :=
              Polynomial.eval₂_zero _ _
            rw [h1, h2]
            show (0 : HahnSeries ℤ R30) + HahnSeries.C (-r) * XSeries ^ k * YSeries = _
            ring
          rw [hB0_ev, map_mul, map_mul, map_pow, map_XSeries, map_YSeries]
          have hC : HahnSeries.mapRingHom ringHomToComplex (HahnSeries.C (-r) : LaurentSeries R30) =
              HahnSeries.C (ringHomToComplex (-r)) := by
            rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C]
          rw [hC]
        have hh'_ord : ((-(N - 1 : ℕ) : ℤ) : WithTop ℤ) ≤
            meromorphicOrderAt (cuspFunction 1 h') 0 := by
          rw [← orderTop_laurentQExpansion hh'_mer, HahnSeries.le_orderTop_iff_forall]
          intro n hn
          have hn_lt : n < -((N - 1 : ℕ) : ℤ) := WithTop.coe_lt_coe.mp hn
          rw [hh'_lau, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
            smul_eq_mul]
          have hpow := pow_mul_coeff_lower_bound hX_lt hX_lead hY_lt hY_lead k
          rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | rfl
          · rw [hfN n (WithTop.coe_lt_coe.mpr hlt), hpow.1 n (by omega), mul_zero, sub_zero]
          · have h2k3 : -(N : ℤ) = -(2 * (k : ℤ) + 3) := by omega
            rw [h2k3, hpow.2, map_neg, mul_neg_one, neg_neg, ← h2k3, hr, sub_self]
        have hh'_hol : MDiff h' :=
          hh_hol.sub ((mdifferentiable_const.mul (mdiff_X.pow k)).mul mdiff_Y)
        have hh'_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, h' (γ • τ) = h' τ :=
          fun γ hγ τ ↦ by simp only [h', hh_inv γ hγ τ, X_smul hγ τ, Y_smul hγ τ]
        have hh'_bdd0 : IsBoundedAtImInfty (fun τ ↦ h' (frickeGL ℝ 11 • τ)) := by
          refine hh_bdd0.sub (isBoundedAtImInfty_mul_fn
            (isBoundedAtImInfty_mul_fn (isBoundedAtImInfty_const_c _) ?_)
            isBoundedAtImInfty_Y_fricke)
          have hpow_bdd : ∀ m : ℕ,
              IsBoundedAtImInfty (fun τ ↦ X0Eleven.X (frickeGL ℝ 11 • τ) ^ m) := by
            intro m
            induction m with
            | zero => simpa using isBoundedAtImInfty_const_c 1
            | succ m ihm =>
              simpa [pow_succ] using
                isBoundedAtImInfty_mul_fn ihm X0Eleven.isBoundedAtImInfty_X_fricke
          exact hpow_bdd k
        have hh'_R30 : ∀ n ≤ 0,
            (laurentQExpansion 1 h').coeff n ∈ Set.range ringHomToComplex := by
          intro n hn
          obtain ⟨a, ha⟩ := hh_R30 n hn
          refine ⟨a - (-r) * (XSeries ^ k * YSeries).coeff n, ?_⟩
          rw [hh'_lau, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
            smul_eq_mul, ← map_XSeries, ← map_YSeries, ← map_pow, ← map_mul,
            HahnSeries.coeff_mapRingHom, map_sub, map_mul, ha]
        obtain ⟨A, B, hAB⟩ :=
          ih (N - 1) (by omega) hh'_hol hh'_inv hh'_mer hh'_bdd0 hh'_ord hh'_R30
        refine ⟨A, B + B0, fun τ ↦ ?_⟩
        have hτ := hAB τ
        rw [eval₂_normalToMv] at hτ ⊢
        simp only [Polynomial.eval₂_add, B0, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X_pow]
        simp only [h'] at hτ
        linear_combination hτ

private theorem exists_normalForm_of_weaklyHolomorphic {h : ℍ → ℂ}
    (hh_hol : MDiff h) (hh_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, h (γ • τ) = h τ)
    (hh_mer : MeromorphicAt (cuspFunction 1 h) 0)
    (hh_bdd0 : IsBoundedAtImInfty (fun τ ↦ h (frickeGL ℝ 11 • τ)))
    (hh_R30 : ∀ n ≤ 0, (laurentQExpansion 1 h).coeff n ∈ Set.range ringHomToComplex) :
    ∃ A B : Polynomial R30, ∀ τ : ℍ,
      MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ] (normalToMv A B) =
        h τ := by
  obtain ⟨N, hN⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction 1 h
  exact exists_normalForm_of_weaklyHolomorphic_bdd hh_hol hh_inv hh_mer hh_bdd0 hN hh_R30

/-! ## Section 6: Construction of `Ψ_ℓ`, `Ψ_ℓ^Y`, Hecke vanishing, and Kronecker congruence -/

/-! ### Curve identity in `LaurentSeries R30` and normal-form reduction of `Y^n` -/

private theorem mapRingHom_sub {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : LaurentSeries R) :
    HahnSeries.mapRingHom φ (f - g) = HahnSeries.mapRingHom φ f - HahnSeries.mapRingHom φ g := by
  ext n
  simp [HahnSeries.coeff_mapRingHom]

private theorem curve_identity_series :
    YSeries ^ 2 + YSeries = XSeries ^ 3 - XSeries ^ 2 - 10 * XSeries - 20 := by
  have hL : HahnSeries.mapRingHom ringHomToComplex (YSeries ^ 2 + YSeries) =
      laurentQExpansion 1 (X0Eleven.Y ^ 2 + X0Eleven.Y) := by
    rw [map_add, map_pow, map_YSeries,
      laurentQExpansion_add (meromorphicAt_cuspFunction_pow meromorphicAt_cuspFunction_Y 2)
        meromorphicAt_cuspFunction_Y,
      laurentQExpansion_pow meromorphicAt_cuspFunction_Y 2]
  have hmX := meromorphicAt_cuspFunction_X
  have hmX3 := meromorphicAt_cuspFunction_pow hmX 3
  have hmX2 := meromorphicAt_cuspFunction_pow hmX 2
  have hm10X := meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const (10 : ℂ)) hmX
  have hmX32 := meromorphicAt_cuspFunction_sub hmX3 hmX2
  have hmX3210 := meromorphicAt_cuspFunction_sub hmX32 hm10X
  have hm20 := meromorphicAt_cuspFunction_const (h := 1) (20 : ℂ)
  have hR : HahnSeries.mapRingHom ringHomToComplex
        (XSeries ^ 3 - XSeries ^ 2 - 10 * XSeries - 20) =
      laurentQExpansion 1
        (X0Eleven.X ^ 3 - X0Eleven.X ^ 2 - (fun _ : ℍ ↦ (10 : ℂ)) * X0Eleven.X -
          fun _ : ℍ ↦ (20 : ℂ)) := by
    rw [laurentQExpansion_sub hmX3210 hm20, laurentQExpansion_sub hmX32 hm10X,
      laurentQExpansion_sub hmX3 hmX2, laurentQExpansion_pow hmX 3,
      laurentQExpansion_pow hmX 2, laurentQExpansion_mul (meromorphicAt_cuspFunction_const _) hmX,
      laurentQExpansion_const, laurentQExpansion_const,
      mapRingHom_sub, mapRingHom_sub, mapRingHom_sub, map_pow, map_pow, map_mul,
      map_ofNat, map_ofNat, map_XSeries]
    have hC10 : HahnSeries.C (10 : ℂ) = (10 : LaurentSeries ℂ) := map_ofNat HahnSeries.C 10
    have hC20 : HahnSeries.C (20 : ℂ) = (20 : LaurentSeries ℂ) := map_ofNat HahnSeries.C 20
    rw [hC10, hC20]
  have hfun : (X0Eleven.Y ^ 2 + X0Eleven.Y : ℍ → ℂ) =
      X0Eleven.X ^ 3 - X0Eleven.X ^ 2 - (fun _ : ℍ ↦ (10 : ℂ)) * X0Eleven.X -
        fun _ : ℍ ↦ (20 : ℂ) := by
    funext τ
    exact X0Eleven.curve_identity τ
  have hCeq : HahnSeries.mapRingHom ringHomToComplex (YSeries ^ 2 + YSeries) =
      HahnSeries.mapRingHom ringHomToComplex
        (XSeries ^ 3 - XSeries ^ 2 - 10 * XSeries - 20) := by
    rw [hL, hR, hfun]
  ext n
  apply ringHomToComplex_injective
  rw [← HahnSeries.coeff_mapRingHom ringHomToComplex,
    ← HahnSeries.coeff_mapRingHom ringHomToComplex, hCeq]

noncomputable def curveE {R : Type*} [CommRing R] : Polynomial R :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 10 * Polynomial.X - Polynomial.C 20

private theorem map_curveE {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (curveE (R := R)).map φ = curveE (R := S) := by
  simp [curveE, map_ofNat]

private theorem eval₂_curveE {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : S) :
    (curveE (R := R)).eval₂ φ x = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  change (Polynomial.eval₂RingHom φ x) curveE = _
  simp [curveE, map_ofNat]

noncomputable def reduceYPow {R : Type*} [CommRing R] : ℕ → Polynomial R × Polynomial R
  | 0 => (1, 0)
  | n + 1 =>
    let uv := reduceYPow n
    (uv.2 * curveE, uv.1 - uv.2)

private theorem map_reduceYPow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    ((reduceYPow (R := R) n).1.map φ, (reduceYPow (R := R) n).2.map φ) =
      reduceYPow (R := S) n := by
  induction n with
  | zero => simp [reduceYPow]
  | succ n ih =>
    have h1 : (reduceYPow (R := R) n).1.map φ = (reduceYPow (R := S) n).1 := congrArg Prod.fst ih
    have h2 : (reduceYPow (R := R) n).2.map φ = (reduceYPow (R := S) n).2 := congrArg Prod.snd ih
    simp only [reduceYPow, Polynomial.map_mul, Polynomial.map_sub, map_curveE]
    rw [h1, h2]

private theorem eval₂_reduceYPow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {x y : S} (hy : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) (n : ℕ) :
    MvPolynomial.eval₂ φ ![x, y]
        (normalToMv (reduceYPow (R := R) n).1 (reduceYPow (R := R) n).2) = y ^ n := by
  induction n with
  | zero =>
    simp [reduceYPow, eval₂_normalToMv]
  | succ n ih =>
    rw [eval₂_normalToMv] at ih ⊢
    simp only [reduceYPow]
    have hmul : ((reduceYPow (R := R) n).2 * curveE).eval₂ φ x =
        (reduceYPow (R := R) n).2.eval₂ φ x * (x ^ 3 - x ^ 2 - 10 * x - 20) := by
      change (Polynomial.eval₂RingHom φ x) ((reduceYPow (R := R) n).2 * curveE) = _
      rw [map_mul, Polynomial.coe_eval₂RingHom, eval₂_curveE]
    have hsub : ((reduceYPow (R := R) n).1 - (reduceYPow (R := R) n).2).eval₂ φ x =
        (reduceYPow (R := R) n).1.eval₂ φ x - (reduceYPow (R := R) n).2.eval₂ φ x := by
      change (Polynomial.eval₂RingHom φ x)
        ((reduceYPow (R := R) n).1 - (reduceYPow (R := R) n).2) = _
      rw [map_sub, Polynomial.coe_eval₂RingHom]
    rw [hmul, hsub, pow_succ]
    linear_combination ih * y - (reduceYPow (R := R) n).2.eval₂ φ x * hy

private theorem eval₂_reduceYPow_laurent {R : Type*} [CommRing R] {x_s y_s : LaurentSeries R}
    (hy : y_s ^ 2 + y_s = x_s ^ 3 - x_s ^ 2 - 10 * x_s - 20) (n : ℕ) :
    (reduceYPow (R := R) n).1.eval₂ HahnSeries.C x_s +
        (reduceYPow (R := R) n).2.eval₂ HahnSeries.C x_s * y_s = y_s ^ n := by
  simpa [eval₂_normalToMv] using eval₂_reduceYPow (R := R) (S := LaurentSeries R)
    HahnSeries.C hy n

/-! ### Helper lemmas for polynomial degree, monicity, and Kronecker product coefficients -/

private theorem mapRingHom_eval₂_C {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Polynomial R) (x : LaurentSeries R) :
    HahnSeries.mapRingHom φ (P.eval₂ HahnSeries.C x) =
      (P.map φ).eval₂ HahnSeries.C (HahnSeries.mapRingHom φ x) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  have hC : (HahnSeries.mapRingHom φ).comp (HahnSeries.C : R →+* LaurentSeries R) =
      (HahnSeries.C : S →+* LaurentSeries S).comp φ := by
    ext r
    simp only [RingHom.comp_apply, HahnSeries.mapRingHom_apply, HahnSeries.map_C]
  rw [hC]

private theorem monic_and_natDegree_of_coeff {R : Type*} [Semiring R] [Nontrivial R]
    (P : Polynomial R) (d : ℕ) (hd : P.coeff d = 1) (hgt : ∀ i, d < i → P.coeff i = 0) :
    P.natDegree = d ∧ P.Monic := by
  have hdeg : P.natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hd]; exact one_ne_zero)
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hd]

private theorem heckePoly_monic_and_natDegree {ℓ : ℕ} (hℓ : ℓ.Prime) (f : ℍ → ℂ)
    (τ : ℍ) :
    (heckePoly ℓ hℓ f τ).Monic ∧ (heckePoly ℓ hℓ f τ).natDegree = ℓ + 1 := by
  have hmon : (heckePoly ℓ hℓ f τ).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun A _ ↦ Polynomial.monic_X_sub_C _
  refine ⟨hmon, ?_⟩
  rw [heckePoly, Polynomial.natDegree_prod_of_monic _ _ fun A _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    card_primitiveReps_prime hℓ]

private theorem heckePoly_eq_X_pow_add_sum {ℓ : ℕ} (hℓ : ℓ.Prime) (f : ℍ → ℂ)
    (τ : ℍ) :
    heckePoly ℓ hℓ f τ =
      Polynomial.X ^ (ℓ + 1) +
        ∑ i ∈ Finset.range (ℓ + 1),
          Polynomial.C ((heckePoly ℓ hℓ f τ).coeff i) * Polynomial.X ^ i := by
  have ⟨hmon, hdeg⟩ := heckePoly_monic_and_natDegree hℓ f τ
  have hlt : (heckePoly ℓ hℓ f τ).natDegree < ℓ + 2 := by omega
  have has := Polynomial.as_sum_range' (heckePoly ℓ hℓ f τ) (ℓ + 2) hlt
  have htop : (heckePoly ℓ hℓ f τ).coeff (ℓ + 1) = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  conv_lhs => rw [has]
  rw [Finset.sum_range_succ, htop, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
    add_comm]
  refine congrArg (Polynomial.X ^ (ℓ + 1) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Polynomial.C_mul_X_pow_eq_monomial]

private theorem coeff_X_pow_add_sum {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (i : ℕ) :
    (Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.C (c j) * Polynomial.X ^ j).coeff i =
      if i = d then 1 else if i < d then c i else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hsum : (∑ j ∈ Finset.range d, (Polynomial.C (c j) * Polynomial.X ^ j).coeff i) =
      if i < d then c i else 0 := by
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hi) hnot
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := by
        have := Finset.mem_range.mp hj
        omega
      simp [hne]
  rw [hsum]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

private theorem coeff_kronecker_poly {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (a : R) (i : ℕ) :
    ((Polynomial.X - Polynomial.C (a ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C a)).coeff i =
      if i = ℓ + 1 then 1
      else if i = ℓ then -(a ^ ℓ)
      else if i = 1 then -a
      else if i = 0 then a ^ (ℓ + 1)
      else 0 := by
  have hexp :
      (Polynomial.X - Polynomial.C (a ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C a) =
        Polynomial.X ^ (ℓ + 1) - Polynomial.C (a ^ ℓ) * Polynomial.X ^ ℓ -
          Polynomial.C a * Polynomial.X ^ 1 + Polynomial.C (a ^ (ℓ + 1)) := by
    have hmul : Polynomial.C (a ^ ℓ) * Polynomial.C a = Polynomial.C (a ^ (ℓ + 1)) := by
      rw [← map_mul, ← pow_succ]
    rw [pow_one, pow_succ']
    linear_combination hmul
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C]
  split_ifs <;> simp_all <;> omega

/-! ### Choosing normal-form coefficients for `heckePoly` of `X` and `Y` -/

theorem exists_hecke_normalForm {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {f : ℍ → ℂ} (hf_hol : MDiff f)
    (hf_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hf_mer : MeromorphicAt (cuspFunction 1 f) 0)
    (hf_bdd0 : IsBoundedAtImInfty (fun τ ↦ f (frickeGL ℝ 11 • τ)))
    (FSeries : LaurentSeries R30)
    (hFser : HahnSeries.mapRingHom ringHomToComplex FSeries = laurentQExpansion 1 f) (i : ℕ) :
    ∃ AB : Polynomial R30 × Polynomial R30,
      (∀ τ : ℍ,
        MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ]
          (normalToMv AB.1 AB.2) = (heckePoly ℓ hℓ f τ).coeff i) ∧
      (let φZ := ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)
       let XZ := HahnSeries.mapRingHom φZ XSeries
       let YZ := HahnSeries.mapRingHom φZ YSeries
       let FZ := HahnSeries.mapRingHom φZ FSeries
       (AB.1.map φZ).eval₂ HahnSeries.C XZ + (AB.2.map φZ).eval₂ HahnSeries.C XZ * YZ =
         ((Polynomial.X - Polynomial.C (FZ ^ ℓ)) *
           (Polynomial.X ^ ℓ - Polynomial.C FZ)).coeff i) := by
  have ⟨hmer_all, cR30, hcC, hcZ⟩ :=
    hecke_laurent_descent_and_kronecker hℓ hℓ13 hf_hol hf_inv hf_mer FSeries hFser
  have hh_inv : ∀ γ ∈ Gamma0 11, ∀ τ : ℍ,
      (heckePoly ℓ hℓ f (γ • τ)).coeff i = (heckePoly ℓ hℓ f τ).coeff i :=
    fun γ hγ τ ↦ by rw [heckePoly_smul hℓ hℓ13 hf_inv hγ τ]
  have hh_R30 : ∀ n ≤ 0,
      (laurentQExpansion 1 fun τ ↦ (heckePoly ℓ hℓ f τ).coeff i).coeff n ∈
        Set.range ringHomToComplex :=
    fun n _ ↦ ⟨(cR30 i).coeff n, by rw [← HahnSeries.coeff_mapRingHom, hcC i]⟩
  obtain ⟨A, B, hAB⟩ := exists_normalForm_of_weaklyHolomorphic
    (mdiff_coeff_heckePoly hℓ hf_hol i) hh_inv (hmer_all i)
    (isBoundedAtImInfty_coeff_heckePoly_fricke hℓ hℓ13 hf_inv hf_bdd0 i) hh_R30
  refine ⟨(A, B), hAB, ?_⟩
  have hEqR30 :
      A.eval₂ HahnSeries.C XSeries + B.eval₂ HahnSeries.C XSeries * YSeries = cR30 i := by
    ext n
    apply ringHomToComplex_injective
    rw [← HahnSeries.coeff_mapRingHom ringHomToComplex,
      ← HahnSeries.coeff_mapRingHom ringHomToComplex]
    congr 1
    rw [← (eval₂_normalToMv_laurent A B).2, hcC i]
    congr 1
    funext τ
    exact hAB τ
  dsimp only
  have hmap := congrArg (HahnSeries.mapRingHom (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ))) hEqR30
  rw [map_add, map_mul, mapRingHom_eval₂_C, mapRingHom_eval₂_C, hcZ i] at hmap
  exact hmap

noncomputable def coeffPairX (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (i : ℕ) : Polynomial R30 × Polynomial R30 :=
  (exists_hecke_normalForm hℓ hℓ13 mdiff_X (fun _ hγ τ ↦ X_smul hγ τ)
    meromorphicAt_cuspFunction_X X0Eleven.isBoundedAtImInfty_X_fricke
    XSeries map_XSeries i).choose

private theorem coeffPairX_spec (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (i : ℕ) :
    (∀ τ : ℍ,
      MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ]
        (normalToMv (coeffPairX ℓ hℓ hℓ13 i).1 (coeffPairX ℓ hℓ hℓ13 i).2) =
        (heckePoly ℓ hℓ X0Eleven.X τ).coeff i) ∧
    (let φZ := ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)
     let XZ := HahnSeries.mapRingHom φZ XSeries
     let YZ := HahnSeries.mapRingHom φZ YSeries
     ((coeffPairX ℓ hℓ hℓ13 i).1.map φZ).eval₂ HahnSeries.C XZ +
         ((coeffPairX ℓ hℓ hℓ13 i).2.map φZ).eval₂ HahnSeries.C XZ * YZ =
       ((Polynomial.X - Polynomial.C (XZ ^ ℓ)) *
         (Polynomial.X ^ ℓ - Polynomial.C XZ)).coeff i) :=
  (exists_hecke_normalForm hℓ hℓ13 mdiff_X (fun _ hγ τ ↦ X_smul hγ τ)
    meromorphicAt_cuspFunction_X X0Eleven.isBoundedAtImInfty_X_fricke
    XSeries map_XSeries i).choose_spec

noncomputable def coeffPairY (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (i : ℕ) : Polynomial R30 × Polynomial R30 :=
  (exists_hecke_normalForm hℓ hℓ13 mdiff_Y (fun _ hγ τ ↦ Y_smul hγ τ)
    meromorphicAt_cuspFunction_Y isBoundedAtImInfty_Y_fricke
    YSeries map_YSeries i).choose

private theorem coeffPairY_spec (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (i : ℕ) :
    (∀ τ : ℍ,
      MvPolynomial.eval₂ ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ]
        (normalToMv (coeffPairY ℓ hℓ hℓ13 i).1 (coeffPairY ℓ hℓ hℓ13 i).2) =
        (heckePoly ℓ hℓ X0Eleven.Y τ).coeff i) ∧
    (let φZ := ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)
     let XZ := HahnSeries.mapRingHom φZ XSeries
     let YZ := HahnSeries.mapRingHom φZ YSeries
     ((coeffPairY ℓ hℓ hℓ13 i).1.map φZ).eval₂ HahnSeries.C XZ +
         ((coeffPairY ℓ hℓ hℓ13 i).2.map φZ).eval₂ HahnSeries.C XZ * YZ =
       ((Polynomial.X - Polynomial.C (YZ ^ ℓ)) *
         (Polynomial.X ^ ℓ - Polynomial.C YZ)).coeff i) :=
  (exists_hecke_normalForm hℓ hℓ13 mdiff_Y (fun _ hγ τ ↦ Y_smul hγ τ)
    meromorphicAt_cuspFunction_Y isBoundedAtImInfty_Y_fricke
    YSeries map_YSeries i).choose_spec

/-! ### Public definitions of `psiX` and `psiY` -/

/-- Level-11 Hecke polynomial `Ψ_ℓ ∈ ℤ[1/30][X, Y][T]` for the `X`-coordinate on `X₀(11)`.
-/
noncomputable def psiX (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    Polynomial (MvPolynomial (Fin 2) R30) :=
  Polynomial.X ^ (ℓ + 1) +
    ∑ i ∈ Finset.range (ℓ + 1),
      Polynomial.C (normalToMv (coeffPairX ℓ hℓ hℓ13 i).1 (coeffPairX ℓ hℓ hℓ13 i).2) *
        Polynomial.X ^ i

noncomputable def psiY_nf (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    Polynomial (MvPolynomial (Fin 2) R30) :=
  Polynomial.X ^ (ℓ + 1) +
    ∑ i ∈ Finset.range (ℓ + 1),
      Polynomial.C (normalToMv (coeffPairY ℓ hℓ hℓ13 i).1 (coeffPairY ℓ hℓ hℓ13 i).2) *
        Polynomial.X ^ i

/-- Level-11 Hecke polynomial `Ψ_ℓ^Y` over `ℤ[1/30][X, Y]` for the `Y`-coordinate on `X₀(11)`. -/
noncomputable def psiY (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    Polynomial (MvPolynomial (Fin 2) R30) :=
  psiY_nf ℓ hℓ hℓ13 +
    Polynomial.C
      (normalToMv (reduceYPow (R := R30) ℓ).1 (reduceYPow (R := R30) ℓ).2 -
        MvPolynomial.X 1 ^ ℓ) * Polynomial.X ^ ℓ +
    Polynomial.C
      (MvPolynomial.X 1 ^ (ℓ + 1) -
        normalToMv (reduceYPow (R := R30) (ℓ + 1)).1 (reduceYPow (R := R30) (ℓ + 1)).2)

/-! ### Monicity and degree `ℓ + 1` -/

private local instance nontrivial_mvR30 : Nontrivial (MvPolynomial (Fin 2) R30) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R30)
    (by simpa using congrArg MvPolynomial.constantCoeff h)⟩⟩

/-- `psiX ℓ hℓ hℓ13` is monic. -/
theorem monic_psiX (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    (psiX ℓ hℓ hℓ13).Monic :=
  (monic_and_natDegree_of_coeff (psiX ℓ hℓ hℓ13) (ℓ + 1)
    (by rw [psiX, coeff_X_pow_add_sum]; simp)
    (fun i hi ↦ by
      rw [psiX, coeff_X_pow_add_sum]
      have hne : i ≠ ℓ + 1 := by omega
      have hnot : ¬ i < ℓ + 1 := by omega
      simp [hne, hnot])).2

/-- `psiX ℓ hℓ hℓ13` has degree `ℓ + 1`. -/
theorem natDegree_psiX (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    (psiX ℓ hℓ hℓ13).natDegree = ℓ + 1 :=
  (monic_and_natDegree_of_coeff (psiX ℓ hℓ hℓ13) (ℓ + 1)
    (by rw [psiX, coeff_X_pow_add_sum]; simp)
    (fun i hi ↦ by
      rw [psiX, coeff_X_pow_add_sum]
      have hne : i ≠ ℓ + 1 := by omega
      have hnot : ¬ i < ℓ + 1 := by omega
      simp [hne, hnot])).1

private theorem coeff_psiY_of_ge (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (i : ℕ) (hi : ℓ + 1 ≤ i) :
    (psiY ℓ hℓ hℓ13).coeff i = if i = ℓ + 1 then 1 else 0 := by
  rw [psiY, Polynomial.coeff_add, Polynomial.coeff_add, psiY_nf, coeff_X_pow_add_sum,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  have hne1 : ¬ i < ℓ + 1 := by omega
  have hne2 : i ≠ ℓ := by omega
  have hne3 : i ≠ 0 := by omega
  simp [hne1, hne2, hne3]

/-- `psiY ℓ hℓ hℓ13` is monic. -/
theorem monic_psiY (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    (psiY ℓ hℓ hℓ13).Monic :=
  (monic_and_natDegree_of_coeff (psiY ℓ hℓ hℓ13) (ℓ + 1)
    (by simpa using coeff_psiY_of_ge ℓ hℓ hℓ13 (ℓ + 1) le_rfl)
    (fun i hi ↦ by
      rw [coeff_psiY_of_ge ℓ hℓ hℓ13 i (le_of_lt hi)]
      simp [ne_of_gt hi])).2

/-- `psiY ℓ hℓ hℓ13` has degree `ℓ + 1`. -/
theorem natDegree_psiY (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    (psiY ℓ hℓ hℓ13).natDegree = ℓ + 1 :=
  (monic_and_natDegree_of_coeff (psiY ℓ hℓ hℓ13) (ℓ + 1)
    (by simpa using coeff_psiY_of_ge ℓ hℓ hℓ13 (ℓ + 1) le_rfl)
    (fun i hi ↦ by
      rw [coeff_psiY_of_ge ℓ hℓ hℓ13 i (le_of_lt hi)]
      simp [ne_of_gt hi])).1

/-! ### Complex specialization and vanishing at every Hecke translate -/

/-- Specializing `psiX` at `(X τ, Y τ)` yields the Hecke polynomial over `primitiveReps ℓ`. -/
theorem specializePsi_psiX_complex (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (τ : ℍ) :
    specializePsi (psiX ℓ hℓ hℓ13) ringHomToComplex (X0Eleven.X τ) (X0Eleven.Y τ) =
      ∏ A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ),
        (Polynomial.X - Polynomial.C
          (X0Eleven.X (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ))) := by
  change specializePsi (psiX ℓ hℓ hℓ13) ringHomToComplex (X0Eleven.X τ) (X0Eleven.Y τ) =
    heckePoly ℓ hℓ X0Eleven.X τ
  rw [specializePsi, psiX, heckePoly_eq_X_pow_add_sum hℓ X0Eleven.X τ]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C]
  refine congrArg (Polynomial.X ^ (ℓ + 1) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [MvPolynomial.coe_eval₂Hom, (coeffPairX_spec ℓ hℓ hℓ13 i).1 τ]

/-- `psiX` vanishes at `(X (A • τ), X τ, Y τ)` for all `τ` and `A ∈ primitiveReps ℓ`. -/
theorem evalPsi_psiX_hecke_eq_zero (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (τ : ℍ)
    {A : FixedDetMatrix (Fin 2) ℤ ℓ} (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
    evalPsi (psiX ℓ hℓ hℓ13) ringHomToComplex
      (X0Eleven.X (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ))
      (X0Eleven.X τ) (X0Eleven.Y τ) = 0 := by
  rw [evalPsi, specializePsi_psiX_complex ℓ hℓ hℓ13 τ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero hA ?_
  simp

/-- Specializing `psiY` at `(X τ, Y τ)` yields the Hecke polynomial over `primitiveReps ℓ`. -/
theorem specializePsi_psiY_complex (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (τ : ℍ) :
    specializePsi (psiY ℓ hℓ hℓ13) ringHomToComplex (X0Eleven.X τ) (X0Eleven.Y τ) =
      ∏ A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ),
        (Polynomial.X - Polynomial.C
          (X0Eleven.Y (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ))) := by
  change specializePsi (psiY ℓ hℓ hℓ13) ringHomToComplex (X0Eleven.X τ) (X0Eleven.Y τ) =
    heckePoly ℓ hℓ X0Eleven.Y τ
  have hcorr1 :
      MvPolynomial.eval₂Hom ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ]
        (normalToMv (reduceYPow (R := R30) ℓ).1 (reduceYPow (R := R30) ℓ).2 -
          MvPolynomial.X 1 ^ ℓ) = 0 := by
    rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      MvPolynomial.coe_eval₂Hom, eval₂_reduceYPow ringHomToComplex
        (X0Eleven.curve_identity τ) ℓ, sub_self]
  have hcorr2 :
      MvPolynomial.eval₂Hom ringHomToComplex ![X0Eleven.X τ, X0Eleven.Y τ]
        (MvPolynomial.X 1 ^ (ℓ + 1) -
          normalToMv (reduceYPow (R := R30) (ℓ + 1)).1
            (reduceYPow (R := R30) (ℓ + 1)).2) = 0 := by
    rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      MvPolynomial.coe_eval₂Hom, eval₂_reduceYPow ringHomToComplex
        (X0Eleven.curve_identity τ) (ℓ + 1), sub_self]
  rw [specializePsi, psiY, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, hcorr1, hcorr2, map_zero, zero_mul, add_zero, add_zero,
    psiY_nf, heckePoly_eq_X_pow_add_sum hℓ X0Eleven.Y τ]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C]
  refine congrArg (Polynomial.X ^ (ℓ + 1) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [MvPolynomial.coe_eval₂Hom, (coeffPairY_spec ℓ hℓ hℓ13 i).1 τ]

/-- `psiY` vanishes at `(Y (A • τ), X τ, Y τ)` for all `τ` and `A ∈ primitiveReps ℓ`. -/
theorem evalPsi_psiY_hecke_eq_zero (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (τ : ℍ)
    {A : FixedDetMatrix (Fin 2) ℤ ℓ} (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
    evalPsi (psiY ℓ hℓ hℓ13) ringHomToComplex
      (X0Eleven.Y (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ))
      (X0Eleven.X τ) (X0Eleven.Y τ) = 0 := by
  rw [evalPsi, specializePsi_psiY_complex ℓ hℓ hℓ13 τ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero hA ?_
  simp

/-- `psiX` vanishes at `(X (ℓ · τ), X τ, Y τ)` for every `τ : ℍ`. -/
theorem evalPsi_psiX_scale_eq_zero (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (τ : ℍ) :
    evalPsi (psiX ℓ hℓ hℓ13) ringHomToComplex
      (X0Eleven.X ((⟨(ℓ : ℝ), Nat.cast_pos.mpr hℓ.pos⟩ : {r : ℝ // 0 < r}) • τ))
      (X0Eleven.X τ) (X0Eleven.Y τ) = 0 := by
  classical
  have hmem : matInf ℓ ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ) := by
    rw [primitiveReps_prime_eq hℓ]
    exact Finset.mem_insert_self _ _
  have h0 := evalPsi_psiX_hecke_eq_zero ℓ hℓ hℓ13 τ hmem
  rwa [toGLReal_matInf_smul hℓ τ] at h0

/-- `psiY` vanishes at `(Y (ℓ · τ), X τ, Y τ)` for every `τ : ℍ`. -/
theorem evalPsi_psiY_scale_eq_zero (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) (τ : ℍ) :
    evalPsi (psiY ℓ hℓ hℓ13) ringHomToComplex
      (X0Eleven.Y ((⟨(ℓ : ℝ), Nat.cast_pos.mpr hℓ.pos⟩ : {r : ℝ // 0 < r}) • τ))
      (X0Eleven.X τ) (X0Eleven.Y τ) = 0 := by
  classical
  have hmem : matInf ℓ ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ) := by
    rw [primitiveReps_prime_eq hℓ]
    exact Finset.mem_insert_self _ _
  have h0 := evalPsi_psiY_hecke_eq_zero ℓ hℓ hℓ13 τ hmem
  rwa [toGLReal_matInf_smul hℓ τ] at h0

/-! ### Kronecker congruence modulo `ℓ` -/

private theorem normalForm_eq_of_eval_laurent_eq {R : Type*} [CommRing R]
    {x_s y_s : LaurentSeries R}
    (hx_lt : ∀ n < -2, x_s.coeff n = 0) (hx_lead : x_s.coeff (-2) = 1)
    (hy_lt : ∀ n < -3, y_s.coeff n = 0) (hy_lead : y_s.coeff (-3) = -1)
    {A₁ B₁ A₂ B₂ : Polynomial R}
    (h : A₁.eval₂ HahnSeries.C x_s + B₁.eval₂ HahnSeries.C x_s * y_s =
      A₂.eval₂ HahnSeries.C x_s + B₂.eval₂ HahnSeries.C x_s * y_s) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hsub : (A₁ - A₂).eval₂ HahnSeries.C x_s +
      (B₁ - B₂).eval₂ HahnSeries.C x_s * y_s = 0 := by
    have hA : (A₁ - A₂).eval₂ HahnSeries.C x_s =
        A₁.eval₂ HahnSeries.C x_s - A₂.eval₂ HahnSeries.C x_s := by
      change (Polynomial.eval₂RingHom HahnSeries.C x_s) (A₁ - A₂) = _
      rw [map_sub, Polynomial.coe_eval₂RingHom]
    have hB : (B₁ - B₂).eval₂ HahnSeries.C x_s =
        B₁.eval₂ HahnSeries.C x_s - B₂.eval₂ HahnSeries.C x_s := by
      change (Polynomial.eval₂RingHom HahnSeries.C x_s) (B₁ - B₂) = _
      rw [map_sub, Polynomial.coe_eval₂RingHom]
    rw [hA, hB]
    linear_combination h
  have ⟨hA0, hB0⟩ := normalForm_eq_zero_of_eval_laurent_eq_zero hx_lt hx_lead hy_lt hy_lead hsub
  exact ⟨sub_eq_zero.mp hA0, sub_eq_zero.mp hB0⟩

/-- Reduction of `psiX` to `(ZMod ℓ)[X, Y][T]` satisfies the exact Kronecker congruence. -/
theorem map_psiX_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    (psiX ℓ hℓ hℓ13).map (MvPolynomial.map (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ))) =
      (Polynomial.X - Polynomial.C (MvPolynomial.X 0 ^ ℓ)) *
        (Polynomial.X ^ ℓ - Polynomial.C (MvPolynomial.X 0)) := by
  set φZ := ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)
  let XZ : LaurentSeries (ZMod ℓ) := HahnSeries.mapRingHom φZ XSeries
  let YZ : LaurentSeries (ZMod ℓ) := HahnSeries.mapRingHom φZ YSeries
  have hXZ_lt : ∀ n < -2, XZ.coeff n = 0 := fun n hn ↦ by
    rw [HahnSeries.coeff_mapRingHom, XSeries_coeff_of_lt hn, map_zero]
  have hXZ_lead : XZ.coeff (-2) = 1 := by
    rw [HahnSeries.coeff_mapRingHom, XSeries_coeff_neg_two, map_one]
  have hYZ_lt : ∀ n < -3, YZ.coeff n = 0 := fun n hn ↦ by
    rw [HahnSeries.coeff_mapRingHom, YSeries_coeff_of_lt hn, map_zero]
  have hYZ_lead : YZ.coeff (-3) = -1 := by
    rw [HahnSeries.coeff_mapRingHom, YSeries_coeff_neg_three, map_neg, map_one]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_map, psiX, coeff_X_pow_add_sum, coeff_kronecker_poly (by omega)]
  by_cases htop : i = ℓ + 1
  · simp [htop]
  · by_cases hlt : i < ℓ + 1
    · simp only [htop, ↓reduceIte, hlt, map_normalToMv]
      have hspec := (coeffPairX_spec ℓ hℓ hℓ13 i).2
      dsimp only at hspec
      rw [coeff_kronecker_poly (by omega)] at hspec
      by_cases h1 : i = ℓ
      · subst i
        simp only [htop, ↓reduceIte] at hspec ⊢
        have hEq : ((coeffPairX ℓ hℓ hℓ13 ℓ).1.map φZ) = -(Polynomial.X ^ ℓ) ∧
            ((coeffPairX ℓ hℓ hℓ13 ℓ).2.map φZ) = 0 := by
          refine normalForm_eq_of_eval_laurent_eq hXZ_lt hXZ_lead hYZ_lt hYZ_lead ?_
          rw [hspec]
          have hA : (-(Polynomial.X ^ ℓ) : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ =
              -(XZ ^ ℓ) := by
            change (Polynomial.eval₂RingHom HahnSeries.C XZ) (-(Polynomial.X ^ ℓ)) = _
            rw [map_neg, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          have hB : (0 : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ = 0 :=
            Polynomial.eval₂_zero _ _
          rw [hA, hB]
          show -(XZ ^ ℓ) =
            (-(XZ ^ ℓ) : HahnSeries ℤ (ZMod ℓ)) + (0 : HahnSeries ℤ (ZMod ℓ)) * YZ
          ring
        rw [hEq.1, hEq.2, normalToMv, Polynomial.eval₂_zero, zero_mul, add_zero]
        change (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
          (-(Polynomial.X ^ ℓ)) = _
        rw [map_neg, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      · by_cases h2 : i = 1
        · subst i
          simp only [htop, h1, ↓reduceIte] at hspec ⊢
          have hEq : ((coeffPairX ℓ hℓ hℓ13 1).1.map φZ) = -Polynomial.X ∧
              ((coeffPairX ℓ hℓ hℓ13 1).2.map φZ) = 0 := by
            refine normalForm_eq_of_eval_laurent_eq hXZ_lt hXZ_lead hYZ_lt hYZ_lead ?_
            rw [hspec]
            have hA : (-Polynomial.X : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ = -XZ := by
              change (Polynomial.eval₂RingHom HahnSeries.C XZ) (-Polynomial.X) = _
              rw [map_neg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
            have hB : (0 : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ = 0 :=
              Polynomial.eval₂_zero _ _
            rw [hA, hB]
            show -XZ = (-XZ : HahnSeries ℤ (ZMod ℓ)) + (0 : HahnSeries ℤ (ZMod ℓ)) * YZ
            ring
          rw [hEq.1, hEq.2, normalToMv, Polynomial.eval₂_zero, zero_mul, add_zero]
          change (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (-Polynomial.X) = _
          rw [map_neg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        · by_cases h3 : i = 0
          · subst i
            simp only [htop, h1, h2, ↓reduceIte] at hspec ⊢
            have hEq : ((coeffPairX ℓ hℓ hℓ13 0).1.map φZ) = Polynomial.X ^ (ℓ + 1) ∧
                ((coeffPairX ℓ hℓ hℓ13 0).2.map φZ) = 0 := by
              refine normalForm_eq_of_eval_laurent_eq hXZ_lt hXZ_lead hYZ_lt hYZ_lead ?_
              rw [hspec]
              have hA : (Polynomial.X ^ (ℓ + 1) : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ =
                  XZ ^ (ℓ + 1) := by
                change (Polynomial.eval₂RingHom HahnSeries.C XZ) (Polynomial.X ^ (ℓ + 1)) = _
                rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
              have hB : (0 : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ = 0 :=
                Polynomial.eval₂_zero _ _
              rw [hA, hB]
              show XZ ^ (ℓ + 1) =
                (XZ ^ (ℓ + 1) : HahnSeries ℤ (ZMod ℓ)) + (0 : HahnSeries ℤ (ZMod ℓ)) * YZ
              ring
            rw [hEq.1, hEq.2, normalToMv, Polynomial.eval₂_zero, zero_mul, add_zero]
            change (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
              (Polynomial.X ^ (ℓ + 1)) = _
            rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          · simp only [htop, h1, h2, h3, ↓reduceIte] at hspec ⊢
            have hEq := normalForm_eq_zero_of_eval_laurent_eq_zero
              hXZ_lt hXZ_lead hYZ_lt hYZ_lead hspec
            rw [hEq.1, hEq.2, normalToMv, Polynomial.eval₂_zero, zero_mul, add_zero]
    · have hne1 : i ≠ ℓ := by omega
      have hne2 : i ≠ 1 := by omega
      have hne3 : i ≠ 0 := by omega
      simp [htop, hlt, hne1, hne2, hne3]

/-- Reduction of `psiY` to `(ZMod ℓ)[X, Y][T]` satisfies the exact Kronecker congruence. -/
theorem map_psiY_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ) :
    (psiY ℓ hℓ hℓ13).map (MvPolynomial.map (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ))) =
      (Polynomial.X - Polynomial.C (MvPolynomial.X 1 ^ ℓ)) *
        (Polynomial.X ^ ℓ - Polynomial.C (MvPolynomial.X 1)) := by
  set φZ := ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)
  let XZ : LaurentSeries (ZMod ℓ) := HahnSeries.mapRingHom φZ XSeries
  let YZ : LaurentSeries (ZMod ℓ) := HahnSeries.mapRingHom φZ YSeries
  have hXZ_lt : ∀ n < -2, XZ.coeff n = 0 := fun n hn ↦ by
    rw [HahnSeries.coeff_mapRingHom, XSeries_coeff_of_lt hn, map_zero]
  have hXZ_lead : XZ.coeff (-2) = 1 := by
    rw [HahnSeries.coeff_mapRingHom, XSeries_coeff_neg_two, map_one]
  have hYZ_lt : ∀ n < -3, YZ.coeff n = 0 := fun n hn ↦ by
    rw [HahnSeries.coeff_mapRingHom, YSeries_coeff_of_lt hn, map_zero]
  have hYZ_lead : YZ.coeff (-3) = -1 := by
    rw [HahnSeries.coeff_mapRingHom, YSeries_coeff_neg_three, map_neg, map_one]
  have hcurveZ : YZ ^ 2 + YZ = XZ ^ 3 - XZ ^ 2 - 10 * XZ - 20 := by
    have h := congrArg (HahnSeries.mapRingHom φZ) curve_identity_series
    rw [map_add, map_pow, mapRingHom_sub, mapRingHom_sub, mapRingHom_sub,
      map_pow, map_pow, map_mul, map_ofNat, map_ofNat] at h
    exact h
  have hred_coeff (i : ℕ) (hi : i < ℓ + 1) :
      MvPolynomial.map φZ
          (normalToMv (coeffPairY ℓ hℓ hℓ13 i).1 (coeffPairY ℓ hℓ hℓ13 i).2) =
        if i = ℓ then
          -normalToMv (reduceYPow (R := ZMod ℓ) ℓ).1 (reduceYPow (R := ZMod ℓ) ℓ).2
        else if i = 1 then -MvPolynomial.X 1
        else if i = 0 then
          normalToMv (reduceYPow (R := ZMod ℓ) (ℓ + 1)).1
            (reduceYPow (R := ZMod ℓ) (ℓ + 1)).2
        else 0 := by
    have hspec := (coeffPairY_spec ℓ hℓ hℓ13 i).2
    dsimp only at hspec
    rw [coeff_kronecker_poly (by omega)] at hspec
    rw [map_normalToMv]
    split_ifs with hi1 hi2 hi3
    · subst i
      have hne : ℓ ≠ ℓ + 1 := by omega
      simp only [hne, ↓reduceIte] at hspec
      have hEq :
          ((coeffPairY ℓ hℓ hℓ13 ℓ).1.map φZ) = -(reduceYPow (R := ZMod ℓ) ℓ).1 ∧
          ((coeffPairY ℓ hℓ hℓ13 ℓ).2.map φZ) = -(reduceYPow (R := ZMod ℓ) ℓ).2 := by
        refine normalForm_eq_of_eval_laurent_eq hXZ_lt hXZ_lead hYZ_lt hYZ_lead ?_
        rw [hspec]
        have h1 : (-(reduceYPow (R := ZMod ℓ) ℓ).1).eval₂ HahnSeries.C XZ =
            -((reduceYPow (R := ZMod ℓ) ℓ).1.eval₂ HahnSeries.C XZ) := by
          change (Polynomial.eval₂RingHom HahnSeries.C XZ)
            (-(reduceYPow (R := ZMod ℓ) ℓ).1) = _
          rw [map_neg, Polynomial.coe_eval₂RingHom]
        have h2 : (-(reduceYPow (R := ZMod ℓ) ℓ).2).eval₂ HahnSeries.C XZ =
            -((reduceYPow (R := ZMod ℓ) ℓ).2.eval₂ HahnSeries.C XZ) := by
          change (Polynomial.eval₂RingHom HahnSeries.C XZ)
            (-(reduceYPow (R := ZMod ℓ) ℓ).2) = _
          rw [map_neg, Polynomial.coe_eval₂RingHom]
        rw [h1, h2, ← eval₂_reduceYPow_laurent hcurveZ ℓ]
        ring
      rw [hEq.1, hEq.2, normalToMv, normalToMv]
      have h1 :
          (-(reduceYPow (R := ZMod ℓ) ℓ).1).eval₂ MvPolynomial.C
            (MvPolynomial.X (0 : Fin 2)) =
            -((reduceYPow (R := ZMod ℓ) ℓ).1.eval₂ MvPolynomial.C (MvPolynomial.X 0)) := by
        change (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
          (-(reduceYPow (R := ZMod ℓ) ℓ).1) = _
        rw [map_neg, Polynomial.coe_eval₂RingHom]
      have h2 :
          (-(reduceYPow (R := ZMod ℓ) ℓ).2).eval₂ MvPolynomial.C
            (MvPolynomial.X (0 : Fin 2)) =
            -((reduceYPow (R := ZMod ℓ) ℓ).2.eval₂ MvPolynomial.C (MvPolynomial.X 0)) := by
        change (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
          (-(reduceYPow (R := ZMod ℓ) ℓ).2) = _
        rw [map_neg, Polynomial.coe_eval₂RingHom]
      rw [h1, h2]
      ring
    · subst i
      have hne1 : (1 : ℕ) ≠ ℓ + 1 := by omega
      simp only [hne1, hi1, ↓reduceIte] at hspec
      have hEq : ((coeffPairY ℓ hℓ hℓ13 1).1.map φZ) = 0 ∧
          ((coeffPairY ℓ hℓ hℓ13 1).2.map φZ) = -1 := by
        refine normalForm_eq_of_eval_laurent_eq hXZ_lt hXZ_lead hYZ_lt hYZ_lead ?_
        rw [hspec]
        have h1 : (0 : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ = 0 :=
          Polynomial.eval₂_zero _ _
        have h2 : (-1 : Polynomial (ZMod ℓ)).eval₂ HahnSeries.C XZ = -1 := by
          change (Polynomial.eval₂RingHom HahnSeries.C XZ) (-1) = _
          rw [map_neg, map_one]
        rw [h1, h2]
        show -YZ = (0 : HahnSeries ℤ (ZMod ℓ)) + (-1 : HahnSeries ℤ (ZMod ℓ)) * YZ
        ring
      rw [hEq.1, hEq.2, normalToMv, Polynomial.eval₂_zero, zero_add]
      have h2 : (-1 : Polynomial (ZMod ℓ)).eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) =
          -1 := by
        change (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (-1) = _
        rw [map_neg, map_one]
      rw [h2, neg_one_mul]
    · subst i
      have hne1 : (0 : ℕ) ≠ ℓ + 1 := by omega
      simp only [hne1, hi1, hi2, ↓reduceIte] at hspec
      have hEq :
          ((coeffPairY ℓ hℓ hℓ13 0).1.map φZ) = (reduceYPow (R := ZMod ℓ) (ℓ + 1)).1 ∧
          ((coeffPairY ℓ hℓ hℓ13 0).2.map φZ) =
            (reduceYPow (R := ZMod ℓ) (ℓ + 1)).2 := by
        refine normalForm_eq_of_eval_laurent_eq hXZ_lt hXZ_lead hYZ_lt hYZ_lead ?_
        rw [hspec, eval₂_reduceYPow_laurent hcurveZ (ℓ + 1)]
      rw [hEq.1, hEq.2]
    · have hne1 : i ≠ ℓ + 1 := by omega
      simp only [hne1, hi1, hi2, hi3, ↓reduceIte] at hspec
      have hEq := normalForm_eq_zero_of_eval_laurent_eq_zero hXZ_lt hXZ_lead hYZ_lt hYZ_lead hspec
      rw [hEq.1, hEq.2, normalToMv, Polynomial.eval₂_zero, zero_mul, add_zero]
  have hmap_red (n : ℕ) :
      MvPolynomial.map φZ (normalToMv (reduceYPow (R := R30) n).1 (reduceYPow (R := R30) n).2) =
        normalToMv (reduceYPow (R := ZMod ℓ) n).1 (reduceYPow (R := ZMod ℓ) n).2 := by
    rw [map_normalToMv]
    have h1 : (reduceYPow (R := R30) n).1.map φZ = (reduceYPow (R := ZMod ℓ) n).1 :=
      congrArg Prod.fst (map_reduceYPow φZ n)
    have h2 : (reduceYPow (R := R30) n).2.map φZ = (reduceYPow (R := ZMod ℓ) n).2 :=
      congrArg Prod.snd (map_reduceYPow φZ n)
    rw [h1, h2]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_map, psiY, Polynomial.coeff_add, Polynomial.coeff_add, psiY_nf,
    coeff_X_pow_add_sum, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
    coeff_kronecker_poly (by omega)]
  simp only [map_add]
  by_cases htop : i = ℓ + 1
  · subst i
    have hne1 : ℓ + 1 ≠ ℓ := by omega
    have hne2 : ℓ + 1 ≠ 0 := by omega
    simp only [↓reduceIte, hne1, hne2, map_one, map_zero, add_zero]
  · by_cases hlt : i < ℓ + 1
    · simp only [htop, ↓reduceIte, hlt, hred_coeff i hlt]
      by_cases h1 : i = ℓ
      · subst i
        have hne0 : ℓ ≠ 0 := by omega
        simp only [↓reduceIte, hne0, map_zero, add_zero, map_sub, hmap_red, map_pow,
          MvPolynomial.map_X]
        ring
      · by_cases h2 : i = 1
        · subst i
          have hne0 : (1 : ℕ) ≠ 0 := by omega
          simp only [h1, ↓reduceIte, hne0, map_zero, add_zero]
        · by_cases h3 : i = 0
          · subst i
            simp only [h1, h2, ↓reduceIte, map_zero, add_zero, map_sub, hmap_red, map_pow,
              MvPolynomial.map_X]
            ring
          · simp only [h1, h2, h3, ↓reduceIte, map_zero, add_zero]
    · have hne1 : i ≠ ℓ := by omega
      have hne2 : i ≠ 1 := by omega
      have hne3 : i ≠ 0 := by omega
      simp only [htop, hlt, hne1, hne2, hne3, ↓reduceIte, map_zero, add_zero]

private theorem specializePsi_eq_map_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    (P : Polynomial (MvPolynomial (Fin 2) R30))
    {S : Type*} [CommRing S] [CharP S ℓ] (x y : S) :
    specializePsi P (ringHomToChar ℓ hℓ hℓ13 S) x y =
      (P.map (MvPolynomial.map (ringHomToChar ℓ hℓ hℓ13 (ZMod ℓ)))).map
        (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl ℓ) S) ![x, y]) := by
  rw [specializePsi, Polynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
      ringHomToChar_eq_comp_zmod ℓ hℓ hℓ13 S]
  · intro j
    simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']

/-- Specialization of `psiX` to any commutative ring `S` of prime characteristic `ℓ ≥ 13`
equals `(T - x^ℓ)(T^ℓ - x)`. -/
theorem specializePsi_psiX_charP (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {S : Type*} [CommRing S] [CharP S ℓ] (x y : S) :
    specializePsi (psiX ℓ hℓ hℓ13) (ringHomToChar ℓ hℓ hℓ13 S) x y =
      (Polynomial.X - Polynomial.C (x ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C x) := by
  rw [specializePsi_eq_map_zmod ℓ hℓ hℓ13 (psiX ℓ hℓ hℓ13) x y,
    map_psiX_zmod ℓ hℓ hℓ13]
  simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

/-- Kronecker congruence for `psiX`: in any commutative ring `S` of prime char `ℓ ≥ 13`,
`Ψ_ℓ(t, x, y) = (t - x^ℓ)(t^ℓ - x)`. -/
theorem evalPsi_psiX_charP (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {S : Type*} [CommRing S] [CharP S ℓ] (t x y : S) :
    evalPsi (psiX ℓ hℓ hℓ13) (ringHomToChar ℓ hℓ hℓ13 S) t x y =
      (t - x ^ ℓ) * (t ^ ℓ - x) := by
  rw [evalPsi, specializePsi_psiX_charP ℓ hℓ hℓ13 x y]
  simp

/-- Specialization of `psiY` to any commutative ring `S` of prime characteristic `ℓ ≥ 13`
equals `(T - y^ℓ)(T^ℓ - y)`. -/
theorem specializePsi_psiY_charP (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {S : Type*} [CommRing S] [CharP S ℓ] (x y : S) :
    specializePsi (psiY ℓ hℓ hℓ13) (ringHomToChar ℓ hℓ hℓ13 S) x y =
      (Polynomial.X - Polynomial.C (y ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C y) := by
  rw [specializePsi_eq_map_zmod ℓ hℓ hℓ13 (psiY ℓ hℓ hℓ13) x y,
    map_psiY_zmod ℓ hℓ hℓ13]
  simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

/-- Kronecker congruence for `psiY`: in any commutative ring `S` of prime char `ℓ ≥ 13`,
`Ψ_ℓ^Y(t, x, y) = (t - y^ℓ)(t^ℓ - y)`. -/
theorem evalPsi_psiY_charP (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ13 : 13 ≤ ℓ)
    {S : Type*} [CommRing S] [CharP S ℓ] (t x y : S) :
    evalPsi (psiY ℓ hℓ hℓ13) (ringHomToChar ℓ hℓ hℓ13 S) t x y =
      (t - y ^ ℓ) * (t ^ ℓ - y) := by
  rw [evalPsi, specializePsi_psiY_charP ℓ hℓ hℓ13 x y]
  simp

end TauTrack.Heegner.Level11Kronecker
