module

public import TauTrack.Braiding.LatticeTheta
public import TauCeti.NumberTheory.Modular.SpecialLinearPresentation
public import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.Poisson.Lattice
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import all Mathlib.Tactic.IntervalCases
import all Mathlib.Tactic.Ring.Common
import Aesop.Search.Queue
import Mathlib.GroupTheory.IsPerfect
import Mathlib.Order.CompleteSublattice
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
import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.DirectSum.AddChar
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ModEq
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Regular.Pi
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Control.Lawful
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.GroupTheory.Perm.ConjAct
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteSpan
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.ZMatrix
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.Logic.Equiv.Pairwise
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.Monotone.Extension
import Mathlib.Order.Monotone.Odd
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.Probability.Independence.Integration
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.SimpleRing.DivisionRing
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.ExtrClosure
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.ExteriorPower
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Group
import TauCeti.Analysis.Complex.Fuchsian.Polygon.CuspDatum
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.Periodic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.IdealVertex.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.NormalForm
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.HorodiscChart
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Macbeath
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Neighbours
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.Complex.UpperHalfPlane.SemicircleHeight
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Poisson.Periodic
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.InnerProductSpace.StrictCauchySchwarz
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.InfiniteSum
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
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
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
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Real.Sign
import TauCeti.CategoryTheory.Groupoid.SingleObj
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Int.CongrAllPrimes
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
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Factorization.GcdSplit
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.ExactDivisor
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.Data.ZMod.Units
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.JorgensenSequence
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.QuotientGroup.ThirdIso
import TauCeti.GroupTheory.Rank
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Reverse
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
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
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.LinearAlgebra.QuadraticForm.Even
import TauCeti.LinearAlgebra.QuadraticForm.FourSquares
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Jacobian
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
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.Order.Hom.Basic
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Preorder.Finite
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import TauCeti.Topology.MetricSpace.IsometricSMul
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all TauCeti.NumberTheory.Modular.Generators

/-!
# The metaplectic group `Mp₂(ℤ)` and its Weil representations (S76)

TauCeti presents `SL(2, ℤ)` as `⟨s, r | s⁴, s² = r³⟩` with `s = S` and `r = R = S T`
(`TauCeti.ModularGroup.slPresentation`). Relaxing `s⁴ = 1` to `s⁸ = 1` gives the **metaplectic
group** `Mp₂(ℤ) = ⟨s, r | s⁸, s² = r³⟩`: the double cover of `SL(2, ℤ)` on which theta series of
odd rank, and the Weil representations of odd signature, live.

* `Mp2Z`, `s`, `r`, `t = s⁻¹ r`; `lift`, `hom_ext`: the universal property.
* `toSL`: the projection to `SL(2, ℤ)` (`s ↦ S`, `r ↦ R`, `t ↦ T`), surjective.
* `toSL_eq_one_iff`: **its kernel is `{1, s⁴}`**. The element `s²` is central, and TauCeti's
  presentation of `SL(2, ℤ)` inverts the projection modulo `⟨s⁴⟩`.
* `etaChar`: the character `s ↦ e(−1/8)`, `r ↦ e(−1/12)`, `t ↦ e(1/24)` of Dedekind's `η`.
  It sends `s⁴` to `−1`, so `s⁴ ≠ 1` (`s_pow_four_ne_one`): `Mp₂(ℤ) → SL(2, ℤ)` is a double
  cover, and it has no section (`not_exists_section`).
* `weilRep A hA`: **the Weil representation of `Mp₂(ℤ)`** on `ℂ[A]` for a nondegenerate finite
  quadratic module `A` with Gauss-sum invariant `σ ∈ ℤ/8`: `s ↦ e(−σ/8) S`, `t ↦ T`. The
  relations are `S² = C` and `(ST)³ = e(σ/8) C` (TauCeti).
* `weilRep_s_pow_four`: `s⁴ ↦ e(−σ/2) = (−1)^σ`; `exists_weilRep_eq_comp_toSL_iff`: **the
  Weil representation factors through `SL(2, ℤ)` exactly when `4σ = 0`**, that is, when `σ` is
  even. The semion (`σ = 1`) and every even lattice of odd rank are genuinely metaplectic.
* `exists_eq_etaChar_pow`, `etaChar_pow_eq_one_iff`: **every character of `Mp₂(ℤ)` is a power
  of the eta character, which has order `24`**. In a commutative image `s = t⁻³` and `t²⁴ = 1`.

**The weight-`k/2` action.** With the principal square root `√τ`, the operators
`(F ∣ s)(τ) = (√τ)^{−k} ρ(s)⁻¹ F(−1/τ)` and `(F ∣ r)(τ) = (√(τ+1))^{−k} ρ(r)⁻¹ F(Rτ)` satisfy the
relations of `Mp₂(ℤ)` (`slashS_pow_eight`, `slashS_sq_eq_slashR_cube`), because
`√τ √(−1/τ) = i` and `√(τ+1) √(Rτ+1) √(R²τ+1) = i` (`halfPow_mul_halfPow_S`,
`halfPow_R_three`): products of first-quadrant numbers squaring to `−1`. So `mslash k ρ` is a
right action of `Mp₂(ℤ)` on functions `ℍ → V`, and invariance under `s` and `r` is invariance under
the whole group (`mslash_eq_self`).

**Theta series of every rank.**
* `thetaCoset_S_smul_cpow`, `thetaVec_S_smul_cpow`: the inversion law in every rank `n`,
  `Θ_L(−1/τ) = (−iτ)^{n/2} S Θ_L(τ)`, from Poisson summation and the Gaussian's Fourier transform
  in every dimension (TauCeti); `neg_I_mul_cpow`: `(−iτ)^{n/2} = e(−n/8)(√τ)^n`.
* `gaussSign_latticeModule`: the Gauss-sum invariant of an even lattice in Euclidean space is its
  rank mod `8` (TauCeti's signature formula).
* `thetaVec_mslash`: **the theta vector of an even lattice of rank `n` is invariant under the
  weight-`n/2` action of `Mp₂(ℤ)` with its Weil representation**; for odd `n`,
  `weilRep_latticeModule_s_pow_four`: `s⁴` acts by `−1`.
-/

@[expose] public section

namespace TauTrack.Braiding.Metaplectic

open TauTrack.Braiding.WeilOwn
open TauCeti Complex Module
open scoped MatrixGroups Real UpperHalfPlane

/-! ### The group -/

/-- The relators `s⁸` and `s² r⁻³` of `Mp₂(ℤ)`, with `s = of 0` and `r = of 1`. -/
def mpRelators : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 8, FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹}

/-- **The metaplectic group** `Mp₂(ℤ) = ⟨s, r | s⁸, s² = r³⟩`. -/
abbrev Mp2Z : Type := PresentedGroup mpRelators

/-- The generator `s`, lifting `S = (0 −1; 1 0)`. -/
def s : Mp2Z := PresentedGroup.of 0

/-- The generator `r`, lifting `R = S T = (0 −1; 1 1)`. -/
def r : Mp2Z := PresentedGroup.of 1

/-- The lift `t = s⁻¹ r` of `T = (1 1; 0 1)`. -/
def t : Mp2Z := s⁻¹ * r

theorem s_pow_eight : s ^ 8 = 1 := by
  rw [s, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl rfl)

theorem s_sq : s ^ 2 = r ^ 3 := by
  rw [s, r, PresentedGroup.of, PresentedGroup.of, ← map_pow, ← map_pow]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr rfl)

theorem r_eq_s_mul_t : r = s * t := by rw [t, mul_inv_cancel_left]

section Lift

variable {G : Type*} [Group G]

/-- **The universal property of `Mp₂(ℤ)`**: elements with `a⁸ = 1` and `a² = b³` define a
homomorphism sending `s ↦ a`, `r ↦ b`. -/
def lift (a b : G) (h8 : a ^ 8 = 1) (h : a ^ 2 = b ^ 3) : Mp2Z →* G :=
  PresentedGroup.toGroup (f := ![a, b]) <| by
    rintro _ (rfl | rfl) <;> simp [h8, h]

variable (a b : G) (h8 : a ^ 8 = 1) (h : a ^ 2 = b ^ 3)

@[simp] theorem lift_s : lift a b h8 h s = a := PresentedGroup.toGroup.of _

@[simp] theorem lift_r : lift a b h8 h r = b := PresentedGroup.toGroup.of _

theorem lift_t : lift a b h8 h t = a⁻¹ * b := by simp [t]

omit a b h8 h in
theorem hom_ext {φ ψ : Mp2Z →* G} (hs : φ s = ψ s) (hr : φ r = ψ r) : φ = ψ :=
  PresentedGroup.ext fun i ↦ by fin_cases i; exacts [hs, hr]

end Lift

section LiftMonoid

variable {M : Type*} [Monoid M] {a b : M}

/-- `a` is a unit when `a⁸ = 1`. -/
def unitS (h8 : a ^ 8 = 1) : Mˣ where
  val := a
  inv := a ^ 7
  val_inv := by rw [← pow_succ', h8]
  inv_val := by rw [← pow_succ, h8]

/-- `b` is a unit when `a⁸ = 1` and `a² = b³`, with inverse `b² a⁶`. -/
def unitR (h8 : a ^ 8 = 1) (h : a ^ 2 = b ^ 3) : Mˣ where
  val := b
  inv := b ^ 2 * a ^ 6
  val_inv := by
    rw [← mul_assoc, ← pow_succ', ← h, ← pow_add, h8]
  inv_val := by
    rw [show a ^ 6 = (a ^ 2) ^ 3 by rw [← pow_mul], h, ← pow_mul, mul_assoc, ← pow_succ,
      ← pow_add, show 2 + (3 * 3 + 1) = 3 * 4 from rfl, pow_mul, ← h, ← pow_mul, h8]

/-- The universal property into a monoid: `a⁸ = 1` and `a² = b³` give `Mp₂(ℤ) →* Mˣ`. -/
def liftMonoid (h8 : a ^ 8 = 1) (h : a ^ 2 = b ^ 3) : Mp2Z →* Mˣ :=
  lift (unitS h8) (unitR h8 h) (Units.ext (by simpa [unitS] using h8))
    (Units.ext (by simpa [unitS, unitR] using h))

variable (h8 : a ^ 8 = 1) (h : a ^ 2 = b ^ 3)

@[simp] theorem liftMonoid_s : (liftMonoid h8 h s : M) = a := by simp [liftMonoid, unitS]

@[simp] theorem liftMonoid_r : (liftMonoid h8 h r : M) = b := by simp [liftMonoid, unitR]

end LiftMonoid

/-! ### The projection to `SL(2, ℤ)` and its kernel -/

open TauCeti.ModularGroup _root_.ModularGroup in
/-- **The projection `Mp₂(ℤ) → SL(2, ℤ)`**, `s ↦ S`, `r ↦ R = S T`. -/
def toSL : Mp2Z →* SL(2, ℤ) :=
  lift S R (by rw [show 8 = 4 * 2 from rfl, pow_mul, S_pow_four, one_pow])
    (by rw [sq, S_mul_S_eq, R_pow_three])

open TauCeti.ModularGroup _root_.ModularGroup in
@[simp] theorem toSL_s : toSL s = S := lift_s ..

open TauCeti.ModularGroup _root_.ModularGroup in
@[simp] theorem toSL_r : toSL r = R := lift_r ..

open TauCeti.ModularGroup _root_.ModularGroup in
@[simp] theorem toSL_t : toSL t = T := by
  rw [t, map_mul, map_inv, toSL_s, toSL_r, R, inv_mul_cancel_left]

open _root_.ModularGroup in
theorem toSL_surjective : Function.Surjective toSL := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  rintro _ (rfl | rfl)
  exacts [⟨s, toSL_s⟩, ⟨t, toSL_t⟩]

/-- `s²` is central in `Mp₂(ℤ)`: it is `r³`. -/
theorem s_sq_mem_center : s ^ 2 ∈ Subgroup.center Mp2Z := by
  rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← PresentedGroup.closure_range_of,
    Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact Commute.self_pow _ 2
  · change PresentedGroup.of 1 * s ^ 2 = s ^ 2 * PresentedGroup.of 1
    rw [s_sq]
    exact (Commute.self_pow _ 3).eq

theorem s_pow_four_mem_center : s ^ 4 ∈ Subgroup.center Mp2Z := by
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  exact Subgroup.pow_mem _ s_sq_mem_center 2

/-- The subgroup `⟨s⁴⟩ = {1, s⁴}`. -/
abbrev kerSubgroup : Subgroup Mp2Z := Subgroup.zpowers (s ^ 4)

instance : kerSubgroup.Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 s_pow_four_mem_center)

theorem mem_kerSubgroup_iff {g : Mp2Z} : g ∈ kerSubgroup ↔ g = 1 ∨ g = s ^ 4 := by
  have h2 : (s ^ 4) ^ 2 = 1 := by rw [← pow_mul, s_pow_eight]
  constructor
  · rintro ⟨k, rfl⟩
    simp only
    rw [zpow_eq_zpow_emod' k h2]
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  · rintro (rfl | rfl)
    exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _]

open TauCeti.ModularGroup _root_.ModularGroup in
/-- **The kernel of `Mp₂(ℤ) → SL(2, ℤ)` is `{1, s⁴}`.** Modulo `⟨s⁴⟩` the generators satisfy
the relations of TauCeti's presentation of `SL(2, ℤ)`, which gives an inverse of the projection
there. -/
theorem toSL_eq_one_iff {g : Mp2Z} : toSL g = 1 ↔ g = 1 ∨ g = s ^ 4 := by
  rw [← mem_kerSubgroup_iff]
  constructor
  · intro hg
    let p := QuotientGroup.mk' kerSubgroup
    have h4 : p s ^ 4 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers _
    have h : p s ^ 2 = p r ^ 3 := by rw [← map_pow, ← map_pow, s_sq]
    have hπ : (slLift (p s) (p r) h4 h).comp toSL = p :=
      hom_ext (by simp) (by simp)
    have := congrArg (· g) hπ
    simp only [MonoidHom.coe_comp, Function.comp_apply, hg, map_one] at this
    exact (QuotientGroup.eq_one_iff g).mp this.symm
  · rintro ⟨k, rfl⟩
    rw [map_zpow, map_pow, toSL_s, S_pow_four, one_zpow]

/-! ### The eta character and the double cover -/

/-- `e(x) = exp(2πix)` as a unit. -/
noncomputable def eUnit (x : ℝ) : ℂˣ := Units.mk0 (cexp (2 * π * I * x)) (Complex.exp_ne_zero _)

theorem eUnit_pow (x : ℝ) (n : ℕ) : eUnit x ^ n = eUnit (n * x) := by
  ext
  simp only [eUnit, Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem eUnit_int (n : ℤ) : eUnit n = 1 := by
  ext
  simp only [eUnit, Units.val_mk0, Units.val_one]
  rw [show 2 * π * I * (n : ℝ) = n * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- **The character of Dedekind's `η`**: `s ↦ e(−1/8)`, `r ↦ e(−1/12)`. It sends `t = s⁻¹ r`
to `e(1/24)`: `η(τ + 1) = e(1/24) η(τ)` and `η(−1/τ) = √(−iτ) η(τ) = e(−1/8) √τ η(τ)`. -/
noncomputable def etaChar : Mp2Z →* ℂˣ :=
  lift (eUnit (-1 / 8)) (eUnit (-1 / 12))
    (by rw [eUnit_pow, show ((8 : ℕ) : ℝ) * (-1 / 8) = ((-1 : ℤ) : ℝ) by norm_num, eUnit_int])
    (by rw [eUnit_pow, eUnit_pow]; norm_num)

theorem etaChar_t : etaChar t = eUnit (1 / 24) := by
  rw [etaChar, lift_t]
  ext
  simp only [eUnit, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, ← Complex.exp_neg,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem etaChar_s_pow_four : etaChar (s ^ 4) = -1 := by
  rw [map_pow, etaChar, lift_s, eUnit_pow]
  ext
  simp only [eUnit, Units.val_mk0, Units.val_neg, Units.val_one]
  rw [show 2 * π * I * ((((4 : ℕ) : ℝ) * (-1 / 8) : ℝ) : ℂ) = -(π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- **`s⁴ ≠ 1`**: the kernel of `Mp₂(ℤ) → SL(2, ℤ)` has two elements. -/
theorem s_pow_four_ne_one : s ^ 4 ≠ 1 := by
  intro h
  have := etaChar_s_pow_four
  rw [h, map_one] at this
  have h' := congrArg Units.val this
  norm_num at h'

open _root_.ModularGroup TauCeti.ModularGroup in
/-- **`Mp₂(ℤ) → SL(2, ℤ)` has no section**: a lift of `S` is `s` or `s⁵`, and both have
order `8`, while `S⁴ = 1`. -/
theorem not_exists_section : ¬ ∃ σ : SL(2, ℤ) →* Mp2Z, toSL.comp σ = MonoidHom.id _ := by
  rintro ⟨σ, hσ⟩
  have hS : toSL (s⁻¹ * σ S) = 1 := by
    rw [map_mul, map_inv, toSL_s, ← MonoidHom.comp_apply, hσ, MonoidHom.id_apply,
      inv_mul_cancel]
  have h4 : σ S ^ 4 = 1 := by rw [← map_pow, S_pow_four, map_one]
  rcases toSL_eq_one_iff.mp hS with h | h
  · rw [inv_mul_eq_one] at h
    exact s_pow_four_ne_one (h ▸ h4)
  · rw [inv_mul_eq_iff_eq_mul] at h
    rw [h, ← pow_succ', ← pow_mul,
      show 5 * 4 = 8 * 2 + 4 from rfl, pow_add, pow_mul, s_pow_eight, one_pow, one_mul] at h4
    exact s_pow_four_ne_one h4

/-! ### Characters: the `24` of `η` -/

section Characters

variable {G : Type*} [CommGroup G] (χ : Mp2Z →* G)

/-- In a commutative image, `s ↦ (χ t)⁻³`: from `s² = r³ = (s t)³`. -/
theorem char_s : χ s = (χ t ^ 3)⁻¹ := by
  have h : χ s ^ 2 = χ s ^ 3 * χ t ^ 3 := by
    rw [← map_pow, s_sq, map_pow, r_eq_s_mul_t, map_mul, mul_pow]
  rw [eq_inv_iff_mul_eq_one]
  refine mul_left_cancel (a := χ s ^ 2) ?_
  rw [← mul_assoc, ← pow_succ, mul_one, h]

/-- **In a commutative image, `t` has order dividing `24`**: `s⁸ = 1` and `s = t⁻³`. -/
theorem char_t_pow_twentyFour : χ t ^ 24 = 1 := by
  have h : χ s ^ 8 = 1 := by rw [← map_pow, s_pow_eight, map_one]
  rwa [char_s, inv_pow, inv_eq_one, ← pow_mul] at h

/-- A character of `Mp₂(ℤ)` is determined by its value at `t`. -/
theorem char_ext {χ ψ : Mp2Z →* G} (h : χ t = ψ t) : χ = ψ :=
  hom_ext (by rw [char_s, char_s, h])
    (by rw [r_eq_s_mul_t, map_mul, map_mul, char_s, char_s, h])

theorem etaChar_t_val : (etaChar t : ℂ) = cexp (2 * π * I / (24 : ℕ)) := by
  rw [etaChar_t, eUnit, Units.val_mk0]
  congr 1
  push_cast
  ring

theorem isPrimitiveRoot_etaChar_t : IsPrimitiveRoot (etaChar t : ℂ) 24 := by
  rw [etaChar_t_val]
  exact Complex.isPrimitiveRoot_exp 24 (by norm_num)

/-- **Every character of `Mp₂(ℤ)` is a power of the eta character**: `χ = χ_η^k`, `k < 24`. -/
theorem exists_eq_etaChar_pow (χ : Mp2Z →* ℂˣ) : ∃ k < 24, χ = etaChar ^ k := by
  have h24 : (χ t : ℂ) ^ 24 = 1 := by
    rw [← Units.val_pow_eq_pow_val, char_t_pow_twentyFour, Units.val_one]
  obtain ⟨k, hk, hkχ⟩ := isPrimitiveRoot_etaChar_t.eq_pow_of_pow_eq_one h24
  refine ⟨k, hk, char_ext (Units.ext ?_)⟩
  rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, hkχ]

/-- **The eta character has order `24`**: `χ_η^k = 1` exactly when `24 ∣ k`. So the characters
of `Mp₂(ℤ)` form a cyclic group of order `24`, generated by that of `η`. -/
theorem etaChar_pow_eq_one_iff (k : ℕ) : etaChar ^ k = 1 ↔ 24 ∣ k := by
  rw [← isPrimitiveRoot_etaChar_t.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have := congrArg (fun φ : Mp2Z →* ℂˣ ↦ (φ t : ℂ)) h
    simpa [MonoidHom.pow_apply, Units.val_pow_eq_pow_val] using this
  · intro h
    exact char_ext (Units.ext (by
      rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, h, MonoidHom.one_apply, Units.val_one]))

end Characters

/-! ### The Weil representation of `Mp₂(ℤ)` -/

section Weil

variable (A : FiniteQuadraticModule) (hA : A.IsNondegenerate)

/-- The phase `e(σ/8)` of `A`, with `σ ∈ ℤ/8` its Gauss-sum invariant. -/
noncomputable def phase : ℂ := expCircle (ZMod.toRatAddCircle 8 A.gaussSign)

theorem phase_pow (n : ℕ) : phase A ^ n = expCircle (ZMod.toRatAddCircle 8 (n • A.gaussSign)) := by
  rw [phase, map_nsmul, AddChar.map_nsmul_eq_pow]

theorem phase_pow_eight : phase A ^ 8 = 1 := by
  rw [phase_pow, show (8 : ℕ) • A.gaussSign = 0 by
    rw [nsmul_eq_mul]; exact (show ((8 : ℕ) : ZMod 8) = 0 from rfl) ▸ zero_mul _,
    map_zero, AddChar.map_zero_eq_one]

theorem phase_ne_zero : phase A ≠ 0 := by
  intro h
  have := phase_pow_eight A
  rw [h, zero_pow (by norm_num)] at this
  exact zero_ne_one this

/-- The image of `s`: `e(−σ/8) S`. -/
noncomputable def weilSMp : Module.End ℂ (A → ℂ) := (phase A)⁻¹ • weilS A

include hA in
theorem weilS_mul_weilS : weilS A * weilS A = chargeConj A := weilS_comp_weilS hA

include hA in
theorem weilSMp_sq : weilSMp A ^ 2 = (phase A ^ 2)⁻¹ • chargeConj A := by
  rw [weilSMp, sq, smul_mul_smul_comm, weilS_mul_weilS A hA, ← mul_inv, ← sq]

theorem chargeConj_sq : chargeConj A ^ 2 = 1 := by
  rw [sq]
  exact chargeConj_comp_chargeConj A

include hA in
theorem weilSMp_pow_eight : weilSMp A ^ 8 = 1 := by
  rw [show 8 = 2 * 4 from rfl, pow_mul, weilSMp_sq A hA, smul_pow, inv_pow, ← pow_mul,
    show 2 * 4 = 8 from rfl, phase_pow_eight, inv_one, one_smul,
    show 4 = 2 * 2 from rfl, pow_mul, chargeConj_sq, one_pow]

include hA in
theorem weilSMp_mul_weilT_pow_three :
    (weilSMp A * weilT A) ^ 3 = weilSMp A ^ 2 := by
  rw [weilSMp_sq A hA, weilSMp, smul_mul_assoc, smul_pow, weilS_mul_weilT_pow_three hA, ← phase,
    smul_smul]
  congr 1
  have h := phase_ne_zero A
  field_simp

/-- **The Weil representation of `Mp₂(ℤ)`** on `ℂ[A]`: `s ↦ e(−σ/8) S`, `r ↦ e(−σ/8) S T`. -/
noncomputable def weilRep : Mp2Z →* (Module.End ℂ (A → ℂ))ˣ :=
  liftMonoid (weilSMp_pow_eight A hA) (weilSMp_mul_weilT_pow_three A hA).symm

@[simp] theorem weilRep_s : (weilRep A hA s : Module.End ℂ (A → ℂ)) = weilSMp A :=
  liftMonoid_s ..

@[simp] theorem weilRep_r : (weilRep A hA r : Module.End ℂ (A → ℂ)) = weilSMp A * weilT A :=
  liftMonoid_r ..

/-- **`t ↦ T`.** -/
@[simp] theorem weilRep_t : (weilRep A hA t : Module.End ℂ (A → ℂ)) = weilT A := by
  have h : (weilRep A hA r : Module.End ℂ (A → ℂ)) =
      (weilRep A hA s : Module.End ℂ (A → ℂ)) * (weilRep A hA t : Module.End ℂ (A → ℂ)) := by
    rw [← Units.val_mul, ← map_mul, ← r_eq_s_mul_t]
  rw [weilRep_r, ← weilRep_s A hA] at h
  exact (IsUnit.mul_left_cancel (Units.isUnit _) h).symm

/-- **`s⁴ ↦ e(−σ/2) = (−1)^σ`.** -/
theorem weilRep_s_pow_four :
    (weilRep A hA (s ^ 4) : Module.End ℂ (A → ℂ)) = (phase A ^ 4)⁻¹ • 1 := by
  rw [map_pow, Units.val_pow_eq_pow_val, weilRep_s, show 4 = 2 * 2 from rfl,
    pow_mul, weilSMp_sq A hA, smul_pow, chargeConj_sq, inv_pow, ← pow_mul]

theorem phase_pow_four_eq_one_iff : phase A ^ 4 = 1 ↔ 4 * A.gaussSign = 0 := by
  rw [phase_pow, expCircle_eq_one_iff, ← map_zero (ZMod.toRatAddCircle 8),
    (ZMod.toRatAddCircle_injective 8).eq_iff, nsmul_eq_mul]
  norm_cast

/-- **The Weil representation factors through `SL(2, ℤ)` exactly when `4σ = 0`.** -/
theorem exists_weilRep_eq_comp_toSL_iff [Nonempty A] :
    (∃ ρ : SL(2, ℤ) →* (Module.End ℂ (A → ℂ))ˣ, weilRep A hA = ρ.comp toSL) ↔
      4 * A.gaussSign = 0 := by
  rw [← phase_pow_four_eq_one_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    have h := congrArg Units.val (DFunLike.congr_fun hρ (s ^ 4))
    rw [MonoidHom.comp_apply, map_pow toSL, toSL_s, TauCeti.ModularGroup.S_pow_four, map_one,
      Units.val_one, weilRep_s_pow_four] at h
    have h1 := congrArg (fun f : Module.End ℂ (A → ℂ) ↦ f (fun _ ↦ 1) (Classical.arbitrary A)) h
    simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
      mul_one] at h1
    exact inv_eq_one.mp h1
  · intro h
    have h4 : weilRep A hA s ^ 4 = 1 := by
      ext1
      rw [← map_pow, weilRep_s_pow_four, h, inv_one, one_smul, Units.val_one]
    have h23 : weilRep A hA s ^ 2 = weilRep A hA r ^ 3 := by rw [← map_pow, ← map_pow, s_sq]
    exact ⟨TauCeti.ModularGroup.slLift _ _ h4 h23, hom_ext (by simp) (by simp)⟩

end Weil

/-! ### Square roots on the upper half-plane -/

section HalfPow

open UpperHalfPlane (modular_S_smul modular_T_smul coe_vadd)

/-- The principal square root `√z = z^{1/2}`. -/
noncomputable abbrev halfPow (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

theorem halfPow_sq (z : ℂ) : halfPow z ^ 2 = z := by
  rw [halfPow, ← cpow_nat_mul]
  norm_num

theorem arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < π :=
  ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr hz.le)
    (fun h ↦ by rw [eq_comm, arg_eq_zero_iff] at h; linarith [h.2]),
    arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

/-- On the upper half-plane, `√z` lies in the open first quadrant. -/
theorem halfPow_re_pos_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (halfPow z).re ∧ 0 < (halfPow z).im := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  obtain ⟨h0, hπ⟩ := arg_pos_of_im_pos hz
  have him : (log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    simp [log_im, div_eq_mul_inv]
  rw [halfPow, cpow_def_of_ne_zero hz0, exp_re, exp_im, him]
  refine ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
    mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩

theorem halfPow_ne_zero {z : ℂ} (hz : 0 < z.im) : halfPow z ≠ 0 := fun h ↦ by
  have := (halfPow_re_pos_im_pos hz).1
  rw [h, zero_re] at this
  exact lt_irrefl 0 this

/-- A square root of `−1` in the upper half-plane is `i`. -/
theorem eq_I_of_sq_eq_neg_one {w : ℂ} (hw : w ^ 2 = -1) (him : 0 < w.im) : w = I := by
  have h : (w - I) * (w + I) = 0 := by linear_combination hw - I_sq
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · rw [add_eq_zero_iff_eq_neg.mp h] at him
    simp at him
    linarith

theorem im_mul_pos {a b : ℂ} (ha : 0 < a.re ∧ 0 < a.im) (hb : 0 < b.re ∧ 0 < b.im) :
    0 < (a * b).im := by
  rw [mul_im]
  nlinarith [mul_pos ha.1 hb.2, mul_pos ha.2 hb.1]

/-- Two first-quadrant numbers whose squares multiply to `−1` multiply to `i`. -/
theorem mul_eq_I_of_two {a b : ℂ} (ha : 0 < a.re ∧ 0 < a.im) (hb : 0 < b.re ∧ 0 < b.im)
    (h : a ^ 2 * b ^ 2 = -1) : a * b = I :=
  eq_I_of_sq_eq_neg_one (by rw [mul_pow, h]) (im_mul_pos ha hb)

/-- A number in the upper half-plane times a first-quadrant number is never `−i`. -/
theorem mul_ne_neg_I {p c : ℂ} (hp : 0 < p.im) (hc : 0 < c.re ∧ 0 < c.im) : p * c ≠ -I := by
  intro he
  have h1 := congrArg re he
  have h2 := congrArg im he
  simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, neg_zero] at h1 h2
  have hpre : 0 < p.re := by nlinarith [mul_pos hp hc.2]
  nlinarith [mul_pos hpre hc.2, mul_pos hp hc.1]

/-- Three first-quadrant numbers whose squares multiply to `−1` multiply to `i`: the product is
`±i`, and `−i` would need the first two to multiply into the lower half-plane. -/
theorem mul_eq_I_of_three {a b c : ℂ} (ha : 0 < a.re ∧ 0 < a.im) (hb : 0 < b.re ∧ 0 < b.im)
    (hc : 0 < c.re ∧ 0 < c.im) (h : a ^ 2 * b ^ 2 * c ^ 2 = -1) : a * b * c = I := by
  have hsq : (a * b * c) ^ 2 = -1 := by rw [mul_pow, mul_pow, h]
  have hpm : (a * b * c - I) * (a * b * c + I) = 0 := by linear_combination hsq - I_sq
  rcases mul_eq_zero.mp hpm with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (add_eq_zero_iff_eq_neg.mp h') (mul_ne_neg_I (im_mul_pos ha hb) hc)

theorem coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
  rw [modular_S_smul]
  simp [inv_neg]

open TauCeti.ModularGroup in
theorem coe_R_smul (τ : ℍ) : ((R • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [R, mul_smul, coe_S_smul, modular_T_smul, coe_vadd]
  push_cast
  ring

/-- **The automorphy factors of `s`**: `√τ · √(−1/τ) = i`. -/
theorem halfPow_mul_halfPow_S (τ : ℍ) :
    halfPow τ * halfPow ((ModularGroup.S • τ : ℍ) : ℂ) = I :=
  mul_eq_I_of_two (halfPow_re_pos_im_pos τ.im_pos)
    (halfPow_re_pos_im_pos (ModularGroup.S • τ).im_pos) (by
      rw [halfPow_sq, halfPow_sq, coe_S_smul]
      field_simp [τ.ne_zero])

theorem im_add_one_pos (τ : ℍ) : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos

open TauCeti.ModularGroup in
/-- **The automorphy factors of `r`**: `√(τ + 1) · √(Rτ + 1) · √(R²τ + 1) = i`. -/
theorem halfPow_R_three (τ : ℍ) :
    halfPow ((τ : ℂ) + 1) * halfPow ((R • τ : ℍ) + 1) * halfPow ((R • R • τ : ℍ) + 1) = I := by
  refine mul_eq_I_of_three (halfPow_re_pos_im_pos (im_add_one_pos τ))
    (halfPow_re_pos_im_pos (im_add_one_pos _)) (halfPow_re_pos_im_pos (im_add_one_pos _)) ?_
  rw [halfPow_sq, halfPow_sq, halfPow_sq, coe_R_smul (R • τ), coe_R_smul τ]
  have h1 : (τ : ℂ) + 1 ≠ 0 := fun h ↦ by have := im_add_one_pos τ; rw [h] at this; simp at this
  have h2 : -((τ : ℂ) + 1)⁻¹ + 1 ≠ 0 := by
    rw [neg_add_eq_sub, sub_ne_zero, ne_eq, eq_comm, inv_eq_one]
    intro h
    have := τ.ne_zero
    apply this
    linear_combination h
  have h0 := τ.ne_zero
  field_simp
  rw [show (-1 : ℂ) + ((τ : ℂ) + 1) = τ by ring]
  field_simp
  ring

end HalfPow

/-! ### The metaplectic slash action of weight `k/2` -/

section Slash

open ModularGroup (SL_neg_smul)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (k : ℕ)

/-- The operator `F ↦ (τ ↦ (j τ)^{−k} φ(F(g τ)))` on functions `ℍ → V`. -/
noncomputable def slashGen (j : ℍ → ℂ) (g : SL(2, ℤ)) (φ : Module.End ℂ V) :
    Module.End ℂ (ℍ → V) where
  toFun F τ := ((j τ) ^ k)⁻¹ • φ (F (g • τ))
  map_add' F G := by funext τ; simp [smul_add]
  map_smul' c F := by funext τ; simp [smul_comm c]

/-- The pointwise operator `F ↦ (τ ↦ c φ(F τ))`. -/
noncomputable def ptw (c : ℂ) (φ : Module.End ℂ V) : Module.End ℂ (ℍ → V) where
  toFun F τ := c • φ (F τ)
  map_add' F G := by funext τ; simp [smul_add]
  map_smul' c' F := by funext τ; simp [smul_comm c']

theorem ptw_mul (c c' : ℂ) (φ φ' : Module.End ℂ V) :
    (ptw c φ : Module.End ℂ (ℍ → V)) * ptw c' φ' = ptw (c * c') (φ * φ') := by
  ext F τ : 2
  simp [ptw, smul_smul]

theorem ptw_pow (c : ℂ) (φ : Module.End ℂ V) (n : ℕ) :
    (ptw c φ : Module.End ℂ (ℍ → V)) ^ n = ptw (c ^ n) (φ ^ n) := by
  induction n with
  | zero => ext F τ : 2; simp [ptw]
  | succ n ih => rw [pow_succ, ih, ptw_mul, ← pow_succ, ← pow_succ]

theorem ptw_one_one : (ptw 1 1 : Module.End ℂ (ℍ → V)) = 1 := by
  ext F τ : 2; simp [ptw]

variable (ρ : Mp2Z →* (Module.End ℂ V)ˣ)

/-- **The slash by `s` in weight `k/2`**: `(F ∣ s)(τ) = (√τ)^{−k} ρ(s)⁻¹ F(−1/τ)`. -/
noncomputable def slashS : Module.End ℂ (ℍ → V) :=
  slashGen k (fun τ ↦ halfPow τ) ModularGroup.S ↑(ρ s)⁻¹

open TauCeti.ModularGroup in
/-- **The slash by `r` in weight `k/2`**: `(F ∣ r)(τ) = (√(τ+1))^{−k} ρ(r)⁻¹ F(Rτ)`. -/
noncomputable def slashR : Module.End ℂ (ℍ → V) :=
  slashGen k (fun τ ↦ halfPow ((τ : ℂ) + 1)) R ↑(ρ r)⁻¹

theorem slashS_sq : slashS k ρ ^ 2 = ptw ((I ^ k)⁻¹) ↑(ρ (s ^ 2))⁻¹ := by
  ext F τ : 2
  have hSS : ModularGroup.S • ModularGroup.S • τ = τ := by
    rw [← mul_smul, ModularGroup.S_mul_S_eq, SL_neg_smul, one_smul]
  simp only [sq, mul_apply_eq_comp, slashS, slashGen, LinearMap.coe_mk, AddHom.coe_mk, ptw,
    map_smul]
  rw [hSS]
  simp only [smul_smul, ← halfPow_mul_halfPow_S τ, mul_pow, mul_inv]
  congr 1
  simp [mul_inv_rev, Units.val_mul]

open TauCeti.ModularGroup in
theorem slashR_cube : slashR k ρ ^ 3 = ptw ((I ^ k)⁻¹) ↑(ρ (r ^ 3))⁻¹ := by
  ext F τ : 2
  have hRRR : R • R • R • τ = τ := by
    rw [← mul_smul, ← mul_smul, ← pow_three', R_pow_three, SL_neg_smul, one_smul]
  simp only [pow_three, mul_apply_eq_comp, slashR, slashGen, LinearMap.coe_mk, AddHom.coe_mk,
    ptw, map_smul]
  rw [hRRR]
  simp only [smul_smul, ← halfPow_R_three τ, mul_pow, mul_inv]
  congr 1
  · ring
  · simp [mul_inv_rev, Units.val_mul, mul_assoc]

theorem slashS_pow_eight : slashS k ρ ^ 8 = 1 := by
  rw [show 8 = 2 * 4 from rfl, pow_mul, slashS_sq, ptw_pow]
  have h1 : ((I ^ k)⁻¹ : ℂ) ^ 4 = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, I_pow_four, one_pow, inv_one]
  have h2 : ((↑(ρ (s ^ 2))⁻¹ : Module.End ℂ V)) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_inv, ← map_pow, inv_pow, ← pow_mul,
      show 2 * 4 = 8 from rfl, s_pow_eight, inv_one, map_one, Units.val_one]
  rw [h1, h2, ptw_one_one]

theorem slashS_sq_eq_slashR_cube : slashS k ρ ^ 2 = slashR k ρ ^ 3 := by
  rw [slashS_sq, slashR_cube, s_sq]

/-- **The metaplectic slash action of weight `k/2`**: `Mp₂(ℤ)` acts on the right on functions
`ℍ → V`, through the opposite monoid. -/
noncomputable def slashRep : Mp2Z →* (Module.End ℂ (ℍ → V))ᵐᵒᵖˣ :=
  liftMonoid (a := MulOpposite.op (slashS k ρ)) (b := MulOpposite.op (slashR k ρ))
    (by rw [← MulOpposite.op_pow, slashS_pow_eight, MulOpposite.op_one])
    (by rw [← MulOpposite.op_pow, ← MulOpposite.op_pow, slashS_sq_eq_slashR_cube])

/-- `F ∣[k/2, ρ] g`. -/
noncomputable def mslash (g : Mp2Z) (F : ℍ → V) : ℍ → V :=
  ((slashRep k ρ g : (Module.End ℂ (ℍ → V))ᵐᵒᵖ).unop F)

theorem mslash_mul (g h : Mp2Z) (F : ℍ → V) :
    mslash k ρ (g * h) F = mslash k ρ h (mslash k ρ g F) := by
  simp [mslash, Units.val_mul]

theorem mslash_one (F : ℍ → V) : mslash k ρ 1 F = F := by simp [mslash]

theorem mslash_s (F : ℍ → V) : mslash k ρ s F = slashS k ρ F := by
  simp [mslash, slashRep]

theorem mslash_r (F : ℍ → V) : mslash k ρ r F = slashR k ρ F := by
  simp [mslash, slashRep]

/-- **Invariance under `s` and `r` is invariance under all of `Mp₂(ℤ)`.** -/
theorem mslash_eq_self {F : ℍ → V} (hs : slashS k ρ F = F) (hr : slashR k ρ F = F)
    (g : Mp2Z) : mslash k ρ g F = F := by
  let H : Subgroup Mp2Z :=
    { carrier := {g | mslash k ρ g F = F}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mslash_mul, ha, hb]
      one_mem' := mslash_one k ρ F
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        conv_lhs => rw [← ha]
        rw [← mslash_mul, mul_inv_cancel, mslash_one] }
  have hH : H = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (mslash_s k ρ F).trans hs
    · exact (mslash_r k ρ F).trans hr
  exact (hH ▸ Subgroup.mem_top g : g ∈ H)

end Slash

/-! ### Theta series in every rank -/

section ThetaAnyRank

open ZLattice
open scoped RealInnerProductSpace FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem arg_neg_I_mul_ne_pi (τ : ℍ) : (-I * τ).arg ≠ π := by
  rw [Ne, arg_eq_pi_iff, not_and_or, not_lt]
  left
  simpa using τ.im_pos.le

/-- **`(−iτ)^{n/2} = e(−n/8) (√τ)^n`** on the upper half-plane, with principal branches. -/
theorem neg_I_mul_cpow (τ : ℍ) (n : ℕ) :
    (-I * τ) ^ ((n : ℂ) / 2) = cexp (2 * π * I * (-(n : ℝ) / 8)) * halfPow τ ^ n := by
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  obtain ⟨h0, hπ⟩ := arg_pos_of_im_pos τ.im_pos
  have h1 : (-I * τ) ^ (1 / 2 : ℂ) = cexp (-(π / 4) * I) * halfPow τ := by
    rw [cpow_def_of_ne_zero (mul_ne_zero hI τ.ne_zero), halfPow, cpow_def_of_ne_zero τ.ne_zero,
      (log_mul_eq_add_log_iff hI τ.ne_zero).mpr ?_, log_neg_I, ← Complex.exp_add]
    · congr 1; ring
    · rw [arg_neg_I]; constructor <;> linarith
  rw [show (n : ℂ) / 2 = n * (1 / 2 : ℂ) by ring, cpow_nat_mul, h1, mul_pow,
    ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **The inversion law of theta series in every rank**: with `n = dim E` and the principal
branch, `θ_{v+L}(−1/τ) = (covol L)⁻¹ (−iτ)^{n/2} ∑_{m ∈ L^∨} e(⟪v, m⟫) exp(πi‖m‖²τ)`. TauCeti's
`ZLattice.thetaCoset_S_smul` is the case `n = 2k`; the proof is the same Poisson summation, with
the Gaussian's Fourier transform in every dimension
(`TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul`). -/
theorem thetaCoset_S_smul_cpow (v : E) (τ : ℍ) :
    thetaCoset L v (ModularGroup.S • τ) = (covolume L : ℂ)⁻¹ *
      (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) *
      ∑' m : dual L, cexp (2 * π * I * ⟪v, (m : E)⟫) *
        cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ) := by
  generalize hσ : ModularGroup.S • τ = σ
  have hστ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by rw [← hσ, coe_S_smul]
  have hb : 0 < (-(π * I * (σ : ℂ))).re := by simpa using mul_pos Real.pi_pos σ.im_pos
  have hg : (SchwartzMap.gaussian hb : E → ℂ) =
      fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * σ) := by
    ext x
    rw [SchwartzMap.gaussian_apply]
    push_cast
    ring_nf
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hF (m : E) : 𝓕 (SchwartzMap.gaussian hb : E → ℂ) m =
      (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) * cexp (π * I * (‖m‖ ^ 2 : ℝ) * τ) := by
    have hdiv : (σ : ℂ) / I = (-I * τ)⁻¹ := by
      rw [hστ, div_I, mul_inv, inv_neg, inv_I]
      ring
    have hinv : -1 / (σ : ℂ) = τ := by rw [hστ]; field_simp
    rw [hg, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul σ.im_pos, hdiv,
      inv_cpow _ _ (arg_neg_I_mul_ne_pi τ), neg_div, cpow_neg, inv_inv, hinv]
  calc thetaCoset L v σ = ∑' ℓ : L, (SchwartzMap.gaussian hb : E → ℂ) (v + ℓ) := by
        rw [thetaCoset_apply, hg]
    _ = (covolume L : ℂ)⁻¹ * ∑' m : dual L, ((-I * τ) ^ ((finrank ℝ E : ℂ) / 2)) *
          (cexp (2 * π * I * ⟪v, (m : E)⟫) * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ)) := by
        rw [SchwartzMap.tsum_eq_tsum_dual_fourier]
        congr 1
        exact tsum_congr fun m ↦ by rw [hF]; ring
    _ = _ := by rw [tsum_mul_left, ← mul_assoc]

/-- The vector-valued inversion law in every rank, for an integral lattice. -/
theorem thetaCoset_S_smul_cpow_of_isIntegral (hL : IsIntegral L) [Fintype (DiscriminantGroup L)]
    (γ : dual L) (τ : ℍ) :
    thetaCoset L γ (ModularGroup.S • τ) = (covolume L : ℂ)⁻¹ *
      (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) *
      ∑ δ : DiscriminantGroup L,
        hL.discriminantPairingChar (Submodule.Quotient.mk γ) δ * thetaCosetClass L δ τ := by
  rw [thetaCoset_S_smul_cpow L, ← hL.tsum_exp_inner_mul_thetaTerm γ τ]

variable {L}

/-- **The theta vector under `S` in every rank**: `Θ_L(−1/τ) = (−iτ)^{n/2} · S Θ_L(τ)`. For
`n = 2k` this is `thetaVec_S_smul`. -/
theorem thetaVec_S_smul_cpow (hL : IsEven L) [Fintype (DiscriminantGroup L)] (τ : ℍ) :
    thetaVec hL (ModularGroup.S • τ) =
      ((-I * τ) ^ ((finrank ℝ E : ℂ) / 2)) • weilS (latticeModule hL) (thetaVec hL τ) := by
  classical
  have : Fintype (latticeModule hL) := Fintype.ofEquiv _ (latticeEquiv hL).toEquiv
  funext a
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hL).symm a)
  rw [thetaVec, ← hx, thetaCosetClass_mk, thetaCoset_S_smul_cpow_of_isIntegral L hL.isIntegral,
    hL.isIntegral.covolume_eq_sqrt_card_discriminantGroup, Pi.smul_apply,
    WeilOwn.weilS_def, LinearMap.smul_apply, Pi.smul_apply,
    WeilOwn.weilFourier_apply_eq_sum, smul_eq_mul, smul_eq_mul,
    natCard_latticeModule, show ∀ c P S : ℂ, c * P * S = P * (c * S) from fun _ _ _ ↦ by ring]
  congr 2
  refine Fintype.sum_equiv ((latticeEquiv hL).toEquiv.trans (Equiv.neg _)) _ _ fun δ ↦ ?_
  simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Equiv.neg_apply]
  rw [thetaVec_neg, thetaVec, AddEquiv.symm_apply_apply, discriminantPairingChar_eq, hx,
    AddEquiv.apply_symm_apply, FiniteBilinearModule.pairing_neg_right, neg_neg]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Milgram for an even lattice in Euclidean space**: the Gauss-sum invariant of
`latticeModule hL` is the rank, mod `8` (TauCeti's signature formula for its rational model,
which is positive definite). -/
theorem gaussSign_latticeModule (hL : IsEven L) :
    (latticeModule hL).gaussSign = (finrank ℝ E : ZMod 8) := by
  have hP := isPosDef_ratModel hL.isIntegral
  rw [IntegralLattice.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg]
  have hs := hP.signature_eq
  simp only [IntegralLattice.signature, Prod.mk.injEq] at hs
  rw [hs.1, hs.2.2, finrank_ratModel]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem phase_latticeModule (hL : IsEven L) :
    phase (latticeModule hL) = cexp (2 * π * I * ((finrank ℝ E : ℝ) / 8)) := by
  rw [phase, gaussSign_latticeModule, ZMod.toRatAddCircle_natCast, expCircle_coe]
  push_cast
  ring_nf

/-- **The theta vector under `s`**: `Θ_L(−1/τ) = (√τ)^n ρ_L(s) Θ_L(τ)`, with
`ρ_L(s) = e(−n/8) S`. -/
theorem thetaVec_S_smul_mp (hL : IsEven L) [Fintype (DiscriminantGroup L)] (τ : ℍ) :
    thetaVec hL (ModularGroup.S • τ) =
      halfPow τ ^ finrank ℝ E • weilSMp (latticeModule hL) (thetaVec hL τ) := by
  rw [thetaVec_S_smul_cpow, neg_I_mul_cpow, weilSMp, phase_latticeModule, LinearMap.smul_apply,
    smul_smul, ← Complex.exp_neg]
  congr 1
  rw [mul_comm]
  congr 2
  ring

open TauCeti.ModularGroup in
open UpperHalfPlane (modular_T_smul coe_vadd) in
/-- **The theta vector under `r`**: `Θ_L(Rτ) = (√(τ + 1))^n ρ_L(r) Θ_L(τ)`. -/
theorem thetaVec_R_smul (hL : IsEven L) [Fintype (DiscriminantGroup L)] (τ : ℍ) :
    thetaVec hL (R • τ) = halfPow ((τ : ℂ) + 1) ^ finrank ℝ E •
      (weilSMp (latticeModule hL) * weilT (latticeModule hL)) (thetaVec hL τ) := by
  rw [R, mul_smul, thetaVec_S_smul_mp, modular_T_smul, thetaVec_one_vadd, coe_vadd,
    mul_apply_eq_comp]
  push_cast
  rw [add_comm]

/-- **The theta vector of an even lattice of rank `n` is a vector-valued modular form of weight
`n/2` for `Mp₂(ℤ)`**: invariant under the metaplectic slash action with the Weil representation
of its discriminant module. For odd `n` the representation does not factor through
`SL(2, ℤ)`. -/
theorem thetaVec_mslash (hL : IsEven L) [Fintype (DiscriminantGroup L)] (g : Mp2Z) :
    mslash (finrank ℝ E) (weilRep (latticeModule hL) (isNondegenerate_latticeModule hL)) g
      (thetaVec hL) = thetaVec hL := by
  set A := latticeModule hL
  set hA := isNondegenerate_latticeModule hL
  refine mslash_eq_self _ _ ?_ ?_ g
  · funext τ
    simp only [slashS, slashGen, LinearMap.coe_mk, AddHom.coe_mk, thetaVec_S_smul_mp, map_smul,
      smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (halfPow_ne_zero τ.im_pos)), one_smul,
      ← weilRep_s A hA, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]
  · funext τ
    simp only [slashR, slashGen, LinearMap.coe_mk, AddHom.coe_mk, thetaVec_R_smul, map_smul,
      smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (halfPow_ne_zero (im_add_one_pos τ))), one_smul,
      ← weilRep_r A hA, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **For an even lattice of odd rank, `s⁴` acts by `−1`**: its Weil representation is a
genuine representation of `Mp₂(ℤ)`. -/
theorem weilRep_latticeModule_s_pow_four (hL : IsEven L) (hn : Odd (finrank ℝ E)) :
    (weilRep (latticeModule hL) (isNondegenerate_latticeModule hL) (s ^ 4) :
      Module.End ℂ (latticeModule hL → ℂ)) = -1 := by
  rw [weilRep_s_pow_four, phase_latticeModule, ← Complex.exp_natCast_mul]
  obtain ⟨j, hj⟩ := hn
  rw [show ((4 : ℕ) : ℂ) * (2 * π * I * (((finrank ℝ E : ℝ) : ℂ) / 8)) =
      j * (2 * π * I) + π * I by rw [hj]; push_cast; ring, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I, inv_neg, inv_one]
  exact neg_one_smul ℂ (1 : Module.End ℂ (latticeModule hL → ℂ))

end ThetaAnyRank

end TauTrack.Braiding.Metaplectic
