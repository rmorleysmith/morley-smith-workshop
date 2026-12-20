module

public import TauTrack.S69.PsiPrimes
public import TauTrack.S69.RankinTate
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import all Mathlib.RingTheory.FractionalIdeal.Norm
import all Mathlib.RingTheory.Ideal.Defs
import all Mathlib.RingTheory.Ideal.Norm.AbsNorm
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import all TauTrack.S69.PsiIdeal
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.DedekindDomain.Ideal.UnitsAway
import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RamificationInertia.Bijective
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
import ImportGraph.Lean.List
import ImportGraph.Lean.PHashSet
import ImportGraph.Lean.Syntax
import ImportGraph.Util.Modules
import ImportGraph.WorkspaceModel.Summary.Cache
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
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.Algebra.GroupAction.Equiv
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.LinearRecurrence.OrderTwo
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Module.Submodule.Invariant
import TauCeti.Algebra.Module.Submodule.Ker
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Module.Torsion.Localization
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
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Field.SquareGap
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Prime.Basic
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.SingularPointCount
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Approximation
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Calculus.Deriv.AffineProfile
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.RadialField
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.OneSidedDerivLimit
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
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
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.Curve.FTC
import TauCeti.Analysis.Contour.Curve.Integrability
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
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Path
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.StarConvex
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
import TauCeti.Analysis.Convex.Segment
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.NonnegTestFunction
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.Fourier.Poisson.Periodic
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.ExponentialStep
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Sawtooth
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.Meromorphic.NormalForm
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
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.Polynomial.CoeffBound
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.PositiveDefinite.Kernel.Bounds
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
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
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Factorial
import TauCeti.Analysis.SpecialFunctions.Log.InvLog
import TauCeti.Analysis.SpecialFunctions.Log.NatCastAdd
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.ReciprocalSeries
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Complex.ConjZPow
import TauCeti.Basic.Real.Sign
import TauCeti.Combinatorics.Enumerative.Partition.Basic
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
import TauCeti.Data.Int.DivMod
import TauCeti.Data.Int.Interval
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
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.Data.Nat.Choose.Factorization
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Factorization.PowDvd
import TauCeti.Data.Nat.Interval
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
import TauCeti.Data.ZMod.Pow
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Sqrt
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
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
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.Isomorphisms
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
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.Polynomial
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
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Prod.Index
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Path
import TauCeti.MeasureTheory.Function.EssSup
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
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Star
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.CurveIntegral.Basic
import TauCeti.MeasureTheory.Integral.CurveIntegral.Segment
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.Prod.Basic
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
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.Chebyshev.LogFactorial
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import TauCeti.NumberTheory.Chebyshev.PrimeTail
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.FloorSum
import TauCeti.NumberTheory.HeckeRing.GL2.AntiInvolution
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CoprimeRepresentative
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.LaplaceBridge
import TauCeti.NumberTheory.LSeries.CoefficientGrowth
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.MeanSquare
import TauCeti.NumberTheory.LSeries.Moebius
import TauCeti.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.Positivity
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.EulerMaclaurin
import TauCeti.NumberTheory.LSeries.Term
import TauCeti.NumberTheory.LSeries.WienerIkehara.Chebyshev
import TauCeti.NumberTheory.LSeries.ZMod
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.OddPart
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.LegendreSymbol.SquareClass
import TauCeti.NumberTheory.Mertens.Basic
import TauCeti.NumberTheory.Mertens.CofinalCutoff
import TauCeti.NumberTheory.Modular.Acyclicity
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.DedekindEta.Scaled.Kronecker
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.FiniteZeros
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
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SplitPrime
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.NumberTheory.NumberField.Global.Counting.Ray.Ideal.Count
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.LatticeCount
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.MainTerm
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Reindex
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.Units.Conjugate
import TauCeti.NumberTheory.NumberField.Units.Elimination.GoldenRatio
import TauCeti.NumberTheory.NumberField.Units.Normalization
import TauCeti.NumberTheory.NumberField.Units.PrimeDegree
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.Padics.AbsoluteValue
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.PrimeFactors.Bounds
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.Real.GoldenRatio
import TauCeti.NumberTheory.SumPrimePow
import TauCeti.NumberTheory.ZetaValues
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Order.Filter.AtTopBot.Finset
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Order.Interval.Set.UnorderedInterval
import TauCeti.Order.Preorder.Finite
import TauCeti.Order.SuccPred.IntermediateValue
import TauCeti.Order.WithBot
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.DedekindDomain.Totient
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Span
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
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
import TauCeti.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Topology.Algebra.InfiniteSum.PiProd
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Closure
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.Discrete
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Real.TSupport
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.Ascoli
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.Pi
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.Analysis.Contour.Residue.Basic
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
import all TauTrack.RankinSelberg.LFunction
import all TauTrack.S54.Gauss32
import all TauTrack.S69.PsiPrimes
import all TauTrack.S69.RankinL
import all TauTrack.S69.RankinTate
import all TauTrack.S69.ShimuraInputs
import all TauTrack.S69.ThetaCoeffs
import all TauTrack.Zeta12.TateGlobal
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.FractionalIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.DedekindDomain.Ideal.Congruence
import TauCeti.RingTheory.Frobenius
import TauCeti.RingTheory.Ideal.PrimesOver
import TauCeti.RingTheory.Ideal.RamificationGroup

/-!
# `L(ψ, s)` over the ideals of `ℤ[ζ₁₂]` is `L_RS`

S69, the ideal layer of stage 5(d) (`docs/S69-RANKIN-SELBERG-P.md`).

`L(ψ, t) = Σ_𝔞 ψ(𝔞) N𝔞^{−t}`, in TauCeti's form `LSeries (normCoeff K ψ)` (the coefficient at `n` is
the sum of `ψ` over the ideals of norm `n`), is the Rankin–Selberg function
`L_RS(t) = Σ_N (Σ_{m²n = N} η(m)m³ aₙb̄ₙ) N^{−t}` of `f₁ ⊗ f₂`, coefficient by coefficient, with no
correction at `2` or `3` (`normCoeff_psi_eq`).

* **At `p ≥ 5`** both coefficient series are `S_p(X)⁻¹`. For `ψ`: TauCeti's Euler factor at `p` is
  the product of `(1 − ψ(𝔓)X^f)⁻¹` over the primes above `p` (`f` the residue degree), and their
  product is `S_p(X)` (`PsiPrimes.localIdentity`). For `L_RS`: the coefficients at `pᵏ` are the
  convolution of `η(p^j)p^{3j}` on squares, the series `(1 − χ₋₄(p)p³X²)⁻¹`, with `a_{pᵏ}b_{pᵏ}`,
  whose series times `S_p(X)` is `1 − χ₋₄(p)p³X²` (`ThetaCoeffs.rankin_local_P`).
* **At `p = 2, 3`** both are `1, 0, 0, …`: `ψ` vanishes on ideals of norm divisible by `p`, and
  `η(p) = 0`, `a_{pᵏ} = 0`.
* **Both are multiplicative**: TauCeti's `IsMultiplicative.normCoeff`; `η(m)m³` on squares and
  `aₙb̄ₙ` are multiplicative, so is their convolution.

Then `L(ψ, t) = L_RS(t)` (`LSeries_psi_eq`), `Λ_ψ` is the completion of the ideal sum
(`completedRS_eq_psi`), and Hecke's functional equation with Tate's root number holds for it
(`completedRS_four_sub_tateW`).
-/

@[expose] public section

open NumberField Ideal TauCeti PowerSeries
open scoped nonZeroDivisors LSeries.notation

namespace TauTrack.S69.PsiLSeries

open TauTrack TauTrack.S56 TauTrack.S69 CycloTwelve PsiIdeal PsiPrimes ThetaCoeffs RankinL
  RankinEuler RankinHecke ShimuraInputs F1Form Eta26Form

/-! ### Two power series -/

theorem mk_pow_mul_one_sub (a : ℂ) : mk (fun n ↦ a ^ n) * (1 - C a * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  rcases n with _ | n
  · simp [coeff_zero_mul_X]
  · rw [coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_mk, coeff_one, pow_succ]
    simp

/-- `(1 − aX^f)⁻¹ = Σ aⁿ X^{fn}`. -/
theorem subst_mul_one_sub (a : ℂ) {f : ℕ} (hf : f ≠ 0) :
    (mk (fun n ↦ a ^ n)).subst ((X : PowerSeries ℂ) ^ f) * (1 - C a * X ^ f) = 1 := by
  have hS : HasSubst ((X : PowerSeries ℂ) ^ f) := HasSubst.X_pow hf
  have h1 : (1 : PowerSeries ℂ).subst ((X : PowerSeries ℂ) ^ f) = (1 : PowerSeries ℂ) := by
    rw [← coe_substAlgHom hS, map_one]
  have h := congrArg (subst ((X : PowerSeries ℂ) ^ f)) (mk_pow_mul_one_sub a)
  rw [subst_mul hS, subst_sub hS, subst_mul hS, subst_X hS, subst_C, h1] at h
  exact h

theorem eq_of_mul_eq_one {A B S : PowerSeries ℂ} (hA : A * S = 1) (hB : B * S = 1) : A = B :=
  calc A = A * (B * S) := by rw [hB, mul_one]
    _ = B * (A * S) := by ring
    _ = B := by rw [hA, mul_one]

/-! ### The ideal side at `p ≥ 5` -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem normCoeff_series (h5 : 5 ≤ p) :
    mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) * satakePS p = 1 := by
  classical
  obtain ⟨S, hcov, f, hf0, hnorm, hprod⟩ := localIdentity h5
  have hlaf : ∀ P ∈ S, IdealArithmeticFunction.localArithmeticFactor psiArith P =
      ArithmeticFunction.ofPowerSeries p
        ((mk fun n ↦ psiHom P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f)) := by
    intro P hP
    rw [IdealArithmeticFunction.localArithmeticFactor_def, hnorm P hP, ArithmeticFunction.ofPowerSeries_pow p hf0]
    congr 2
    ext n
    rw [IdealArithmeticFunction.coeff_localPowerSeries, coeff_mk]
    show psiHom ((P.primeIdealPow n : (Ideal (𝓞 Kz))⁰) : Ideal (𝓞 Kz)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.coe_primeIdealPow, map_pow]
  have key : mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) =
      ∏ P ∈ S, (mk fun n ↦ psiHom P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f) := by
    ext k
    rw [coeff_mk, IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      isMultiplicative_psiArith hp.out S hcov k, Finset.prod_congr rfl hlaf, ← map_prod,
      ArithmeticFunction.ofPowerSeries_apply_pow hp.out.one_lt]
  rw [key, ← hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun P _ ↦ subst_mul_one_sub _ hf0)

/-! ### The Rankin–Selberg side -/

omit hp in
theorem sqEta_prime_pow (hp' : p.Prime) (k : ℕ) :
    sqEta (p ^ k) =
      if 2 ∣ k then ((etaShimura (p : ZMod 144) : ℂ) * p ^ 3) ^ (k / 2) else 0 := by
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    rw [show p ^ (2 * m) = p ^ m * p ^ m by ring, sqEta_mul_self,
      Nat.mul_div_cancel_left m two_pos, Nat.cast_pow, map_pow]
    push_cast
    ring
  · apply sqEta_eq_zero
    rintro ⟨m, hm⟩
    apply hk
    have hm' : m * m = p ^ k := hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact pow_ne_zero k hp'.ne_zero (by rw [← hm']; rfl)
    have := congrArg (fun n ↦ n.factorization p) hm'
    simp only [Nat.factorization_mul hm0 hm0, Nat.factorization_pow, hp'.factorization_self,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mul_one] at this
    exact ⟨m.factorization p, by omega⟩

omit hp in
theorem rsCoeff_series (hp' : p.Prime) :
    mk (fun k ↦ rsCoeff (p ^ k)) = mk (fun i ↦ sqEta (p ^ i)) * mk (fun j ↦ abCoeff (p ^ j)) := by
  ext k
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, rsCoeff,
    LSeries.convolution, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ toArithmeticFunction sqEta x *
      toArithmeticFunction abCoeff y), Nat.sum_divisors_prime_pow hp']
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [toArithmeticFunction, Nat.pow_div hik hp'.pos, hp'.ne_zero]

omit hp in
theorem sqEta_series (hp' : p.Prime) :
    mk (fun i ↦ sqEta (p ^ i)) * (1 - C ((etaShimura (p : ZMod 144) : ℂ) * p ^ 3) * X ^ 2) = 1 := by
  have h : mk (fun i ↦ sqEta (p ^ i)) =
      (mk fun n ↦ ((etaShimura (p : ZMod 144) : ℂ) * p ^ 3) ^ n).subst
        ((X : PowerSeries ℂ) ^ 2) := by
    ext i
    rw [coeff_mk, coeff_subst_X_pow two_ne_zero, sqEta_prime_pow hp']
    simp
  rw [h]
  exact subst_mul_one_sub _ two_ne_zero

theorem abCoeff_series (h5 : 5 ≤ p) :
    satakePS p * mk (fun k ↦ abCoeff (p ^ k)) = 1 - C ((chiM4 p : ℂ) * p ^ 3) * X ^ 2 := by
  have hP := rankin_local_P w24 w24_rel p h5
  simp only at hP
  have hmk : mk (fun k ↦ abCoeff (p ^ k)) =
      mk (fun k ↦ coeffA w24 w24_rel ((p : ℤ) ^ k) * coeffB w24 w24_rel ((p : ℤ) ^ k)) := by
    ext k
    rw [coeff_mk, coeff_mk, abCoeff_eq]
    push_cast
    rfl
  rw [hmk]
  exact hP

theorem rsCoeff_series_mul (h5 : 5 ≤ p) : mk (fun k ↦ rsCoeff (p ^ k)) * satakePS p = 1 := by
  have hE := sqEta_series hp.out
  rw [eta_prime_ge_five hp.out h5] at hE
  rw [rsCoeff_series hp.out, mul_assoc, mul_comm (mk _) (satakePS p), abCoeff_series h5, hE]

/-! ### `p = 2, 3` -/

theorem small_series (hp2 : p = 2 ∨ p = 3) :
    mk (fun k ↦ rsCoeff (p ^ k)) = 1 ∧ mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) = 1 := by
  constructor
  · rw [rsCoeff_series hp.out]
    have hA : mk (fun j ↦ abCoeff (p ^ j)) = 1 := by
      ext j
      rw [coeff_mk, coeff_one]
      rcases j with _ | j
      · simp [abCoeff_one]
      · rw [if_neg (Nat.succ_ne_zero j)]
        exact abCoeff_pow_small hp2 (Nat.succ_pos j)
    have hE := sqEta_series hp.out
    rw [eta_small hp2, zero_mul, map_zero, zero_mul, sub_zero, mul_one] at hE
    rw [hA, hE, mul_one]
  · ext k
    rw [coeff_mk, coeff_one]
    rcases k with _ | k
    · rw [pow_zero, normCoeff_apply_one, if_pos rfl]
      exact isMultiplicative_psiArith.map_one
    · rw [if_neg (Nat.succ_ne_zero k), normCoeff_eq_sum_absNormFiber]
      apply Finset.sum_eq_zero
      intro I hI
      apply psiHom_eq_zero_of_not_coprime
      rw [Ideal.mem_absNormFiber.mp hI]
      intro h
      have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) h
      rcases hp2 with rfl | rfl <;> norm_num at this

/-- **At every prime, the two coefficient series agree.** -/
theorem series_eq : mk (fun k ↦ normCoeff Kz psiArith (p ^ k)) = mk (fun k ↦ rsCoeff (p ^ k)) := by
  by_cases h5 : 5 ≤ p
  · exact eq_of_mul_eq_one (normCoeff_series h5) (rsCoeff_series_mul h5)
  · have hp2 : p = 2 ∨ p = 3 := by
      have h2 := hp.out.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp.out (by decide)
    obtain ⟨h1, h2⟩ := small_series hp2
    rw [h1, h2]

/-! ### Multiplicativity and the global identity -/

theorem isMultiplicative_abCoeff : (toArithmeticFunction abCoeff).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [toArithmeticFunction, abCoeff_one], fun {m n} hm hn hmn ↦ ?_⟩
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn,
    if_false]
  exact abCoeff_mul hmn

theorem sq_of_mul_sq {m n d : ℕ} (hmn : m.Coprime n) (hd : d * d = m * n) : ∃ a, m = a * a := by
  obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow (a := m) (b := n) (c := d) (k := 2)
    (by rw [Nat.isUnit_iff]; exact hmn) (by rw [← hd]; ring)
  exact ⟨e, by rw [he]; ring⟩

theorem isMultiplicative_sqEta : (toArithmeticFunction sqEta).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn hmn ↦ ?_⟩
  · have := sqEta_mul_self 1
    simp only [mul_one, Nat.cast_one, map_one, one_pow] at this
    simp [toArithmeticFunction, this]
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn,
    if_false]
  by_cases hms : ∃ a, m = a * a
  · by_cases hns : ∃ b, n = b * b
    · obtain ⟨a, rfl⟩ := hms
      obtain ⟨b, rfl⟩ := hns
      rw [show a * a * (b * b) = a * b * (a * b) by ring, sqEta_mul_self, sqEta_mul_self,
        sqEta_mul_self, Nat.cast_mul, map_mul]
      push_cast
      ring
    · rw [sqEta_eq_zero (n := n) (fun ⟨d, hd⟩ ↦ hns ⟨d, hd.symm⟩),
        sqEta_eq_zero (n := m * n) (fun ⟨d, hd⟩ ↦ hns (sq_of_mul_sq hmn.symm (d := d)
          (by rw [mul_comm n m]; exact hd))), mul_zero]
  · rw [sqEta_eq_zero (n := m) (fun ⟨d, hd⟩ ↦ hms ⟨d, hd.symm⟩),
      sqEta_eq_zero (n := m * n) (fun ⟨d, hd⟩ ↦ hms (sq_of_mul_sq hmn (d := d) hd)), zero_mul]

/-- **`L(ψ)` over the ideals is `L_RS`**, as arithmetic functions: the sum of `ψ` over the ideals
of `ℤ[ζ₁₂]` of norm `n` is `Σ_{m²k = n} η(m)m³ a_k b̄_k`. -/
theorem normCoeff_psi_eq :
    normCoeff Kz psiArith = toArithmeticFunction sqEta * toArithmeticFunction abCoeff := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    isMultiplicative_psiArith.normCoeff _ (isMultiplicative_sqEta.mul isMultiplicative_abCoeff)]
  intro q i hq
  have : Fact q.Prime := ⟨hq⟩
  have h := congrArg (coeff i) (series_eq (p := q))
  rw [coeff_mk, coeff_mk] at h
  exact h

theorem normCoeff_psi_apply (n : ℕ) : normCoeff Kz psiArith n = rsCoeff n := by
  rw [normCoeff_psi_eq]
  rfl

/-- **`L(ψ, t) = L_RS(t)`** for every `t`. -/
theorem LSeries_psi_eq (t : ℂ) : LSeries (normCoeff Kz psiArith) t = LSeries rsCoeff t := by
  congr 1
  funext n
  exact normCoeff_psi_apply n

/-- `ψ̄` (the conjugate ideal function) gives the same `L`-function: the coefficients are real. -/
theorem LSeries_psi_star_eq (t : ℂ) :
    LSeries (normCoeff Kz (star psiArith)) t = LSeries (normCoeff Kz psiArith) t := by
  congr 1
  funext n
  rw [normCoeff_star_apply, normCoeff_psi_apply]
  exact RankinTate.rsCoeff_conj n

/-! ### The sum over the ideals converges for `Re t > 5/2` -/

theorem norm_w24 : ‖w24‖ = 1 := by
  show ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24)‖ = 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 24 = ((Real.pi / 12 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem w24_pow_six : w24 ^ 6 = Complex.I := by
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24) ^ 6 = Complex.I
  rw [← Complex.exp_nat_mul, show ((6 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 24) =
    ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem w24_pow_eight : w24 ^ 8 = -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h4 : w24 ^ 4 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24) ^ 4 = _
    rw [← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 24) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show w24 ^ 8 = (w24 ^ 4) ^ 2 by ring, h4]
  push_cast
  linear_combination (-1 / 4 : ℂ) * hs + (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq

theorem norm_w24_pow (n : ℕ) : ‖w24 ^ n‖ = 1 := by rw [norm_pow, norm_w24, one_pow]

theorem norm_conjI (α : GaussianInt) :
    ‖conjI w24 α‖ = Real.sqrt (ladderGauss.nrm α) := by
  have h : ‖conjI w24 α‖ ^ 2 = ladderGauss.nrm α := by
    rw [conjI, w24_pow_six, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    show _ = (((α.re ^ 2 + α.im ^ 2 : ℤ)) : ℝ)
    push_cast
    ring
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_embR (β : Zω) : ‖embR w24 β‖ ^ 2 = ladderRho.nrm β := by
  rw [embR, w24_pow_eight, Complex.sq_norm, Complex.normSq_apply]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_re, Complex.div_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im]
  show _ = ((nrmE β : ℤ) : ℝ)
  simp only [nrmE]
  push_cast
  norm_num
  linear_combination ((β.im : ℝ) ^ 2 / 4) * hs

theorem norm_omega1_le (α : GaussianInt) : ‖omega1 w24 α‖ ≤ 1 := by
  unfold omega1
  split_ifs
  · simp
  · rw [norm_w24_pow]

theorem norm_omega2_le (β : Zω) : ‖omega2 w24 β‖ ≤ 1 := by
  unfold omega2
  split_ifs
  · simp
  · rw [norm_w24_pow]

theorem norm_phiI_le {α : GaussianInt} (hα : IsCoprime (ladderGauss.nrm α) 6) :
    ‖phiI α‖ ≤ Real.sqrt (ladderGauss.nrm α) := by
  obtain ⟨u, hu, -, e⟩ := phiI_eq_g1 hα
  rw [e, g1_apply, norm_mul, norm_conjI, ladderGauss.nrm_mul,
    ladderGauss.nrm_eq (N := 1) (by rw [hu]; simp), one_mul]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (norm_omega1_le _)

theorem norm_phiR_le {β : Zω} (hβ : IsCoprime (ladderRho.nrm β) 6) :
    ‖phiR β‖ ≤ ladderRho.nrm β := by
  rw [phiR_eq_g2 hβ, g2_apply, norm_mul, norm_pow, norm_embR]
  exact mul_le_of_le_one_left (by exact_mod_cast ladderRho.nrm_nonneg β) (norm_omega2_le _)

/-- **`|ψ(𝔞)| ≤ N𝔞^{3/2}`**: `ψ` has weight `3/2` (`|φ_i| = N^{1/2}`, `|φ_ρ| = N`). -/
theorem norm_psiHom_le (I : Ideal (𝓞 Kz)) :
    ‖psiHom I‖ ≤ (absNorm I : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨x, rfl⟩ := exists_span I
  have hN : (absNorm (span {x}) : ℝ) = (normC (coords x) : ℝ) := by
    rw [← coord_coords x, absNorm_span_coord, coords_coord]
    exact_mod_cast Int.toNat_of_nonneg (normC_nonneg _)
  rw [psiHom_span, psiElt, hN]
  split_ifs with h
  · have h1 := norm_phiI_le (α := n1 x) (by rwa [nrm_n1])
    have h2 := norm_phiR_le (β := n2 x) (by rwa [nrm_n2])
    rw [nrm_n1] at h1
    rw [nrm_n2] at h2
    have hN0 : (0 : ℝ) ≤ normC (coords x) := by exact_mod_cast normC_nonneg _
    rw [norm_mul, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hN0 (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  · rw [norm_zero]
    exact Real.rpow_nonneg (by exact_mod_cast normC_nonneg _) _

theorem summable_idealTerm_psi {t : ℂ} (ht : 5 / 2 < t.re) :
    Summable (idealTerm Kz psiArith t) := by
  have hs : Summable fun I : (Ideal (𝓞 Kz))⁰ ↦
      (absNorm (I : Ideal (𝓞 Kz)) : ℝ) ^ (-(t.re - 3 / 2)) :=
    summable_absNorm_rpow_ideal_iff.mpr (by linarith)
  refine Summable.of_norm_bounded hs (fun I ↦ ?_)
  have hpos : (0 : ℝ) < absNorm (I : Ideal (𝓞 Kz)) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  rw [norm_idealTerm, show -(t.re - 3 / 2) = 3 / 2 - t.re by ring, Real.rpow_sub hpos]
  exact div_le_div_of_nonneg_right (norm_psiHom_le _) (Real.rpow_nonneg hpos.le _)

/-- **`L_RS(t) = Σ_𝔞 ψ(𝔞) N𝔞^{−t}`**, the sum over the nonzero ideals of `ℤ[ζ₁₂]`, absolutely
convergent for `Re t > 5/2`. -/
theorem LSeries_rsCoeff_eq_tsum_ideals {t : ℂ} (ht : 5 / 2 < t.re) :
    LSeries rsCoeff t =
      ∑' 𝔞 : (Ideal (𝓞 Kz))⁰, psiHom 𝔞 / (absNorm (𝔞 : Ideal (𝓞 Kz)) : ℂ) ^ t := by
  rw [← LSeries_psi_eq, LSeries_normCoeff Kz (summable_idealTerm_psi ht)]
  rfl

/-! ### The completed function and its functional equation, over the ideals -/

/-- **`Λ(ψ, t)` is the completion of the ideal sum**: for `Re t > 7/2`,
`Λ(ψ, t) = 2 · 144^{t−1} π^{1−t} (4π)^{−t} Γ(t − 1) Γ(t) Σ_𝔞 ψ(𝔞) N𝔞^{−t}`. -/
theorem completedRS_eq_psi {t : ℂ} (ht : 7 / 2 < t.re) :
    completedRS t = 2 * (144 : ℂ) ^ (t - 1) * (Real.pi : ℂ) ^ (1 - t) *
      ((4 * Real.pi : ℝ) : ℂ) ^ (-t) * Complex.Gamma (t - 1) * Complex.Gamma t *
        LSeries (normCoeff Kz psiArith) t := by
  rw [completedRS_eq ht, LSeries_psi_eq]

/-- **`Λ(ψ̄, t)` is the completion of the ideal sum of `ψ̄`**, for `Re t > 7/2`. -/
theorem completedRSbar_eq_psi_star {t : ℂ} (ht : 7 / 2 < t.re) :
    RankinTate.completedRSbar t = 2 * (144 : ℂ) ^ (t - 1) * (Real.pi : ℂ) ^ (1 - t) *
      ((4 * Real.pi : ℝ) : ℂ) ^ (-t) * Complex.Gamma (t - 1) * Complex.Gamma t *
        LSeries (normCoeff Kz (star psiArith)) t := by
  rw [RankinTate.completedRSbar_eq, completedRS_eq_psi ht, LSeries_psi_star_eq]

/-- **Hecke's functional equation over the ideals of `ℤ[ζ₁₂]`**: `Λ(ψ, t)`, entire, completing
`Σ_𝔞 ψ(𝔞)N𝔞^{−t}`, satisfies `Λ(ψ, 4 − t) = W · Λ(ψ̄, t)` with `W` Tate's root number
`W_∞ χ_u(12) τ(χ_f)/√144 = −1`. -/
theorem functional_equation_psi (t : ℂ) :
    completedRS (4 - t) =
      Zeta12.TateGlobal.tateW Complex.I
        (Zeta12.TateGlobal.gaussGlobal Zeta12.TateGlobal.w24) * RankinTate.completedRSbar t :=
  RankinTate.completedRS_four_sub_tateW t

/-! ### The forced central zero -/

/-- **`Λ(ψ, t)` is odd about the centre**: `Λ(ψ, 2 + u) = −Λ(ψ, 2 − u)`, from the sign `W = −1`. -/
theorem completedRS_two_add (u : ℂ) : completedRS (2 + u) = -completedRS (2 - u) := by
  rw [← completedRS_four_sub, show (4 : ℂ) - (2 - u) = 2 + u by ring]

/-- **The forced central zero**: `Λ(ψ, 2) = 0`. The sign `−1` of the functional equation forces
`Λ(ψ, t)` to vanish at the centre; `Λ` is not identically zero (`exists_completedRS_ne_zero`), so
the sign is determined. -/
theorem completedRS_two_eq_zero : completedRS 2 = 0 := by
  have h := completedRS_two_add 0
  rw [add_zero, sub_zero] at h
  linear_combination h / 2

/-! ### `Λ(ψ, t)` is not identically zero

Without this, `Λ ≡ 0` would satisfy every functional equation and the sign `W = −1` would say
nothing. The first coefficient of `L_RS` is `1`, so `L_RS(x) → 1` along real `x → ∞`
(Mathlib's `LSeries_eventually_eq_zero_iff'`), and the Gamma prefactor does not vanish. -/

/-- The first Rankin–Selberg coefficient: `rsCoeff 1 = sqEta 1 · a₁ b̄₁ = 1`. -/
theorem rsCoeff_one : rsCoeff 1 = 1 := by
  have h1 : sqEta 1 = 1 := by simpa using sqEta_mul_self 1
  simp [rsCoeff, LSeries.convolution, ArithmeticFunction.mul_apply]
  simp [_root_.toArithmeticFunction, h1, abCoeff_one]

/-- **`Λ(ψ, t)` is not identically zero**: some `t` has `Λ(ψ, t) ≠ 0`. -/
theorem exists_completedRS_ne_zero : ∃ t : ℂ, completedRS t ≠ 0 := by
  by_contra! h
  have hL : (fun x : ℝ ↦ LSeries rsCoeff x) =ᶠ[Filter.atTop] 0 := by
    filter_upwards [Filter.eventually_gt_atTop (7 / 2 : ℝ)] with x hx
    have ht : (7 / 2 : ℝ) < (x : ℂ).re := by simpa using hx
    have h0 := h x
    rw [completedRS_eq ht] at h0
    have hG1 : Complex.Gamma ((x : ℂ) - 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hG : Complex.Gamma (x : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * Real.pi) ≠ 0)
    simpa [hG1, hG, Complex.cpow_eq_zero_iff, hpi, h4pi] using h0
  rcases LSeries_eventually_eq_zero_iff'.mp hL with h1 | htop
  · exact one_ne_zero (rsCoeff_one.symm.trans (h1 1 one_ne_zero))
  · have hs := LSeriesSummable_rsCoeff (s := (3 : ℂ)) (by norm_num)
    have := hs.abscissaOfAbsConv_le
    rw [htop] at this
    exact absurd this (not_le.mpr (EReal.coe_lt_top _))

end TauTrack.S69.PsiLSeries
