module

public import TauTrack.BSDLadder.Rank389Mellin
public import TauTrack.S56.EulerCoeffBad
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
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
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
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
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.CubicDiscriminant
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.Units.PowEq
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
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.Invariant
import TauCeti.Algebra.Module.Submodule.Ker
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.Module.ZLattice.BaseChange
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
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Parity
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Invariance
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.Reflection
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
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Measurable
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
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Analysis.Normed.Module.Multilinear.Basis
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.Module.RelativeApproximation
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.UnitBall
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
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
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
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Complex.ConjZPow
import TauCeti.Basic.Real.Sign
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.ENNReal
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Fin.Rev
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Range
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Int.ChineseRemainder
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
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Prime.IntCast
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Set.Finite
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
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Sqrt
import TauCeti.FieldTheory.Separable.FractionRing.Basic
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Free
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
import TauCeti.GroupTheory.Rank
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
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
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.End.Restrict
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
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence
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
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition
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
import TauCeti.MeasureTheory.Integral.Hausdorff.FiberCardinality
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow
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
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.FloorSum
import TauCeti.NumberTheory.HeckeRing.GL2.AntiInvolution
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CoprimeRepresentative
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.MeanSquare
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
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
import TauCeti.NumberTheory.Modular.Acyclicity
import TauCeti.NumberTheory.ModularForms.AtkinLehner.DoubleCoset
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.DedekindEta.Scaled.Kronecker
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
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Order.Northcott.Comparison
import TauCeti.Order.Preorder.Finite
import TauCeti.Order.WithBot
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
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
import TauCeti.RingTheory.Ideal.Norm.RelNorm
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.Ideal.Span
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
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
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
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
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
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
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.InverseFunction
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.PowerSeries.SubringCoeff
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
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.DirectedIntersection
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Coinvariants.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Topology.Algebra.InfiniteSum.Extend
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.UniformRing
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Closure
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Frontier
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Antilipschitz
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import TauCeti.Topology.MetricSpace.PiNat
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.Pi
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform

/-!
# Rank two for 389a1: `L″(E, 1) > 0` and the rank clause of BSD, under S52's modularity input

S52 proved, for a newform `f` of level 389 with `a₂ = −2` and `a₃₈₉ = 1`, that `L(f, s)` vanishes
to order at least 2 at `s = 1`, and stated modularity of `E = 389a1` (`y² + y = x³ + x² − 2x`)
as the named input `Modularity389`. This file proves the reverse inequality under that input.

* `a389_two` … `a389_nineteen`, `LFunction_E389Q_eq`: **`aₙ(E)` for `n ≤ 20`** from point counts
  over `𝔽_p` (`decide +kernel`), the Hecke recursion at good primes (S56) and multiplicativity.
  `a389_two` is S52's field `LFunction389_apply_2`, now a theorem.
* `a389_389`: **`a₃₈₉(E) = 1`**: modulo 389 the node has rational tangent slopes (the node
  polynomial `112 T² − 214` splits over `𝔽₃₈₉`), TauCeti's `frobeniusTrace_eq_one_of_splits`. With
  `a389_two`, both local fields of S52's `Modularity389` are theorems (`modularity389`).
* `abs_trace_le`, `abs_LFunction_prime_pow_le`, `abs_LFunction_le_sq`: **`|aₙ(E)| ≤ n²` for all
  `n`**: TauCeti's Hasse bound `a_p² ≤ 4p` gives `|a_p| ≤ p`; the recursion gives
  `|a(pᵉ)| ≤ (2p)ᵉ ≤ p²ᵉ`; multiplicativity does the rest.
* `x389_gt`, `x389_lt`, `exp_neg_x389_gt`, `exp_neg_x389_lt`: enclosures of `x = 2π/√389` and
  `e^{−x}` (Taylor with remainder, Mathlib's `Real.exp_bound`), `log 2` from Mathlib.
* `K_x389_ge`, `K_two_x389_le`, `K_three_x389_le`, `K_mul_x389_le`: `K(x) ≥ 3.779` (chords),
  `K(2x) ≤ 1.0064`, `K(3x) ≤ 0.3167` (tangents at 4 and 2), `K(mx) ≤ 2e^{−mx}/(mx)³`.
* `series389_ge`: **`Σ aₙ K(n x) ≥ 0.44`**: the terms `n ≤ 20` with signs, the tail
  `n ≥ 21` bounded by `|aₙ| ≤ n²` (calibration and the same exact check in
  `scripts/numerics/l389_calibrate.py`; the value is `2.3835…`).
* `Modularity389.analyticRank_eq_two`: **the analytic rank of the newform is exactly 2**.
* `Modularity389.deriv_deriv_L_eq`, `Modularity389.deriv_deriv_L_pos`: **`L″(f, 1) = 2x S` with
  `S = Σ aₙ K(nx) ≥ 0.44`**, so `L″(E, 1) > 0` (classically `L″(E, 1)/2 = 0.7593…`, not asserted).
* `Modularity389.analyticOrderNatAt_eq_two_389a1`,
  `Modularity389.analyticOrderNatAt_eq_finrank_389a1`:
  **the rank clause of BSD for 389a1**: every continuation of `L(E, s)` to an open set containing
  1 vanishes there to order exactly `2 = rank E(ℚ)` (rank two: S51).

* `coeff_eq_of_traces`, `modularity389_of_traces`, `analyticRank_eq_two_of_traces`,
  `analyticOrderNatAt_eq_finrank_389a1_of_traces`: the same from the trace input `Traces389 f`
  (`a_p(f)` = trace of Frobenius of `E mod p` at every prime), through the Hecke relations of `f`.

## The named input

`Modularity389` (S52): a newform of level 389, weight 2, trivial nebentypus, with
`aₙ(f) = aₙ(E)` for all `n`, and `a₂(E) = −2`, `a₃₈₉(E) = 1`. True (Wiles, Taylor–Wiles, Breuil–
Conrad–Diamond–Taylor; for 389a1 also by the modular-symbols computation of its period lattice,
Cremona's tables). It does not contain the conclusion: it says nothing about `L` at `s = 1` beyond
what the coefficients determine. Both local fields are theorems here (`a389_two`, `a389_389`), so
the input is the coefficient identity alone (`modularity389`), or equivalently `Traces389 f` for a
newform `f` (Eichler–Shimura; `coeff_eq_of_traces`). Not witnessed: the newform of level 389 is
not constructed in Lean (sheet in the round-2 report).

Classical sources: J. Buhler, B. Gross, D. Zagier, Math. Comp. 44 (1985); J. Cremona,
*Algorithms for modular elliptic curves*, §2.13; H. Hasse (1936) for `a_p² ≤ 4p`.

Lane D of the 8 Dec 2026 push (round 2).

**Update (14 Dec 2026).** The named inputs of the 389a1 strand are theorems: `coeffs389 : Coeffs389`,
`rel389`, `traces389` and the rank clause `analyticOrderNatAt_eq_finrank_389a1` with no hypothesis are in
`BSDLadder/Coeffs389/Proof.lean` (Kronecker certificate to `q⁶⁵⁰`). The conditional statements of this file
are kept as stated; they are the steps of that proof.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real WeierstrassCurve TauCeti HeckeRing.GL2 ArithmeticFunction Filter

noncomputable section

namespace TauTrack.BSDLadder.Rank389

open TauTrack.S51 TauTrack.S52 TauTrack.S56

/-! ### Point counts and the coefficients `aₙ(E)`, `n ≤ 20` -/

theorem curve389a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve389a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- The affine points of `y² + y = x³ + x² − 2x` over `ℤ/p`. -/
abbrev Pts389 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 2 * q.1}

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ + x² − 2x}`. -/
theorem frobeniusTrace_curve389a1 (p : ℕ) [Fact p.Prime] :
    (curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts389 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve389a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card389_two : Nat.card (Pts389 2) = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_three : Nat.card (Pts389 3) = 5 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_five : Nat.card (Pts389 5) = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_seven : Nat.card (Pts389 7) = 12 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_eleven : Nat.card (Pts389 11) = 15 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_thirteen : Nat.card (Pts389 13) = 16 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_seventeen : Nat.card (Pts389 17) = 23 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_nineteen : Nat.card (Pts389 19) = 14 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem not_dvd_Δ_curve389a1 {p : ℕ} (hp : p.Prime) (h389 : p ≠ 389) :
    ¬ (p : ℤ) ∣ curve389a1.Δ := by
  rw [Δ_curve389a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp (by norm_num) h389 (by norm_num)

theorem LFunction_E389Q_prime_of_card {p : ℕ} [Fact p.Prime] (h389 : p ≠ 389) {n : ℕ}
    (hn : Nat.card (Pts389 p) = n) : E389Q.LFunction p = p - n := by
  rw [LFunction_baseChange_prime curve389a1 p (not_dvd_Δ_curve389a1 Fact.out h389),
    frobeniusTrace_curve389a1, hn]

theorem isMultiplicative389 : (E389Q.LFunction).IsMultiplicative := E389Q.isMultiplicative_LFunction

theorem a389_one : E389Q.LFunction 1 = 1 := isMultiplicative389.map_one

/-- **`a₂(E) = −2`**: S52's field `LFunction389_apply_2` is a theorem. -/
theorem a389_two : E389Q.LFunction 2 = -2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_two]; norm_num

theorem a389_three : E389Q.LFunction 3 = -2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_three]; norm_num

theorem a389_five : E389Q.LFunction 5 = -3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_five]; norm_num

theorem a389_seven : E389Q.LFunction 7 = -5 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_seven]; norm_num

theorem a389_eleven : E389Q.LFunction 11 = -4 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_eleven]; norm_num

theorem a389_thirteen : E389Q.LFunction 13 = -3 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_thirteen]; norm_num

theorem a389_seventeen : E389Q.LFunction 17 = -6 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_seventeen]; norm_num

theorem a389_nineteen : E389Q.LFunction 19 = 5 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_of_card (by norm_num) card389_nineteen]; norm_num

/-- `a(p^{e+2}) = a_p a(p^{e+1}) − p a(pᵉ)` at a good prime. -/
theorem a389_pow_add_two {p : ℕ} [Fact p.Prime] (h389 : p ≠ 389) (e : ℕ) :
    E389Q.LFunction (p ^ (e + 2)) =
      E389Q.LFunction p * E389Q.LFunction (p ^ (e + 1)) - p * E389Q.LFunction (p ^ e) := by
  have h := LFunction_baseChange_prime_pow_add_two curve389a1 p
    (not_dvd_Δ_curve389a1 Fact.out h389) e
  rwa [← LFunction_baseChange_prime curve389a1 p (not_dvd_Δ_curve389a1 Fact.out h389)] at h

theorem a389_four : E389Q.LFunction 4 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h := a389_pow_add_two (p := 2) (by norm_num) 0
  norm_num [a389_two, a389_one] at h
  exact h

theorem a389_eight : E389Q.LFunction 8 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h := a389_pow_add_two (p := 2) (by norm_num) 1
  norm_num [a389_two, a389_four] at h
  exact h

theorem a389_sixteen : E389Q.LFunction 16 = -4 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h := a389_pow_add_two (p := 2) (by norm_num) 2
  norm_num [a389_two, a389_four, a389_eight] at h
  exact h

theorem a389_nine : E389Q.LFunction 9 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := a389_pow_add_two (p := 3) (by norm_num) 0
  norm_num [a389_three, a389_one] at h
  exact h

theorem a389_mul {m n : ℕ} (h : m.Coprime n) :
    E389Q.LFunction (m * n) = E389Q.LFunction m * E389Q.LFunction n :=
  isMultiplicative389.map_mul_of_coprime h

theorem a389_six : E389Q.LFunction 6 = 4 := by
  rw [show 6 = 2 * 3 by rfl, a389_mul (by norm_num), a389_two, a389_three]; norm_num

theorem a389_ten : E389Q.LFunction 10 = 6 := by
  rw [show 10 = 2 * 5 by rfl, a389_mul (by norm_num), a389_two, a389_five]; norm_num

theorem a389_twelve : E389Q.LFunction 12 = -4 := by
  rw [show 12 = 4 * 3 by rfl, a389_mul (by norm_num), a389_four, a389_three]; norm_num

theorem a389_fourteen : E389Q.LFunction 14 = 10 := by
  rw [show 14 = 2 * 7 by rfl, a389_mul (by norm_num), a389_two, a389_seven]; norm_num

theorem a389_fifteen : E389Q.LFunction 15 = 6 := by
  rw [show 15 = 3 * 5 by rfl, a389_mul (by norm_num), a389_three, a389_five]; norm_num

theorem a389_eighteen : E389Q.LFunction 18 = -2 := by
  rw [show 18 = 2 * 9 by rfl, a389_mul (by norm_num), a389_two, a389_nine]; norm_num

theorem a389_twenty : E389Q.LFunction 20 = -6 := by
  rw [show 20 = 4 * 5 by rfl, a389_mul (by norm_num), a389_four, a389_five]; norm_num

/-- The coefficients `a₀, …, a₂₀` of `L(389a1, s)`. -/
def v389 : List ℤ := [0, 1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4, -3, 10, 6, -4, -6, -2, 5, -6]

theorem LFunction_E389Q_eq (m : ℕ) (hm : m < 21) : E389Q.LFunction m = v389.getD m 0 := by
  interval_cases m <;> simp [v389, a389_two, a389_three, a389_four, a389_five,
    a389_six, a389_seven, a389_eight, a389_nine, a389_ten, a389_eleven, a389_twelve,
    a389_thirteen, a389_fourteen, a389_fifteen, a389_sixteen, a389_seventeen, a389_eighteen,
    a389_nineteen, a389_twenty]

/-! ### `|aₙ(E)| ≤ n²` from the Hasse bound -/

/-- The trace of Frobenius of `389a1 mod p` has absolute value at most `p` (Hasse: `a_p² ≤ 4p`). -/
theorem abs_trace_le (p : ℕ) [hp : Fact p.Prime] :
    |(curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace| ≤ p := by
  have h := (curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace_sq_le_four_mul_card
  rw [Nat.card_zmod] at h
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  by_contra hc
  rw [not_le] at hc
  have h3 : (p : ℤ) + 1 ≤ |(curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace| := hc
  have h4 : ((p : ℤ) + 1) ^ 2 ≤ (curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace ^ 2 := by
    rw [← sq_abs (curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace]
    exact pow_le_pow_left₀ (by positivity) h3 2
  nlinarith

theorem LFunction_E389Q_prime_eq_trace (p : ℕ) [Fact p.Prime] :
    E389Q.LFunction p = (curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  by_cases h : p = 389
  · subst h
    have h1 := LFunction_baseChange_prime_pow_of_dvd curve389a1 389
      (by rw [Δ_curve389a1]; norm_num) (by rw [Δ_curve389a1]; norm_num) 1
    simpa using h1
  · exact LFunction_baseChange_prime curve389a1 p (not_dvd_Δ_curve389a1 Fact.out h)

theorem zmod389_cast_self : (Int.castRingHom (ZMod 389)) 389 = 0 := by decide

theorem zmod389_node_const :
    (54 : ZMod 389) * 1 - 3 * 4 * -4 + 1 * 112 = -(112 * (148 * 241)) := by decide

theorem zmod389_node_linear : (112 : ZMod 389) * (148 + 241) = 0 := by decide

theorem zmod389_c4_ne_zero : (112 : ZMod 389) ≠ 0 := by decide

open Polynomial in
/-- **`a₃₈₉(E) = 1`**: modulo 389 the curve has a node whose tangent slopes are rational (split
multiplicative reduction): the node polynomial is `112 T² − 214 = 112 (T − 148)(T − 241)` over
`𝔽₃₈₉`, and TauCeti's `frobeniusTrace_eq_one_of_splits` applies. S52's field
`LFunction389_apply_389` is a theorem. -/
theorem a389_389 : E389Q.LFunction 389 = 1 := by
  have : Fact (Nat.Prime 389) := ⟨by norm_num⟩
  rw [LFunction_E389Q_prime_eq_trace]
  set W := curve389a1.map (Int.castRingHom (ZMod 389))
  have ha1 : W.a₁ = 0 := by simp [W]
  have ha2 : W.a₂ = 1 := by simp [W]
  have hb2 : W.b₂ = 4 := by simp only [W, map_b₂]; simp [b₂]
  have hb4 : W.b₄ = -4 := by simp only [W, map_b₄]; simp [b₄]
  have hb6 : W.b₆ = 1 := by simp only [W, map_b₆]; simp [b₆]
  have hc4 : W.c₄ = 112 := by simp only [W, map_c₄]; simp [c₄, b₂, b₄]
  have hΔ : W.Δ = 0 := by
    simp only [W, map_Δ, Δ_curve389a1]
    exact zmod389_cast_self
  have hn : W.nodePolynomial = C (112 : ZMod 389) * ((X - C 148) * (X - C 241)) := by
    rw [nodePolynomial_def, ha1, ha2, hb2, hb4, hb6, hc4]
    rw [zmod389_node_const]
    have : C (112 : ZMod 389) * ((X - C 148) * (X - C 241)) =
        C 112 * X ^ 2 - C (112 * (148 + 241)) * X + C (112 * (148 * 241)) := by
      simp only [map_mul, map_add]; ring
    rw [this, zmod389_node_linear]
    simp only [map_neg, _root_.map_zero, zero_mul, sub_zero, map_mul]
    ring
  refine W.frobeniusTrace_eq_one_of_splits hΔ (by rw [hc4]; exact zmod389_c4_ne_zero) ?_
  rw [hn]
  exact (Splits.C _).mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _))

/-- **`|a(pᵉ)| ≤ (2p)ᵉ`.** -/
theorem abs_LFunction_prime_pow_le (p : ℕ) [hp : Fact p.Prime] (e : ℕ) :
    |E389Q.LFunction (p ^ e)| ≤ 2 ^ e * (p : ℤ) ^ e := by
  have ht := abs_trace_le p
  have hp0 : (0 : ℤ) ≤ p := by positivity
  by_cases h : p = 389
  · subst h
    rw [LFunction_baseChange_prime_pow_of_dvd curve389a1 389 (by rw [Δ_curve389a1]; norm_num)
      (by rw [Δ_curve389a1]; norm_num) e, abs_pow]
    calc |(curve389a1.map (Int.castRingHom (ZMod 389))).frobeniusTrace| ^ e
        ≤ ((389 : ℕ) : ℤ) ^ e := pow_le_pow_left₀ (abs_nonneg _) ht e
      _ ≤ 2 ^ e * ((389 : ℕ) : ℤ) ^ e :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · rw [← LFunction_E389Q_prime_eq_trace] at ht
    induction e using Nat.twoStepInduction with
    | zero => simp
    | one => simp only [pow_one]; linarith
    | more e ih0 ih1 =>
      rw [a389_pow_add_two h e]
      calc |E389Q.LFunction p * E389Q.LFunction (p ^ (e + 1)) - p * E389Q.LFunction (p ^ e)|
          ≤ |E389Q.LFunction p| * |E389Q.LFunction (p ^ (e + 1))| +
              p * |E389Q.LFunction (p ^ e)| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hp0]
        _ ≤ p * (2 ^ (e + 1) * (p : ℤ) ^ (e + 1)) + p * (2 ^ e * (p : ℤ) ^ e) := by
            gcongr
        _ ≤ 2 ^ (e + 2) * (p : ℤ) ^ (e + 2) := by
            have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
            have hpe : (0 : ℤ) ≤ 2 ^ e * (p : ℤ) ^ (e + 1) := by positivity
            have : p * (2 ^ (e + 1) * (p : ℤ) ^ (e + 1)) + p * (2 ^ e * (p : ℤ) ^ e) =
                2 ^ e * (p : ℤ) ^ (e + 1) * (2 * p + 1) := by ring
            rw [this, show (2 : ℤ) ^ (e + 2) * (p : ℤ) ^ (e + 2) =
              2 ^ e * (p : ℤ) ^ (e + 1) * (4 * p) by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) hpe

/-- **`|aₙ(E)| ≤ n²` for every `n`.** -/
theorem abs_LFunction_le_sq (n : ℕ) : |E389Q.LFunction n| ≤ (n : ℤ) ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp _ =>
    have : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    refine (abs_LFunction_prime_pow_le p e).trans ?_
    push_cast
    calc (2 : ℤ) ^ e * (p : ℤ) ^ e ≤ (p : ℤ) ^ e * (p : ℤ) ^ e :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 e) (by positivity)
      _ = ((p : ℤ) ^ e) ^ 2 := by ring
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [a389_mul hab, abs_mul]
    push_cast
    rw [mul_pow]
    exact mul_le_mul iha ihb (abs_nonneg _) (by positivity)

/-- The real coefficients `cₙ = aₙ(E)`. -/
def c389 (n : ℕ) : ℝ := (E389Q.LFunction n : ℝ)

theorem abs_c389_le (n : ℕ) : |c389 n| ≤ (n : ℝ) ^ 2 := by
  rw [c389, ← Int.cast_abs]
  exact_mod_cast abs_LFunction_le_sq n

/-! ### Enclosures of `x = 2π/√389`, `1/x`, `e^{−x}` -/

theorem sqrt389_gt : (19.723 : ℝ) < Real.sqrt 389 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt389_lt : Real.sqrt 389 < 19.7231 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem x389_gt : (0.31856 : ℝ) < x389 := by
  rw [x389, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_gt_d6, sqrt389_lt]

theorem x389_lt : x389 < 0.31858 := by
  rw [x389, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_lt_d6, sqrt389_gt]

theorem inv_x389_gt : (3.1389 : ℝ) < x389⁻¹ := by
  rw [lt_inv_comm₀ (by norm_num) x389_pos]
  have := x389_lt
  norm_num at this ⊢
  linarith

theorem inv_x389_lt : x389⁻¹ < 3.1392 := by
  rw [inv_lt_comm₀ x389_pos (by norm_num)]
  have := x389_gt
  norm_num at this ⊢
  linarith

theorem exp_neg_x389_gt : (0.72718 : ℝ) < Real.exp (-x389) := by
  have h := Real.exp_bound (x := -(0.31858 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8) (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-(15929 / 50000 : ℝ)) < Real.exp (-x389) :=
    Real.exp_lt_exp.2 (by have := x389_lt; norm_num at this ⊢; linarith)
  linarith

theorem exp_neg_x389_lt : Real.exp (-x389) < 0.7272 := by
  have h := Real.exp_bound (x := -(0.31856 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8) (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-x389) < Real.exp (-(1991 / 6250 : ℝ)) :=
    Real.exp_lt_exp.2 (by have := x389_gt; norm_num at this ⊢; linarith)
  linarith

theorem exp_neg_mul_eq (y : ℝ) (n : ℕ) : Real.exp (-(n * y)) = Real.exp (-y) ^ n := by
  rw [← Real.exp_natCast_mul]
  ring_nf

/-! ### The bounds on `K(x)`, `K(2x)`, `K(3x)` and `K(mx)` -/

/-- The three chord pieces at `y`, in powers of `e^{−y}` and `1/y`. -/
theorem chordSum_eq {y : ℝ} (hy : 0 < y) :
    chordPiece y 2 + chordPiece y 4 + chordPiece y 8 =
      Real.log 2 ^ 2 * (Real.exp (-y) ^ 2 * (y⁻¹ + y⁻¹ ^ 2 + y⁻¹ ^ 3 / 2) -
        Real.exp (-y) ^ 4 * (y⁻¹ ^ 2 + 3 * y⁻¹ ^ 3 / 8) -
        Real.exp (-y) ^ 8 * (3 * y⁻¹ ^ 2 / 4 + 3 * y⁻¹ ^ 3 / 32) -
        Real.exp (-y) ^ 16 * (16 * y⁻¹ + y⁻¹ ^ 2 + y⁻¹ ^ 3 / 32)) := by
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have e : ∀ n : ℕ, Real.exp (-y * n) = Real.exp (-y) ^ n := fun n ↦ by
    rw [← exp_neg_mul_eq]; ring_nf
  have e2 := e 2
  have e4 := e 4
  have e8 := e 8
  have e16 := e 16
  push_cast at e2 e4 e8 e16
  simp only [chordPiece, sqQ, l4, l8]
  rw [show -y * (2 * 2) = -y * 4 by ring, show -y * (2 * 4) = -y * 8 by ring,
    show -y * (2 * 8) = -y * 16 by ring, e2, e4, e8, e16]
  field_simp
  ring

/-- **`K(x) ≥ 3.779`**, by the chords on `[2, 16]`. -/
theorem K_x389_ge : (3.779 : ℝ) ≤ K x389 := by
  have h := le_K_chords x389_pos
  rw [chordSum_eq x389_pos] at h
  have hE1 := exp_neg_x389_gt
  have hE2 := exp_neg_x389_lt
  have hu1 := inv_x389_gt
  have hu2 := inv_x389_lt
  have hl1 := Real.log_two_gt_d9
  set E := Real.exp (-x389)
  set u := x389⁻¹
  have t1 : (0.72718 : ℝ) ^ 2 * (3.1389 + 3.1389 ^ 2 + 3.1389 ^ 3 / 2) ≤
      E ^ 2 * (u + u ^ 2 + u ^ 3 / 2) := by gcongr
  have t2 : E ^ 4 * (u ^ 2 + 3 * u ^ 3 / 8) ≤
      (0.7272 : ℝ) ^ 4 * (3.1392 ^ 2 + 3 * 3.1392 ^ 3 / 8) := by
    gcongr
  have t3 : E ^ 8 * (3 * u ^ 2 / 4 + 3 * u ^ 3 / 32) ≤
      (0.7272 : ℝ) ^ 8 * (3 * 3.1392 ^ 2 / 4 + 3 * 3.1392 ^ 3 / 32) := by gcongr
  have t4 : E ^ 16 * (16 * u + u ^ 2 + u ^ 3 / 32) ≤
      (0.7272 : ℝ) ^ 16 * (16 * 3.1392 + 3.1392 ^ 2 + 3.1392 ^ 3 / 32) := by gcongr
  have hB : (7.868 : ℝ) ≤ E ^ 2 * (u + u ^ 2 + u ^ 3 / 2) - E ^ 4 * (u ^ 2 + 3 * u ^ 3 / 8) -
      E ^ 8 * (3 * u ^ 2 / 4 + 3 * u ^ 3 / 32) - E ^ 16 * (16 * u + u ^ 2 + u ^ 3 / 32) := by
    norm_num at t1 t2 t3 t4 ⊢
    linarith
  have hl : (0.6931471803 : ℝ) ^ 2 ≤ Real.log 2 ^ 2 := pow_le_pow_left₀ (by norm_num) hl1.le 2
  calc (3.779 : ℝ) ≤ 0.6931471803 ^ 2 * 7.868 := by norm_num
    _ ≤ Real.log 2 ^ 2 * (E ^ 2 * (u + u ^ 2 + u ^ 3 / 2) - E ^ 4 * (u ^ 2 + 3 * u ^ 3 / 8) -
        E ^ 8 * (3 * u ^ 2 / 4 + 3 * u ^ 3 / 32) - E ^ 16 * (16 * u + u ^ 2 + u ^ 3 / 32)) :=
      mul_le_mul hl hB (by norm_num) (sq_nonneg _)
    _ ≤ K x389 := h

/-- **`K(2x) ≤ 1.0064`**, by the tangent at 4. -/
theorem K_two_x389_le : K (2 * x389) ≤ 1.0064 := by
  have h := K_le_tangent (mul_pos two_pos x389_pos) (by norm_num : (0 : ℝ) < 4)
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hE1 := exp_neg_x389_gt
  have hE2 := exp_neg_x389_lt
  have hu1 := inv_x389_gt
  have hu2 := inv_x389_lt
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  rw [show -(2 * x389) = -((2 : ℕ) * x389) by norm_num, exp_neg_mul_eq, sqQ, l4] at h
  have hx := x389_pos
  set E := Real.exp (-x389)
  set u := x389⁻¹
  have hval : E ^ 2 * ((2 * Real.log 2 - 1 + 4⁻¹ * 1) ^ 2 / (2 * x389) +
      2 * 4⁻¹ * (2 * Real.log 2 - 1 + 4⁻¹ * 1) / (2 * x389) ^ 2 + 2 * 4⁻¹ ^ 2 / (2 * x389) ^ 3) =
      E ^ 2 * ((2 * Real.log 2 - 3 / 4) ^ 2 * u / 2 + (2 * Real.log 2 - 3 / 4) * u ^ 2 / 8 +
        u ^ 3 / 64) := by
    simp only [u]
    field_simp
    ring
  rw [hval] at h
  have hw0 : 0 ≤ 2 * Real.log 2 - 3 / 4 := by linarith
  have hw : 2 * Real.log 2 - 3 / 4 ≤ 2 * 0.6931471808 - 3 / 4 := by linarith
  have t : E ^ 2 * ((2 * Real.log 2 - 3 / 4) ^ 2 * u / 2 + (2 * Real.log 2 - 3 / 4) * u ^ 2 / 8 +
      u ^ 3 / 64) ≤
      (0.7272 : ℝ) ^ 2 * ((2 * 0.6931471808 - 3 / 4) ^ 2 * 3.1392 / 2 +
        (2 * 0.6931471808 - 3 / 4) * 3.1392 ^ 2 / 8 + 3.1392 ^ 3 / 64) := by
    gcongr
  have hn : (0.7272 : ℝ) ^ 2 * ((2 * 0.6931471808 - 3 / 4) ^ 2 * 3.1392 / 2 +
      (2 * 0.6931471808 - 3 / 4) * 3.1392 ^ 2 / 8 + 3.1392 ^ 3 / 64) ≤ 1.0064 := by norm_num
  linarith

/-- **`K(3x) ≤ 0.3167`**, by the tangent at 2. -/
theorem K_three_x389_le : K (3 * x389) ≤ 0.3167 := by
  have h := K_le_tangent (mul_pos three_pos x389_pos) (by norm_num : (0 : ℝ) < 2)
  have hE1 := exp_neg_x389_gt
  have hE2 := exp_neg_x389_lt
  have hu1 := inv_x389_gt
  have hu2 := inv_x389_lt
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  rw [show -(3 * x389) = -((3 : ℕ) * x389) by norm_num, exp_neg_mul_eq, sqQ] at h
  have hx := x389_pos
  set E := Real.exp (-x389)
  set u := x389⁻¹
  have hval : E ^ 3 * ((Real.log 2 - 1 + 2⁻¹ * 1) ^ 2 / (3 * x389) +
      2 * 2⁻¹ * (Real.log 2 - 1 + 2⁻¹ * 1) / (3 * x389) ^ 2 + 2 * 2⁻¹ ^ 2 / (3 * x389) ^ 3) =
      E ^ 3 * ((Real.log 2 - 1 / 2) ^ 2 * u / 3 + (Real.log 2 - 1 / 2) * u ^ 2 / 9 +
        u ^ 3 / 54) := by
    simp only [u]
    field_simp
    ring
  rw [hval] at h
  have hw0 : 0 ≤ Real.log 2 - 1 / 2 := by linarith
  have hw : Real.log 2 - 1 / 2 ≤ 0.6931471808 - 1 / 2 := by linarith
  have t : E ^ 3 * ((Real.log 2 - 1 / 2) ^ 2 * u / 3 + (Real.log 2 - 1 / 2) * u ^ 2 / 9 +
      u ^ 3 / 54) ≤
      (0.7272 : ℝ) ^ 3 * ((0.6931471808 - 1 / 2) ^ 2 * 3.1392 / 3 +
        (0.6931471808 - 1 / 2) * 3.1392 ^ 2 / 9 + 3.1392 ^ 3 / 54) := by
    gcongr
  have hn : (0.7272 : ℝ) ^ 3 * ((0.6931471808 - 1 / 2) ^ 2 * 3.1392 / 3 +
      (0.6931471808 - 1 / 2) * 3.1392 ^ 2 / 9 + 3.1392 ^ 3 / 54) ≤ 0.3167 := by norm_num
  linarith

/-- **`K(m x) ≤ 2 · 0.7272^m · 3.1392³/m³`** for `m ≥ 1`. -/
theorem K_mul_x389_le (m : ℕ) (hm : 1 ≤ m) :
    K (m * x389) ≤ 2 * 0.7272 ^ m * 3.1392 ^ 3 / (m : ℝ) ^ 3 := by
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx := x389_pos
  refine (K_le_crude (mul_pos hm1 hx)).trans ?_
  rw [exp_neg_mul_eq, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hE := exp_neg_x389_lt
  have hu := inv_x389_lt
  have hE0 := (Real.exp_pos (-x389)).le
  have hux : x389⁻¹ ^ 3 * x389 ^ 3 = 1 := by field_simp
  have hpow : Real.exp (-x389) ^ m ≤ 0.7272 ^ m := pow_le_pow_left₀ hE0 hE.le m
  have hu3 : 1 ≤ 3.1392 ^ 3 * x389 ^ 3 := by
    calc (1 : ℝ) = x389⁻¹ ^ 3 * x389 ^ 3 := hux.symm
      _ ≤ 3.1392 ^ 3 * x389 ^ 3 := by gcongr
  calc 2 * Real.exp (-x389) ^ m * ((m : ℝ) ^ 3)
      ≤ 2 * 0.7272 ^ m * ((m : ℝ) ^ 3) * 1 := by rw [mul_one]; gcongr
    _ ≤ 2 * 0.7272 ^ m * ((m : ℝ) ^ 3) * (3.1392 ^ 3 * x389 ^ 3) := by gcongr
    _ = 2 * 0.7272 ^ m * 3.1392 ^ 3 * ((m : ℝ) ^ 3 * x389 ^ 3) := by ring

/-- One term `cₘ K(mx)` is at least `min(cₘ, 0)` times the crude bound. -/
theorem term_ge (m : ℕ) (hm : 1 ≤ m) {v : ℤ} (hv : E389Q.LFunction m = v) :
    min (v : ℝ) 0 * (2 * 0.7272 ^ m * 3.1392 ^ 3 / (m : ℝ) ^ 3) ≤ c389 m * K (m * x389) := by
  rw [c389, hv]
  have hK := K_mul_x389_le m hm
  have hK0 := K_nonneg (m * x389)
  rcases le_or_gt 0 (v : ℝ) with h | h
  · rw [min_eq_right h, zero_mul]
    exact mul_nonneg h hK0
  · rw [min_eq_left h.le]
    exact mul_le_mul_of_nonpos_left hK h.le

/-! ### `Σ aₙ K(n x) ≥ 0.44` -/

theorem summable389 : Summable fun m : ℕ ↦ c389 m * K (m * x389) :=
  summable_c_mul_K abs_c389_le

/-- **The tail `n ≥ 21`** is at least `−2 · 3.1392³ · 0.7272²¹/(1 − 0.7272)`. -/
theorem tail389_ge :
    -(2 * 3.1392 ^ 3 * 0.7272 ^ 21 / (1 - 0.7272)) ≤
      ∑' m : ℕ, c389 (m + 21) * K (((m + 21 : ℕ) : ℝ) * x389) := by
  have hs := (summable_nat_add_iff (f := fun m : ℕ ↦ c389 m * K (m * x389)) 21).2 summable389
  have hg : Summable fun m : ℕ ↦ -(2 * 3.1392 ^ 3 * 0.7272 ^ 21) * (0.7272 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeom : ∑' m : ℕ, -(2 * 3.1392 ^ 3 * 0.7272 ^ 21) * (0.7272 : ℝ) ^ m =
      -(2 * 3.1392 ^ 3 * 0.7272 ^ 21 / (1 - 0.7272)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [← hgeom]
  refine hg.tsum_le_tsum (fun m ↦ ?_) hs
  have h := abs_c_mul_K_le abs_c389_le (m + 21)
  have habs := neg_abs_le (c389 (m + 21) * K (((m + 21 : ℕ) : ℝ) * x389))
  rw [abs_mul, abs_of_nonneg (K_nonneg _)] at habs
  have hx := x389_pos
  have hE := exp_neg_x389_lt
  have hE0 := (Real.exp_pos (-x389)).le
  have hu := inv_x389_lt
  have hb : 2 / x389 ^ 3 * Real.exp (-x389) ^ (m + 21) ≤
      2 * 3.1392 ^ 3 * 0.7272 ^ 21 * (0.7272 : ℝ) ^ m := by
    rw [div_eq_mul_inv, ← inv_pow, pow_add]
    have h1 : x389⁻¹ ^ 3 ≤ 3.1392 ^ 3 := pow_le_pow_left₀ (inv_pos.2 hx).le hu.le 3
    have h2 : Real.exp (-x389) ^ m ≤ 0.7272 ^ m := pow_le_pow_left₀ hE0 hE.le m
    have h3 : Real.exp (-x389) ^ 21 ≤ 0.7272 ^ 21 := pow_le_pow_left₀ hE0 hE.le 21
    calc 2 * x389⁻¹ ^ 3 * (Real.exp (-x389) ^ m * Real.exp (-x389) ^ 21)
        ≤ 2 * 3.1392 ^ 3 * (0.7272 ^ m * 0.7272 ^ 21) := by gcongr
      _ = 2 * 3.1392 ^ 3 * 0.7272 ^ 21 * (0.7272 : ℝ) ^ m := by ring
  linarith

/-- **`Σ aₙ K(n x) ≥ 0.44`.** -/
theorem series389_ge : (0.44 : ℝ) ≤ ∑' m : ℕ, c389 m * K (m * x389) := by
  rw [← summable389.sum_add_tsum_nat_add 21]
  have ht := tail389_ge
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have f1 : (3.779 : ℝ) ≤ c389 1 * K (((1 : ℕ) : ℝ) * x389) := by
    rw [c389, a389_one]; simpa using K_x389_ge
  have f2 : -(2 * 1.0064 : ℝ) ≤ c389 2 * K (((2 : ℕ) : ℝ) * x389) := by
    rw [c389, a389_two]; push_cast; linarith [K_two_x389_le]
  have f3 : -(2 * 0.3167 : ℝ) ≤ c389 3 * K (((3 : ℕ) : ℝ) * x389) := by
    rw [c389, a389_three]; push_cast; linarith [K_three_x389_le]
  have f4 := term_ge 4 (by norm_num) a389_four
  have f5 := term_ge 5 (by norm_num) a389_five
  have f6 := term_ge 6 (by norm_num) a389_six
  have f7 := term_ge 7 (by norm_num) a389_seven
  have f8 := term_ge 8 (by norm_num) a389_eight
  have f9 := term_ge 9 (by norm_num) a389_nine
  have f10 := term_ge 10 (by norm_num) a389_ten
  have f11 := term_ge 11 (by norm_num) a389_eleven
  have f12 := term_ge 12 (by norm_num) a389_twelve
  have f13 := term_ge 13 (by norm_num) a389_thirteen
  have f14 := term_ge 14 (by norm_num) a389_fourteen
  have f15 := term_ge 15 (by norm_num) a389_fifteen
  have f16 := term_ge 16 (by norm_num) a389_sixteen
  have f17 := term_ge 17 (by norm_num) a389_seventeen
  have f18 := term_ge 18 (by norm_num) a389_eighteen
  have f19 := term_ge 19 (by norm_num) a389_nineteen
  have f20 := term_ge 20 (by norm_num) a389_twenty
  norm_num at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 ht ⊢
  have f0 : c389 0 * K 0 = 0 := by simp [c389]
  linarith

theorem series389_pos : 0 < ∑' m : ℕ, c389 m * K (m * x389) :=
  lt_of_lt_of_le (by norm_num) series389_ge

/-! ### S52's input from modularity alone, and from the traces -/

/-- **S52's `Modularity389` from the coefficient identity alone**: its two local fields
`a₂(E) = −2` and `a₃₈₉(E) = 1` are theorems (`a389_two`, `a389_389`). -/
def modularity389 (f : Newform 389 2) (hχ : f.χ = 1)
    (hcoeff : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E389Q.LFunction n : ℂ)) :
    Modularity389 where
  f := f
  hχ := hχ
  coeff := hcoeff
  LFunction389_apply_2 := a389_two
  LFunction389_apply_389 := a389_389

theorem ofUnitHom_one_apply_of_coprime389 {p : ℕ} (hp : Nat.Coprime p 389) :
    (MulChar.ofUnitHom (1 : (ZMod 389)ˣ →* ℂˣ) : DirichletCharacter ℂ 389) p = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp, MulChar.ofUnitHom_coe]
  simp

theorem ofUnitHom_one_apply_389 :
    (MulChar.ofUnitHom (1 : (ZMod 389)ˣ →* ℂˣ) : DirichletCharacter ℂ 389) (389 : ℕ) = 0 := by
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.natCast_self]
  exact not_isUnit_zero

variable {f : Newform 389 2}

/-- The Hecke recursion of `f` at a prime `p ≠ 389`. -/
theorem coeff_prime_pow_add_two (hχ : f.χ = 1) {p : ℕ} (hp : p.Prime) (h389 : p ≠ 389)
    (e : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff (p ^ (e + 2)) =
      (qExpansion 1 f.toCuspForm).coeff p * (qExpansion 1 f.toCuspForm).coeff (p ^ (e + 1)) -
        p * (qExpansion 1 f.toCuspForm).coeff (p ^ e) := by
  have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one hp e
  have hc : Nat.Coprime p 389 := (Nat.coprime_primes hp (by norm_num)).2 h389
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, hχ] at h
  rw [h, ofUnitHom_one_apply_of_coprime389 hc]
  norm_num

/-- `a(389^{e+2}) = a₃₈₉ a(389^{e+1})` for `f` (the character vanishes at 389). -/
theorem coeff_389_pow_add_two (hχ : f.χ = 1) (e : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff (389 ^ (e + 2)) =
      (qExpansion 1 f.toCuspForm).coeff 389 *
        (qExpansion 1 f.toCuspForm).coeff (389 ^ (e + 1)) := by
  have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one
    (by norm_num : Nat.Prime 389) e
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, hχ] at h
  rw [h, ofUnitHom_one_apply_389]
  ring

variable (f) in
/-- **The trace input**: `a_p(f)` is the trace of Frobenius of `389a1 mod p` at every prime `p`
(Eichler–Shimura; at `p = 389`, `a₃₈₉(f) = 1`). -/
def Traces389 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (qExpansion 1 f.toCuspForm).coeff p =
    ((curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ)

/-- **Modularity of 389a1 from the traces**: `aₙ(f) = aₙ(E)` for every `n`. -/
theorem coeff_eq_of_traces (hχ : f.χ = 1) (htr : Traces389 f) (n : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff n = (E389Q.LFunction n : ℂ) := by
  have h1 : (qExpansion 1 f.toCuspForm).coeff 1 = 1 := f.toEigenform_qExpansion_coeff_one
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    have hap : (qExpansion 1 f.toCuspForm).coeff p = (E389Q.LFunction p : ℂ) := by
      rw [htr p, LFunction_E389Q_prime_eq_trace]
    by_cases h389 : p = 389
    · subst h389
      induction e using Nat.twoStepInduction with
      | zero => simp [h1]
      | one => simpa using hap
      | more e _ ih1 =>
        rw [coeff_389_pow_add_two hχ e, ih1, hap, LFunction_baseChange_prime_pow_of_dvd curve389a1
          389 (by rw [Δ_curve389a1]; norm_num) (by rw [Δ_curve389a1]; norm_num),
          LFunction_baseChange_prime_pow_of_dvd curve389a1 389 (by rw [Δ_curve389a1]; norm_num)
          (by rw [Δ_curve389a1]; norm_num), ← LFunction_E389Q_prime_eq_trace]
        push_cast
        ring
    · induction e using Nat.twoStepInduction with
      | zero => simp [h1]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [coeff_prime_pow_add_two hχ hp h389 e, a389_pow_add_two h389 e, ih0, ih1, hap]
        push_cast
        ring
  | zero =>
    rw [CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (one_mem_strictPeriods_Gamma1_map 389)]
    simp
  | one => simp [h1]
  | coprime a b _ _ hab iha ihb =>
    have hm := f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hab
    simp only [Newform.toEigenform_toCuspForm] at hm
    rw [hm, a389_mul hab, iha, ihb]
    push_cast
    ring

/-- **S52's `Modularity389` from the trace input.** -/
def modularity389_of_traces (hχ : f.χ = 1) (htr : Traces389 f) : Modularity389 :=
  modularity389 f hχ (coeff_eq_of_traces hχ htr)

end TauTrack.BSDLadder.Rank389

/-! ### Rank two -/

namespace TauTrack.S52.Modularity389

open TauTrack.BSDLadder.Rank389 TauTrack.S51

variable (M : Modularity389)
include M

theorem coeff_eq_c389 (m : ℕ) : (qExpansion 1 M.f.toCuspForm).coeff m = (c389 m : ℂ) := by
  rw [M.coeff m, c389, Complex.ofReal_intCast]

theorem coeff_two : (qExpansion 1 M.f.toCuspForm).coeff 2 = -2 := by
  rw [M.coeff, a389_two]; push_cast; ring

theorem coeff_389 : (qExpansion 1 M.f.toCuspForm).coeff 389 = 1 := by
  rw [M.coeff, M.LFunction389_apply_389]; push_cast; ring

/-- **The analytic rank of the newform of 389a1 is exactly 2.** -/
theorem analyticRank_eq_two : M.f.analyticRank (by norm_num : (0 : ℤ) < 2) = 2 :=
  analyticRank_eq_two_of_series M.hχ M.coeff_two M.coeff_389 M.coeff_eq_c389 abs_c389_le
    series389_pos.ne'

/-- **`L″(f, 1) = 2x S`**, `x = 2π/√389`, `S = Σ aₙ K(n x)`. -/
theorem deriv_deriv_L_eq :
    deriv (deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm)) 1 =
      ((2 * x389 * ∑' m : ℕ, c389 m * K (m * x389) : ℝ) : ℂ) :=
  deriv_deriv_L_eq_series M.hχ M.coeff_two M.coeff_389 M.coeff_eq_c389 abs_c389_le

/-- **`L″(f, 1) ≥ 2 · 0.3185 · 0.44 > 0`.** -/
theorem deriv_deriv_L_pos :
    (0.28 : ℝ) ≤
      (deriv (deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm)) 1).re := by
  rw [M.deriv_deriv_L_eq, Complex.ofReal_re]
  have h1 := series389_ge
  have h2 := x389_gt
  nlinarith

/-- **Order exactly two**: every continuation of `L(389a1, s)` to an open set containing 1
vanishes there to order exactly 2. -/
theorem analyticOrderNatAt_eq_two_389a1 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = 2 := by
  rw [M.analyticOrderNatAt_eq hF h₁, M.analyticRank_eq_two]

/-- **The rank clause of BSD for 389a1**: `ord_{s=1} L(E, s) = rank E(ℚ) = 2`, under S52's
modularity input. -/
theorem analyticOrderNatAt_eq_finrank_389a1 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = Module.finrank ℤ E389Q.toAffine.Point := by
  rw [M.analyticOrderNatAt_eq_two_389a1 hF h₁, finrank_point_curve389a1]

end TauTrack.S52.Modularity389

namespace TauTrack.BSDLadder.Rank389

open TauTrack.S52

/-- **Analytic rank two from the trace input**: a newform of level 389 with trivial nebentypus
whose `a_p` are the traces of Frobenius of 389a1 has analytic rank exactly 2. -/
theorem analyticRank_eq_two_of_traces {f : Newform 389 2} (hχ : f.χ = 1) (htr : Traces389 f) :
    f.analyticRank (by norm_num : (0 : ℤ) < 2) = 2 :=
  (modularity389_of_traces hχ htr).analyticRank_eq_two

/-- **The rank clause of BSD for 389a1 from the trace input**: every continuation of `L(E, s)`
to an open set containing 1 vanishes there to order exactly `rank E(ℚ) = 2`. -/
theorem analyticOrderNatAt_eq_finrank_389a1_of_traces {f : Newform 389 2} (hχ : f.χ = 1)
    (htr : Traces389 f) ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = Module.finrank ℤ E389Q.toAffine.Point :=
  (modularity389_of_traces hχ htr).analyticOrderNatAt_eq_finrank_389a1 hF h₁

end TauTrack.BSDLadder.Rank389
