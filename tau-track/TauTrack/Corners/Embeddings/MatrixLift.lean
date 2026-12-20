module

public import TauTrack.Corners.Embeddings.GrossLink
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import all Mathlib.Algebra.Ring.Subring.Defs
import all Mathlib.Computability.TuringMachine.Config
import all Mathlib.LinearAlgebra.Matrix.Adjugate
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import all TauTrack.MassFormula.ResidueAlgebra
import Aesop.Search.Queue
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Subring.Basic
import TauCeti.RingTheory.Subring.Torsion
import TauCeti.RingTheory.Valuation.Pair
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.CubicDiscriminant
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import TauCeti.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.ExteriorPower
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Perfect
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.Algebra.LinearRecurrence.OrderTwo
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.Invariant
import TauCeti.Algebra.Module.Submodule.Ker
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZMod.Span.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.Algebra.MonoidAlgebra.TensorProduct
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
import TauCeti.Algebra.Order.Field.HalfInteger
import TauCeti.Algebra.Order.Field.SquareGap
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.QDerivative
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Prime.Basic
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Commutator
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Algebra.Ring.TwoPowMulThreePow
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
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
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Analytic.Reflection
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
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Measurable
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
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Group
import TauCeti.Analysis.Complex.Fuchsian.Polygon.CuspDatum
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.IdealVertex.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.NormalForm
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.HorodiscChart
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Macbeath
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Neighbours
import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive
import TauCeti.Analysis.Complex.UpperHalfPlane.SemicircleHeight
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
import TauCeti.Analysis.Contour.Residue.Quotient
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
import TauCeti.Analysis.Fourier.Poisson.Periodic
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Fourier.Uniqueness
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
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Trace
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.StrictCauchySchwarz
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.InnerProductSpace.TwoDim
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
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.Polynomial.CoeffBound
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.PositiveDefinite.Kernel.Bounds
import TauCeti.Analysis.Real.PowerClasses
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.SpecialFunctions.Exp.Summable
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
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
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Groupoid.SingleObj
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Linear.Yoneda
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.DFinsupp.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.ENNReal
import TauCeti.Data.ENat.Monoid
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
import TauCeti.Data.Int.DivMod
import TauCeti.Data.Int.GCD
import TauCeti.Data.Int.Interval
import TauCeti.Data.Int.LinearCongruence
import TauCeti.Data.Int.MulPred
import TauCeti.Data.Int.Progression
import TauCeti.Data.Int.Round
import TauCeti.Data.Int.Sign
import TauCeti.Data.Int.SumSquares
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
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Pow
import TauCeti.Data.Nat.Prime.IntCast
import TauCeti.Data.Nat.Squarefree
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Rat.PrimitiveDenominator
import TauCeti.Data.Set.Finite
import TauCeti.Data.Set.Lattice
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Eight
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
import TauCeti.FieldTheory.Finite.EulerCriterion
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
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.Mobius
import TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
import TauCeti.FieldTheory.IsAlgClosed.PowerClasses
import TauCeti.FieldTheory.Kummer.Cyclic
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
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.ExponentPrime
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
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
import TauCeti.GroupTheory.JorgensenSequence
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.Rank
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.BilinearForm.Even.Henselian
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Odd.LocalRing
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
import TauCeti.LinearAlgebra.CliffordAlgebra.ParitySwap
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.Zero
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Subspace
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum.AffineLagrangian
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.VanDerBlij
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.CosetNorm
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Metabolic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Antitranspose
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Split
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.StdBasis
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.LinearAlgebra.QuadraticForm.Even
import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.FourSquares
import TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
import TauCeti.LinearAlgebra.QuadraticForm.QuaternaryDescent
import TauCeti.LinearAlgebra.QuadraticForm.Standard
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.SesquilinearForm.TorsionFree
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Prod.Index
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Basic
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Path
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.EssSup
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
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.Action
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
import TauCeti.MeasureTheory.Integral.Hausdorff.FiberCardinality
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow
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
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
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
import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.Chebyshev.LogFactorial
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import TauCeti.NumberTheory.Chebyshev.PrimeTail
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.CoprimeNorm
import TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.FrobeniusGeneration
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.HerbrandQuotient
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SecondInequality
import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Classification
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.NumberTheory.DirichletCharacter.OddPrimePower.Quadratic
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.FloorSum
import TauCeti.NumberTheory.GCDMatrix
import TauCeti.NumberTheory.HeckeRing.GL2.AntiInvolution
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CoprimeRepresentative
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.HilbertSymbol.IsAlgClosed
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Unimodular
import TauCeti.NumberTheory.IntegralLattice.Localization.Characteristic
import TauCeti.NumberTheory.IntegralLattice.UnimodularGenus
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
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.LegendreSymbol.SquareClass
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.DiscreteValuationRing
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.IntegerRing.Quotient
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.DirectIndex
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Eisenstein.Count
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Eisenstein.OddDefect
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Index
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.OddDefect
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.SquareClass
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.UnitQuotient
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Formula
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddValuation
import TauCeti.NumberTheory.LocalField.QuadraticForm.Ramification.Dictionary
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.UnitFiltration.Map
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Square
import TauCeti.NumberTheory.LocalField.UnitFiltration.Quotient
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.NumberTheory.LocalField.Unramified.Reduction
import TauCeti.NumberTheory.Mertens.Basic
import TauCeti.NumberTheory.Mertens.CofinalCutoff
import TauCeti.NumberTheory.Modular.Acyclicity
import TauCeti.NumberTheory.ModularForms.AtkinLehner.DoubleCoset
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.DedekindEta.Scaled.Kronecker
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Squarefree
import TauCeti.NumberTheory.ModularForms.EllipticPoints
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.FiniteZeros
import TauCeti.NumberTheory.ModularForms.Fricke.Hecke
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Conjugation
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientCriterion
import TauCeti.NumberTheory.ModularForms.JacobiTheta.EtaQuotient
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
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
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.ClassNumber
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Hyperbolic
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Parabolic
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Translation
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Injective
import TauCeti.NumberTheory.ModularForms.Petersson.Conjugate
import TauCeti.NumberTheory.ModularForms.Primitive
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Examples
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Frobenius.SplitBasis
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Counting.Ray.Ideal.Count
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.LatticeCount
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.MainTerm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Support
import TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Reindex
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Tower
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.Kummer.SUnitRadical
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Ambiguous.Structure
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.NegOne
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Units
import TauCeti.NumberTheory.NumberField.Quadratic.Inert
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.NumberField.Units.Conjugate
import TauCeti.NumberTheory.NumberField.Units.Elimination.GoldenRatio
import TauCeti.NumberTheory.NumberField.Units.Normalization
import TauCeti.NumberTheory.NumberField.Units.PrimeDegree
import TauCeti.NumberTheory.Padics.AbsoluteValue
import TauCeti.NumberTheory.Padics.BilinearForm.OddUnimodular
import TauCeti.NumberTheory.Padics.BilinearForm.Unimodular
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.PrimeFactors.Bounds
import TauCeti.NumberTheory.QuadraticForm.CompletionTransport
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.NormForm
import TauCeti.NumberTheory.QuadraticForm.Global.Squares
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.NumberTheory.Real.GoldenRatio
import TauCeti.NumberTheory.SumPrimePow
import TauCeti.NumberTheory.ZetaValues
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Order.Filter.AtTopBot.Finset
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Hom.Basic
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Order.Interval.Set.UnorderedInterval
import TauCeti.Order.Northcott.Comparison
import TauCeti.Order.Preorder.Finite
import TauCeti.Order.SuccPred.IntermediateValue
import TauCeti.Order.WithBot
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel
import TauCeti.RepresentationTheory.Cyclic.Norm
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GaloisDescent.Range
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Naturality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Trans
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Character
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedComm
import TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import TauCeti.RepresentationTheory.Homological.TateCohomology.Lattice
import TauCeti.RepresentationTheory.Lattice
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.ClassGroup.CoprimeRepresentative
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
import TauCeti.RingTheory.DiscreteValuationRing.Monogenic
import TauCeti.RingTheory.DiscreteValuationRing.Norm
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.Finite.ArtinSchreier
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Norm.RelNorm
import TauCeti.RingTheory.Ideal.Pointwise
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.IntegralClosure.LinearSeparation
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.PurelyInseparable
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
import TauCeti.RingTheory.LocalRing.RamificationGroup.UnitFiltration
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.FiniteDimensional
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
import TauCeti.RingTheory.Norm.CharpolyRev
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Norm.Filtration
import TauCeti.RingTheory.Norm.Henselian
import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing
import TauCeti.RingTheory.Polynomial.Eisenstein.Minpoly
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
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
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
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.EqMod
import TauCeti.RingTheory.Valuation.FinsetDvd
import TauCeti.RingTheory.Valuation.FrobeniusElement
import TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
import TauCeti.RingTheory.Valuation.Irreducible
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Polynomial.Weighted
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Topology.Algebra.Algebra.Norm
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
import TauCeti.Topology.Algebra.InfiniteSum.PiProd
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Module.DualContinuity
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
import TauCeti.Topology.Algebra.RestrictedProduct.SecondCountable
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Closure
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Instances.Real.TSupport
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.IsometricSMul
import TauCeti.Topology.MetricSpace.PiNat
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

/-!
# Hensel lifting of matrix units `O / ℓ^k O ≃+* M₂(ℤ/ℓ^k ℤ)` and `ℓ`-adic isotropy

Given an order `O ⊆ ℍ[ℚ, c₁, 0, c₃]` (`IntOrder O`) and `MatrixUnits O N` (elements `e, u, v ∈ O`
reducing to `E₁₁, E₁₂, E₂₁` modulo `N`, `MassFormula.Residue.MatrixUnits`), this module constructs:

1. `matrixUnits_dvd_nrdZ_and_trdZ` / `matrixUnits_dvd_uv`: `N ∣ nrdZ e`, `N ∣ trdZ e − 1`, and
   `N ∣ trdZ u, trdZ v, nrdZ u, nrdZ v`.
2. `liftMatrixUnitsSq`: **Newton–Hensel squaring** `MatrixUnits O N → MatrixUnits O (N²)` via
   `e' = 3 e² − 2 e³`, `u' = e' u (1 − e')`, `v' = (2 − trdZ(u' (1 − e') v e')) • (1 − e') v e'`,
   satisfying `e' ≡ e`, `u' ≡ u`, `v' ≡ v (mod N)` — valid for every `N ≥ 1`, including `N = 2^k`.
3. `matrixUnitsPow` / `exists_matrixUnitsPow_of_glue`: lifting `MatrixUnits O ℓ` to
   `MatrixUnits O (ℓ ^ k)` for every prime `ℓ ≠ q` and every `k`.
4. `matRepOfMatrixUnits`: **the surjective ring homomorphism `O →+* M₂(ZMod N)`** with kernel `N O`,
   preserving trace (`Matrix.trace = trdZ`), determinant (`Matrix.det = nrdZ`), and adjugate
   (`adjugate = star`).
5. `exists_pure_im_padic_isotropic_of_glue`: **at every prime `ℓ ≠ q` (including `ℓ = 2`), the
   pure-imaginary ternary form `−c₁ x² − c₃ y² + c₁ c₃ z²` is isotropic over `ℚ_[ℓ]`**, proved
   uniformly by taking the `ℓ`-adic limit of the lifted nilpotent elements `u_n ∈ O`.

Classical (recalled): idempotent lifting in noncommutative rings (`e ↦ 3e² − 2e³`), Wedderburn /
local matrix isomorphism `O ⊗ ℤ_ℓ ≅ M₂(ℤ_ℓ)` for `ℓ ∤ disc(B)` (Voight, *Quaternion Algebras*,
§10.4 and §23.2). No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix Filter Topology

namespace TauTrack.Corners.Embeddings

open TauTrack.GrossZagier
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.MassFormula TauTrack.MassFormula.Residue

variable {c₁ c₃ : ℚ}

/-! ## Residue arithmetic modulo arbitrary `N : ℕ` -/

section ResModN

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- Integer casts commute with all elements of `O`. -/
theorem intCast_mul_comm_order (a : ℤ) (x : O) : x * (a : O) = (a : O) * x := by
  apply Subtype.ext
  rw [Subring.coe_mul, Subring.coe_mul, MassFormula.Residue.coe_intCast]
  ext <;> (simp; ring)

/-- Natural casts commute with all elements of `O`. -/
theorem natCast_mul_comm_order (n : ℕ) (x : O) : x * (n : O) = (n : O) * x := by
  have := intCast_mul_comm_order (n : ℤ) x
  simpa using this

/-- An integer scalar vanishes in `Res O N` iff `N ∣ a` (using `O ∩ ℚ = ℤ`). -/
theorem intCast_res_eq_zero_iff (hO : IntOrder O) {N : ℕ} (hN : 0 < N) (a : ℤ) :
    (a : Res O N) = 0 ↔ (N : ℤ) ∣ a := by
  constructor
  · intro h
    have h0 : toRes O N (a : O) = 0 := by rwa [map_intCast]
    obtain ⟨y, hy⟩ := toRes_eq_zero_iff.mp h0
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hy_coe : (y : ℍ[ℚ, c₁, 0, c₃]) = (((a : ℚ) / (N : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      have hval := congrArg Subtype.val hy
      rw [Subring.coe_mul, MassFormula.Residue.coe_intCast, Subring.coe_natCast] at hval
      have hsmul : (N : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) = ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        have h1 : (N : ℍ[ℚ, c₁, 0, c₃]) * (y : ℍ[ℚ, c₁, 0, c₃]) =
            (N : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) := by
          rw [← QuaternionAlgebra.coe_mul_eq_smul]; congr 1
        rw [← h1, ← hval]
      have h2 := congrArg ((N : ℚ)⁻¹ • ·) hsmul
      simp only [smul_smul, inv_mul_cancel₀ hNq, one_smul] at h2
      rw [h2]; ext <;> simp [div_eq_inv_mul]
    have hmem : (((a : ℚ) / (N : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ O := hy_coe ▸ y.2
    obtain ⟨k, hk⟩ := (rat_mem_intOrder_iff hO _).mp hmem
    refine ⟨k, ?_⟩
    have hq : (a : ℚ) = (N : ℚ) * (k : ℚ) := by rw [← hk]; field_simp [hNq]
    have hq' : (a : ℚ) = (((N : ℤ) * k : ℤ) : ℚ) := by push_cast; exact hq
    exact_mod_cast hq'
  · intro hdvd
    exact intCast_eq_zero hdvd

/-- Reduction projection `toRes O N₁ x = 0` from `toRes O N₂ x = 0` when `N₁ ∣ N₂`. -/
theorem toRes_eq_zero_of_dvd {N₁ N₂ : ℕ} (hdvd : N₁ ∣ N₂) {x : O}
    (hx : toRes O N₂ x = 0) : toRes O N₁ x = 0 := by
  obtain ⟨y, rfl⟩ := toRes_eq_zero_iff.mp hx
  obtain ⟨k, rfl⟩ := hdvd
  rw [toRes_eq_zero_iff]
  exact ⟨(k : O) * y, by push_cast; noncomm_ring⟩

theorem toRes_eq_of_dvd {N₁ N₂ : ℕ} (hdvd : N₁ ∣ N₂) {x y : O}
    (h : toRes O N₂ x = toRes O N₂ y) : toRes O N₁ x = toRes O N₁ y := by
  have hsub : toRes O N₂ (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hsub' := toRes_eq_zero_of_dvd hdvd hsub
  rw [map_sub, sub_eq_zero] at hsub'
  exact hsub'

/-- Product of two elements vanishing mod `N` vanishes mod `N²`. -/
theorem toRes_mul_eq_zero_sq {N : ℕ} {x y : O}
    (hx : toRes O N x = 0) (hy : toRes O N y = 0) : toRes O (N ^ 2) (x * y) = 0 := by
  obtain ⟨a, rfl⟩ := toRes_eq_zero_iff.mp hx
  obtain ⟨b, rfl⟩ := toRes_eq_zero_iff.mp hy
  rw [toRes_eq_zero_iff]
  refine ⟨a * b, ?_⟩
  rw [Nat.cast_pow, pow_two]
  calc (N : O) * a * ((N : O) * b) = (N : O) * (a * (N : O)) * b := by noncomm_ring
    _ = (N : O) * ((N : O) * a) * b := by rw [natCast_mul_comm_order]
    _ = (N : O) * (N : O) * (a * b) := by noncomm_ring

theorem toRes_eq_of_sub_eq_zero {N : ℕ} {x y : O} (h : toRes O N (x - y) = 0) :
    toRes O N x = toRes O N y := by
  rw [map_sub, sub_eq_zero] at h; exact h

/-- `trdZ (x + y) = trdZ x + trdZ y`. -/
theorem trdZ_add_order (hO : IntOrder O) (x y : O) : trdZ (x + y) = trdZ x + trdZ y := by
  have : ((trdZ (x + y) : ℤ) : ℚ) = ((trdZ x + trdZ y : ℤ) : ℚ) := by
    push_cast
    rw [hO.trdZ_cast, hO.trdZ_cast, hO.trdZ_cast, Subring.coe_add, QuaternionAlgebra.re_add]
    ring
  exact_mod_cast this

theorem trdZ_zero_order (hO : IntOrder O) : trdZ (0 : O) = 0 := by
  have : ((trdZ (0 : O) : ℤ) : ℚ) = 0 := by rw [hO.trdZ_cast]; simp
  exact_mod_cast this

/-- For `M : MatrixUnits O N` (`N > 0`), `N ∣ nrdZ M.e` and `N ∣ trdZ M.e − 1`. -/
theorem matrixUnits_dvd_nrdZ_and_trdZ (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : (N : ℤ) ∣ nrdZ M.e ∧ (N : ℤ) ∣ trdZ M.e - 1 := by
  set π := toRes O N
  have hee : π M.e * π M.e = π M.e := by rw [← map_mul, M.ee]
  have heu : π M.e * π M.u = π M.u := by rw [← map_mul, M.eu]
  have hue : π M.u * π M.e = 0 := by rw [← map_mul, M.ue]
  have huv : π M.u * π M.v = π M.e := by rw [← map_mul, M.uv]
  have hvu : π M.v * π M.u = 1 - π M.e := by rw [← map_mul, M.vu]
  have hsq : π M.e = (trdZ M.e : Res O N) * π M.e - (nrdZ M.e : Res O N) :=
    hee.symm.trans (hO.toRes_sq M.e)
  have hnu : (nrdZ M.e : Res O N) * π M.u = 0 := by
    have h1 := congrArg (π M.u * ·) hsq
    rw [hue, mul_sub] at h1
    have h2 : π M.u * ((trdZ M.e : Res O N) * π M.e) = 0 := by
      rw [← mul_assoc, ← intCast_comm, mul_assoc, hue, mul_zero]
    rw [h2, zero_sub, ← intCast_comm] at h1
    exact neg_eq_zero.mp h1.symm
  have htu : ((trdZ M.e - 1 : ℤ) : Res O N) * π M.u = 0 := by
    have h1 := congrArg (· * π M.u) hsq
    rw [heu, sub_mul, mul_assoc, heu, hnu, sub_zero] at h1
    push_cast
    rw [sub_mul, one_mul, sub_eq_zero]
    exact h1.symm
  have hkill : ∀ k : ℤ, (k : Res O N) * π M.u = 0 → (N : ℤ) ∣ k := fun k hk ↦ by
    have hsum : π M.u * π M.v + π M.v * π M.u = 1 := by rw [huv, hvu]; abel
    have h1 : (k : Res O N) * (π M.u * π M.v) = 0 := by rw [← mul_assoc, hk, zero_mul]
    have h2 : (k : Res O N) * (π M.v * π M.u) = 0 := by
      rw [← mul_assoc, intCast_comm, mul_assoc, hk, mul_zero]
    have h3 : (k : Res O N) = 0 := by
      calc (k : Res O N) = (k : Res O N) * 1 := (mul_one _).symm
        _ = (k : Res O N) * (π M.u * π M.v + π M.v * π M.u) := by rw [hsum]
        _ = (k : Res O N) * (π M.u * π M.v) + (k : Res O N) * (π M.v * π M.u) := mul_add _ _ _
        _ = 0 := by rw [h1, h2, add_zero]
    exact (intCast_res_eq_zero_iff hO hN k).mp h3
  exact ⟨hkill (nrdZ M.e) hnu, hkill (trdZ M.e - 1) htu⟩

/-- For `M : MatrixUnits O N` (`N > 0`), `u` and `v` have trace and norm divisible by `N`. -/
theorem matrixUnits_dvd_uv (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) :
    (N : ℤ) ∣ trdZ M.u ∧ (N : ℤ) ∣ trdZ M.v ∧ (N : ℤ) ∣ nrdZ M.u ∧ (N : ℤ) ∣ nrdZ M.v := by
  have heu : toRes O N M.e * toRes O N M.u = toRes O N M.u := by rw [← map_mul, M.eu]
  have hue : toRes O N M.u * toRes O N M.e = 0 := by rw [← map_mul, M.ue]
  have hev : toRes O N M.e * toRes O N M.v = 0 := by rw [← map_mul, M.ev]
  have hve : toRes O N M.v * toRes O N M.e = toRes O N M.v := by rw [← map_mul, M.ve]
  have htu : (N : ℤ) ∣ trdZ M.u := by
    have h1 : (N : ℤ) ∣ trdZ (M.e * M.u) - trdZ M.u := hO.dvd_trdZ_sub M.eu
    have h2 : trdZ (M.e * M.u) = trdZ (M.u * M.e) := hO.trdZ_mul_comm M.e M.u
    have h3 : (N : ℤ) ∣ trdZ (M.u * M.e) := hO.dvd_trdZ_of_toRes_eq_zero M.ue
    rw [h2] at h1
    have := dvd_sub h3 h1
    rwa [sub_sub_cancel] at this
  have htv : (N : ℤ) ∣ trdZ M.v := by
    have h1 : (N : ℤ) ∣ trdZ (M.v * M.e) - trdZ M.v := hO.dvd_trdZ_sub M.ve
    have h2 : trdZ (M.v * M.e) = trdZ (M.e * M.v) := hO.trdZ_mul_comm M.v M.e
    have h3 : (N : ℤ) ∣ trdZ (M.e * M.v) := hO.dvd_trdZ_of_toRes_eq_zero M.ev
    rw [h2] at h1
    have := dvd_sub h3 h1
    rwa [sub_sub_cancel] at this
  have hnu : (N : ℤ) ∣ nrdZ M.u := by
    have hu2 : toRes O N M.u * toRes O N M.u = 0 := by
      calc toRes O N M.u * toRes O N M.u
          = toRes O N M.u * (toRes O N M.e * toRes O N M.u) := by rw [heu]
        _ = (toRes O N M.u * toRes O N M.e) * toRes O N M.u := by noncomm_ring
        _ = 0 := by rw [hue, zero_mul]
    have hsq := hO.toRes_sq (ℓ := N) M.u
    rw [hu2, intCast_eq_zero htu, zero_mul, zero_sub] at hsq
    exact (intCast_res_eq_zero_iff hO hN _).mp (neg_eq_zero.mp hsq.symm)
  have hnv : (N : ℤ) ∣ nrdZ M.v := by
    have hv2 : toRes O N M.v * toRes O N M.v = 0 := by
      calc toRes O N M.v * toRes O N M.v
          = (toRes O N M.v * toRes O N M.e) * toRes O N M.v := by rw [hve]
        _ = toRes O N M.v * (toRes O N M.e * toRes O N M.v) := by noncomm_ring
        _ = 0 := by rw [hev, mul_zero]
    have hsq := hO.toRes_sq (ℓ := N) M.v
    rw [hv2, intCast_eq_zero htv, zero_mul, zero_sub] at hsq
    exact (intCast_res_eq_zero_iff hO hN _).mp (neg_eq_zero.mp hsq.symm)
  exact ⟨htu, htv, hnu, hnv⟩

/-- Explicit trace identity for `3 e² − 2 e³` in any `IntOrder`. -/
theorem trdZ_three_sq_sub_two_cube (hO : IntOrder O) (e : O) :
    trdZ ((3 : O) * (e * e) - (2 : O) * (e * e * e)) - 1 =
      -(trdZ e - 1) ^ 2 * (2 * trdZ e + 1) + 6 * nrdZ e * (trdZ e - 1) := by
  have heq_sq : e * e = (trdZ e : O) * e - (nrdZ e : O) := by
    have h1 : e + hO.sr e = (trdZ e : O) := hO.add_sr e
    have h2 : e * hO.sr e = (nrdZ e : O) := hO.mul_sr e
    have h3 : hO.sr e = (trdZ e : O) - e := by rw [← h1]; abel
    rw [h3, mul_sub, intCast_mul_comm_order] at h2
    rw [← h2]; abel
  have htr_int : ∀ a : ℤ, trdZ (a : O) = 2 * a := fun a ↦ by
    have h := hO.trdZ_intCast_mul a 1
    rw [mul_one, hO.trdZ_one] at h; linarith
  have htr2 : trdZ (e * e) = trdZ e ^ 2 - 2 * nrdZ e := by
    rw [heq_sq, hO.trdZ_sub, hO.trdZ_intCast_mul, htr_int]; ring
  have htr3 : trdZ (e * e * e) = trdZ e ^ 3 - 3 * trdZ e * nrdZ e := by
    have hcube : e * e * e = (trdZ e : O) * (e * e) - (nrdZ e : O) * e := by
      calc e * e * e = ((trdZ e : O) * e - (nrdZ e : O)) * e := by rw [heq_sq]
        _ = (trdZ e : O) * (e * e) - (nrdZ e : O) * e := by noncomm_ring
    rw [hcube, hO.trdZ_sub, hO.trdZ_intCast_mul, hO.trdZ_intCast_mul, htr2]; ring
  have htr32 : trdZ ((3 : O) * (e * e)) = 3 * trdZ (e * e) := by
    simpa using hO.trdZ_intCast_mul 3 (e * e)
  have htr23 : trdZ ((2 : O) * (e * e * e)) = 2 * trdZ (e * e * e) := by
    simpa using hO.trdZ_intCast_mul 2 (e * e * e)
  rw [hO.trdZ_sub, htr32, htr23, htr2, htr3]
  ring

/-- Helper: Newton–Hensel formulas for lifted matrix units. -/
noncomputable def liftE {N : ℕ} (M : MatrixUnits O N) : O :=
  (3 : O) * (M.e * M.e) - (2 : O) * (M.e * M.e * M.e)

noncomputable def liftU {N : ℕ} (M : MatrixUnits O N) : O :=
  liftE M * M.u * (1 - liftE M)

noncomputable def liftV {N : ℕ} (M : MatrixUnits O N) : O :=
  let e' := liftE M
  let u' := liftU M
  let v₀ := (1 - e') * M.v * e'
  (2 - trdZ (u' * v₀)) • v₀

/-- **Newton–Hensel squaring of matrix units**: lifts `MatrixUnits O N` to `MatrixUnits O (N²)`
with `e' ≡ e`, `u' ≡ u`, `v' ≡ v (mod N)`. Works for every `N ≥ 1` (including powers of `2`). -/
theorem liftMatrixUnitsSq_spec (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) :
    let e' := liftE M; let u' := liftU M; let v' := liftV M
    toRes O (N ^ 2) (e' * e') = toRes O (N ^ 2) e' ∧
    toRes O (N ^ 2) (e' * u') = toRes O (N ^ 2) u' ∧
    toRes O (N ^ 2) (u' * e') = 0 ∧
    toRes O (N ^ 2) (e' * v') = 0 ∧
    toRes O (N ^ 2) (v' * e') = toRes O (N ^ 2) v' ∧
    toRes O (N ^ 2) (u' * v') = toRes O (N ^ 2) e' ∧
    toRes O (N ^ 2) (v' * u') = 1 - toRes O (N ^ 2) e' ∧
    toRes O N e' = toRes O N M.e ∧
    toRes O N u' = toRes O N M.u ∧
    toRes O N v' = toRes O N M.v := by
  intro e' u' v'
  obtain ⟨hnrd, htrd⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
  set e := M.e; set u := M.u; set v := M.v
  set f' : O := 1 - e'
  have hd0 : toRes O N (e * e - e) = 0 := by rw [map_sub, M.ee, sub_self]
  have he'_mod : toRes O N e' = toRes O N e := by
    apply toRes_eq_of_sub_eq_zero
    have hfac : e' - e = (e * e - e) * ((1 : O) - (2 : O) * e) := by
      simp only [e', liftE, e]; noncomm_ring
    rw [hfac, map_mul, hd0, zero_mul]
  have he'e' : toRes O (N ^ 2) (e' * e') = toRes O (N ^ 2) e' := by
    apply toRes_eq_of_sub_eq_zero
    have hfac : e' * e' - e' = ((e * e - e) * (e * e - e)) * ((4 : O) * (e * e) - (4 : O) * e - 3) := by
      simp only [e', liftE, e]; noncomm_ring
    rw [hfac, map_mul, toRes_mul_eq_zero_sq hd0 hd0, zero_mul]
  have htrd' : ((N ^ 2 : ℕ) : ℤ) ∣ trdZ e' - 1 := by
    rw [Nat.cast_pow]
    have ht := trdZ_three_sq_sub_two_cube hO e
    change trdZ e' - 1 = _ at ht
    rw [ht]
    obtain ⟨a, ha⟩ := htrd
    obtain ⟨b, hb⟩ := hnrd
    refine ⟨-a ^ 2 * (2 * trdZ e + 1) + 6 * b * a, ?_⟩
    rw [ha, hb]; ring
  have hte' : (trdZ e' : Res O (N ^ 2)) = 1 := by
    have : ((trdZ e' - 1 : ℤ) : Res O (N ^ 2)) = 0 := intCast_eq_zero htrd'
    push_cast at this
    exact sub_eq_zero.mp this
  have he2 : toRes O (N ^ 2) e' * toRes O (N ^ 2) e' = toRes O (N ^ 2) e' := by
    rw [← map_mul, he'e']
  have hf'f' : toRes O (N ^ 2) f' * toRes O (N ^ 2) f' = toRes O (N ^ 2) f' := by
    simp only [f', map_sub, map_one]
    calc (1 - toRes O (N ^ 2) e') * (1 - toRes O (N ^ 2) e')
        = 1 - toRes O (N ^ 2) e' - toRes O (N ^ 2) e' + toRes O (N ^ 2) e' * toRes O (N ^ 2) e' := by
          noncomm_ring
      _ = 1 - toRes O (N ^ 2) e' := by rw [he2]; abel
  have htf' : (trdZ f' : Res O (N ^ 2)) = 1 := by
    rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [hte']; norm_num
  have he'f' : toRes O (N ^ 2) e' * toRes O (N ^ 2) f' = 0 := by
    simp only [f', map_sub, map_one, mul_sub, mul_one, he2, sub_self]
  have hf'e' : toRes O (N ^ 2) f' * toRes O (N ^ 2) e' = 0 := by
    simp only [f', map_sub, map_one, sub_mul, one_mul, he2, sub_self]
  set v₀ : O := f' * v * e'
  have hu'_eq : u' = e' * u * f' := rfl
  have hu'_mod : toRes O N u' = toRes O N u := by
    rw [hu'_eq]; simp only [f', map_mul, map_sub, map_one, he'_mod]
    have heu : toRes O N e * toRes O N u = toRes O N u := by rw [← map_mul, M.eu]
    have hue : toRes O N u * toRes O N e = 0 := by rw [← map_mul, M.ue]
    rw [heu, mul_sub, mul_one, hue, sub_zero]
  have hv₀_mod : toRes O N v₀ = toRes O N v := by
    simp only [v₀, f', map_mul, map_sub, map_one, he'_mod]
    have hev : toRes O N e * toRes O N v = 0 := by rw [← map_mul, M.ev]
    have hve : toRes O N v * toRes O N e = toRes O N v := by rw [← map_mul, M.ve]
    rw [sub_mul, one_mul, hev, sub_zero, hve]
  set c : ℤ := trdZ (u' * v₀)
  have hc_mod : (N : ℤ) ∣ c - 1 := by
    have h1 : toRes O N (u' * v₀) = toRes O N e := by
      rw [map_mul, hu'_mod, hv₀_mod, ← map_mul, M.uv]
    have h2 : (N : ℤ) ∣ c - trdZ e := hO.dvd_trdZ_sub h1
    have h3 : c - 1 = (c - trdZ e) + (trdZ e - 1) := by ring
    rw [h3]; exact dvd_add h2 htrd
  set s : ℤ := 2 - c
  have hsc : ((s : Res O (N ^ 2)) * (c : Res O (N ^ 2))) = 1 := by
    have hdvd : ((N ^ 2 : ℕ) : ℤ) ∣ s * c - 1 := by
      obtain ⟨r, hr⟩ := hc_mod
      refine ⟨-r ^ 2, ?_⟩
      have hc' : c = 1 + (N : ℤ) * r := by linarith
      rw [Nat.cast_pow, show s = 2 - c from rfl, hc']; ring
    have h0 : ((s * c - 1 : ℤ) : Res O (N ^ 2)) = 0 := intCast_eq_zero hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hs_mod : (s : Res O N) = 1 := by
    have hdvd : (N : ℤ) ∣ s - 1 := by
      obtain ⟨r, hr⟩ := hc_mod
      refine ⟨-r, ?_⟩
      simp only [s]; linarith
    have h0 : ((s - 1 : ℤ) : Res O N) = 0 := intCast_eq_zero hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hv'_eq : v' = (s : O) * v₀ := zsmul_eq_mul _ _
  have hv'_mod : toRes O N v' = toRes O N v := by
    rw [hv'_eq, map_mul, map_intCast, hs_mod, one_mul, hv₀_mod]
  have huv₀ : toRes O (N ^ 2) (u' * v₀) = (c : Res O (N ^ 2)) * toRes O (N ^ 2) e' := by
    have heq : u' * v₀ = e' * (u * f' * f' * v) * e' := by rw [hu'_eq]; simp only [v₀]; noncomm_ring
    rw [show c = trdZ (e' * (u * f' * f' * v) * e') by rw [← heq], heq]
    exact hO.peirce he2 hte' _
  have hu'v' : toRes O (N ^ 2) (u' * v') = toRes O (N ^ 2) e' := by
    have hmul : u' * v' = (s : O) * (u' * v₀) := by
      rw [hv'_eq, ← mul_assoc, intCast_mul_comm_order, mul_assoc]
    rw [hmul, map_mul, map_intCast, huv₀, ← mul_assoc, hsc, one_mul]
  have hv'u' : toRes O (N ^ 2) (v' * u') = 1 - toRes O (N ^ 2) e' := by
    set Z : O := (s : O) * (v * e' * e' * u)
    have hvu : v' * u' = f' * Z * f' := by
      rw [hv'_eq, hu'_eq]
      calc (s : O) * (f' * v * e') * (e' * u * f')
          = ((s : O) * f') * (v * e' * e' * u) * f' := by noncomm_ring
        _ = (f' * (s : O)) * (v * e' * e' * u) * f' := by rw [intCast_mul_comm_order]
        _ = f' * Z * f' := by simp only [Z]; noncomm_ring
    have htr : (trdZ (f' * Z * f') : Res O (N ^ 2)) = 1 := by
      rw [← hvu, hO.trdZ_mul_comm, hO.trdZ_congr hu'v', hte']
    rw [hvu, hO.peirce hf'f' htf', htr, one_mul]
    simp [f']
  refine ⟨he'e', ?_, ?_, ?_, ?_, hu'v', hv'u', he'_mod, hu'_mod, hv'_mod⟩
  · rw [hu'_eq]; simp only [map_mul]; rw [← mul_assoc, ← mul_assoc, he2]
  · rw [hu'_eq]; simp only [map_mul]; rw [mul_assoc, hf'e', mul_zero]
  · rw [hv'_eq]; simp only [v₀, map_mul, map_intCast]
    calc toRes O (N ^ 2) e' * ((s : Res O (N ^ 2)) * (toRes O (N ^ 2) f' * toRes O (N ^ 2) v *
          toRes O (N ^ 2) e'))
        = (s : Res O (N ^ 2)) * ((toRes O (N ^ 2) e' * toRes O (N ^ 2) f') *
            toRes O (N ^ 2) v * toRes O (N ^ 2) e') := by
          rw [← mul_assoc, ← intCast_comm]; noncomm_ring
      _ = 0 := by rw [he'f', zero_mul, zero_mul, mul_zero]
  · rw [hv'_eq]; simp only [v₀, map_mul, map_intCast]
    rw [mul_assoc, mul_assoc, he2]

/-- Newton–Hensel squaring constructor `MatrixUnits O N → MatrixUnits O (N²)`. -/
noncomputable def liftMatrixUnitsSq (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : MatrixUnits O (N ^ 2) where
  e := liftE M
  u := liftU M
  v := liftV M
  ee := (liftMatrixUnitsSq_spec hO hN M).1
  eu := (liftMatrixUnitsSq_spec hO hN M).2.1
  ue := (liftMatrixUnitsSq_spec hO hN M).2.2.1
  ev := (liftMatrixUnitsSq_spec hO hN M).2.2.2.1
  ve := (liftMatrixUnitsSq_spec hO hN M).2.2.2.2.1
  uv := (liftMatrixUnitsSq_spec hO hN M).2.2.2.2.2.1
  vu := (liftMatrixUnitsSq_spec hO hN M).2.2.2.2.2.2.1

/-- Transport `MatrixUnits O a` along an equality `a = b` keeping `e, u, v` definitionally unchanged. -/
def matrixUnitsCast {a b : ℕ} (h : a = b) (M : MatrixUnits O a) : MatrixUnits O b where
  e := M.e
  u := M.u
  v := M.v
  ee := h ▸ M.ee
  eu := h ▸ M.eu
  ue := h ▸ M.ue
  ev := h ▸ M.ev
  ve := h ▸ M.ve
  uv := h ▸ M.uv
  vu := h ▸ M.vu

/-- Iterative Hensel lift: produces a sequence `M n : MatrixUnits O (ℓ ^ (2 ^ n))` with
`M (n + 1) ≡ M n (mod ℓ ^ (2 ^ n))`. -/
noncomputable def matrixUnitsTower (hO : IntOrder O) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (M₀ : MatrixUnits O ℓ) : (n : ℕ) → MatrixUnits O (ℓ ^ (2 ^ n))
  | 0 => matrixUnitsCast (by simp) M₀
  | n + 1 =>
    matrixUnitsCast (by rw [← pow_mul, pow_succ])
      (liftMatrixUnitsSq hO (pow_pos hℓ _) (matrixUnitsTower hO hℓ M₀ n))

/-- Coherence of the Hensel tower: step `n + 1` agrees with step `n` modulo `ℓ ^ (2 ^ n)`. -/
theorem matrixUnitsTower_succ_mod (hO : IntOrder O) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (M₀ : MatrixUnits O ℓ) (n : ℕ) :
    toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ (n + 1)).e =
        toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ n).e ∧
      toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ (n + 1)).u =
        toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ n).u ∧
      toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ (n + 1)).v =
        toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ n).v :=
  (liftMatrixUnitsSq_spec hO (pow_pos hℓ _) (matrixUnitsTower hO hℓ M₀ n)).2.2.2.2.2.2.2

/-- Project `MatrixUnits O N₂` to `MatrixUnits O N₁` whenever `N₁ ∣ N₂`. -/
def matrixUnitsOfDvd {N₁ N₂ : ℕ} (hdvd : N₁ ∣ N₂) (M : MatrixUnits O N₂) :
    MatrixUnits O N₁ where
  e := M.e
  u := M.u
  v := M.v
  ee := toRes_eq_of_dvd hdvd M.ee
  eu := toRes_eq_of_dvd hdvd M.eu
  ue := toRes_eq_zero_of_dvd hdvd M.ue
  ev := toRes_eq_zero_of_dvd hdvd M.ev
  ve := toRes_eq_of_dvd hdvd M.ve
  uv := toRes_eq_of_dvd hdvd M.uv
  vu := by
    have h := toRes_eq_of_dvd hdvd (x := M.v * M.u) (y := 1 - M.e) (by
      rw [M.vu, map_sub, map_one])
    simpa [map_sub, map_one] using h

/-- **Matrix units modulo any prime power `ℓ^k`** from `MatrixUnits O ℓ`. -/
noncomputable def matrixUnitsPow (hO : IntOrder O) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (M₀ : MatrixUnits O ℓ) (k : ℕ) : MatrixUnits O (ℓ ^ k) :=
  matrixUnitsOfDvd (Nat.pow_dvd_pow ℓ (Nat.lt_two_pow_self (n := k)).le)
    (matrixUnitsTower hO hℓ M₀ k)

/-- **Matrix units modulo `ℓ^k` exist for any `QuatGlue` of level `q` and any prime `ℓ ≠ q`.** -/
theorem exists_matrixUnitsPow_of_glue {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hstar : ∀ x ∈ O, star x ∈ O)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q) (k : ℕ) :
    Nonempty (MatrixUnits O (ℓ ^ k)) := by
  obtain ⟨M₀⟩ := exists_matrixUnits_of_glue Q hn hQ hstar hℓ hℓq
  exact ⟨matrixUnitsPow (intOrder_of_glue Q hn hQ hstar) hℓ.pos M₀ k⟩

end ResModN

/-! ## Explicit ring homomorphism `O →+* M₂(ZMod N)` from `MatrixUnits O N` -/

section MatRep

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- Helper: `trdZ a ≡ trdZ b (mod N)` as integers when `toRes O N a = toRes O N b`. -/
theorem zmod_trdZ_eq_of_toRes_eq (hO : IntOrder O) {N : ℕ} {a b : O}
    (h : toRes O N a = toRes O N b) : (trdZ a : ZMod N) = (trdZ b : ZMod N) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hO.dvd_trdZ_sub h

/-- Peirce expansion of any `x : O` in the matrix-unit basis `(e, u, v, 1 − e)` modulo `N`. -/
theorem toRes_eq_matrixUnits_combo (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    let e := M.e; let u := M.u; let v := M.v; let f := (1 : O) - e
    toRes O N x =
      (trdZ (e * x) : Res O N) * toRes O N e +
      (trdZ (v * x) : Res O N) * toRes O N u +
      (trdZ (u * x) : Res O N) * toRes O N v +
      (trdZ (f * x) : Res O N) * toRes O N f := by
  intro e u v f
  set π := toRes O N
  obtain ⟨_, htrd⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
  have hte : (trdZ e : Res O N) = 1 := by
    have h0 : ((trdZ e - 1 : ℤ) : Res O N) = 0 := intCast_eq_zero htrd
    push_cast at h0; exact sub_eq_zero.mp h0
  have hee : π e * π e = π e := by rw [← map_mul, M.ee]
  have hff : π f * π f = π f := by
    simp only [f, map_sub, map_one]
    calc (1 - π e) * (1 - π e) = 1 - π e - π e + π e * π e := by noncomm_ring
      _ = 1 - π e := by rw [hee]; abel
  have htf : (trdZ f : Res O N) = 1 := by
    rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [hte]; norm_num
  have heu : π e * π u = π u := by rw [← map_mul, M.eu]
  have hve : π v * π e = π v := by rw [← map_mul, M.ve]
  have hvu : π v * π u = π f := by
    calc π v * π u = toRes O N (M.v * M.u) := (map_mul _ _ _).symm
      _ = 1 - π e := M.vu
      _ = π f := by simp only [f, π, map_sub, map_one]
  have hsplit : x = e * x * e + e * x * f + f * x * e + f * x * f := by
    simp only [f]; noncomm_ring
  have h11 : π (e * x * e) = (trdZ (e * x) : Res O N) * π e := by
    rw [hO.peirce hee hte x]
    congr 1
    rw [hO.trdZ_mul_comm (e * x) e, ← mul_assoc]
    exact hO.trdZ_congr (by rw [map_mul, M.ee, ← map_mul])
  have h12 : π (e * x * f) = (trdZ (v * x) : Res O N) * π u := by
    have h1 : π (e * x * f) = π (e * (x * v) * e) * π u := by
      simp only [map_mul, ← hvu]
      calc π e * π x * (π v * π u) = π e * π x * (π v * π e) * π u := by rw [hve]; noncomm_ring
        _ = π e * (π x * π v) * π e * π u := by noncomm_ring
    rw [h1, hO.peirce hee hte (x * v), mul_assoc, heu]
    congr 1
    have htr1 : trdZ (e * (x * v) * e) = trdZ ((e * e) * (x * v)) := by
      rw [hO.trdZ_mul_comm (e * (x * v)) e, ← mul_assoc]
    have htr2 : trdZ (e * (x * v)) = trdZ ((v * e) * x) := by
      rw [← mul_assoc, hO.trdZ_mul_comm (e * x) v, mul_assoc]
    rw [htr1]
    calc (trdZ ((e * e) * (x * v)) : Res O N)
        = (trdZ (e * (x * v)) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.ee, ← map_mul])
      _ = (trdZ ((v * e) * x) : Res O N) := by rw [htr2]
      _ = (trdZ (v * x) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.ve, ← map_mul])
  have h21 : π (f * x * e) = (trdZ (u * x) : Res O N) * π v := by
    have h1 : π (f * x * e) = π v * π (e * (u * x) * e) := by
      simp only [map_mul, ← hvu]
      calc π v * π u * π x * π e = π v * (π e * π u) * π x * π e := by rw [heu]
        _ = π v * (π e * (π u * π x) * π e) := by noncomm_ring
    rw [h1, hO.peirce hee hte (u * x)]
    change π v * ((trdZ (e * (u * x) * e) : Res O N) * π e) = (trdZ (u * x) : Res O N) * π v
    rw [← mul_assoc, ← intCast_comm, mul_assoc, hve]
    congr 1
    have htr1 : trdZ (e * (u * x) * e) = trdZ ((e * e) * (u * x)) := by
      rw [hO.trdZ_mul_comm (e * (u * x)) e, ← mul_assoc]
    rw [htr1]
    calc (trdZ ((e * e) * (u * x)) : Res O N)
        = (trdZ (e * (u * x)) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.ee, ← map_mul])
      _ = (trdZ ((e * u) * x) : Res O N) := by rw [mul_assoc]
      _ = (trdZ (u * x) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.eu, ← map_mul])
  have h22 : π (f * x * f) = (trdZ (f * x) : Res O N) * π f := by
    rw [hO.peirce hff htf x]
    congr 1
    rw [hO.trdZ_mul_comm (f * x) f, ← mul_assoc]
    exact hO.trdZ_congr (by rw [map_mul, map_mul, hff, ← map_mul])
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, map_add, h11, h12, h21, h22]

/-- **The explicit matrix representation `O →+* M₂(ZMod N)`** attached to `MatrixUnits O N`. -/
noncomputable def matRepOfMatrixUnits (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : O →+* Matrix (Fin 2) (Fin 2) (ZMod N) where
  toFun x := !![(trdZ (M.e * x) : ZMod N), (trdZ (M.v * x) : ZMod N);
                (trdZ (M.u * x) : ZMod N), (trdZ (((1 : O) - M.e) * x) : ZMod N)]
  map_one' := by
    obtain ⟨_, hte⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
    obtain ⟨htu, htv, _, _⟩ := matrixUnits_dvd_uv hO hN M
    have he1 : (trdZ M.e : ZMod N) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hte
    have hu0 : (trdZ M.u : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htu
    have hv0 : (trdZ M.v : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htv
    have hf1 : (trdZ ((1 : O) - M.e) : ZMod N) = 1 := by
      rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [he1]; ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [he1, hu0, hv0, hf1]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trdZ_zero_order hO]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add, trdZ_add_order hO]
  map_mul' x y := by
    set e := M.e; set u := M.u; set v := M.v; set f := (1 : O) - e
    set π := toRes O N
    obtain ⟨_, hte_dvd⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
    obtain ⟨htu_dvd, htv_dvd, _, _⟩ := matrixUnits_dvd_uv hO hN M
    have he1 : (trdZ e : ZMod N) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hte_dvd
    have hu0 : (trdZ u : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htu_dvd
    have hv0 : (trdZ v : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htv_dvd
    have hf1 : (trdZ f : ZMod N) = 1 := by
      rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [he1]; ring
    have hee : π e * π e = π e := by rw [← map_mul, M.ee]
    have heu : π e * π u = π u := by rw [← map_mul, M.eu]
    have hue : π u * π e = 0 := by rw [← map_mul, M.ue]
    have hev : π e * π v = 0 := by rw [← map_mul, M.ev]
    have hve : π v * π e = π v := by rw [← map_mul, M.ve]
    have huv : π u * π v = π e := by rw [← map_mul, M.uv]
    have hvu : π v * π u = π f := by
      calc π v * π u = toRes O N (M.v * M.u) := (map_mul _ _ _).symm
        _ = 1 - π e := M.vu
        _ = π f := by simp only [f, π, map_sub, map_one]
    have hef : π e * π f = 0 := by simp only [f, map_sub, map_one, mul_sub, mul_one, hee, sub_self]
    have hfe : π f * π e = 0 := by simp only [f, map_sub, map_one, sub_mul, one_mul, hee, sub_self]
    have hff : π f * π f = π f := by
      simp only [f, map_sub, map_one]
      calc (1 - π e) * (1 - π e) = 1 - π e - π e + π e * π e := by noncomm_ring
        _ = 1 - π e := by rw [hee]; abel
    have hfu : π f * π u = 0 := by simp only [f, map_sub, map_one, sub_mul, one_mul, heu, sub_self]
    have huf : π u * π f = π u := by simp only [f, map_sub, map_one, mul_sub, mul_one, hue, sub_zero]
    have hfv : π f * π v = π v := by simp only [f, map_sub, map_one, sub_mul, one_mul, hev, sub_zero]
    have hvf : π v * π f = 0 := by simp only [f, map_sub, map_one, mul_sub, mul_one, hve, sub_self]
    have huu : π u * π u = 0 := by
      calc π u * π u = π u * (π e * π u) := by rw [heu]
        _ = (π u * π e) * π u := by noncomm_ring
        _ = 0 := by rw [hue, zero_mul]
    have hvv : π v * π v = 0 := by
      calc π v * π v = (π v * π e) * π v := by rw [hve]
        _ = π v * (π e * π v) := by noncomm_ring
        _ = 0 := by rw [hev, mul_zero]
    set a₁ := trdZ (e * x); set b₁ := trdZ (v * x); set c₁' := trdZ (u * x); set d₁ := trdZ (f * x)
    set a₂ := trdZ (e * y); set b₂ := trdZ (v * y); set c₂' := trdZ (u * y); set d₂ := trdZ (f * y)
    have hx : π x = (a₁ : Res O N) * π e + (b₁ : Res O N) * π u +
        (c₁' : Res O N) * π v + (d₁ : Res O N) * π f :=
      toRes_eq_matrixUnits_combo hO hN M x
    have hy : π y = (a₂ : Res O N) * π e + (b₂ : Res O N) * π u +
        (c₂' : Res O N) * π v + (d₂ : Res O N) * π f :=
      toRes_eq_matrixUnits_combo hO hN M y
    have term : ∀ (r₁ r₂ : ℤ) (g₁ g₂ : Res O N),
        ((r₁ : Res O N) * g₁) * ((r₂ : Res O N) * g₂) =
          ((r₁ * r₂ : ℤ) : Res O N) * (g₁ * g₂) := fun r₁ r₂ g₁ g₂ ↦ by
      rw [mul_assoc, ← mul_assoc g₁, ← intCast_comm, mul_assoc, ← mul_assoc (r₁ : Res O N),
        Int.cast_mul]
    have hxy : π (x * y) =
        ((a₁ * a₂ + b₁ * c₂' : ℤ) : Res O N) * π e +
        ((a₁ * b₂ + b₁ * d₂ : ℤ) : Res O N) * π u +
        ((c₁' * a₂ + d₁ * c₂' : ℤ) : Res O N) * π v +
        ((c₁' * b₂ + d₁ * d₂ : ℤ) : Res O N) * π f := by
      rw [map_mul, hx, hy]
      simp only [add_mul, mul_add, term, hee, heu, hev, hef, hue, huu, huv, huf,
        hve, hvu, hvv, hvf, hfe, hfu, hfv, hff, mul_zero, add_zero, zero_add, Int.cast_add]
      abel_nf
    have htr_combo : ∀ (w : O) (A B C D : ℤ),
        π w = (A : Res O N) * π e + (B : Res O N) * π u + (C : Res O N) * π v + (D : Res O N) * π f →
        (trdZ w : ZMod N) = (A : ZMod N) + (D : ZMod N) := fun w A B C D hw ↦ by
      have h1 : π w = π ((A : O) * e + (B : O) * u + (C : O) * v + (D : O) * f) := by
        simp only [map_add, map_mul, map_intCast, hw]
      rw [zmod_trdZ_eq_of_toRes_eq hO h1, trdZ_add_order hO, trdZ_add_order hO, trdZ_add_order hO,
        hO.trdZ_intCast_mul, hO.trdZ_intCast_mul, hO.trdZ_intCast_mul, hO.trdZ_intCast_mul]
      push_cast
      rw [he1, hu0, hv0, hf1]
      ring
    have lmul : ∀ (g h : Res O N) (r : ℤ), g * ((r : Res O N) * h) = (r : Res O N) * (g * h) :=
      fun g h r ↦ by rw [← mul_assoc, ← intCast_comm, mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · have hw : π (e * (x * y)) =
          ((a₁ * a₂ + b₁ * c₂' : ℤ) : Res O N) * π e +
          ((a₁ * b₂ + b₁ * d₂ : ℤ) : Res O N) * π u +
          ((0 : ℤ) : Res O N) * π v + ((0 : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hee, heu, hev, hef, mul_zero, Int.cast_zero, zero_mul, add_zero]
      simpa using htr_combo _ _ _ _ _ hw
    · have hw : π (v * (x * y)) =
          ((0 : ℤ) : Res O N) * π e + ((0 : ℤ) : Res O N) * π u +
          ((a₁ * a₂ + b₁ * c₂' : ℤ) : Res O N) * π v +
          ((a₁ * b₂ + b₁ * d₂ : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hve, hvu, hvv, hvf, mul_zero, Int.cast_zero, zero_mul,
          add_zero, zero_add]
      simpa using htr_combo _ _ _ _ _ hw
    · have hw : π (u * (x * y)) =
          ((c₁' * a₂ + d₁ * c₂' : ℤ) : Res O N) * π e +
          ((c₁' * b₂ + d₁ * d₂ : ℤ) : Res O N) * π u +
          ((0 : ℤ) : Res O N) * π v + ((0 : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hue, huu, huv, huf, mul_zero, Int.cast_zero, zero_mul,
          add_zero, zero_add]
      simpa using htr_combo _ _ _ _ _ hw
    · have hw : π (f * (x * y)) =
          ((0 : ℤ) : Res O N) * π e + ((0 : ℤ) : Res O N) * π u +
          ((c₁' * a₂ + d₁ * c₂' : ℤ) : Res O N) * π v +
          ((c₁' * b₂ + d₁ * d₂ : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hfe, hfu, hfv, hff, mul_zero, Int.cast_zero, zero_mul,
          add_zero, zero_add]
      simpa using htr_combo _ _ _ _ _ hw

/-- **Kernel of `matRepOfMatrixUnits` is `N • O`**: `matRep x = 0 ↔ toRes O N x = 0`. -/
theorem matRepOfMatrixUnits_eq_zero_iff (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    matRepOfMatrixUnits hO hN M x = 0 ↔ toRes O N x = 0 := by
  constructor
  · intro h
    have h00 : (N : ℤ) ∣ trdZ (M.e * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 0) 0)
    have h01 : (N : ℤ) ∣ trdZ (M.v * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 0) 1)
    have h10 : (N : ℤ) ∣ trdZ (M.u * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 1) 0)
    have h11 : (N : ℤ) ∣ trdZ (((1 : O) - M.e) * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 1) 1)
    rw [toRes_eq_matrixUnits_combo hO hN M x,
      intCast_eq_zero h00, intCast_eq_zero h01, intCast_eq_zero h10, intCast_eq_zero h11]
    simp
  · intro hx
    have htr : ∀ g : O, (trdZ (g * x) : ZMod N) = 0 := fun g ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (hO.dvd_trdZ_of_toRes_eq_zero (by rw [map_mul, hx, mul_zero]))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, htr]

/-- **Surjectivity of `matRepOfMatrixUnits` onto `M₂(ZMod N)`.** -/
theorem matRepOfMatrixUnits_surjective (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : Function.Surjective (matRepOfMatrixUnits hO hN M) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨_, hte⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
  obtain ⟨htu, htv, _, _⟩ := matrixUnits_dvd_uv hO hN M
  have he1 : (trdZ M.e : ZMod N) = 1 := by
    rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hte
  have hu0 : (trdZ M.u : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htu
  have hv0 : (trdZ M.v : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htv
  have hf1 : (trdZ ((1 : O) - M.e) : ZMod N) = 1 := by
    rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [he1]; ring
  have hme : matRepOfMatrixUnits hO hN M M.e = !![1, 0; 0, 0] := by
    have h00 : (trdZ (M.e * M.e) : ZMod N) = 1 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.ee, he1]
    have h01 : (trdZ (M.v * M.e) : ZMod N) = 0 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.ve, hv0]
    have h10 : (trdZ (M.u * M.e) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (M.u * M.e) = toRes O N 0 by
        rw [M.ue, map_zero]), trdZ_zero_order hO, Int.cast_zero]
    have h11 : (trdZ (((1 : O) - M.e) * M.e) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (((1 : O) - M.e) * M.e) = toRes O N 0 by
        rw [map_mul, map_sub, map_one, sub_mul, one_mul, ← map_mul, M.ee, sub_self, map_zero]),
        trdZ_zero_order hO, Int.cast_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, h00, h01, h10, h11]
  have hmu : matRepOfMatrixUnits hO hN M M.u = !![0, 1; 0, 0] := by
    have heu : toRes O N M.e * toRes O N M.u = toRes O N M.u := by rw [← map_mul, M.eu]
    have hue : toRes O N M.u * toRes O N M.e = 0 := by rw [← map_mul, M.ue]
    have h00 : (trdZ (M.e * M.u) : ZMod N) = 0 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.eu, hu0]
    have h01 : (trdZ (M.v * M.u) : ZMod N) = 1 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (M.v * M.u) = toRes O N (1 - M.e) by
        rw [M.vu, map_sub, map_one]), hf1]
    have h10 : (trdZ (M.u * M.u) : ZMod N) = 0 := by
      have huu : toRes O N (M.u * M.u) = toRes O N 0 := by
        rw [map_zero, map_mul]
        calc toRes O N M.u * toRes O N M.u
            = toRes O N M.u * (toRes O N M.e * toRes O N M.u) := by rw [heu]
          _ = (toRes O N M.u * toRes O N M.e) * toRes O N M.u := by noncomm_ring
          _ = 0 := by rw [hue, zero_mul]
      rw [zmod_trdZ_eq_of_toRes_eq hO huu, trdZ_zero_order hO, Int.cast_zero]
    have h11 : (trdZ (((1 : O) - M.e) * M.u) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (((1 : O) - M.e) * M.u) = toRes O N 0 by
        rw [map_mul, map_sub, map_one, sub_mul, one_mul, heu, sub_self, map_zero]),
        trdZ_zero_order hO, Int.cast_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, h00, h01, h10, h11]
  have hmv : matRepOfMatrixUnits hO hN M M.v = !![0, 0; 1, 0] := by
    have hev : toRes O N M.e * toRes O N M.v = 0 := by rw [← map_mul, M.ev]
    have hve : toRes O N M.v * toRes O N M.e = toRes O N M.v := by rw [← map_mul, M.ve]
    have h00 : (trdZ (M.e * M.v) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (M.e * M.v) = toRes O N 0 by
        rw [M.ev, map_zero]), trdZ_zero_order hO, Int.cast_zero]
    have h01 : (trdZ (M.v * M.v) : ZMod N) = 0 := by
      have hvv : toRes O N (M.v * M.v) = toRes O N 0 := by
        rw [map_zero, map_mul]
        calc toRes O N M.v * toRes O N M.v
            = (toRes O N M.v * toRes O N M.e) * toRes O N M.v := by rw [hve]
          _ = toRes O N M.v * (toRes O N M.e * toRes O N M.v) := by noncomm_ring
          _ = 0 := by rw [hev, mul_zero]
      rw [zmod_trdZ_eq_of_toRes_eq hO hvv, trdZ_zero_order hO, Int.cast_zero]
    have h10 : (trdZ (M.u * M.v) : ZMod N) = 1 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.uv, he1]
    have h11 : (trdZ (((1 : O) - M.e) * M.v) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (((1 : O) - M.e) * M.v) = toRes O N M.v by
        rw [map_mul, map_sub, map_one, sub_mul, one_mul, hev, sub_zero]), hv0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, h00, h01, h10, h11]
  have hmf : matRepOfMatrixUnits hO hN M ((1 : O) - M.e) = !![0, 0; 0, 1] := by
    rw [map_sub, map_one, hme]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  intro A
  refine ⟨((A 0 0).val : O) * M.e + ((A 0 1).val : O) * M.u +
      ((A 1 0).val : O) * M.v + ((A 1 1).val : O) * ((1 : O) - M.e), ?_⟩
  simp only [map_add, map_mul, map_natCast, hme, hmu, hmv, hmf]
  have hnc : ∀ (a : ZMod N) (i j : Fin 2),
      ((a.val : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) = if i = j then a else 0 := fun a i j ↦ by
    rw [← nsmul_one, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hnc,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> simp

/-- **Trace compatibility**: `Matrix.trace (matRep x) = (trdZ x : ZMod N)`. -/
theorem trace_matRepOfMatrixUnits (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    (matRepOfMatrixUnits hO hN M x).trace = (trdZ x : ZMod N) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matRepOfMatrixUnits,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Int.cast_add, ← trdZ_add_order hO, ← add_mul, add_sub_cancel, one_mul]

/-- **Conjugation / adjugate compatibility**: `matRep (hO.sr x) = (matRep x).adjugate`. -/
theorem matRepOfMatrixUnits_sr (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    matRepOfMatrixUnits hO hN M (hO.sr x) = (matRepOfMatrixUnits hO hN M x).adjugate := by
  have h1 : hO.sr x = (trdZ x : O) - x := by
    have := hO.add_sr x; rw [← this]; abel
  have htr : (trdZ x : ZMod N) =
      matRepOfMatrixUnits hO hN M x 0 0 + matRepOfMatrixUnits hO hN M x 1 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using
      (trace_matRepOfMatrixUnits hO hN M x).symm
  have hic : ∀ (k : ℤ) (i j : Fin 2),
      ((k : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) = if i = j then (k : ZMod N) else 0 := fun k i j ↦ by
    rw [← zsmul_one, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h1, map_sub, map_intCast]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, hic, htr, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- **Determinant compatibility**: `Matrix.det (matRep x) = (nrdZ x : ZMod N)`. -/
theorem det_matRepOfMatrixUnits (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    (matRepOfMatrixUnits hO hN M x).det = (nrdZ x : ZMod N) := by
  have hmul : matRepOfMatrixUnits hO hN M (x * hO.sr x) =
      matRepOfMatrixUnits hO hN M (nrdZ x : O) := by rw [hO.mul_sr]
  rw [map_mul, matRepOfMatrixUnits_sr hO hN M x, Matrix.mul_adjugate, map_intCast] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  have hic : ((nrdZ x : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0) = (nrdZ x : ZMod N) := by
    rw [← zsmul_one, Matrix.smul_apply, Matrix.one_apply]; simp
  simpa [hic] using h00

end MatRep

/-! ## Uniform `ℓ`-adic isotropy of the pure-imaginary ternary form at every prime `ℓ ≠ q` -/

section PadicIsotropy

variable {q : ℕ} {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- **At every prime `ℓ ≠ q` (including `ℓ = 2`), the pure-imaginary ternary form
`−c₁ x² − c₃ y² + c₁ c₃ z²` is isotropic over `ℚ_[ℓ]`** for any maximal order `O` given by a
`QuatGlue q c₁ c₃`. -/
theorem exists_pure_im_padic_isotropic_of_glue (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hstar : ∀ x ∈ O, star x ∈ O)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓq : ℓ ≠ q) :
    ∃ x y z : ℚ_[ℓ], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      -(c₁ : ℚ_[ℓ]) * x ^ 2 - (c₃ : ℚ_[ℓ]) * y ^ 2 + (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * z ^ 2 = 0 := by
  have hℓ : ℓ.Prime := Fact.out
  set hO : IntOrder O := intOrder_of_glue Q hn hQ hstar
  obtain ⟨M₀⟩ := exists_matrixUnits_of_glue Q hn hQ hstar hℓ hℓq
  let M : (n : ℕ) → MatrixUnits O (ℓ ^ (2 ^ n)) := matrixUnitsTower hO hℓ.pos M₀
  let u : ℕ → O := fun n ↦ (M n).u
  choose w hw using fun n ↦ exists_coord Q hQ (u n)
  -- Step 1: `ℓ ^ (2 ^ n) ∣ w (n + 1) i − w n i` for every `n` and `i : Fin 4`.
  have hw_step : ∀ n i, ((ℓ ^ (2 ^ n) : ℕ) : ℤ) ∣ w (n + 1) i - w n i := by
    intro n i
    have hmod := (matrixUnitsTower_succ_mod hO hℓ.pos M₀ n).2.1
    have hdiff : toRes O (ℓ ^ (2 ^ n)) (u (n + 1) - u n) = 0 := by
      rw [map_sub, hmod, sub_self]
    have hcoord : ofCoord Q.b (w (n + 1) - w n) = ((u (n + 1) - u n : O) : ℍ[ℚ, c₁, 0, c₃]) := by
      have hsub : ofCoord Q.b (w (n + 1) - w n) = ofCoord Q.b (w (n + 1)) - ofCoord Q.b (w n) := by
        simp only [ofCoord, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
      rw [hsub, hw (n + 1), hw n, AddSubgroupClass.coe_sub]
    have hdvd := (toRes_eq_zero_iff_coord Q hQ hcoord).mp hdiff i
    simpa using hdvd
  -- Step 2: `(w n i : ℤ_[ℓ])` is Cauchy in `ℤ_[ℓ]` with geometric rate `(ℓ : ℝ)⁻¹ ^ n`.
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := Nat.one_lt_cast.mpr hℓ.one_lt
  have hρ_lt : ((ℓ : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hℓ_gt
  have hρ_nn : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := by positivity
  have hdist : ∀ i n, dist ((w n i : ℤ_[ℓ])) ((w (n + 1) i : ℤ_[ℓ])) ≤ ((ℓ : ℝ)⁻¹) ^ n := by
    intro i n
    rw [dist_comm, dist_eq_norm, ← Int.cast_sub]
    obtain ⟨k, hk⟩ := hw_step n i
    rw [hk, Int.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast, norm_mul, norm_pow,
      PadicInt.norm_p]
    have h1 : (ℓ : ℝ)⁻¹ ^ (2 ^ n) * ‖(k : ℤ_[ℓ])‖ ≤ (ℓ : ℝ)⁻¹ ^ (2 ^ n) :=
      mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    have h2 : (ℓ : ℝ)⁻¹ ^ (2 ^ n) ≤ (ℓ : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one hρ_nn hρ_lt.le (Nat.lt_two_pow_self (n := n)).le
    exact h1.trans h2
  have hcauchy : ∀ i, CauchySeq (fun n ↦ (w n i : ℤ_[ℓ])) := fun i ↦
    cauchySeq_of_le_geometric ((ℓ : ℝ)⁻¹) 1 hρ_lt (fun n ↦ by simpa using hdist i n)
  choose z hz using fun i ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  -- Step 3: `z i₀ ≠ 0` for some `i₀`, because `u 0 ∉ ℓ O` and `w n ≡ w 0 (mod ℓ)`.
  have hu0_ne : toRes O ℓ (u 0) ≠ 0 := by
    intro h0
    let M0' : MatrixUnits O ℓ := matrixUnitsOfDvd (by simp : ℓ ∣ ℓ ^ (2 ^ 0)) (M 0)
    have h1 : (1 : Res O ℓ) = 0 := by
      have huv : toRes O ℓ (M0'.u * M0'.v) = toRes O ℓ M0'.e := M0'.uv
      have hvu : toRes O ℓ (M0'.v * M0'.u) = 1 - toRes O ℓ M0'.e := M0'.vu
      have h0' : toRes O ℓ M0'.u = 0 := h0
      rw [map_mul, h0', zero_mul] at huv
      rw [map_mul, h0', mul_zero] at hvu
      rw [← huv] at hvu
      exact (sub_zero _).symm.trans hvu.symm
    have hdvd : (ℓ : ℤ) ∣ 1 := (intCast_res_eq_zero_iff hO hℓ.pos 1).mp (by simpa using h1)
    exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  have hex_i₀ : ∃ i₀ : Fin 4, ¬ (ℓ : ℤ) ∣ w 0 i₀ := by
    by_contra hall
    push Not at hall
    exact hu0_ne ((toRes_eq_zero_iff_coord Q hQ (hw 0)).mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hw_mod_l : ∀ n, (ℓ : ℤ) ∣ w n i₀ - w 0 i₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (ℓ : ℤ) ∣ w (n + 1) i₀ - w n i₀ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ (by positivity))) (hw_step n i₀)
      have := dvd_add h1 ih
      rwa [sub_add_sub_cancel] at this
  have hnorm_wn : ∀ n, ‖(w n i₀ : ℤ_[ℓ])‖ = 1 := fun n ↦ by
    rw [PadicInt.norm_intCast_eq_one_iff]
    have hndvd : ¬ (ℓ : ℤ) ∣ w n i₀ := fun h ↦ by
      have := dvd_sub h (hw_mod_l n)
      rw [sub_sub_cancel] at this
      exact hi₀ this
    exact ((Nat.prime_iff_prime_int.mp hℓ).coprime_iff_not_dvd.mpr hndvd).symm
  have hz_i₀_ne : (z i₀ : ℚ_[ℓ]) ≠ 0 := by
    have hnt : Tendsto (fun n ↦ ‖(w n i₀ : ℤ_[ℓ])‖) atTop (nhds ‖z i₀‖) :=
      (continuous_norm.tendsto (z i₀)).comp (hz i₀)
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds ‖z i₀‖) := by
      simpa [hnorm_wn] using hnt
    have hnorm1 : ‖z i₀‖ = 1 := tendsto_nhds_unique hconst tendsto_const_nhds
    intro h0
    have hz0 : z i₀ = 0 := PadicInt.coe_eq_zero.mp h0
    rw [hz0, norm_zero] at hnorm1
    norm_num at hnorm1
  -- Step 4: Lift limits to `ℚ_[ℓ]` and define `(t, x, y, z') = ∑ (z i : ℚ_[ℓ]) • Q.b i`.
  have hcont_coe : Continuous ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) := continuous_subtypeVal
  have hzQ : ∀ i, Tendsto (fun n ↦ ((w n i : ℤ) : ℚ_[ℓ])) atTop (nhds (z i : ℚ_[ℓ])) := fun i ↦ by
    have h1 := (hcont_coe.tendsto (z i)).comp (hz i)
    have hfun : (((↑) : ℤ_[ℓ] → ℚ_[ℓ]) ∘ fun n ↦ (w n i : ℤ_[ℓ])) =
        fun n ↦ ((w n i : ℤ) : ℚ_[ℓ]) := funext fun _ ↦ rfl
    rwa [hfun] at h1
  let t : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).re : ℚ_[ℓ])
  let x : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).imI : ℚ_[ℓ])
  let y : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).imJ : ℚ_[ℓ])
  let z' : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).imK : ℚ_[ℓ])
  have htr_tendsto : Tendsto (fun n ↦ ((trdZ (u n) : ℤ) : ℚ_[ℓ])) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt)
    obtain ⟨k, hk⟩ := (matrixUnits_dvd_uv hO (pow_pos hℓ.pos _) (M n)).1
    have hcast : ((trdZ (u n) : ℤ) : ℚ_[ℓ]) = (((trdZ (u n) : ℤ) : ℤ_[ℓ]) : ℚ_[ℓ]) := by simp
    rw [hcast, PadicInt.norm_coe, hk, Int.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast,
      norm_mul, norm_pow, PadicInt.norm_p]
    exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans
      (pow_le_pow_of_le_one hρ_nn hρ_lt.le (Nat.lt_two_pow_self (n := n)).le)
  have hnr_tendsto : Tendsto (fun n ↦ ((nrdZ (u n) : ℤ) : ℚ_[ℓ])) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt)
    obtain ⟨k, hk⟩ := (matrixUnits_dvd_uv hO (pow_pos hℓ.pos _) (M n)).2.2.1
    have hcast : ((nrdZ (u n) : ℤ) : ℚ_[ℓ]) = (((nrdZ (u n) : ℤ) : ℤ_[ℓ]) : ℚ_[ℓ]) := by simp
    rw [hcast, PadicInt.norm_coe, hk, Int.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast,
      norm_mul, norm_pow, PadicInt.norm_p]
    exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans
      (pow_le_pow_of_le_one hρ_nn hρ_lt.le (Nat.lt_two_pow_self (n := n)).le)
  have hsum4 : ∀ (f : Fin 4 → ℚ_[ℓ]),
      Tendsto (fun n ↦ ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * f i) atTop
        (nhds (∑ i : Fin 4, (z i : ℚ_[ℓ]) * f i)) := fun f ↦ by
    simp only [Fin.sum_univ_four]
    exact ((((hzQ 0).mul_const _).add ((hzQ 1).mul_const _)).add
      ((hzQ 2).mul_const _)).add ((hzQ 3).mul_const _)
  have hre_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).re : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have himI_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).imI : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).imI : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have himJ_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).imJ : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).imJ : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have himK_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).imK : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).imK : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have ht_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ])) atTop (nhds t) := by
    simp_rw [hre_n]; exact hsum4 _
  have hx_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).imI : ℚ) : ℚ_[ℓ])) atTop (nhds x) := by
    simp_rw [himI_n]; exact hsum4 _
  have hy_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).imJ : ℚ) : ℚ_[ℓ])) atTop (nhds y) := by
    simp_rw [himJ_n]; exact hsum4 _
  have hz'_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).imK : ℚ) : ℚ_[ℓ])) atTop (nhds z') := by
    simp_rw [himK_n]; exact hsum4 _
  -- Step 5: `t = 0` from `2 * (u n).re = trdZ (u n) → 0`.
  have ht0 : t = 0 := by
    have h2t : Tendsto (fun n ↦ ((trdZ (u n) : ℤ) : ℚ_[ℓ])) atTop (nhds ((2 : ℚ_[ℓ]) * t)) := by
      have hcast : ∀ n, ((trdZ (u n) : ℤ) : ℚ_[ℓ]) =
          (2 : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ]) := fun n ↦ by
        have hq : ((trdZ (u n) : ℤ) : ℚ) = 2 * (u n : ℍ[ℚ, c₁, 0, c₃]).re := hO.trdZ_cast (u n)
        have := congrArg (Rat.cast (K := ℚ_[ℓ])) hq
        simpa using this
      simp_rw [hcast]
      exact ht_lim.const_mul 2
    have heq : (2 : ℚ_[ℓ]) * t = 0 := tendsto_nhds_unique h2t htr_tendsto
    exact (mul_eq_zero.mp heq).resolve_left (by norm_num)
  -- Step 6: `−c₁ x² − c₃ y² + c₁ c₃ z'² = 0` from `nrdZ (u n) → 0`.
  have hiso : -(c₁ : ℚ_[ℓ]) * x ^ 2 - (c₃ : ℚ_[ℓ]) * y ^ 2 +
      (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * z' ^ 2 = 0 := by
    have hqnrd_lim : Tendsto (fun n ↦ ((nrdZ (u n) : ℤ) : ℚ_[ℓ])) atTop
        (nhds (t ^ 2 - (c₁ : ℚ_[ℓ]) * x ^ 2 - (c₃ : ℚ_[ℓ]) * y ^ 2 +
          (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * z' ^ 2)) := by
      have hcast : ∀ n, ((nrdZ (u n) : ℤ) : ℚ_[ℓ]) =
          (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ]) ^ 2 -
          (c₁ : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).imI : ℚ) : ℚ_[ℓ]) ^ 2 -
          (c₃ : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).imJ : ℚ) : ℚ_[ℓ]) ^ 2 +
          (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).imK : ℚ) : ℚ_[ℓ]) ^ 2 := fun n ↦ by
        have hq : ((nrdZ (u n) : ℤ) : ℚ) = qnrd (u n : ℍ[ℚ, c₁, 0, c₃]) := hO.nrdZ_cast (u n)
        have := congrArg (Rat.cast (K := ℚ_[ℓ])) hq
        simpa [qnrd] using this
      simp_rw [hcast]
      exact (((ht_lim.pow 2).sub ((hx_lim.pow 2).const_mul _)).sub
        ((hy_lim.pow 2).const_mul _)).add ((hz'_lim.pow 2).const_mul _)
    have heq := tendsto_nhds_unique hqnrd_lim hnr_tendsto
    rw [ht0, zero_pow two_ne_zero, zero_sub] at heq
    simpa [neg_mul] using heq
  -- Step 7: `(x, y, z') ≠ (0, 0, 0)` since `det (coordMat Q.b) ≠ 0` and `z i₀ ≠ 0`.
  have hne : x ≠ 0 ∨ y ≠ 0 ∨ z' ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hx0, hy0, hz'0⟩
    have hdet_q : (coordMat Q.b).det ≠ 0 := by
      intro hd0
      have hkq := Q.kappaQ_sq
      rw [QuatGlue.kappaQ, hd0, mul_zero, zero_div, zero_pow two_ne_zero] at hkq
      have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Q.hq.ne_zero
      have : (0 : ℚ) < 16 * (q : ℚ) ^ 2 := by positivity
      linarith
    set Mq : Matrix (Fin 4) (Fin 4) ℚ_[ℓ] := (coordMat Q.b).map (Rat.cast : ℚ → ℚ_[ℓ])
    have hdet_p : Mq.det ≠ 0 := by
      have h := (Rat.castHom ℚ_[ℓ]).map_det (coordMat Q.b)
      rw [RingHom.mapMatrix_apply] at h
      have : Mq.det = ((coordMat Q.b).det : ℚ_[ℓ]) := by simpa [Mq] using h.symm
      rw [this]
      exact Rat.cast_ne_zero.mpr hdet_q
    have hmul : Mqᵀ *ᵥ (fun i ↦ (z i : ℚ_[ℓ])) = 0 := by
      ext j
      fin_cases j
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, t] using ht0
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, x] using hx0
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, y] using hy0
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, z'] using hz'0
    have hdet_T : (Mqᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
    have hinv := congrArg ((Mqᵀ)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_T),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hz_i₀_ne (congrFun hinv i₀)
  exact ⟨x, y, z', hne, hiso⟩

end PadicIsotropy

end TauTrack.Corners.Embeddings
