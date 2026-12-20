module

public import TauTrack.BSDLadder.HondaParamGeneral
public import TauTrack.S56.EulerCoeffBad
public import TauTrack.S51.AnalyticHalf37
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
import TauCeti.Algebra.Ring.Hom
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Restrict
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.FormalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Invariance
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Scheme.PowerSeries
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
import TauCeti.Data.Finset.Image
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
import TauCeti.LinearAlgebra.CrossProduct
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
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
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
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Expand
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
import TauCeti.RingTheory.Spectrum.Prime.PowerSeries
import TauCeti.RingTheory.Spectrum.Prime.Topology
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
import TauCeti.Topology.Homeomorph.SetCongr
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
# Modularity of a curve of prime conductor from a weight-20 identity

`Curve43a1.lean`, `Traces43Honda.lean` and `Analytic43.lean` attach the curve 43a1 to its newform.
The arguments use only: a newform `f` of prime level `N`, weight 2 and trivial nebentypus; a
Weierstrass equation `E` over `ℤ` with `|Δ| = N`; and the weight-20 identity of a parametrization.
This file states them for these data.

For a newform `f : Newform N 2` with `f.χ = 1`, `N` prime, write `aₙ = ac f n` for its
coefficients.

* `ac_mul_coprime`, `coeff_prime_pow_add_two`, `coeff_level_pow`, `isMultiplicative_aAF`: the
  Hecke relations of `f` at every prime (TauCeti's full eigenform attached to a newform);
  `a(Nᵉ) = a(N)ᵉ`.
* `R_prime_mul`, `R_prime_mul_prime_mul`, `even_R`: for integers `R(n)` with `R(n) = 2aₙ`, the
  Hecke relations over `ℤ` at a prime `p ≠ N`, and `2 ∣ R(p)` (so `a_p ∈ ℤ`).
* `frobeniusTrace_eq_coeff_of_rel`: **Eichler–Shimura at an odd prime `p ≠ N`** from the
  weight-20 identity (`HondaParam.frobeniusTrace_eq_of_rel`).
* `coeff_eq_LFunction_of_traces`: **modularity from the traces**: if `a_p(E) = a_p(f)` at every
  prime, then `aₙ(f) = aₙ(E)` for every `n`.
* `modularity_of_rel`: **modularity from the weight-20 identity** and the traces at `2` and `N`.
* `isContinuation_eqOn`, `analyticOrderNatAt_eq`, `exists_isContinuationOn_univ`: for a curve
  over `ℚ` whose `L`-coefficients are those of `f`, every continuation of `L(E, s)` is `L(f, s)`
  on its domain, its order at `s = 1` is the analytic rank of `f`, and a continuation to `ℂ`
  exists.

Classical sources: M. Eichler, Arch. Math. 5 (1954); G. Shimura, J. Math. Soc. Japan 10 (1958);
T. Honda, Osaka J. Math. 5 (1968) (`[memory]`). Templates: `Curve43a1.lean`,
`Traces43Honda.lean`, `Analytic43.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2 ArithmeticFunction Filter

noncomputable section

namespace TauTrack.BSDLadder.PrimeLevel

open TauTrack.S56

variable {N : ℕ} [NeZero N] (f : Newform N 2)

/-! ### The Hecke relations of a newform of prime level and trivial nebentypus -/

/-- `aₙ(f)`. -/
abbrev ac (n : ℕ) : ℂ := (qExpansion 1 f.toCuspForm).coeff n

theorem ac_zero : ac f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero _ one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)

theorem ac_one : ac f 1 = 1 := f.toEigenform_qExpansion_coeff_one

/-- The coefficients of `f`, as an arithmetic function. -/
def aAF : ArithmeticFunction ℂ := ⟨ac f, ac_zero f⟩

theorem aAF_apply (n : ℕ) : aAF f n = (qExpansion 1 f.toCuspForm).coeff n := rfl

theorem ac_mul_coprime {m n : ℕ} (h : m.Coprime n) : ac f (m * n) = ac f m * ac f n := by
  have hm := f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one h
  simp only [Newform.toEigenform_toCuspForm] at hm
  exact hm

theorem isMultiplicative_aAF : (aAF f).IsMultiplicative :=
  ⟨ac_one f, fun {_ _} hmn ↦ ac_mul_coprime f hmn⟩

omit [NeZero N] in
/-- The trivial character of `(ℤ/N)ˣ`, extended by zero, at an integer prime to `N`. -/
theorem ofUnitHom_one_apply_of_coprime {p : ℕ} (hp : Nat.Coprime p N) :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) p = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp, MulChar.ofUnitHom_coe]
  simp

omit [NeZero N] in
theorem ofUnitHom_one_apply_self (hN : 1 < N) :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) (N : ℕ) = 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.natCast_self]
  exact not_isUnit_zero

section Hecke

variable (hχ : f.χ = 1) (hN : N.Prime)
include hχ hN

/-- **`a_{p^{e+2}} = a_p a_{p^{e+1}} − p a_{p^e}`** at a prime `p ≠ N`. -/
theorem coeff_prime_pow_add_two {p : ℕ} (hp : p.Prime) (hpN : p ≠ N) (e : ℕ) :
    ac f (p ^ (e + 2)) = ac f p * ac f (p ^ (e + 1)) - p * ac f (p ^ e) := by
  have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two
    f.toEigenform_qExpansion_coeff_one hp e
  have hc : Nat.Coprime p N := (Nat.coprime_primes hp hN).2 hpN
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, hχ] at h
  rw [ac, h, ofUnitHom_one_apply_of_coprime hc]
  norm_num

/-- **`a(Nᵉ) = a(N)ᵉ`**, from `U_N f = a_N f`. -/
theorem coeff_level_pow (e : ℕ) : ac f (N ^ e) = ac f N ^ e := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more e ih0 ih1 =>
    have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two
      f.toEigenform_qExpansion_coeff_one hN e
    simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, hχ] at h
    rw [ac, h, ofUnitHom_one_apply_self hN.one_lt]
    change ac f N * ac f (N ^ (e + 1)) - _ = _
    rw [ih1]
    ring

variable {p : ℕ} (hp : p.Prime)
include hp

omit hχ hN in
theorem ac_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : ac f (p * m) = ac f p * ac f m :=
  ac_mul_coprime f ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

theorem ac_prime_mul_prime_mul (hpN : p ≠ N) (m : ℕ) :
    ac f (p * (p * m)) = ac f p * ac f (p * m) - p * ac f m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ac_zero]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  rw [show p * (p * (p ^ e * m')) = p ^ (e + 2) * m' by ring,
    show p * (p ^ e * m') = p ^ (e + 1) * m' by ring, ac_mul_coprime f (hc _),
    ac_mul_coprime f (hc _), ac_mul_coprime f (hc _), coeff_prime_pow_add_two f hχ hN hp hpN e]
  ring

variable {R : ℕ → ℤ} (hR : ∀ n, (R n : ℂ) = 2 * ac f n)
include hR

omit hχ hN in
theorem R_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : 2 * R (p * m) = R p * R m := by
  have h : ((2 * R (p * m) : ℤ) : ℂ) = ((R p * R m : ℤ) : ℂ) := by
    push_cast
    rw [hR, hR, hR, ac_prime_mul f hp hm]
    ring
  exact_mod_cast h

theorem R_prime_mul_prime_mul (hpN : p ≠ N) (m : ℕ) :
    2 * R (p * (p * m)) = R p * R (p * m) - 2 * p * R m := by
  have h : ((2 * R (p * (p * m)) : ℤ) : ℂ) =
      ((R p * R (p * m) - 2 * p * R m : ℤ) : ℂ) := by
    push_cast
    rw [hR, hR, hR, hR, ac_prime_mul_prime_mul f hχ hN hp hpN]
    ring
  exact_mod_cast h

/-- **`a_p(f)` is an integer**: `R(p)² = 2R(p²) + 4p` is even, so `R(p) = 2a_p` is even. -/
theorem even_R (hpN : p ≠ N) : Even (R p) := by
  have h1 : R 1 = 2 := by
    have := hR 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have h := R_prime_mul_prime_mul f hχ hN hp hR hpN 1
  simp only [mul_one, h1] at h
  have hsq : Even (R p * R p) := ⟨R (p * p) + 2 * p, by linear_combination -h⟩
  exact (Int.even_mul.mp hsq).elim id id

end Hecke

/-! ### Eichler–Shimura at an odd good prime, and modularity -/

section Curve

variable (hχ : f.χ = 1) [hN : Fact N.Prime] (E : WeierstrassCurve ℤ)
include hχ

omit [NeZero N] hχ in
theorem not_dvd_Δ (hΔ : E.Δ.natAbs = N) {p : ℕ} (hp : p.Prime) (hpN : p ≠ N) :
    ¬ (p : ℤ) ∣ E.Δ :=
  not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp hN.out hpN (by rw [hΔ, pow_one])

omit [NeZero N] hχ in
theorem isElliptic_map (hΔ : E.Δ.natAbs = N) {p : ℕ} (hp : p.Prime) (hpN : p ≠ N) :
    (E.map (Int.castRingHom (ZMod p))).IsElliptic := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ E hΔ hp hpN

/-- **Eichler–Shimura at an odd prime `p ≠ N`**, from the weight-20 identity of a
parametrization of `E` by series `F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2f`. -/
theorem frobeniusTrace_eq_coeff_of_rel (hΔ : E.Δ.natAbs = N) {F G φ : ℤ⟦X⟧}
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = 4)
    (hG_0 : constantCoeff G = 4)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C E.b₂ * G ^ 2 * F + C (2 * E.b₄) * G * F ^ 2 +
        C E.b₆ * F ^ 3)))
    (hφ : ∀ m, ((coeff m φ : ℤ) : ℂ) = 2 * ac f m)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpN : p ≠ N) :
    ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = ac f p := by
  have : (E.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_map E hΔ hp.out hpN
  obtain ⟨a, ha⟩ := even_R f hχ hN.out hp.out (R := fun n ↦ coeff n φ) hφ hpN
  have ha' : coeff p φ = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 φ = 0 := by
    have := hφ 0
    rw [ac_zero, mul_zero] at this
    exact_mod_cast this
  have hφ_1 : coeff 1 φ = 2 := by
    have := hφ 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have key := HondaParam.frobeniusTrace_eq_of_rel hp2 E hF_0 hF_1 hF_2 hG_0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul f hχ hN.out hp.out (R := fun n ↦ coeff n φ) hφ hpN)
    (fun m hm ↦ R_prime_mul f hp.out (R := fun n ↦ coeff n φ) hφ hm)
  rw [key]
  have hc := hφ p
  rw [ha'] at hc
  push_cast at hc
  linear_combination hc / 2

/-- **Modularity from the traces**: if the trace of Frobenius of `E mod p` is `a_p(f)` at every
prime `p` (the level `N = |Δ|` included), then `aₙ(f) = aₙ(E)` for every `n`. -/
theorem coeff_eq_LFunction_of_traces (hΔ : E.Δ.natAbs = N)
    (htr : ∀ (p : ℕ) [Fact p.Prime],
      ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = ac f p) (n : ℕ) :
    ac f n = ((E.baseChange ℚ).LFunction n : ℂ) := by
  have hdvd : (N : ℤ) ∣ E.Δ := Int.natCast_dvd.mpr (hΔ ▸ dvd_rfl)
  have h12 : ¬ (N : ℤ) ^ 12 ∣ E.Δ := by
    intro h
    have h' : N ^ 12 ∣ E.Δ.natAbs := by
      have := Int.natCast_dvd.mp (by exact_mod_cast h : ((N ^ 12 : ℕ) : ℤ) ∣ E.Δ)
      exact this
    rw [hΔ] at h'
    have := Nat.le_of_dvd hN.out.pos h'
    have h2 := hN.out.two_le
    have : N ^ 12 = N * N ^ 11 := by ring
    nlinarith [Nat.one_lt_pow (n := 11) (by norm_num) hN.out.one_lt]
  have key : ((E.baseChange ℚ).LFunction : ArithmeticFunction ℂ) = aAF f := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
      (E.baseChange ℚ).isMultiplicative_LFunction.intCast _ (isMultiplicative_aAF f)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [intCoe_apply, aAF_apply]
    by_cases hpN : p = N
    · subst hpN
      rw [LFunction_baseChange_prime_pow_of_dvd E p hdvd h12 i]
      change _ = ac f (p ^ i)
      rw [coeff_level_pow f hχ hN.out, ← htr p]
      push_cast
      rfl
    · induction i using Nat.twoStepInduction with
      | zero =>
        rw [pow_zero, (E.baseChange ℚ).isMultiplicative_LFunction.map_one]
        change _ = ac f 1
        rw [ac_one]
        push_cast
        rfl
      | one =>
        rw [pow_one, LFunction_baseChange_prime E p (not_dvd_Δ E hΔ hp hpN)]
        exact htr p
      | more e ih0 ih1 =>
        have hrec := coeff_prime_pow_add_two f hχ hN.out hp hpN e
        simp only [ac] at hrec
        have htp : ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
            (qExpansion 1 f.toCuspForm).coeff p := htr p
        rw [LFunction_baseChange_prime_pow_add_two E p (not_dvd_Δ E hΔ hp hpN) e,
          hrec, ← htp, ← ih0, ← ih1]
        push_cast
        rfl
  have h := congrArg (fun g : ArithmeticFunction ℂ ↦ g n) key
  simp only [intCoe_apply, aAF_apply] at h
  exact h.symm

/-- **Modularity from the weight-20 identity**: for a Weierstrass equation `E` over `ℤ` with
`|Δ| = N` prime, a newform `f` of level `N` with trivial nebentypus, and series
`F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2f` in `ℤ⟦q⟧` with
`4(F·θG − G·θF)² = φ²·F·(4G³ + b₂G²F + 2b₄GF² + b₆F³)`: if the traces of Frobenius of `E` at `2`
and at `N` are `a₂(f)` and `a_N(f)`, then the trace at every prime `p` is `a_p(f)`. -/
theorem frobeniusTrace_eq_coeff (hΔ : E.Δ.natAbs = N) {F G φ : ℤ⟦X⟧}
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = 4)
    (hG_0 : constantCoeff G = 4)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C E.b₂ * G ^ 2 * F + C (2 * E.b₄) * G * F ^ 2 +
        C E.b₆ * F ^ 3)))
    (hφ : ∀ m, ((coeff m φ : ℤ) : ℂ) = 2 * ac f m)
    (h2 : ((E.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℂ) = ac f 2)
    (hbad : ((E.map (Int.castRingHom (ZMod N))).frobeniusTrace : ℂ) = ac f N)
    (p : ℕ) [Fact p.Prime] :
    ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = ac f p := by
  by_cases hpN : p = N
  · subst hpN
    exact hbad
  rcases eq_or_ne p 2 with rfl | hp2
  · exact h2
  · exact frobeniusTrace_eq_coeff_of_rel f hχ E hΔ hF_0 hF_1 hF_2 hG_0 hrel hφ hp2 hpN

/-- **Modularity from the weight-20 identity**: `aₙ(E) = aₙ(f)` for every `n`. -/
theorem modularity_of_rel (hΔ : E.Δ.natAbs = N) {F G φ : ℤ⟦X⟧}
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = 4)
    (hG_0 : constantCoeff G = 4)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C E.b₂ * G ^ 2 * F + C (2 * E.b₄) * G * F ^ 2 +
        C E.b₆ * F ^ 3)))
    (hφ : ∀ m, ((coeff m φ : ℤ) : ℂ) = 2 * ac f m)
    (h2 : ((E.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℂ) = ac f 2)
    (hbad : ((E.map (Int.castRingHom (ZMod N))).frobeniusTrace : ℂ) = ac f N) (n : ℕ) :
    ((E.baseChange ℚ).LFunction n : ℂ) = ac f n :=
  (coeff_eq_LFunction_of_traces f hχ E hΔ
    (fun p _ ↦ frobeniusTrace_eq_coeff f hχ E hΔ hF_0 hF_1 hF_2 hG_0 hrel hφ h2 hbad p)
    n).symm

end Curve

/-! ### The `L`-function of a modular curve -/

section Analytic

variable (E : WeierstrassCurve ℚ) (hmod : ∀ n, (E.LFunction n : ℂ) = ac f n)
include hmod

/-- Every continuation of `L(E, s)` agrees with `L(f, s)` on its domain. -/
theorem isContinuation_eqOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) :
    Set.EqOn F (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF (CuspForm.differentiable_L _ _)
    (c := 2) fun {s} hs => ?_
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 2)
    f.toCuspForm (s := s) (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow,
    one_mul] at h
  rw [← h]
  congr 1
  funext n
  simp [hmod n]

/-- **The order of vanishing at `s = 1` of every continuation of `L(E, s)` is the analytic rank
of `f`.** -/
theorem analyticOrderNatAt_eq {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = f.analyticRank (by norm_num : (0 : ℤ) < 2) := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num]
  have hev : F =ᶠ[nhds 1] ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (isContinuation_eqOn f E hmod hF)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]

/-- **`L(E, s)` has a continuation to all of `ℂ`**: its coefficients are those of `f`, whose
series has an entire extension (TauCeti `CuspForm.hasEntireExtension_qExpansion_coeff`). -/
theorem exists_isContinuationOn_univ :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff f.toCuspForm
  rw [show ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    ).strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma1 N] at h
  have ha : (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) = ((↑) ∘ E.LFunction : ℕ → ℂ) := by
    funext n
    rw [Function.comp_apply, hmod n]
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **If the analytic rank of `f` is odd, every continuation of `L(E, s)` to an open set
containing `1` vanishes there to odd order**, and in particular vanishes. -/
theorem continuation_odd_of_odd (hodd : Odd (f.analyticRank (by norm_num : (0 : ℤ) < 2)))
    {F : ℂ → ℂ} {U : Set ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : Odd (analyticOrderNatAt F 1) ∧ F 1 = 0 := by
  refine ⟨by rw [analyticOrderNatAt_eq f E hmod hF h₁]; exact hodd, ?_⟩
  rw [isContinuation_eqOn f E hmod hF h₁]
  have h := (f.analyticRank_pos_iff (by norm_num : (0 : ℤ) < 2)).1 hodd.pos
  rwa [show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num] at h

end Analytic

end TauTrack.BSDLadder.PrimeLevel
