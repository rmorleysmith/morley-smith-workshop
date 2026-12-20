module

public import TauTrack.BSDLadder.Newform37Shells
public import TauTrack.BSDLadder.Newform11
public import TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import all Mathlib.Basic.Complex.Basic
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
import all TauCeti.NumberTheory.ModularForms.DiamondOperators
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
import all TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.Newform37Shells
import all TauTrack.S52.Cusp37
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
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
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Group.Finset.Attach
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.Algebra.BigOperators.Ring.Finset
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
import TauCeti.Algebra.Group.Units.Basic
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
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Idempotent.Basic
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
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
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.Coset.Fiber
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
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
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
import TauCeti.RingTheory.IntegralClosure.Transfer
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
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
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
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas

/-!
# `cusp37a = (θ_C − θ_D)/2` as a TauCeti `Newform 37 2`, with Fricke sign `+1`

S52 built `cusp37a`, a cusp form of weight 2 on `Γ₀(37)` from the theta series of two quaternion
lattices of level 37, and proved `T₂ cusp37a = −2·cusp37a` by the Sturm bound
(`S52/Hecke37.lean`). The obstacle to a TauCeti `Newform` (sheet CS-L37) was the eigen-equation
for every Hecke operator: no dimension formula for `S₂(Γ₀(37))` is in Lean. It is passed here by
**multiplicity one for the triple `(T₂, T₃, T₅)`**, which needs only the Sturm bound:

* `heckeT_three_cusp37a`, `heckeT_five_cusp37a`: `T₃ f = −3f` and `T₅ f = −2f`, by the Sturm bound
  (seven coefficients of `T_p f − λ f`, which need `a_{5·6} = a₃₀`; `Newform37Shells.lean`).
* `eq_smul_f37χ_of_eigen`: **the joint eigenspace `T₂ = −2`, `T₃ = −3`, `T₅ = −2` in `S₂(Γ₀(37))`
  is the line `ℂ f`.** A form `g` in it with `a₁ = 0` has, by the Hecke recurrences,
  `a₂ = a₃ = a₄ = a₅ = a₆ = 0` (`a₄ = −2a₂ − 2a₁`, `a₆ = −2a₃`), and the Sturm bound for `Γ₀(37)`
  (seven coefficients) makes it 0.
* `heckeGen_f37χ_eq_smul`: **`f` is an eigenvector of `T_p` for every prime `p ≠ 37`.** The
  `Γ₀(37)` Hecke ring is commutative (TauCeti's Atkin–Lehner anti-involution, Shimura Prop. 3.8),
  so `T_p f` lies in the joint eigenspace, which is `ℂ f`.
* `f37χ_mem_cuspFormsNew`: `f` is new (the only proper divisor level of 37 is 1, where `S₂ = 0`).
* `newform37 : Newform 37 2`, with `coe_newform37 : ⇑newform37.toCuspForm = ⇑cusp37a`; through
  TauCeti's `EigenformAwayFromLevel.ofForallPrime`.
* `qExpansion_newform37_coeff_eq40`: its coefficients up to `q⁴⁰`; `a₃₇ = −1`.
* `frickeSign_newform37`: **the Fricke sign is `+1`**: TauCeti's bad-prime formula
  `a_p = −ε_p (√p)^{k−2}` at `p = 37` with `a₃₇ = −1` (Atkin–Lehner `[memory]`: `a_p = −w_p` in
  weight 2). So the sign of the functional equation is `i²·1 = −1`
  (`rootNumber_newform37`), and the analytic rank is odd (`odd_analyticRank_newform37`).

The modularity of 37a1 is not used: every statement is about the theta series. No named inputs.

Classical sources: J. Sturm, *On the congruence of modular forms* (1987) for the bound;
A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970) for newforms
and `a_p = −w_p`; M. Eichler, *Quaternäre quadratische Formen und die Riemannsche Vermutung für die
Kongruenzzetafunktion* (1954) for the theta series of quaternion orders (`[memory]`).

Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.BSDLadder.Newform37

open TauTrack.S52

/-! ### The trivial-character line -/

/-- `cusp37a` in the trivial-character space `S₂(Γ₁(37), 1)`. -/
def f37χ : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
  ⟨res cusp37a, restrict_mem_cuspFormCharSpace_one cusp37a⟩

theorem coe_f37χ : ⇑(f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) = ⇑cusp37a := rfl

theorem coeff_f37χ (m : ℕ) (hm : m < 41) :
    (qExpansion 1 (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m =
      (coeffs37.getD m 0 : ℤ) := by
  rw [coe_f37χ]
  exact qExpansion_cusp37a_coeff_eq40 m hm

theorem f37χ_ne_zero : (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := coeff_f37χ 1 (by norm_num)
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp [coeffs37] at h1

/-! ### The Sturm checks at 3 and 5 -/

/-- The trivial character at a prime, and the weight-2 power. -/
theorem one_char_mul_pow {p : ℕ} (hp : Nat.Coprime p 37) :
    ((1 : (ZMod 37)ˣ →* ℂˣ) (ZMod.unitOfCoprime p hp) : ℂ) * (p : ℂ) ^ ((2 : ℤ) - 1) = p := by
  simp

/-- **`T_p cusp37a = λ·cusp37a` from seven coefficients**, for a prime `p ≤ 6` prime to 37: the
form `T_p f − λ f` has trivial character, its `i`-th coefficient is
`a_{pi} + p·a_{i/p} − λ a_i` (TauCeti's recurrence for `T_p`), and the Sturm bound at level 37
needs `i ≤ 6`. -/
theorem heckeT_prime_cusp37a_of_coeffs {p : ℕ} (hp : p.Prime) (hp37 : Nat.Coprime p 37) (ev : ℤ)
    (hp6 : p * 6 < 41)
    (hc : ∀ i < 7, coeffs37.getD (p * i) 0 +
      (if p ∣ i then (p : ℤ) * coeffs37.getD (i / p) 0 else 0) = ev * coeffs37.getD i 0) :
    heckeTCuspNat (N := 37) 2 p (_hn := ⟨hp.ne_zero⟩) (res cusp37a) =
      (ev : ℂ) • res cusp37a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem : res cusp37a ∈ cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one cusp37a
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a ∈
      cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩ = 0 := by
    apply cuspForm37_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map 37
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := 37) 2 p (res cusp37a)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res cusp37a) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((-(ev : ℂ)) • res cusp37a)
      one_pos h1
    have e : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) :
        ℍ → ℂ) = ⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a)) +
          (-(ev : ℂ)) • ⇑(res cusp37a) := rfl
    have e2 : (⇑((-(ev : ℂ)) • res cusp37a) : ℍ → ℂ) = (-(ev : ℂ)) • ⇑(res cusp37a) := rfl
    rw [e2] at hs'
    have hrec :=
      qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
        2 hp hp37 (1 : (ZMod 37)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res cusp37a) : ℍ → ℂ) = ⇑cusp37a := rfl
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr',
      map_add, PowerSeries.coeff_smul, heckeTCuspNat_def, hrec, hres, one_char_mul_pow,
      qExpansion_cusp37a_coeff_eq40 (p * i) (by nlinarith),
      qExpansion_cusp37a_coeff_eq40 i (by omega)]
    have hci := congrArg (Int.cast : ℤ → ℂ) (hc i hi)
    by_cases hd : p ∣ i
    · simp only [hd, ↓reduceIte] at hci ⊢
      rw [qExpansion_cusp37a_coeff_eq40 (i / p)
        (lt_of_le_of_lt (Nat.div_le_self i p) (by omega))]
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
    · simp only [hd, ↓reduceIte] at hci ⊢
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
  have hfun : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) :
      ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  refine DFunLike.ext _ _ fun τ ↦ ?_
  have h := congrFun hfun τ
  have e : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) τ) =
      heckeTCuspNat (N := 37) 2 p (res cusp37a) τ + (-(ev : ℂ)) * res cusp37a τ := rfl
  have e' : (⇑((ev : ℂ) • res cusp37a) τ) = (ev : ℂ) * res cusp37a τ := rfl
  rw [e, Pi.zero_apply] at h
  rw [e']
  linear_combination h

/-- **`T₃ cusp37a = −3·cusp37a`.** -/
theorem heckeT_three_cusp37a :
    heckeTCuspNat (N := 37) 2 3 (_hn := ⟨Nat.prime_three.ne_zero⟩) (res cusp37a) =
      ((-3 : ℤ) : ℂ) • res cusp37a :=
  heckeT_prime_cusp37a_of_coeffs Nat.prime_three (by norm_num) (-3) (by norm_num) (by decide)

/-- **`T₅ cusp37a = −2·cusp37a`.** -/
theorem heckeT_five_cusp37a :
    heckeTCuspNat (N := 37) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩) (res cusp37a) =
      ((-2 : ℤ) : ℂ) • res cusp37a :=
  heckeT_prime_cusp37a_of_coeffs Nat.prime_five (by norm_num) (-2) (by norm_num) (by decide)

/-! ### Multiplicity one for `(T₂, T₃, T₅)` -/

/-- The Hecke ring generator at a prime acts on the trivial-character space as `T_p`. -/
theorem coe_heckeGen {p : ℕ} (hp : p.Prime)
    (g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ)) :
    (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) g :
        CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) =
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) :=
  coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 1 hp g

/-- The Hecke recurrence of an eigenvector of the generator at a good prime. -/
theorem coeff_prime_mul_of_heckeGen_eq_smul {p : ℕ} (hp : p.Prime) (hp37 : Nat.Coprime p 37)
    {g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ)} {c : ℂ}
    (h : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) g = c • g) (m : ℕ) :
    (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff (p * m) =
      c * (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m -
        if p ∣ m then (p : ℂ) *
          (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff (m / p) else 0 := by
  have hT : heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩)
      (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) =
      c • (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := by
    rw [← coe_heckeGen hp, h]
    rfl
  have := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hp37 g.property c).1
    hT m
  rw [this, one_char_mul_pow]

/-- **The joint eigenspace `T₂ = −2`, `T₃ = −3`, `T₅ = −2` is the line `ℂ f`.** -/
theorem eq_smul_f37χ_of_eigen (g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ))
    (h2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) g = (-2 : ℂ) • g)
    (h3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) g = (-3 : ℂ) • g)
    (h5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) g = (-2 : ℂ) • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff 1 • f37χ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • f37χ with hh
  have hf2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) f37χ =
      (-2 : ℂ) • f37χ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_two]
    exact_mod_cast heckeT_two_cusp37a
  have hf3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) f37χ =
      (-3 : ℂ) • f37χ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_three]
    exact_mod_cast heckeT_three_cusp37a
  have hf5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) f37χ =
      (-2 : ℂ) • f37χ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_five]
    exact_mod_cast heckeT_five_cusp37a
  have e2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) h = (-2 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h2, hf2, smul_sub, smul_comm]
  have e3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) h = (-3 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h3, hf3, smul_sub, smul_comm]
  have e5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) h = (-2 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h5, hf5, smul_sub, smul_comm]
  -- the coefficients of `h`
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m
    with ha
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma1_map 37
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero _ one_pos h1mem
  have a1 : a 1 = 0 := by
    have hg' := ModularFormClass.analyticAt_cuspFunction_zero
      (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) one_pos h1mem
    have hf' := ModularFormClass.analyticAt_cuspFunction_zero
      (c • (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)) one_pos h1mem
    have hf'' := ModularFormClass.analyticAt_cuspFunction_zero
      (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) one_pos h1mem
    have e : (⇑(h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        ⇑(g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) -
          c • ⇑(f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := rfl
    have e' : (⇑(c • (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)) : ℍ → ℂ) =
        c • ⇑(f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := rfl
    rw [e'] at hf'
    simp only [ha]
    rw [e, UpperHalfPlane.qExpansion_sub hg' hf', UpperHalfPlane.qExpansion_smul hf'', map_sub,
      PowerSeries.coeff_smul, coeff_f37χ 1 (by norm_num), ← hc]
    simp [coeffs37]
  have r2 : ∀ m, a (2 * m) = -2 * a m - if 2 ∣ m then ((2 : ℕ) : ℂ) * a (m / 2) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_two (by norm_num) e2
  have r3 : ∀ m, a (3 * m) = -3 * a m - if 3 ∣ m then ((3 : ℕ) : ℂ) * a (m / 3) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_three (by norm_num) e3
  have r5 : ∀ m, a (5 * m) = -2 * a m - if 5 ∣ m then ((5 : ℕ) : ℂ) * a (m / 5) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_five (by norm_num) e5
  have a2 : a 2 = 0 := by simpa [a1] using r2 1
  have a3 : a 3 = 0 := by simpa [a1] using r3 1
  have a5 : a 5 = 0 := by simpa [a1] using r5 1
  have a4 : a 4 = 0 := by simpa [a1, a2] using r2 2
  have a6 : a 6 = 0 := by simpa [a3] using r2 3
  have hzero : cuspFormCharSpaceOneEquiv 37 2 h = 0 := by
    apply cuspForm37_eq_zero_of_coeff
    intro i hi
    have e : (⇑(cuspFormCharSpaceOneEquiv 37 2 h) : ℍ → ℂ) =
        ⇑(h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := coe_cuspFormCharSpaceOneEquiv_apply _
    rw [e]
    change a i = 0
    interval_cases i
    exacts [a0, a1, a2, a3, a4, a5, a6]
  have h0 : h = 0 := by
    have := congrArg (cuspFormCharSpaceOneEquiv 37 2).symm hzero
    rwa [LinearEquiv.symm_apply_apply, map_zero] at this
  rw [hh, sub_eq_zero] at h0
  exact h0

/-- The `Γ₀(37)` Hecke ring is commutative: the generators at two primes commute on the
trivial-character space. -/
theorem heckeGen_comm (p q : ℕ) (g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ)) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) g) =
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) g) := by
  have h := (Commute.map
    (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution 37)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self 37)
      (heckeTGeneratorGamma0 37 q) (heckeTGeneratorGamma0 37 p))
    (heckeRingHomCuspCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ))).eq
  exact LinearMap.congr_fun h g

/-- **`f` is an eigenvector of the Hecke generator at every `p`**: the generator commutes with
those at 2, 3, 5, so it preserves their joint eigenspace `ℂ f`. -/
theorem heckeGen_f37χ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) f37χ = c • f37χ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) f37χ with hg
  have hf : ∀ (q : ℕ) (hq : q.Prime) (ev : ℂ),
      heckeTCuspNat (N := 37) 2 q (_hn := ⟨hq.ne_zero⟩) (res cusp37a) = ev • res cusp37a →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) g = ev • g := by
    intro q hq ev hT
    have hfq : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) f37χ = ev • f37χ := by
      apply Subtype.ext
      rw [coe_heckeGen hq]
      exact hT
    rw [hg, heckeGen_comm p q, hfq, map_smul]
  refine ⟨_, eq_smul_f37χ_of_eigen g ?_ ?_ ?_⟩
  · exact hf 2 Nat.prime_two (-2) (by exact_mod_cast heckeT_two_cusp37a)
  · exact hf 3 Nat.prime_three (-3) (by exact_mod_cast heckeT_three_cusp37a)
  · exact hf 5 Nat.prime_five (-2) (by exact_mod_cast heckeT_five_cusp37a)

/-! ### Newness -/

/-- **`f` is new**: the only proper divisor level of 37 is 1, where `S₂ = 0`. -/
theorem f37χ_mem_cuspFormsNew :
    (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) ∈ cuspFormsNew 37 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := Newform11.cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 37) _ using 2
  ext τ
  simp

/-! ### The newform -/

/-- **`cusp37a = (θ_C − θ_D)/2` as a TauCeti newform of level 37, weight 2, trivial
nebentypus.** -/
@[no_expose] def newform37 : Newform 37 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime f37χ.property f37χ_ne_zero
    fun p _ _ ↦ heckeGen_f37χ_eq_smul p
  isNew := f37χ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm, coeff_f37χ 1 (by norm_num)]
    simp [coeffs37]

theorem coe_newform37 : ⇑newform37.toCuspForm = ⇑cusp37a := by rfl

theorem newform37_χ : newform37.χ = 1 := by rfl

theorem qExpansion_newform37_coeff_eq40 (m : ℕ) (hm : m < 41) :
    (qExpansion 1 newform37.toCuspForm).coeff m = (coeffs37.getD m 0 : ℤ) :=
  coeff_f37χ m hm

/-! ### The Fricke sign -/

/-- **The Fricke sign of `cusp37a` is `+1`**: `a₃₇ = −ε₃₇·(√37)⁰` and `a₃₇ = −1`. -/
theorem frickeSign_newform37 : newform37.frickeSign newform37_χ = 1 := by
  have hpsq : ¬ 37 ^ 2 ∣ 37 := by norm_num
  have h := newform37.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform37_χ
    (by norm_num : Nat.Prime 37) dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform37.atkinLehnerSign_self newform37_χ, qExpansion_newform37_coeff_eq40 37 (by norm_num),
    coeffs37_thirty_seven] at h
  push_cast at h
  linear_combination h

/-- **The sign of the functional equation of `L(cusp37a, s)` is `i²·(+1) = −1`.** -/
theorem rootNumber_newform37 :
    Complex.I ^ (2 : ℤ) * newform37.frickeSign newform37_χ = -1 := by
  rw [frickeSign_newform37, zpow_two, Complex.I_mul_I, mul_one]

/-- **The analytic rank of `cusp37a` is odd**, from the root number `−1` (TauCeti's parity
theorem). -/
theorem odd_analyticRank_newform37 :
    Odd (newform37.analyticRank (by norm_num : (0 : ℤ) < 2)) := by
  have hr := newform37.neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign newform37_χ
    (by norm_num : (0 : ℤ) < 2)
  rw [rootNumber_newform37] at hr
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).1 hr

/-- **The `Modularity37` input of S51 has a witness for its form**: `newform37` has trivial
nebentypus and `a₃₇ = −1`; only `coeff` (modularity of 37a1) is not proved. -/
theorem newform37_coeff_thirty_seven : (qExpansion 1 newform37.toCuspForm).coeff 37 = -1 := by
  rw [qExpansion_newform37_coeff_eq40 37 (by norm_num), coeffs37_thirty_seven]
  push_cast
  ring

end TauTrack.BSDLadder.Newform37
