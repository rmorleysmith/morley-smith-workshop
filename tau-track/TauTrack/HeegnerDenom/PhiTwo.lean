/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Heegner.ModularPolynomialKronecker
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Hodge.Morphism
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.Degeneracy
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.KroneckerCert
import all TauTrack.BSDLadder.X0ThirtySevenShells
import all TauTrack.BSDLadder.X0ThreeEightyNineShells
import all TauTrack.Heegner.ModularPolynomialKronecker
import all TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all TauTrack.LevelEleven.Integral
import all TauTrack.Siegel.Form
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
import TauCeti.Algebra.Field.Basic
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
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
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
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Prime.Basic
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Algebra.Ring.Int.Units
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
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Analytic.IsolatedZeros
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
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.OneSidedDerivLimit
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.Complex.ModularForms.LevelOne.ModularInvariantBound
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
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
import TauCeti.Analysis.Contour.Residue.Quotient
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
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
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
import TauCeti.Analysis.Normed.Module.Connected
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
import TauCeti.Analysis.Polynomial.CoeffBound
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
import TauCeti.Analysis.SpecialFunctions.Exp.NegPiMulSqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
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
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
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
import TauCeti.Data.Int.DivMod
import TauCeti.Data.Int.LinearCongruence
import TauCeti.Data.Int.MulPred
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
import TauCeti.Data.Rat.PrimitiveDenominator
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
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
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
import TauCeti.GroupTheory.JorgensenSequence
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
import TauCeti.LinearAlgebra.Dual.Divisibility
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
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Extend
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
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Reflection
import TauCeti.NumberTheory.BinaryQuadraticForm.PositiveRepresentative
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
import TauCeti.NumberTheory.LegendreSymbol.SquareClass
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
import TauCeti.NumberTheory.ModularForms.EllipticPoints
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
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Examples
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SplitPrime
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.Padics.AbsoluteValue
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.NumberTheory.QuadraticOrder.NormOne
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Filter.AtTopBot.Finset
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
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.ClassGroup.CoprimeRepresentative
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
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.CoprimeCoset
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Ideal.Quotient.Totient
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
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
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
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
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
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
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
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Maps.LocalSections
import TauCeti.Topology.MetricSpace.Antilipschitz
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import TauCeti.Topology.MetricSpace.PiNat
import TauCeti.Topology.OpenPartialHomeomorph.Box
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.Pi
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Explicit formula for the level-2 modular polynomial `Φ₂(X, Y)`

Proves the classical formula for `TauTrack.Heegner.ModularPolynomial.modularPoly 2`:
```
Φ₂(X, Y) = Y³ + (-X² + 1488 X - 162000) Y²
              + (1488 X² + 40773375 X + 8748000000) Y
              + (X³ - 162000 X² + 8748000000 X - 157464000000000)
```
and its rational lift `phiTwoQ`.

## Method

1. **Weight-12 `Γ₀(2)` identity** (`sturm12_gamma0_two`):
   `η(z)⁸ η(2z)⁸ · E₄(z) = Δ(z) + 256 · Δ(2z)` in `M₁₂(Γ₀(2))`, proved by Sturm's bound
   `⌊12 · 3 / 12⌋ = 3` (four `q`-coefficients: `0, 1, 232, 252`).
2. **Genus-0 Hauptmodul parametrisation** (`j_eq_t2`, `j_two_eq_t2`):
   with `t(τ) = Δ(τ) / Δ(2τ)` (`t(τ) · t(-1/(2τ)) = 4096` from `S ∈ SL₂(ℤ)`), cubing the
   weight-12 identity yields `j(τ) = (t + 256)³ / t²`, and applying `τ ↦ -1/(2τ)` yields
   `j(2τ) = (t + 16)³ / t`.
3. **Vanishing on the `2`-isogeny orbit** (`eval_phiTwo_j_two`, `eval_phiTwo_j_primitiveReps`):
   substituting `(t + 256)³ / t²` and `(t + 16)³ / t` into `phiTwo` closes by `field_simp; ring`;
   symmetry of `phiTwo` and `SL₂(ℤ)`-invariance of `j` extend vanishing to `j(τ/2)` and
   `j((τ+1)/2)`.
4. **Identification** (`modularPoly_two_eq`):
   along `τ = i y` as `y → ∞`, `q(τ) j(τ) → 1` shows the three roots `j(2 i y)`, `j(i y / 2)`,
   `j((i y + 1) / 2)` are pairwise distinct and `‖j(i y)‖ → ∞`, forcing `modularPoly 2 = phiTwo`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Filter ModularForm Polynomial CongruenceSubgroup Matrix.SpecialLinearGroup Topology
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.ModularPolynomial TauTrack.HeegnerBridge.Instances
open scoped MatrixGroups

noncomputable section

namespace TauTrack.HeegnerDenom

private theorem fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two

/-! ## Explicit definition of `Φ₂` over `ℤ` and `ℚ` -/

/-- The classical level-2 modular polynomial `Φ₂(X, Y) ∈ (ℤ[X])[Y]`. -/
def phiTwo : (ℤ[X])[X] :=
  X ^ 3 +
    C (-(X ^ 2) + C 1488 * X - C 162000) * X ^ 2 +
    C (C 1488 * X ^ 2 + C 40773375 * X + C 8748000000) * X +
    C (X ^ 3 - C 162000 * X ^ 2 + C 8748000000 * X - C 157464000000000)

/-- The level-2 modular polynomial `Φ₂(X, Y)` lifted to `(ℚ[X])[Y]`. -/
def phiTwoQ : (ℚ[X])[X] :=
  X ^ 3 +
    C (-(X ^ 2) + C 1488 * X - C 162000) * X ^ 2 +
    C (C 1488 * X ^ 2 + C 40773375 * X + C 8748000000) * X +
    C (X ^ 3 - C 162000 * X ^ 2 + C 8748000000 * X - C 157464000000000)

theorem phiTwo_map_rat :
    phiTwo.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) = phiTwoQ := by
  simp only [phiTwo, phiTwoQ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_C,
    Polynomial.coe_mapRingHom, Polynomial.map_ofNat, map_ofNat]

theorem phiTwo_eval₂ {R : Type*} [CommRing R] (x y : R) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y =
      y ^ 3 + (-x ^ 2 + 1488 * x - 162000) * y ^ 2 +
        (1488 * x ^ 2 + 40773375 * x + 8748000000) * y +
        (x ^ 3 - 162000 * x ^ 2 + 8748000000 * x - 157464000000000) := by
  simp only [phiTwo, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_neg, Polynomial.eval₂_ofNat, map_ofNat]

theorem phiTwo_eval₂_symm {R : Type*} [CommRing R] (x y : R) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y =
      phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) y) x := by
  rw [phiTwo_eval₂, phiTwo_eval₂]
  ring

private theorem monic_X_cube_add_quad {R : Type*} [CommRing R] (a b c : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c : R[X]).Monic := by
  rw [add_assoc, add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (Polynomial.degree_C_mul_X_pow_le 2 a).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have h1 : (C b * X : R[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
        simpa [pow_one] using Polynomial.degree_C_mul_X_pow_le 1 b
      exact h1.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
    · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))

private theorem natDegree_X_cube_add_quad {R : Type*} [CommRing R] [Nontrivial R] (a b c : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c : R[X]).natDegree = 3 := by
  rw [add_assoc, add_assoc]
  have hdeg : (C a * X ^ 2 + (C b * X + C c) : R[X]).natDegree < (X ^ 3 : R[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_X_pow_le a 2).trans_lt (by omega)
    · refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · have h1 : (C b * X : R[X]).natDegree ≤ 1 := by
          simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
        exact h1.trans_lt (by omega)
      · rw [Polynomial.natDegree_C]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]

theorem phiTwo_monic_map {R : Type*} [CommRing R] (f : ℤ[X] →+* R) :
    (phiTwo.map f).Monic := by
  simp only [phiTwo, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  exact monic_X_cube_add_quad _ _ _

theorem phiTwo_natDegree_map {R : Type*} [CommRing R] [Nontrivial R] (f : ℤ[X] →+* R) :
    (phiTwo.map f).natDegree = 3 := by
  simp only [phiTwo, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  exact natDegree_X_cube_add_quad _ _ _

/-! ## Step 1: Weight-12 `Γ₀(2)` identity `η(z)⁸ η(2z)⁸ E₄(z) = Δ(z) + 256 Δ(2z)` -/

section Weight12Gamma0Two

abbrev Γ₂ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 2).map (mapGL ℝ)

def eta88Form : ModularForm Γ₂ 8 :=
  ModularForm.mcast (by norm_num)
    (etaTwoForm 2 8 8 (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨4, by norm_num⟩
      ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩)

private theorem Γ₂_le_SL : Γ₂ ≤ (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range :=
  fun _ ⟨γ, _, hγ⟩ ↦ ⟨γ, hγ⟩

def deltaForm2 : ModularForm Γ₂ 12 :=
  ModularForm.restrict Γ₂_le_SL (CuspForm.toModularFormₗ CuspForm.discriminant)

def delta2Form2 : ModularForm Γ₂ 12 :=
  TauCeti.ModularForm.levelRaise 2 (Γ0_le_conjAct_scaleGL_SL 2)
    (CuspForm.toModularFormₗ CuspForm.discriminant)

def lhs12 : ModularForm Γ₂ 12 :=
  ModularForm.mcast (by norm_num) (eta88Form.mul (e4Form 2))

def rhs12 : ModularForm Γ₂ 12 :=
  deltaForm2 + (256 : ℂ) • delta2Form2

private theorem discriminant_eq_eta_pow24 (τ : ℍ) :
    ModularForm.discriminant τ = ModularForm.eta (τ : ℂ) ^ 24 :=
  rfl

private theorem qExpansion_deltaForm2 :
    PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24) = qExpansion 1 deltaForm2 := by
  have hrep : TauTrack.Rep
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24)
      (fun q ↦ q ^ 1 * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24) :=
    (TauTrack.Rep.var.pow (by norm_num : (1 : ℕ) ≠ 0)).mul
      (TauTrack.Rep.euler.pow (by norm_num : (24 : ℕ) ≠ 0))
  have hprod : ∀ τ : ℍ, deltaForm2 τ = Function.Periodic.qParam 1 (τ : ℂ) ^ 1 *
      (∏' n : ℕ, (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 24 := by
    intro τ
    change (CuspForm.toModularFormₗ CuspForm.discriminant) τ = _
    rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant,
      TauCeti.ModularForm.discriminant_eq_qParam_mul_tprod_pow, pow_one]
  ext n
  rw [PowerSeries.coeff_map]
  refine UpperHalfPlane.qExpansion_coeff_unique (f := deltaForm2)
    (c := fun k ↦ ((PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24).coeff k : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero deltaForm2 zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2)) (fun τ ↦ ?_) n
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := hrep _ hq
  beta_reduce at he
  rw [hprod, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

private theorem one_mem_strictPeriods_SL' :
    (1 : ℝ) ∈ ((mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have h := TauCeti.one_mem_strictPeriods_Gamma0_map 1
  have hsub : (Gamma0 1).map (mapGL ℝ) = (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range := by
    ext g
    simp [CongruenceSubgroup.Gamma0, Subsingleton.elim _ (0 : ZMod 1)]
  rwa [hsub] at h

private theorem qExpansion_delta2Form2 :
    PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.X ^ 2 * PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24) =
      qExpansion 1 delta2Form2 := by
  have hqΔ : qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant) =
      PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24) := by
    have hcoe : (⇑(CuspForm.toModularFormₗ CuspForm.discriminant) : ℍ → ℂ) = (deltaForm2 : ℍ → ℂ) := rfl
    rw [congrArg (qExpansion 1) hcoe]
    exact qExpansion_deltaForm2.symm
  have hexp : PowerSeries.expand 2 (by norm_num)
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24) =
      PowerSeries.X ^ 2 * PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24 := by
    rw [map_mul, map_pow, map_pow, PowerSeries.expand_X, pow_one]
  rw [delta2Form2, TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL',
    hqΔ, ← PowerSeries.map_expand, hexp]

private theorem qExpansion_lhs12 :
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 2 8 8 1 * e4Z) = qExpansion 1 lhs12 := by
  have heta : PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 2 8 8 1) = qExpansion 1 eta88Form := by
    rw [eta88Form, ModularForm.qExpansion_mcast]
    exact map_etaTwoZ 2 8 8 (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨4, by norm_num⟩
      ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have he4 : PowerSeries.map (Int.castRingHom ℂ) e4Z = qExpansion 1 (e4Form 2) :=
    map_e4Z 2
  rw [lhs12, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
    ← heta, ← he4, map_mul]

private theorem qExpansion_rhs12 :
    PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24 +
        PowerSeries.C 256 * (PowerSeries.X ^ 2 *
          PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24)) =
      qExpansion 1 rhs12 := by
  rw [rhs12, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
      deltaForm2 ((256 : ℂ) • delta2Form2),
    FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
      (256 : ℂ) delta2Form2,
    ← qExpansion_deltaForm2, ← qExpansion_delta2Form2, map_add]
  congr 1
  rw [map_mul, PowerSeries.map_C]
  have h256 : (Int.castRingHom ℂ) 256 = (256 : ℂ) := by norm_num
  rw [h256, PowerSeries.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private abbrev B12 : ℤ := 10 ^ 12

private theorem cert_mod {B : ℤ} {N : ℕ} {A : PowerSeries ℤ} {e m : ℤ}
    (h : TauTrack.BSDLadder.Kronecker.Cert B N A e m) :
    TauTrack.BSDLadder.Kronecker.Cert B N A (e % B ^ (N + 1)) m :=
  ⟨h.1.trans (Int.mod_modEq e _).symm, h.2⟩

set_option maxHeartbeats 1000000 in
private theorem agreeZ_pent3 :
    TauTrack.BSDLadder.X0ThreeEightyNine.AgreeTo 3 (PowerSeries.pentagonalSeries ℤ)
      (TauTrack.BSDLadder.X0ThirtySeven.zT [1, -1, -1, 0]) := by
  intro n hn
  rw [agreeZ_pent46 n (by omega)]
  interval_cases n <;> decide

/-- **Weight-12 `Γ₀(2)` identity**: `η(z)⁸ η(2z)⁸ · E₄(z) = Δ(z) + 256 · Δ(2z)` in `M₁₂(Γ₀(2))`. -/
theorem sturm12_gamma0_two : lhs12 = rhs12 := by
  have cP := cert_of_agreeZ B12 agreeZ_pent3 (by decide)
  have hP2_ag := agreeZ_expand (N := 2) (K := 3) (by norm_num) agreeZ_pent3
  have cP2 := cert_of_agreeZ B12 hP2_ag (length_expandList 2 4 _)
  have cE4 := cert_of_agreeZ B12 (agreeZ_e4 3) (by decide)
  have cP8 := cert_mod (cert_pow cP 8)
  have cP2_8 := cert_mod (cert_pow cP2 8)
  have cEta88 := cert_mod (cert_X_pow_mul 1 (cP8.mul cP2_8))
  have cLHS := cert_mod (cEta88.mul cE4)
  have cP24 := cert_mod ((cP8.mul cP8).mul cP8)
  have hP24_eq : PowerSeries.pentagonalSeries ℤ ^ 8 * PowerSeries.pentagonalSeries ℤ ^ 8 *
      PowerSeries.pentagonalSeries ℤ ^ 8 = PowerSeries.pentagonalSeries ℤ ^ 24 := by ring
  rw [hP24_eq] at cP24
  have cD1 := cert_mod (cert_X_pow_mul 1 cP24)
  have cP2_24 := cert_mod ((cP2_8.mul cP2_8).mul cP2_8)
  have hP2_24_eq : PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 8 *
      PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 8 *
      PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 8 =
      PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24 := by ring
  rw [hP2_24_eq] at cP2_24
  have cD2 := cert_mod ((cert_X_pow_mul 2 cP2_24).C_mul 256)
  have cDiff := cLHS.sub (cD1.add cD2)
  exact modularForm_eq_of_cert Nat.prime_two (K := 3) (by norm_num)
    qExpansion_lhs12 qExpansion_rhs12 cDiff (by decide) (by decide)

theorem apply_sturm12_gamma0_two (τ : ℍ) :
    ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 * ModularForm.E₄ τ =
      ModularForm.discriminant τ + 256 * ModularForm.discriminant (scaleGL 2 • τ) := by
  have h := congrArg (fun M : ModularForm Γ₂ 12 ↦ M τ) sturm12_gamma0_two
  have h88 : eta88Form τ = ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 := by
    have h1 := etaTwoForm_apply 2 8 8 (by norm_num) (by norm_num) ⟨4, by norm_num⟩
      ⟨4, by norm_num⟩ ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ τ
    simpa [eta88Form] using h1
  have hl : lhs12 τ =
      ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 * ModularForm.E₄ τ := by
    change eta88Form τ * e4Form 2 τ = _
    rw [h88, e4Form_apply]
  have hr : rhs12 τ =
      ModularForm.discriminant τ + 256 * ModularForm.discriminant (scaleGL 2 • τ) := by
    change deltaForm2 τ + 256 * delta2Form2 τ = _
    have h1 : deltaForm2 τ = ModularForm.discriminant τ := by
      change (CuspForm.toModularFormₗ CuspForm.discriminant) τ = _
      rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant]
    have h2 : delta2Form2 τ = ModularForm.discriminant (scaleGL 2 • τ) := by
      rw [delta2Form2, TauCeti.ModularForm.levelRaise_apply, CuspForm.toModularFormₗ_apply,
        CuspForm.coe_discriminant]
    rw [h1, h2]
  rw [← hl, ← hr]
  exact h

end Weight12Gamma0Two

/-! ## Step 2: Genus-0 Hauptmodul parametrisation of `(j(τ), j(2τ))` -/

section Hauptmodul

/-- The level-2 Hauptmodul `t₂(τ) = Δ(τ) / Δ(2τ)`. -/
def haupt2 (τ : ℍ) : ℂ :=
  ModularForm.discriminant τ / ModularForm.discriminant (scaleGL 2 • τ)

theorem haupt2_ne_zero (τ : ℍ) : haupt2 τ ≠ 0 :=
  div_ne_zero (ModularForm.discriminant_ne_zero τ)
    (ModularForm.discriminant_ne_zero (scaleGL 2 • τ))

private theorem discriminant_S_smul (τ : ℍ) :
    ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 * ModularForm.discriminant τ := by
  have h := (CuspForm.toModularFormₗ CuspForm.discriminant).slash_action_eq'
    (mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h τ
  rw [ModularForm.SL_slash_apply] at h2
  change ModularForm.discriminant (ModularGroup.S • τ) * denom ModularGroup.S τ ^ (-12 : ℤ) =
    ModularForm.discriminant τ at h2
  have hden : denom ModularGroup.S τ = (τ : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.S]
  rw [hden, zpow_neg] at h2
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [← h2]
  field_simp [hτ0]

/-- `w₂(τ) = -1/(2τ)` satisfies `t₂(τ) · t₂(w₂ τ) = 4096`. -/
theorem haupt2_mul_S_scale (τ : ℍ) :
    haupt2 τ * haupt2 (ModularGroup.S • (scaleGL 2 • τ)) = 4096 := by
  set w : ℍ := ModularGroup.S • (scaleGL 2 • τ)
  have h2w : scaleGL 2 • w = ModularGroup.S • τ := by
    apply UpperHalfPlane.ext
    rw [coe_scaleGL_smul, show w = ModularGroup.S • (scaleGL 2 • τ) from rfl]
    simp only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_scaleGL_smul]
    push_cast
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    field_simp [hτ0]
  have hΔw : ModularForm.discriminant w = (2 * (τ : ℂ)) ^ 12 * ModularForm.discriminant (scaleGL 2 • τ) := by
    rw [discriminant_S_smul, coe_scaleGL_smul]
    norm_cast
  have hΔ2w : ModularForm.discriminant (scaleGL 2 • w) = (τ : ℂ) ^ 12 * ModularForm.discriminant τ := by
    rw [h2w, discriminant_S_smul]
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hΔ0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hΔ20 : ModularForm.discriminant (scaleGL 2 • τ) ≠ 0 :=
    ModularForm.discriminant_ne_zero (scaleGL 2 • τ)
  simp only [haupt2, hΔw, hΔ2w]
  field_simp [hτ0, hΔ0, hΔ20]
  norm_num

/-- **`j(τ) = (t₂(τ) + 256)³ / t₂(τ)²`**. -/
theorem j_eq_haupt2 (τ : ℍ) :
    j τ = (haupt2 τ + 256) ^ 3 / haupt2 τ ^ 2 := by
  have h2coe : ((scaleGL 2 • τ : ℍ) : ℂ) = 2 * (τ : ℂ) := by
    rw [coe_scaleGL_smul]; norm_cast
  have hcube := congrArg (· ^ 3) (apply_sturm12_gamma0_two τ)
  have hlhs : (ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 *
      ModularForm.E₄ τ) ^ 3 =
      ModularForm.discriminant τ * ModularForm.discriminant (scaleGL 2 • τ) *
        ModularForm.E₄ τ ^ 3 := by
    rw [discriminant_eq_eta_pow24, discriminant_eq_eta_pow24, h2coe]
    ring
  rw [hlhs] at hcube
  rw [TauCeti.ModularForm.j_apply, haupt2]
  set d1 : ℂ := ModularForm.discriminant τ
  set d2 : ℂ := ModularForm.discriminant (scaleGL 2 • τ)
  set e4 : ℂ := ModularForm.E₄ τ
  have hΔ : d1 ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hΔ2 : d2 ≠ 0 := ModularForm.discriminant_ne_zero (scaleGL 2 • τ)
  field_simp [hΔ, hΔ2]
  linear_combination hcube

/-- **`j(2τ) = (t₂(τ) + 16)³ / t₂(τ)`**. -/
theorem j_two_eq_haupt2 (τ : ℍ) :
    j (scaleGL 2 • τ) = (haupt2 τ + 16) ^ 3 / haupt2 τ := by
  set w : ℍ := ModularGroup.S • (scaleGL 2 • τ)
  have ht : haupt2 τ ≠ 0 := haupt2_ne_zero τ
  have htw : haupt2 w = 4096 / haupt2 τ :=
    eq_div_of_mul_eq ht ((mul_comm _ _).trans (haupt2_mul_S_scale τ))
  have hjw : j w = j (scaleGL 2 • τ) := j_smul_SL2Z ModularGroup.S (scaleGL 2 • τ)
  rw [← hjw, j_eq_haupt2 w, htw]
  set t : ℂ := haupt2 τ
  field_simp [ht]
  ring

/-- `Φ₂(j(τ), j(2τ)) = 0` for every `τ : ℍ`. -/
theorem eval_phiTwo_j_two (τ : ℍ) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) (j (scaleGL 2 • τ)) = 0 := by
  have ht : haupt2 τ ≠ 0 := haupt2_ne_zero τ
  rw [phiTwo_eval₂, j_eq_haupt2 τ, j_two_eq_haupt2 τ]
  set t : ℂ := haupt2 τ
  field_simp [ht]
  ring

def shiftMat2 (b : Fin 2) : FixedDetMatrix (Fin 2) ℤ 2 :=
  ⟨!![1, (b : ℤ); 0, 2], by simp⟩

set_option maxHeartbeats 1000000 in
private theorem j_shift2_two_smul (b : Fin 2) (τ : ℍ) :
    j (scaleGL 2 • (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b) • τ)) = j τ := by
  set τ' : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b) • τ
  have hcoe : ((scaleGL 2 • τ' : ℍ) : ℂ) = (τ : ℂ) + (b : ℂ) := by
    rw [coe_scaleGL_smul]
    have hτ' : (τ' : ℂ) = ((τ : ℂ) + (b : ℂ)) / 2 := by
      have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b)).det : ℝ) := by
        rw [det_toGLReal]; norm_num
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
      simp [shiftMat2]
    rw [hτ']
    push_cast
    ring
  have hT : scaleGL 2 • τ' = ModularGroup.T ^ (b : ℤ) • τ := by
    apply UpperHalfPlane.ext
    rw [hcoe, UpperHalfPlane.modular_T_zpow_smul]
    simp [add_comm]
  rw [hT]
  exact j_smul_SL2Z _ τ

/-- `Φ₂(j(τ), j(shiftMat2 b • τ)) = 0` for `b : Fin 2` and every `τ : ℍ`. -/
theorem eval_phiTwo_j_shift2 (b : Fin 2) (τ : ℍ) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ))
      (j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b) • τ)) = 0 := by
  rw [phiTwo_eval₂_symm, ← j_shift2_two_smul b τ]
  exact eval_phiTwo_j_two _

end Hauptmodul

/-! ## Step 3: Identification `modularPoly 2 = phiTwo` via asymptotics at `i∞` -/

section Identification

private def imagPt (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨Complex.I * (y : ℂ), by simp [hy]⟩

private theorem re_pos_of_norm_mul_sub_one_lt {r : ℝ} (hr : 0 < r) {z : ℂ}
    (h : ‖(r : ℂ) * z - 1‖ < (1 / 2 : ℝ)) : 0 < z.re := by
  have h1 : |((r : ℂ) * z - 1).re| ≤ ‖(r : ℂ) * z - 1‖ := Complex.abs_re_le_norm _
  have h2 : ((r : ℂ) * z - 1).re = r * z.re - 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [h2] at h1
  have h3 : |r * z.re - 1| < 1 / 2 := lt_of_le_of_lt h1 h
  have h4 : -(1 / 2 : ℝ) < r * z.re - 1 := (abs_lt.mp h3).1
  exact pos_of_mul_pos_right (by linarith : 0 < r * z.re) hr.le

private theorem re_neg_of_norm_neg_mul_sub_one_lt {r : ℝ} (hr : 0 < r) {z : ℂ}
    (h : ‖-(r : ℂ) * z - 1‖ < (1 / 2 : ℝ)) : z.re < 0 := by
  have h1 : |(-(r : ℂ) * z - 1).re| ≤ ‖-(r : ℂ) * z - 1‖ := Complex.abs_re_le_norm _
  have h2 : (-(r : ℂ) * z - 1).re = -(r * z.re) - 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul]
  rw [h2] at h1
  have h3 : |-(r * z.re) - 1| < 1 / 2 := lt_of_le_of_lt h1 h
  have h4 : -(1 / 2 : ℝ) < -(r * z.re) - 1 := (abs_lt.mp h3).1
  have hneg : r * z.re < 0 := by linarith
  by_contra hge
  push Not at hge
  linarith [mul_nonneg hr.le hge]

private theorem pairwise_ne_of_asymp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hgap : 3 * a < b)
    {z₂ z₀ z₁ : ℂ}
    (h2 : ‖(a : ℂ) * z₂ - 1‖ < (1 / 2 : ℝ))
    (h0 : ‖(b : ℂ) * z₀ - 1‖ < (1 / 2 : ℝ))
    (h1 : ‖-(b : ℂ) * z₁ - 1‖ < (1 / 2 : ℝ)) :
    z₂ ≠ z₀ ∧ z₂ ≠ z₁ ∧ z₀ ≠ z₁ := by
  have hnorm_lo : (1 / 2 : ℝ) < a * ‖z₂‖ := by
    have hsub := abs_norm_sub_norm_le ((a : ℂ) * z₂) 1
    rw [norm_one] at hsub
    have hnorm : ‖(a : ℂ) * z₂‖ = a * ‖z₂‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    rw [hnorm] at hsub
    linarith [(abs_le.mp hsub).1]
  have hnorm0_hi : b * ‖z₀‖ < (3 / 2 : ℝ) := by
    have hsub := abs_norm_sub_norm_le ((b : ℂ) * z₀) 1
    rw [norm_one] at hsub
    have hnorm : ‖(b : ℂ) * z₀‖ = b * ‖z₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    rw [hnorm] at hsub
    linarith [(abs_le.mp hsub).2]
  have hnorm1_hi : b * ‖z₁‖ < (3 / 2 : ℝ) := by
    have hsub := abs_norm_sub_norm_le (-(b : ℂ) * z₁) 1
    rw [norm_one] at hsub
    have hnorm : ‖-(b : ℂ) * z₁‖ = b * ‖z₁‖ := by
      rw [neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    rw [hnorm] at hsub
    linarith [(abs_le.mp hsub).2]
  have h2_gt_0 : ‖z₀‖ < ‖z₂‖ := by
    have hmul : 3 * a * ‖z₀‖ < 3 * a * ‖z₂‖ := by
      have hle : 3 * a * ‖z₀‖ ≤ b * ‖z₀‖ := mul_le_mul_of_nonneg_right hgap.le (norm_nonneg _)
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have h2_gt_1 : ‖z₁‖ < ‖z₂‖ := by
    have hmul : 3 * a * ‖z₁‖ < 3 * a * ‖z₂‖ := by
      have hle : 3 * a * ‖z₁‖ ≤ b * ‖z₁‖ := mul_le_mul_of_nonneg_right hgap.le (norm_nonneg _)
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hre0 : 0 < z₀.re := re_pos_of_norm_mul_sub_one_lt hb h0
  have hre1 : z₁.re < 0 := re_neg_of_norm_neg_mul_sub_one_lt hb h1
  exact ⟨fun h ↦ h2_gt_0.ne' (congrArg norm h), fun h ↦ h2_gt_1.ne' (congrArg norm h),
    fun h ↦ by linarith [congrArg Complex.re h]⟩

private theorem dist_j_large_im :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ hy : 0 < y,
      j (scaleGL 2 • imagPt y hy) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • imagPt y hy) ∧
      j (scaleGL 2 • imagPt y hy) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • imagPt y hy) ∧
      j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • imagPt y hy) ≠
        j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • imagPt y hy) := by
  have hlim := TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty
  have hball := (Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)
  obtain ⟨Y₀, hY₀⟩ := (UpperHalfPlane.atImInfty_mem _).mp hball
  refine ⟨max (2 * Y₀ + 2) 2, by linarith [le_max_right (2 * Y₀ + 2) 2], fun y hy hy_pos ↦ ?_⟩
  have hy2 : 2 ≤ y := le_trans (le_max_right _ _) hy
  have hyY : Y₀ ≤ y / 2 := by linarith [le_max_left (2 * Y₀ + 2) 2]
  let τ : ℍ := imagPt y hy_pos
  let τ₂ : ℍ := scaleGL 2 • τ
  let τ₀ : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ
  let τ₁ : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ
  have hcoe2 : (τ₂ : ℂ) = Complex.I * ((2 * y : ℝ) : ℂ) := by
    rw [coe_scaleGL_smul]; simp [τ, imagPt]; ring
  have hcoe0 : (τ₀ : ℂ) = Complex.I * ((y / 2 : ℝ) : ℂ) := by
    have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0)).det : ℝ) := by
      rw [det_toGLReal]; norm_num
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
    simp [shiftMat2, τ, imagPt]
    ring
  have hcoe1 : (τ₁ : ℂ) = Complex.I * ((y / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) := by
    have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1)).det : ℝ) := by
      rw [det_toGLReal]; norm_num
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
    simp [shiftMat2, τ, imagPt]
    ring
  have him2 : Y₀ ≤ τ₂.im := by rw [UpperHalfPlane.im, hcoe2]; simp; linarith
  have him0 : Y₀ ≤ τ₀.im := by rw [UpperHalfPlane.im, hcoe0]; simp; linarith
  have him1 : Y₀ ≤ τ₁.im := by rw [UpperHalfPlane.im, hcoe1]; simp; linarith
  have hq2 : Function.Periodic.qParam 1 (τ₂ : ℂ) = ((Real.exp (-(4 * Real.pi * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, hcoe2, Complex.ofReal_exp]
    congr 1; simp only [Complex.ofReal_one, div_one]; push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 4 * (Real.pi : ℂ) * (y : ℂ) * hI2
  have hq0 : Function.Periodic.qParam 1 (τ₀ : ℂ) = ((Real.exp (-(Real.pi * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, hcoe0, Complex.ofReal_exp]
    congr 1; simp only [Complex.ofReal_one, div_one]; push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (Real.pi : ℂ) * (y : ℂ) * hI2
  have hq1 : Function.Periodic.qParam 1 (τ₁ : ℂ) = -((Real.exp (-(Real.pi * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, hcoe1, Complex.ofReal_exp]
    simp only [Complex.ofReal_one, div_one]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((y / 2 : ℝ) : ℂ) + 1 / 2) =
        (-(Real.pi * y : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Real.pi : ℂ) * (y : ℂ) * hI2
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    push_cast
    rfl
  have hb2 := hY₀ τ₂ him2
  have hb0 := hY₀ τ₀ him0
  have hb1 := hY₀ τ₁ him1
  simp only [Set.mem_ofPred_eq, dist_eq_norm, hq2] at hb2
  simp only [Set.mem_ofPred_eq, dist_eq_norm, hq0] at hb0
  simp only [Set.mem_ofPred_eq, dist_eq_norm, hq1] at hb1
  have hgap : 3 * Real.exp (-(4 * Real.pi * y)) < Real.exp (-(Real.pi * y)) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h3 : (3 : ℝ) < 3 * Real.pi * y := by nlinarith
    have hexp : 3 < Real.exp (3 * Real.pi * y) := by
      have hlin := Real.add_one_lt_exp (by linarith : (3 * Real.pi * y) ≠ 0)
      linarith
    have he1 : Real.exp (-(Real.pi * y)) =
        Real.exp (-(4 * Real.pi * y)) * Real.exp (3 * Real.pi * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1, mul_comm (3 : ℝ)]
    exact mul_lt_mul_of_pos_left hexp (Real.exp_pos _)
  exact pairwise_ne_of_asymp (Real.exp_pos _) (Real.exp_pos _) hgap hb2 hb0 hb1

private theorem phiTwo_map_eq_modularPoly_at {τ : ℍ}
    (h12 : j (scaleGL 2 • τ) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ))
    (h13 : j (scaleGL 2 • τ) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ))
    (h23 : j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ) ≠
      j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ)) :
    phiTwo.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) =
      (modularPoly 2).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) := by
  let f : ℤ[X] →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)
  let P : ℂ[X] := phiTwo.map f
  let Q : ℂ[X] := (modularPoly 2).map f
  have hQ_cyc : Q = cyclicIsogenyPolynomial 2 j τ := modularPoly_map_eval_j Nat.prime_two τ
  have hP_mon : P.Monic := phiTwo_monic_map f
  have hQ_mon : Q.Monic := (monic_modularPoly Nat.prime_two).map f
  have hP_deg : P.natDegree = 3 := phiTwo_natDegree_map f
  have hQ_deg : Q.natDegree = 3 := by
    change ((modularPoly 2).map f).natDegree = 3
    rw [(monic_modularPoly Nat.prime_two).natDegree_map, natDegree_modularPoly Nat.prime_two]
  let r₀ := j (scaleGL 2 • τ)
  let r₁ := j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ)
  let r₂ := j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ)
  have hP_r₀ : P.eval r₀ = 0 := by rw [Polynomial.eval_map]; exact eval_phiTwo_j_two τ
  have hP_r₁ : P.eval r₁ = 0 := by rw [Polynomial.eval_map]; exact eval_phiTwo_j_shift2 0 τ
  have hP_r₂ : P.eval r₂ = 0 := by rw [Polynomial.eval_map]; exact eval_phiTwo_j_shift2 1 τ
  let A₀ : FixedDetMatrix (Fin 2) ℤ 2 := ⟨!![(2 : ℤ), 0; 0, 1], by simp⟩
  have hmem0 : A₀ ∈ primitiveReps (2 : ℤ) := by
    rw [mem_primitiveReps]
    exact ⟨⟨by simp [A₀], by simp [A₀], by simp [A₀], by simp [A₀]⟩,
      ⟨(Matrix.entryAddMonoidHom ℤ 1 1).toIntLinearMap, by simp [A₀]⟩⟩
  have hmem1 : shiftMat2 0 ∈ primitiveReps (2 : ℤ) := by
    rw [mem_primitiveReps]
    exact ⟨⟨by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2]⟩,
      ⟨(Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap, rfl⟩⟩
  have hmem2 : shiftMat2 1 ∈ primitiveReps (2 : ℤ) := by
    rw [mem_primitiveReps]
    exact ⟨⟨by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2]⟩,
      ⟨(Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap, rfl⟩⟩
  have hQ_r₀ : Q.eval r₀ = 0 := by
    rw [hQ_cyc, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    refine Finset.prod_eq_zero hmem0 ?_
    have hsm : toGLReal (by norm_num : (2 : ℤ) ≠ 0) A₀ • τ = scaleGL 2 • τ := by
      apply UpperHalfPlane.ext
      have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) A₀).det : ℝ) := by
        rw [det_toGLReal]; norm_num
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet, coe_scaleGL_smul]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
      simp [A₀]
    simp [r₀, hsm]
  have hQ_r₁ : Q.eval r₁ = 0 := by
    rw [hQ_cyc, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem1 (by simp [r₁])
  have hQ_r₂ : Q.eval r₂ = 0 := by
    rw [hQ_cyc, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem2 (by simp [r₂])
  have hsub_deg : (P - Q).natDegree < 3 := by
    by_cases h0 : P - Q = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · refine lt_of_le_of_ne (Polynomial.natDegree_sub_le_of_le hP_deg.le hQ_deg.le) ?_
      intro heq
      have hlc : (P - Q).coeff 3 = 0 := by
        rw [Polynomial.coeff_sub, ← hP_deg, hP_mon.coeff_natDegree, hP_deg, ← hQ_deg,
          hQ_mon.coeff_natDegree, sub_self]
      have hne : (P - Q).coeff 3 ≠ 0 := by
        rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
      exact hne hlc
  by_contra hne
  have hsub0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hR_sub : ({r₀, r₁, r₂} : Finset ℂ) ⊆ (P - Q).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub0, Polynomial.IsRoot, Polynomial.eval_sub]
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · rw [hP_r₀, hQ_r₀, sub_self]
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · rw [hP_r₁, hQ_r₁, sub_self]
      · rw [Finset.mem_singleton.mp hr2, hP_r₂, hQ_r₂, sub_self]
  have hnotmem : r₀ ∉ ({r₁, r₂} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  have hcard3 : ({r₀, r₁, r₂} : Finset ℂ).card = 3 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair h23]
  have hle1 : 3 ≤ (P - Q).roots.toFinset.card := hcard3 ▸ Finset.card_le_card hR_sub
  have hle2 : (P - Q).roots.toFinset.card ≤ Multiset.card (P - Q).roots :=
    Multiset.toFinset_card_le _
  have hle3 : Multiset.card (P - Q).roots ≤ (P - Q).natDegree := Polynomial.card_roots' _
  omega

private theorem eq_of_map_eval_j_eventually_eq (Φ₁ Φ₂ : (ℤ[X])[X]) (Y₂ : ℝ)
    (hmatch : ∀ y : ℝ, Y₂ ≤ y → ∀ hy : 0 < y,
      Φ₂.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j (imagPt y hy))) =
        Φ₁.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j (imagPt y hy)))) :
    Φ₁ = Φ₂ := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  have hlim := TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty
  have hball := (Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)
  obtain ⟨Y₁, hY₁⟩ := (UpperHalfPlane.atImInfty_mem _).mp hball
  set P : ℂ[X] := (Φ₂.coeff k - Φ₁.coeff k).map (Int.castRingHom ℂ)
  have hP_zero : P = 0 := by
    by_contra hP0
    let Y₀ : ℝ := max (max Y₁ Y₂) 1
    have hY₀_pos : 0 < Y₀ := by linarith [le_max_right (max Y₁ Y₂) 1]
    have hroot : ∀ y : ℝ, Y₀ ≤ y → ∀ hy : 0 < y, P.eval (j (imagPt y hy)) = 0 := by
      intro y hy hy_pos
      have hy2 : Y₂ ≤ y := le_trans (le_max_right Y₁ Y₂) (le_trans (le_max_left _ _) hy)
      have hpoly := hmatch y hy2 hy_pos
      have hk := congrArg (fun Q : ℂ[X] ↦ Q.coeff k) hpoly
      simp only [Polynomial.coeff_map, Polynomial.coe_eval₂RingHom] at hk
      rw [show P = (Φ₂.coeff k - Φ₁.coeff k).map (Int.castRingHom ℂ) from rfl,
        Polynomial.eval_map, Polynomial.eval₂_sub, hk, sub_self]
    have hnorm_ge : ∀ y : ℝ, Y₀ ≤ y → ∀ hy : 0 < y,
        (1 / 2 : ℝ) * Real.exp (2 * Real.pi * y) ≤ ‖j (imagPt y hy)‖ := by
      intro y hy hy_pos
      have hy1 : Y₁ ≤ y := le_trans (le_max_left Y₁ Y₂) (le_trans (le_max_left _ _) hy)
      let τ : ℍ := imagPt y hy_pos
      have hb := hY₁ τ (by simpa [UpperHalfPlane.im, τ, imagPt] using hy1)
      have hq : Function.Periodic.qParam 1 (τ : ℂ) =
          ((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) := by
        rw [Function.Periodic.qParam, Complex.ofReal_exp]
        congr 1; simp only [Complex.ofReal_one, div_one, τ, imagPt]; push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * hI2
      simp only [Set.mem_ofPred_eq, dist_eq_norm, hq] at hb
      have h1 : 1 - ‖((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) * j τ‖ ≤
          ‖((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) * j τ - 1‖ := by
        have := abs_norm_sub_norm_le (((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) * j τ) 1
        rw [norm_one] at this
        linarith [(abs_le.mp this).1]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      have hlo : (1 / 2 : ℝ) ≤ Real.exp (-(2 * Real.pi * y)) * ‖j τ‖ := by linarith
      calc (1 / 2 : ℝ) * Real.exp (2 * Real.pi * y)
          ≤ (Real.exp (-(2 * Real.pi * y)) * ‖j τ‖) * Real.exp (2 * Real.pi * y) :=
            mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le
        _ = (Real.exp (-(2 * Real.pi * y)) * Real.exp (2 * Real.pi * y)) * ‖j τ‖ := by ring
        _ = ‖j τ‖ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hne_roots : P.roots.toFinset.Nonempty :=
      ⟨j (imagPt Y₀ hY₀_pos),
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hroot Y₀ le_rfl hY₀_pos))⟩
    set B : ℝ := P.roots.toFinset.sup' hne_roots fun r ↦ ‖r‖
    have hB : ∀ r : ℂ, P.eval r = 0 → ‖r‖ ≤ B := fun r hr ↦
      Finset.le_sup' (fun x : ℂ ↦ ‖x‖) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hr))
    let y : ℝ := max Y₀ (max B 0 + 1)
    have hy_ge : Y₀ ≤ y := le_max_left _ _
    have hy_pos : 0 < y := lt_of_lt_of_le hY₀_pos hy_ge
    have hy_B : max B 0 + 1 ≤ y := le_max_right _ _
    have hleB := hB _ (hroot y hy_ge hy_pos)
    have hge := hnorm_ge y hy_ge hy_pos
    have hexp_gt : 2 * (max B 0 + 1) < Real.exp (2 * Real.pi * y) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy_ge
      have hlin := Real.add_one_lt_exp (by nlinarith : (2 * Real.pi * y) ≠ 0)
      nlinarith
    linarith [le_max_left B 0]
  have h0 : Φ₂.coeff k - Φ₁.coeff k = 0 :=
    Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [P] using hP_zero)
  exact (sub_eq_zero.mp h0).symm

/-- **Explicit formula for `modularPoly 2` in `(ℤ[X])[Y]`**. -/
theorem modularPoly_two_eq : modularPoly 2 = phiTwo := by
  obtain ⟨Y₂, -, hY₂⟩ := dist_j_large_im
  exact eq_of_map_eval_j_eventually_eq (modularPoly 2) phiTwo Y₂ fun y hy hy_pos ↦ by
    obtain ⟨h12, h13, h23⟩ := hY₂ y hy hy_pos
    exact phiTwo_map_eq_modularPoly_at h12 h13 h23

end Identification

end TauTrack.HeegnerDenom
