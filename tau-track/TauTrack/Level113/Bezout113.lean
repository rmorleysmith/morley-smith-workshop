/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.X0113
public import TauTrack.Level113.EtaCert113
public import TauTrack.Level113.Bezout113_Raw
public import TauTrack.HeegnerDenom.WeightTwelveChart
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.RingTheory.PowerSeries.Basic
import Aesop.Search.Queue
import TauCeti.Algebra.Prime.Basic
import TauCeti.Data.Nat.Pow
import TauCeti.Data.Nat.Squarefree
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Multiplicity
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
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Group.Finset.Attach
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Module
import TauCeti.Algebra.BigOperators.RightInverse
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.CharP.Unipotent
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.Basic
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.CompatibleRoots
import TauCeti.Algebra.Group.Pi.Pairing
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.Algebra.Group.Submonoid.Membership
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import TauCeti.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Perfect
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.Algebra.LinearRecurrence.OrderTwo
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Basic
import TauCeti.Algebra.Module.AuslanderReiten.StableTranspose
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.Finite
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.Algebra.Module.Projective.Quotient
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.Algebra.Module.Projective.Reduction.Lift
import TauCeti.Algebra.Module.Projective.Top
import TauCeti.Algebra.Module.Submodule.Invariant
import TauCeti.Algebra.Module.Submodule.Ker
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.Algebra.Module.Torsion.FreeQuotient
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZLattice.GaugeBasis
import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.Algebra.Module.ZMod.Span.Basic
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.Algebra.MonoidAlgebra.ProjectiveTrace
import TauCeti.Algebra.MonoidAlgebra.RelationModule.FractionRing
import TauCeti.Algebra.MonoidAlgebra.Trace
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
import TauCeti.Algebra.Order.BigOperators.Factorial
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
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Monoid.MaxPow
import TauCeti.Algebra.Order.Monoid.Unbundled.Pow
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.QDerivative
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Action.PrimeOrder
import TauCeti.Algebra.Ring.Commutator
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Algebra.Ring.SpectralIdempotent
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Four
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Three
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.CubicDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Multiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Local
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Cardinality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.KernelWeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.QuadraticRelation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Ordinary
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ordinary
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Real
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Compatibility
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Separable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.FormalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.KernelStratum
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NodalReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NodeStratum
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NonsingularStratum
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Scheme.PowerSeries
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Analysis.AbsoluteValue.FiniteOrder
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Reflection
import TauCeti.Analysis.Asymptotics.Sum.Periodic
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
import TauCeti.Analysis.Calculus.Deriv.Bounded
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Deriv.Polynomial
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
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Group
import TauCeti.Analysis.Complex.Fuchsian.Polygon.CuspDatum
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.Complex.ModularForms.LevelOne.ModularInvariantBound
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Basic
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
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Star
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
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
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
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Field.Approximation
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.Finite.Dual
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Analysis.Normed.Module.InfiniteSum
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
import TauCeti.Analysis.Normed.Unbundled.RootBound
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.Polynomial.CoeffBound
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.Analysis.PositiveDefinite.Kernel.Bounds
import TauCeti.Analysis.Real.PowerClasses
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.NegPiMulSqrt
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
import TauCeti.CategoryTheory.Action.Monoidal
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Groupoid.SingleObj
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
import TauCeti.Data.Finset.Image
import TauCeti.Data.Finset.Range
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Int.ChineseRemainder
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
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Rat.PrimitiveDenominator
import TauCeti.Data.Set.Finite
import TauCeti.Data.Set.Lattice
import TauCeti.Data.Set.Prod
import TauCeti.Data.Set.Restrict
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Eight
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OnePoint
import TauCeti.Data.ZMod.Pow
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.FieldTheory.AlgHom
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
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.FieldTheory.Galois.FiberProduct
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.Mobius
import TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
import TauCeti.FieldTheory.IsAlgClosed.PowerClasses
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.FieldTheory.Kummer.Norm
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.PurelyInseparable.Embedding
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.FieldTheory.PurelyInseparable.PowerBasis
import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
import TauCeti.FieldTheory.RatFunc.FixedField
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Sqrt
import TauCeti.FieldTheory.Separable.Closure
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
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.DoubleCoset.Cover
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.Elementary
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.GroupTheory.FiniteAbelian.Quotient
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Orbit.Sum
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Comap
import TauCeti.GroupTheory.Index.Comp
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
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.Order
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Basis.Triangular
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.BilinearForm.Even.Henselian
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Odd.LocalRing
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
import TauCeti.LinearAlgebra.CliffordAlgebra.ParitySwap
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.Zero
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Subspace
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum.AffineLagrangian
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.VanDerBlij
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.CosetNorm
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Metabolic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum
import TauCeti.LinearAlgebra.Isomorphisms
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
import TauCeti.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.FiniteOrder
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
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
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.SesquilinearForm.TorsionFree
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Primitive
import TauCeti.LinearAlgebra.Submodule.Prod.Index
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.Nondegenerate
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Basic
import TauCeti.Logic.Function.Extend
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
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.DegreeOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ComplexLattice
import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
import TauCeti.NumberTheory.BinaryQuadraticForm.PositiveRepresentative
import TauCeti.NumberTheory.Chebotarev.Crossing.CrossingConstant
import TauCeti.NumberTheory.Chebotarev.Crossing.TaggedFibres
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.NumberTheory.Chebotarev.Density.Cyclotomic
import TauCeti.NumberTheory.Chebotarev.Density.FixedField
import TauCeti.NumberTheory.Chebotarev.Density.Ramification
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Series
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Surjective
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.PrimeSum
import TauCeti.NumberTheory.Chebotarev.TaggedFixedField
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.Chebyshev.LogFactorial
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import TauCeti.NumberTheory.Chebyshev.PrimeTail
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.UnitsLayer
import TauCeti.NumberTheory.ClassFieldTheory.Formation.CoprimeNorm
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ExistenceInduction
import TauCeti.NumberTheory.ClassFieldTheory.Formation.InvariantKernel
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Sequence
import TauCeti.NumberTheory.ClassFieldTheory.Global.CorestrictionLocalization
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Compositum
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Input
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.HerbrandQuotient
import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import TauCeti.NumberTheory.ClassFieldTheory.Global.PrescribedInvariant
import TauCeti.NumberTheory.ClassFieldTheory.Global.PrimeDegreeDecomposition
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Kummer
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Norm
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ProductFormula
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Existence
import TauCeti.NumberTheory.Cyclotomic.AbsoluteGaloisGroup
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.PrimePower
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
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
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.OddPart
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.LegendreSymbol.SquareClass
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.DiscreteValuationRing
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.FiniteExtension.GaloisInduction
import TauCeti.NumberTheory.LocalField.Herbrand.Unramified
import TauCeti.NumberTheory.LocalField.IntegerRing.Quotient
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.Norm.PrimeDegree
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
import TauCeti.NumberTheory.LocalField.TotallyRamified
import TauCeti.NumberTheory.LocalField.UnitFiltration.Map
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Square
import TauCeti.NumberTheory.LocalField.UnitFiltration.Quotient
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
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
import TauCeti.NumberTheory.NumberField.Cyclotomic.CyclicSubextension
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.NumberField.Cyclotomic.NormValuation
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Frobenius.FiberCount
import TauCeti.NumberTheory.NumberField.Frobenius.SplitBasis
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Counting.Ray.Ideal.Count
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.LatticeCount
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.MainTerm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Support
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.PartialSums
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Reindex
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.Kummer.SUnitRadical
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Ambiguous.Structure
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.NegOne
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Units
import TauCeti.NumberTheory.NumberField.Quadratic.Inert
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
import TauCeti.NumberTheory.NumberField.Units.Conjugate
import TauCeti.NumberTheory.NumberField.Units.Elimination.GoldenRatio
import TauCeti.NumberTheory.NumberField.Units.Normalization
import TauCeti.NumberTheory.NumberField.Units.PrimeDegree
import TauCeti.NumberTheory.Padics.AbsoluteValue
import TauCeti.NumberTheory.Padics.BilinearForm.OddUnimodular
import TauCeti.NumberTheory.Padics.BilinearForm.Unimodular
import TauCeti.NumberTheory.Padics.GroupAlgebra.Invariants
import TauCeti.NumberTheory.Padics.GroupAlgebra.Projective
import TauCeti.NumberTheory.Padics.GroupAlgebra.Reduction
import TauCeti.NumberTheory.Padics.GroupAlgebra.RelationModule
import TauCeti.NumberTheory.Padics.GroupAlgebra.StableIsomorphism
import TauCeti.NumberTheory.Padics.GroupAlgebra.Trace
import TauCeti.NumberTheory.Padics.GroupAlgebra.Transpose
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Cohomology
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.FreeQuotient
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Cohomology
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Decomposition
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.RelationModule.Cohomology
import TauCeti.NumberTheory.Padics.PadicVal.Nat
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
import TauCeti.RepresentationTheory.Cyclic.Norm
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GaloisDescent.Range
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.ClassIdentification
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Cyclic.FirstCohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Cyclic.Kernel
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Cyclic.SecondCohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Map
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Corestriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transfer
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Comm
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CoeffMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.NatCardComparison
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Naturality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Trans
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Character
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedComm
import TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import TauCeti.RepresentationTheory.Homological.TateCohomology.Lattice
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Projection
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.NormSplit.PGroup
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Regular
import TauCeti.RepresentationTheory.Rep.Projective
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Idempotent
import TauCeti.RingTheory.AdjoinRoot.Idempotent
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.ClassGroup.CoprimeRepresentative
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.RingTheory.DedekindDomain.Different.Trace
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
import TauCeti.RingTheory.DiscreteValuationRing.Norm
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.Finite.ArtinSchreier
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.Henselian.Factorization
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Radical
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.Henselization.Section
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Norm.RelNorm
import TauCeti.RingTheory.Ideal.Pointwise
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Nakayama
import TauCeti.RingTheory.Idempotents.Polynomial
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import TauCeti.RingTheory.IntegralClosure.Action.EmbeddingSubgroup
import TauCeti.RingTheory.IntegralClosure.IntegralRestrict
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.IntegralClosure.LinearSeparation
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.PurelyInseparable
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.Jacobson.Finite
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Jacobson.TNilpotent
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.KrullSchmidt.Localization
import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.FixedPoints.ResidueField
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
import TauCeti.RingTheory.LocalRing.RamificationGroup.UnitFiltration
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.FiniteDimensional
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Localization.TensorProduct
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
import TauCeti.RingTheory.Noetherian.LinearMap
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.RingTheory.Norm.CharpolyRev
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Norm.Filtration
import TauCeti.RingTheory.Norm.Henselian
import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Chebyshev.Taylor
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing
import TauCeti.RingTheory.Polynomial.Eisenstein.Minpoly
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.RealEtale
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.Polynomial.UniversalFactorizationRing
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
import TauCeti.RingTheory.QuasiFinite.ZariskisMainTheorem
import TauCeti.RingTheory.Radical.NatInt
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.Congruence
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
import TauCeti.RingTheory.SimpleModule.Subalgebra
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
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct
import TauCeti.RingTheory.Unramified.Section.Idempotent
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.EqMod
import TauCeti.RingTheory.Valuation.FinsetDvd
import TauCeti.RingTheory.Valuation.FrobeniusElement
import TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
import TauCeti.RingTheory.Valuation.Irreducible
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Polynomial.Weighted
import TauCeti.RingTheory.Valuation.PowSubPow
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
import TauCeti.RingTheory.Valuation.ValuativeRel.Discrete
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Topology.Algebra.Algebra.Norm
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.DirectedIntersection
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basis
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Character.Separation
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Step
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Coinvariants.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension
import TauCeti.Topology.Algebra.Group.Quotient.PGroup
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.MaximalProP
import TauCeti.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Topology.Algebra.InfiniteSum.Extend
import TauCeti.Topology.Algebra.InfiniteSum.PiProd
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.IsUniformGroup.Subring
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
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
import TauCeti.Topology.Algebra.ValuativeRel.HasSum
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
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
import TauCeti.Topology.Maps.LocalSections
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.IsometricSMul
import TauCeti.Topology.MetricSpace.PiNat
import TauCeti.Topology.OpenPartialHomeomorph.Box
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
# Weight-12 Bézout identity for `113a1` (`wt4_fricke`, Sturm bound 114)
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.Level113

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerBridge.Instances

theorem fact_prime_113_bez : Fact (Nat.Prime 113) := ⟨prime_113⟩
attribute [local instance] fact_prime_113_bez

/-! ## 1. Unimodular Fricke dual lattice isometries and `FrickeDualMF` generators -/

theorem dual_thetaForm_113_0 : g113_0.dual.thetaForm = g113_0.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 1; 0, 1, 0, 0; 1, -1, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_0.G * P = g113_0.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_0 g113_0.dual P hdet hG).symm

theorem dual_thetaForm_113_1 : g113_1.dual.thetaForm = g113_1.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_1.G * P = g113_1.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_1 g113_1.dual P hdet hG).symm

theorem dual_thetaForm_113_2 : g113_2.dual.thetaForm = g113_2.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_2.G * P = g113_2.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_2 g113_2.dual P hdet hG).symm

theorem dual_thetaForm_113_4 : g113_4.dual.thetaForm = g113_4.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_4.G * P = g113_4.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_4 g113_4.dual P hdet hG).symm

theorem dual_thetaForm_113_5 : g113_5.dual.thetaForm = g113_5.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_5.G * P = g113_5.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_5 g113_5.dual P hdet hG).symm

theorem dual_thetaForm_113_7 : g113_7.dual.thetaForm = g113_7.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_7.G * P = g113_7.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_7 g113_7.dual P hdet hG).symm

theorem dual_thetaForm_113_8 : g113_8.dual.thetaForm = g113_8.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_8.G * P = g113_8.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_8 g113_8.dual P hdet hG).symm

theorem dual_thetaForm_113_10 : g113_10.dual.thetaForm = g113_13.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, 0; 0, 0, 0, -1; 0, -1, 0, 0; -1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_13.G * P = g113_10.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_13 g113_10.dual P hdet hG).symm

theorem dual_thetaForm_113_11 : g113_11.dual.thetaForm = g113_14.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_14.G * P = g113_11.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_14 g113_11.dual P hdet hG).symm

theorem dual_thetaForm_113_12 : g113_12.dual.thetaForm = g113_15.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g113_15.G * P = g113_12.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g113_15 g113_12.dual P hdet hG).symm

def thFD_113_0 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_0
def thFD_113_1 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_1
def thFD_113_2 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_2
def thFD_113_4 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_4
def thFD_113_5 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_5
def thFD_113_7 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_7
def thFD_113_8 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_8
def thFD_113_10 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_10
def thFD_113_11 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_11
def thFD_113_12 : FrickeDualMF 113 2 := FrickeDualMF.thetaOfEvenQuat g113_12

def F113_fd : FrickeDualMF 113 4 := (((((((((((((((((((((((((((((FrickeDualMF.smul (69 : ℚ) (FrickeDualMF.E4 113))).add (FrickeDualMF.smul (1264131 : ℚ) (FrickeDualMF.E4N 113))).add (FrickeDualMF.smul (69055 : ℚ) (thFD_113_0.mul thFD_113_0))).add (FrickeDualMF.smul (116250 : ℚ) (thFD_113_0.mul thFD_113_1))).add (FrickeDualMF.smul (211254 : ℚ) (thFD_113_0.mul thFD_113_2))).add (FrickeDualMF.smul (134397 : ℚ) (thFD_113_0.mul thFD_113_4))).add (FrickeDualMF.smul (194899 : ℚ) (thFD_113_0.mul thFD_113_5))).add (FrickeDualMF.smul (-109563 : ℚ) (thFD_113_0.mul thFD_113_7))).add (FrickeDualMF.smul (-76357 : ℚ) (thFD_113_0.mul thFD_113_8))).add (FrickeDualMF.smul (103967 : ℚ) (thFD_113_0.mul thFD_113_10))).add (FrickeDualMF.smul (-42278 : ℚ) (thFD_113_0.mul thFD_113_11))).add (FrickeDualMF.smul (-67797 : ℚ) (thFD_113_0.mul thFD_113_12))).add (FrickeDualMF.smul (214980 : ℚ) (thFD_113_1.mul thFD_113_1))).add (FrickeDualMF.smul (74325 : ℚ) (thFD_113_1.mul thFD_113_2))).add (FrickeDualMF.smul (-203459 : ℚ) (thFD_113_1.mul thFD_113_4))).add (FrickeDualMF.smul (-243331 : ℚ) (thFD_113_1.mul thFD_113_5))).add (FrickeDualMF.smul (11923 : ℚ) (thFD_113_1.mul thFD_113_7))).add (FrickeDualMF.smul (-263641 : ℚ) (thFD_113_1.mul thFD_113_8))).add (FrickeDualMF.smul (-172747 : ℚ) (thFD_113_1.mul thFD_113_10))).add (FrickeDualMF.smul (-79028 : ℚ) (thFD_113_1.mul thFD_113_11))).add (FrickeDualMF.smul (193380 : ℚ) (thFD_113_1.mul thFD_113_12))).add (FrickeDualMF.smul (-456874 : ℚ) (thFD_113_2.mul thFD_113_2))).add (FrickeDualMF.smul (-591844 : ℚ) (thFD_113_2.mul thFD_113_4))).add (FrickeDualMF.smul (-519732 : ℚ) (thFD_113_2.mul thFD_113_5))).add (FrickeDualMF.smul (-16485 : ℚ) (thFD_113_2.mul thFD_113_10))).add (FrickeDualMF.smul (-83369 : ℚ) (thFD_113_2.mul thFD_113_11))).add (FrickeDualMF.smul (228121 : ℚ) (thFD_113_2.mul thFD_113_12))).add (FrickeDualMF.smul (213353 : ℚ) (thFD_113_4.mul thFD_113_10))).add (FrickeDualMF.smul (-103599 : ℚ) (thFD_113_4.mul thFD_113_11))
def G113_fd : FrickeDualMF 113 4 := (((((((((((((((((((((((((((((FrickeDualMF.smul (-254 : ℚ) (FrickeDualMF.E4 113))).add (FrickeDualMF.smul (-2477186 : ℚ) (FrickeDualMF.E4N 113))).add (FrickeDualMF.smul (-91545 : ℚ) (thFD_113_0.mul thFD_113_0))).add (FrickeDualMF.smul (-231129 : ℚ) (thFD_113_0.mul thFD_113_1))).add (FrickeDualMF.smul (-36576 : ℚ) (thFD_113_0.mul thFD_113_2))).add (FrickeDualMF.smul (21754 : ℚ) (thFD_113_0.mul thFD_113_4))).add (FrickeDualMF.smul (-6631 : ℚ) (thFD_113_0.mul thFD_113_5))).add (FrickeDualMF.smul (89712 : ℚ) (thFD_113_0.mul thFD_113_7))).add (FrickeDualMF.smul (112594 : ℚ) (thFD_113_0.mul thFD_113_8))).add (FrickeDualMF.smul (193317 : ℚ) (thFD_113_0.mul thFD_113_10))).add (FrickeDualMF.smul (-244633 : ℚ) (thFD_113_0.mul thFD_113_11))).add (FrickeDualMF.smul (16082 : ℚ) (thFD_113_0.mul thFD_113_12))).add (FrickeDualMF.smul (-414130 : ℚ) (thFD_113_1.mul thFD_113_1))).add (FrickeDualMF.smul (-209537 : ℚ) (thFD_113_1.mul thFD_113_2))).add (FrickeDualMF.smul (285228 : ℚ) (thFD_113_1.mul thFD_113_4))).add (FrickeDualMF.smul (462896 : ℚ) (thFD_113_1.mul thFD_113_5))).add (FrickeDualMF.smul (-192382 : ℚ) (thFD_113_1.mul thFD_113_7))).add (FrickeDualMF.smul (264360 : ℚ) (thFD_113_1.mul thFD_113_8))).add (FrickeDualMF.smul (176338 : ℚ) (thFD_113_1.mul thFD_113_10))).add (FrickeDualMF.smul (39168 : ℚ) (thFD_113_1.mul thFD_113_11))).add (FrickeDualMF.smul (38744 : ℚ) (thFD_113_1.mul thFD_113_12))).add (FrickeDualMF.smul (293110 : ℚ) (thFD_113_2.mul thFD_113_2))).add (FrickeDualMF.smul (375173 : ℚ) (thFD_113_2.mul thFD_113_4))).add (FrickeDualMF.smul (318395 : ℚ) (thFD_113_2.mul thFD_113_5))).add (FrickeDualMF.smul (70764 : ℚ) (thFD_113_2.mul thFD_113_10))).add (FrickeDualMF.smul (403565 : ℚ) (thFD_113_2.mul thFD_113_11))).add (FrickeDualMF.smul (267550 : ℚ) (thFD_113_2.mul thFD_113_12))).add (FrickeDualMF.smul (315763 : ℚ) (thFD_113_4.mul thFD_113_10))).add (FrickeDualMF.smul (255250 : ℚ) (thFD_113_4.mul thFD_113_11))

theorem F113_fd_form : F113_fd.form = F113MF := by
  ext τ
  simp only [F113_fd, F113MF, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.mul,
    FrickeDualMF.E4, FrickeDualMF.E4N, FrickeDualMF.thetaOfEvenQuat,
    thFD_113_0, thFD_113_1, thFD_113_2, thFD_113_4, thFD_113_5, thFD_113_7, thFD_113_8, thFD_113_10, thFD_113_11, thFD_113_12,
    bMF_113_0, bMF_113_1, bMF_113_2, bMF_113_3, bMF_113_4, bMF_113_5, bMF_113_6, bMF_113_7, bMF_113_8, bMF_113_9, bMF_113_10, bMF_113_11, bMF_113_12, bMF_113_13, bMF_113_14, bMF_113_15, bMF_113_16, bMF_113_17, bMF_113_18, bMF_113_19, bMF_113_20, bMF_113_21, bMF_113_22, bMF_113_23, bMF_113_24, bMF_113_25, bMF_113_26, bMF_113_27, bMF_113_28,
    FunLike.coe_add, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  push_cast; ring

theorem G113_fd_form : G113_fd.form = G113MF := by
  ext τ
  simp only [G113_fd, G113MF, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.mul,
    FrickeDualMF.E4, FrickeDualMF.E4N, FrickeDualMF.thetaOfEvenQuat,
    thFD_113_0, thFD_113_1, thFD_113_2, thFD_113_4, thFD_113_5, thFD_113_7, thFD_113_8, thFD_113_10, thFD_113_11, thFD_113_12,
    bMF_113_0, bMF_113_1, bMF_113_2, bMF_113_3, bMF_113_4, bMF_113_5, bMF_113_6, bMF_113_7, bMF_113_8, bMF_113_9, bMF_113_10, bMF_113_11, bMF_113_12, bMF_113_13, bMF_113_14, bMF_113_15, bMF_113_16, bMF_113_17, bMF_113_18, bMF_113_19, bMF_113_20, bMF_113_21, bMF_113_22, bMF_113_23, bMF_113_24, bMF_113_25, bMF_113_26, bMF_113_27, bMF_113_28,
    FunLike.coe_add, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  push_cast; ring

def U113_int_fd : FrickeDualMF 113 8 := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((FrickeDualMF.smul (13176226668315879352960861888147112629502882665603368088463416265658857052723056674453067552862584872316842903746060149288480096854581480518398081570698287475091122658907792908882957882474073458547594426421106513085759339916215611441421873246685860144939580826786245429664631502341080842154871279919565530072135591320061123438112621396085215157528077816786096955294298206201381578356967320797945416190314015913309066639087765573261169753091689607541063700 : ℚ) ((thFD_113_0).mul (FrickeDualMF.E6 113)))).add (FrickeDualMF.smul (-363776685688072165173332835009270653752378546561246291082639125784924226597772023704181478008387310656631253206188703720476813711405871742613895410964088605349754453351950583882289884072760281638202535924389323918066975136868123756040401172136144006099019465135863239899798505551484653818094931781032563048824494862407904616733792366577015029976846305468140873889030042699622450130889752323482482170054241597074905171486600612165686172909839614919375434077988660 : ℚ) ((thFD_113_0).mul (FrickeDualMF.E6N 113)))).add (FrickeDualMF.smul (21496771912637096850436999649342245968350278172869318824196636844737664665255174223354736327147975726677498914637962202777475980766997554029157034744473609190524508670092851540836829412767746904798505336391577208287931083202216684323587998846455778709318157998337601366739882484191892647995206639936267228770021522466492738547331012610169355439744498784649531097852517544533230152219750484648783951080927801451480133194518717836215856169858936990655607493574 : ℚ) (((thFD_113_0).mul thFD_113_0).mul (FrickeDualMF.E4 113)))).add (FrickeDualMF.smul (411055046834759343082642643299309261202047989279013616486838289090068987931050503891847917387531568824322718687315926059269065134718601751784218779682267812122392008866547219896013407289060379027365820959666212168490995869672160749982934666933386641819573444133193532411731027728624737525893933598828559071442807957836958081993425449647700977406527274256537785182616654852721968052230894386635708171590933766092652472841124089846236566307639592388167439784719346 : ℚ) (((thFD_113_0).mul thFD_113_0).mul (FrickeDualMF.E4N 113)))).add (FrickeDualMF.smul (34821608976698153168687638925337926175475860367876479692777874315795860784054403497207503391083453461185742445499199161930522062113670005331018567679355124977933372057399965016211095711638556340997728193293490333676853553107044923738411545902005391160799527183731658305678084964079643144267023873311384387851599143032665663585299839079976011205448128092883773097241000192495028250601283649702904325077540322586735818545121000963339396488407821308943517433560000 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_0))).add (FrickeDualMF.smul (46943014712448552477933264840584162944620388415153359135015994493180192217729874881812736074409643754654614675935018573298418789383098471686028461459383839078011952386434632733204194120677809177915462598433600121125686243936069007636877992681399293415625651373238389414369357708274052989139159033808429253884708611064257438010363935404243942480634210047130214503287296099619833737702584496504932359956415932930642405938755190155691355447317929575625117719983660 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_1))).add (FrickeDualMF.smul (-7629093895067155293451367722827915006711480011786872905003669695912984943819351882179630889016942967701323721108455006352183057147568413126192230671753843073619825713777025698875018557368166785570776661770804007960839182808467322627605312984899740077264725034098654241742315171475351593182008877933247913159652084715976185162906341866131886540604264616076259219776300350647170704423927969425862720304280373759526833731911362364677682111986691448804152683253720 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_2))).add (FrickeDualMF.smul (14270397500976989794756507169102518967085362992964041026492468934783949655038754105778116320971781796128056472367178607764787189411559857079393627428378699514026788286081879216242865680976464896464380025340207831047738432716670326142077753522152503952839848115014061232195945936519751463058070641604252813533753830146047955632801342787806148512878464004382026547254535694841233045025060149907057409323907175352403755073976677421224625387835238920276194932687480 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_4))).add (FrickeDualMF.smul (34937577880622477612791976467680631368909307328435645111067607523187647601991852170305425965599845672046434357947191511339056993539895844654926854971868966114387450618978236329012699560400421802517181940521116857676912108286553230885473819050916343827973097008720673747097530338264807024372325503962504536086429960733195369931719606700923437225428744015027886627733619797780450588631303167631485405537112119880718172599712642135822086044813005779688453766686200 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_5))).add (FrickeDualMF.smul (-21172736012463585224711702652191431297754864394752585165695067481681246143247336880945053522279682846876954725997008128791783928481808407119210058390999206657425309192017836534603857557448402547513737631721683774827423399957751438343613958835465033500595717333471741954701252554411830083590967476077150427300819862191955564392151736418582087147023731890961647598038485933604827156148939892063420567957063671451378772482509507961350988565660729759089972380404960 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_7))).add (FrickeDualMF.smul (1834263933192085753174293977768042096907197956568310223108624449949824149817068588472301670696946011468616559116910890028053322063842205103160177021983758418612435146356345340875313294956292454927649592324279558251183167017767571355345225631658450110261842944788292346862863397138349961771199718539525718773606473209731603424918342709172129747883543016128967985796788715489778957764481642241280293485675146996948383297313768658509863999670138628628621855588480 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_8))).add (FrickeDualMF.smul (-1634100470227698317982465468380459433870439033711718695284847288217880834997169918585534172518072253052175871498813466764392317360902545641973625033075103988629761301425765418098606296390692578909333115401556547065831119258799434215576457369762407496939481119754353996226046575984373070002380244953269397754615314569554272093972021640944073845368106476032574250773482937758686226770784235637816896800848334593260352314434755833994385154319937620035257374994640 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_10))).add (FrickeDualMF.smul (-45764770184807836719569280050354953249596818947121554648066709800387899116255894423956631041233609310531064829408105123679774937641700570619794556248470863802640594904676192391045290273992798222250012857779752309249543615160866023406382019393086995181618804636934217465859708920215856108316035509921820584866576875417110991240593670987966106651871568472413651604953611341215128252999105099520778038997984321741478057072772022175331565312976205506552500891063280 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_11))).add (FrickeDualMF.smul (13638110643497174279285475246390131607682451185802512352873731309211113456416106180320735962223939208070896192043567189657014984738553556606798712448065997735576071074677668953486847208618517061531875779372636782909430662055685108506747981065621387913796420680752046662856751774460601001499136585625578805508358252377415282885302024082714798124221641777281068050066126946551323830157152090391176439406416186803437023544791899892790425574420374208836103610508240 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_12))).add (FrickeDualMF.smul (34688533730990269791389964883061794013249823813756608771586962960920577945596213024128302042453266899798024369580024815317395244072872608972944980695752825781943024058835958092812368611400527749058354621203367052733699073278545641114546187643169756253429081153911871995363606701747249085987936047733890289403427062735311515111750711863495391347524982991473525696419117956824188495692926181444545722218812493543750101948826340292011454414903442624602252419786600 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_1))).add (FrickeDualMF.smul (65932433515276384735326238499542838079417118018921335527149170250487111100200416202894853256024527318704588112652709405258872913283076189511603535173728603515948560173491311785506184389588623870576613901896880439209677137469063008360770394398337257352292231324409955475862534234679769394646344734850091196429457502948658826502044136314648059030068838388830995519908874390788136936748364661833394206787402772448831445014823126222612275156451632819173713587937700 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_2))).add (FrickeDualMF.smul (30620011613964054397098470422073792632478622001448545721063143381278973062476558298561926744483723664780276199411696141307566522411162858216186691624890452199338479601197278478054288318829484735037558066772659379721957015401542879130541275735072203632091102787821490999635069109847942617360579027099629673828772696644113832645086687127926651997036961850537989810090815907072867508206957244014123431131839402241894607366670225311120164375772273737834243542938500 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_4))).add (FrickeDualMF.smul (57896229499618165882493660294704874430024745223404638809443017993380966982291346646552830861973183898129683034240142571672518747459725052531547564799159501477322112002808825010452463679760631587120264696684449456301113748886570979734786888276307762036854638608967805144828612201258226977142228305534687994817613766169533684700493625578270754327391662797663722483009923256020000127091530895460756314283437111403160544237082565083953270066642966540468522049982840 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_5))).add (FrickeDualMF.smul (47090200258151696889689668044151464222167990545937222344878785397474522762148497664783620434102520492764458864221302000386000371858686808307452064060990393841659487014538828799200622736077323841189870783822921018357724687773356491441370644344715027320478741874498083577178165837059055904235390179468457966329032329587685076450810893563625035302407802939308616298178545594783153875249511601326151869885330471796932533165718553355404497497865038793834529388562560 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_7))).add (FrickeDualMF.smul (-214481269375039010976060043847227242180412843065289815525896928249837020374949964655592646920995078668141039683660553421649081605341914963935607264020580187361331865579040023708942713545504150458588680262450279402403832158090564789289734963054237222424757321767870682106126154754392912902373795483761404313076840635569108703502786713695859506723864903303711308521041999648296679045465084720807062570720647071209420005279198965116589730716834867101355981866812100 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_8))).add (FrickeDualMF.smul (-104264141649343236971297612425282494612793585893739696835112159571195923418810592922443485256656338363471670235972197600075061456131436288357586186544886408173650587630145577453871989555253162719717662026070809260711931734781607622478702984960733680099020407004595408733369688554079718326280554094818590063494343975639686098827568973165964695333122349236449375201872143883983943430891470928077584577769407861431313477066577252849082888659828640649901172204151880 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_10))).add (FrickeDualMF.smul (63389668461518553520216997894357060456382817985964445215701271462918525626961906098033639609178079056809637630142974258095762776412910945680070957289360088578459697825187155461241180333513700069167062801366288677380377457714217275825457589114672407114629591582147542953427974501975140370949375295717037524310921426151829535827421842231052051632030280586250753265834963255018644942854013202496859612715018241835045136404881830022812241348554455899414899058439640 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_11))).add (FrickeDualMF.smul (-60631778563249938322505601762984728858336097106797451527469042534920411933965405438241388563693314549365219913818098214714615416214909486201637737333658410045741994903171352979628342314659860052947804164468974286232539111309881336419985046230352188319425002355176687860352773405973762989357508185445401329938215223267979012219610210773282201905708375153177431553026404647686952208149642313301245936025419643889363748314764790363316626021350617350854464571936680 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_12))).add (FrickeDualMF.smul (-118645805394132976236428198723342634521044518562329281064761987877977115488424591344741331620826272982089835510717123048161041053093364146682751186942881321099355508187856138395207504954625983079120579503911473592951794317902260476824881689613996268026035821691564084006680114000255286102279412605059406059838532792059875295133484139005257686948431263996179407058215861361093069033582680499494791667906150513928913562338888420211203464228272854755254495113917800 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_2))).add (FrickeDualMF.smul (-125812261709598635814915950390960845622903710483718500724263378971236792933046810056972446348447202326955154829069702946496467691534494114761294049927485384392280290158267601539402440050204618111678261958446775998941052243464716435016053430268232076156341188257602727516627863417040129245445553208055435600704412288496034704802776504447023784391365920717383509845252994711961078551374667772770496237419447613867879212839703670495931608751131906491213248231133120 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_4))).add (FrickeDualMF.smul (-35373683351685553913382976727977320207037056192982051764369673163209652319550896120155876846053127621848285622623854391905675114743113452965861973946514172957748653071874763490083867303252928385605235669652680433376318354538871374788392451198950095232678712649660576197875911256990663120705317781880809264777172690419488162003984001571068171833952381171728537726077868199544092346951880854260475022709880650248737281325627051968912710152478980122504333704910740 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_5))).add (FrickeDualMF.smul (-40113042980394686235687877372059551991708719519029482706385451494478067548193186889226445419970516968412195387753048737791918201327554800533393803281584976895937905489289574699940199463905915340568465781123875214300877885122658903404931306584422857894748595391903005657833399483918139326041623155569629884485012400103073002764893902141773926590687607298279054424113497449484532291336547741954556301494295814557021858787614010930376048951706845019257344352782160 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_10))).add (FrickeDualMF.smul (105368758765172241528287207651386224924302146878121583080150619751827268721403126372426043812076627745845848671176947859525945633349070881001780641356973269882015383256718821817498944145321492807638989720543459885817932976639489684145385050232256030480486498606280192147013453373346804381661440703233330676433542697520865117771308926204922865368223714829575384425631623685791009715116150724477742359765725725793308444071333388070597523892636744693406871281482960 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_11))).add (FrickeDualMF.smul (-105586219026407948906240592587283961452842033264739985028817099079852720456130144055315186613741354790794285778080251536061183372519634821438637055896960398462118316879147586421093413013315044875600986223826798715191810506116654150465135562051162180474334037207118919804284948970246071287657940340800555238265873209729299050671292091595853743238204322019743278143472098280665778920479164608317649022050932250663989766447360626488304174831512682567511366845255760 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_12))).add (FrickeDualMF.smul (87197010197537384740148474333496883838589018071285087531610706493370882788754344596687795771800765558503948434754085234618416817074732664161319835024571260009815063724481018048080973183645823925645944719658838400119160952526031353945376848143493581770471093423133083800154649336721319041356608093093447941340109356384761715183043666502306440801270117029039242753316209712361511067250244969159418832668115316141886202563028676383247352837082759595709173024791120 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_4).mul thFD_113_10))).add (FrickeDualMF.smul (-6148063123779297209363115812887516789485811576199175947320566315908793707621466542170629541923096224682847418416891223585387363939055116725295106374551164033725016442309904667061774592787321244336220879614471359517583221081970117877663497273795332958093688632519470619893110257446231960199270824418929922755635117275168580111798462982134078372510264724645093565222965982102206855229774349830688188575391198152422261488436676292544924006954853627120655117124240 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_4).mul thFD_113_11))).add (FrickeDualMF.smul (881180624344246447687415207116539203892887489970712266226812186150885534304969915762621207364320113389847991147786576229898043756222763625808344008583017659509865162119572596558502098570217686000350635601900717783548219807647715985183628600556531835651870747754941950903870821645839238701231235070488986194663258189728355747272112523722470438742228481134873212937991414068594489768614223624389078734573055569176524260244751379200149616243852467332312031569 : ℚ) (((thFD_113_0).mul thFD_113_1).mul (FrickeDualMF.E4 113)))).add (FrickeDualMF.smul (337911866620178058387558929230126166137966777279377812300911505129811706613229188146319428782005111461914800261757949328954974131248996128247388655992787531783512974192094473044667044399735686440051031381653722121772403046162329697578657098983405791492017847508580418848311173806507519416663436558287720828560263029751488848738891845782968884465399883807974122171807149954313107170740043325423261300561323421918219227427478262319977804056983475332179465886827591 : ℚ) (((thFD_113_0).mul thFD_113_1).mul (FrickeDualMF.E4N 113)))).add (FrickeDualMF.smul (30900096692678937214021572096551158072750474171686690745169116876853548617870630392731166076047231725424527541190706273744992766526620476401953993497884740981523137670542134477876233528968008643108421014608465620664438981848320278328233329247400394136904952981945430509345652089815093489727065266434854554412723876944634362296715397762136989537010563163709711501419486538080152137459436637480151079157136020047754481403492669525408627938000187499938662253083260 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_1))).add (FrickeDualMF.smul (66692288110073120114871207799341451273897787040922945523676670069123916752621895419020830658957858603179035783639845289892147204787912399461133852454365920938845651713850542688816015717426356724230815008026937292607771564627345497200909751230381260558504779900313116364112852868298857500439396918916011859824980567976724021809817511794662956434683343282047890055376234414394010274373807499778013514406782738632396537584562174432905269384834212678228192425820720 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_2))).add (FrickeDualMF.smul (23973997927655052094433197638672422906971303536198651735711737203156338532065809185517246400211801393530291541554166573594412872831426170951888935144380253236747708692741195806339557817627812640357450497219759305313076094404205865326369818418939432453462948931816066732087930175251324050414818185872569832274330484809906827242313289663339042485799977974872061661330533449943062080942911485345789710797404896178326592461831682879022463776842249165976332465929540 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_4))).add (FrickeDualMF.smul (55189461374548191527411967145677918288970951549864981648026178005408322738520525391635917528014540285123088307515214063169182011534006880160346760903331372872141704902261015592211853215987214999976397994681171919554121587609938633112831143191557989599650764586387605089014032757152032740461062385783001267125724336666657492119586205160668312500808718329916014569419888093844955692039519563970598397959479984763141886735804134501879368399485320208921600708853060 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_5))).add (FrickeDualMF.smul (-7332265262945614490742807482129858561048404315953196611149740842177934392493909636384781147504388871115055122365264718379319338499808637695109397501106538271357061515168492615786322044723301249840336717762278462003375766567315218624278703047239355920459299813956937908413275748552419756472134467865150194195879496941147267540414768474681556796257894915726964647892104120346156111568063586655023436135666536883105361267531647614721952352136940622478201834597880 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_7))).add (FrickeDualMF.smul (-81536617849722787329490491607844781001547535691895402270561905393734981449497249728733362122979215351422031423232770662007200108258435495652574147094652306633932031760143309110346948842149228080935706633129017240904854459284371385665456355494607455191014075456577771995655011296264668595807707914225817083157065449024802294587069676029173811074493432434896077688032882306760497214915677830399330150578178370811952821273397084537441252439970459774247467737705460 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_8))).add (FrickeDualMF.smul (-126704365041472116696774133640733257512126880856978826595757804575106116253306158935045417509729230765152236257154013989084834075838741060449863036108693141834137898836110803505109213512254962394524682432608132233613110844302342143323933902623698328767214440390186844303665801836890732346456863296875588821362287796346162956212762739010005332217949248249168819010884893740487021031258071722682837910233927524205490344901440834251849168823548317406973944127979080 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_10))).add (FrickeDualMF.smul (128271602947272732843735754421846102208155312135896058699815717839704885939278824549564781667931713898735364227710998585217678560596192969536762319565595767015570818831092639885901035014771351047253324859082140404028017307093595725814774078747083300143691504121484020709805224529355603808578188718101627305971596836400212980496139931068748467907641796527137549927122245146879350062282041470886332244277678712849617241176521882516385042953570434579652754706893640 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_11))).add (FrickeDualMF.smul (-61324222364964629658149749822738656559543901314753426412315002123653974036924768417264322186744441634840849219345254596767958742106412083096075923658907291988897102017581998837284901101777260519137773242883908310930596853006398802262525669440532345828009049829950733669111201212517668519691971234331078091305479412939547017718613775895332367875003941285192474292817394044690562175631756127799106579667683211392971712831791262708242527617226708344531114396571680 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_12))).add (FrickeDualMF.smul (-51431317811023842167657253996224469033074291373706815245248707028137844289711831707983970378163136724537489683017107805274054643760141139685378256755746847665255612036245221580723685277231766370496415237612482920164278478240633972190579532488662285661361585976090278626644127571621176766754662766569693318953820777907386350919294578816586603321126942180340244781565495586400869065217466570230084786282468979681293082844153928712893633826761642179354686463577060 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_2).mul thFD_113_2))).add (FrickeDualMF.smul (-104462904044988034303876177740547824263519162450386908885168334949378841618092686462091684023299315461349178022605844623670724396084092469459425088590999899649601051780054313125742807654556399128144683943332441058808484799366817623414376511751232934299015974446703374546962541177148978056647953927160395004637296630908901398240647866782235757737562916636045610956891493880059786337839055818977387594516451704294480697862305019483780164377295930736793944941432280 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_2).mul thFD_113_10))).add (FrickeDualMF.smul (77424494248141675486068965122498559590247793929711457432473552399475376048668726054194205728224496843982031476758170629835749170662645183000032128225452162481149998626315835641029540886685390678869499048436986189008067472402198612342166709106490779807178294903323724820169343755917395192591351932487242708945901793891395826006743039888711949254775836057366899308755230424653504681091134873290766730601221758093539742471185772799637464518301513128829512075093560 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_2).mul thFD_113_11))).add (FrickeDualMF.smul (-46643647375906294143561482428416838127944718755238187266261224514226393071047847387433637986597492834390517891827895235680170633692653879344345066402296996901618706585512440208008223778860650398868624676984300069087512337821555298476362453424291635968047689974246489287525179251064956944543904498937962162219016086440050760183024124300460390296965771889757928911807516668974229667028731266217093718811384302083119111884933417299453119170331094475291287612426440 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_2).mul thFD_113_12))).add (FrickeDualMF.smul (43965193591416032235585657696419077863689342713613033124472018037300503659920921377186621634877278407064479157941322928796800438814092515179461088939506695740962662321767059513248827189551368582767893446396130665799641594262696855052644480314281522014567077893723840884608250897908128201209900412611500909456202742585586734945329739705185776678494423860460262760594976531523440292249766055647073927729919859311154297730068622293111409430798865728808846581015400 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_4).mul thFD_113_10))).add (FrickeDualMF.smul (-5091187761520276919191804040035391777602318064436637247720979941520253416146680004462133706183181162603993788120144220470775089632265274916657405562237336641721320383803144405199068042767154961232756840334119988922003513393526628269130792459635764845030668906402781205424121424351636025351690006140436439682031280786591959470120980174442678706274062800723086716196908547501571285613311807093687823909829149854631062274147066580288318359887229879936160871053320 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_4).mul thFD_113_11))).add (FrickeDualMF.smul (-141672574557575536888024826651954402233347405561968123479806730232117986545110278941867163125370905774646196987025946308301698370500789798703838982131974356376393531688210906840380251007084880266094580839988869941652468188502992512205336237114336876955226613084961733713867551217378295134327677433331194662954666510564782691134980272143482019453669079872606436571162487053153453848251140447742171170367928046114454558442832000002512981230679030751239792000 : ℚ) ((thFD_113_1).mul (FrickeDualMF.E6 113)))).add (FrickeDualMF.smul (-127422707894420477950309112295216131061380659819545150713798985748905564270760479621742198578636146409359313276269748039090093732229454778117597460701852457777762066570635431139975321800123975398754480213720584293238472494339250966506557118119924801476834710303632461304468966225409934217938246037995372434587007760235862478401214633481423543342843799871618210968799495649350175015080218928045999960261854828553131716568741399886022792615580690182643231056528000 : ℚ) ((thFD_113_1).mul (FrickeDualMF.E6N 113)))).add (FrickeDualMF.smul (-5644100230369303874356707987539285908896352779183112309862190115634382349352355437160605236412771187789905214951459506455785787892320586191346959468072043364252914760191093502004194591775088477930181823582687363951282009287679441063004210228393416815066641567142429950336605739964844178747625276692493635658478054557551697906052529022273348413411896873770237957720004722648696238600839457849132092475077527603124661994000661525284122843619531563862063092800 : ℚ) (((thFD_113_1).mul thFD_113_1).mul (FrickeDualMF.E4 113)))).add (FrickeDualMF.smul (120436630069345110180608911407941130398455366703682752131629996511975689768576432663254721313951271956986664840678903104568204332913929397072649340357162301287410882746226600738977783043820653141080347728045953343346258453203015702794950877481470676698697211349921189787309361228437692265263866501233140595434770795981418859602202792367780412794784810684186488920450897871084458205997670892354772315154813472452131905266311980562664092560138142130964757387876800 : ℚ) (((thFD_113_1).mul thFD_113_1).mul (FrickeDualMF.E4N 113)))).add (FrickeDualMF.smul (16647981100091997495559540426455303367503822795159829382862389115916616401280902544376390367309764890960044654668202359798411804166315195215633988912060597418448894787447145317262723043486208023140946245043075485099046089875999788145451402021272733730002780861514541806896992745871583357099340499138223585548581139092765826139655705281037972014126955382809566285650262667289188096541445567978590115622844488838260548389961511612078997319338691481009132715264000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_1))).add (FrickeDualMF.smul (7952483899756886366257319508511318988882031766075066581007282336458978828584217319566253724095698250003268533552037033159335393903042946600122261661159009439547940335896530081799780554526926126381148611200428560321760182329219146286517770999240554484899497613641279771748467935015884461324206889220095404128970410810164069804734360123569728240713071256872057481679946358468940452186573298249128459788701989482686550682556301041652636382310580448715467640832000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_2))).add (FrickeDualMF.smul (1653706727168863614530542028047902589442772067083604071885074047826624475217975327791749292097682199073506389142696552842439956861987661624890570690247124742292882449875464425428234047544589820716160418031421612497615083058933367928124890459963781600613904969588398757747966837593469661137700901783332064711633910268338629507011766879489971607768082972767217400589582516970039200680229624475320518055390702208238280313239794883194806203836775434249055256192000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_4))).add (FrickeDualMF.smul (15451527325754418489557029073086156788987329399841402496169799841312482977233000716722187097916200034673683354458331265175449232010567537809801376095601354239971272530996608749295377161911513976585823060310122057144814083697434778391158611648744072071053853890904683545803617640688940487594716052397254474979522070325168837803514950870976994259881395874056597270648705421501314525379467000793484026591254207956260894136612607644719404392442188174932609753152000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_5))).add (FrickeDualMF.smul (-16568664068848240460037334869775574271702936005322609578708201305159508247170739135723909172722193587562917716107310744034876969933167533304169071890600041996250274922264109189801239047977837695776959632082749220374025113542530063118886345602642682170408569927336689513383460181919035309237693520761610049473668658018286153291963993452618378058373858998696273726015054428933651759710630272200482264401650640036091231602052388083922901436270461023948436132288000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_7))).add (FrickeDualMF.smul (9961420856360601638043157849154866388645977813465204925858907451760103203477492888318751763514656889124669516954662139230265601695943670390850678833698746545150295889719638747497153149981385940116551599219416926602451812855251541288275239782564691615781777206751606331167631172732668102617550760594290971646138870992371337406419175142585507673515629432262005929629778087879503009837724911715448008630709088821320110117424603483130562550766432146793901963584000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_8))).add (FrickeDualMF.smul (-21517548099674952504109778396093223882062256669369247840823500947901642016719918379088056027066171992048878769132604819441295004837265314156976657722571875732604842065628771415043125950005270165393545130296499677890003139945877633196139943566543095589820024409780815144379129139965764715786339521833501907318716383837689433980698840989073559159668692867832518498131749634649647095675436704580411377163421315655185851096868202703984413792878494367551254128128000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_10))).add (FrickeDualMF.smul (17534588181302316500489295715950357412261472295742150216069396464206464647434309397819058688978432262373924588183863791386782035551016476764151433127404386083424771411259037880693933609049385331651744133271067237768494681836330437464460802252487778030754766593850270543721532352170451534074866844957547341838406143715131938109408446043553758531059944845715419082530254391694403479111532745606184637100415316361577849022711262688350291378180105819171415235328000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_11))).add (FrickeDualMF.smul (12941114982525030979877739114609112008294226479073561374731461466856876119402936913712702188824167106658195280028393501967439001894066089257832324957894853738365854827994141718201211576080297107277207026521469574396593867331401971259587373476228925445908595276741340859764508401946932243960997378364891061305291805065566127107842753218883715464772675942112059381547498671658344878146504094730794834661257011877707794559099979836328180333366995857403305566208000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_1).mul thFD_113_12))).add (FrickeDualMF.smul (-37744666795403208441902367239469819982767435375829992861985073070456492561864483480094013238855969730897687505162071144019304404377218227761549102251203583400086472651546713590224015924543164720045259709852409599079272743813387542182039950966115879105236626583242500916669870451631919679869382871309859169835770192822681519021707578598138313788835077614721346209451934142588563434059862576336534393654651700622453197312225904182986429177342106935242111255360000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_2).mul thFD_113_2))).add (FrickeDualMF.smul (-61330432409073046540896457060940768554227700507018087533943553365815505159405228829444744767692088319274120887475587843419657157398408693024956916396187860668317861786430248441479333217403934021018958609310970386204555726177596386928442964257914194601340250308963459362146972822519440687884045102677308947375047375815840095054626879213826987060059984153709168862795547465521597422686158640792228981372162343370580258715559764717285832871017317413565758316544000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_2).mul thFD_113_10))).add (FrickeDualMF.smul (-29879329952512539817356313264350516225554299190305173208961570046665067670356134942258991102806057002287870831168219501008007697656138383824745787147939355208959738706537786357857022403345487699157259819406806320079931991530121016667687273793088474927663638230973724083744788809383403040187584303659378030353788797197337056157268611105778920489358797613404237154495507973200687439636916471316489774509146294585549588197015747798585990953091787786273958024960000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_2).mul thFD_113_11))).add (FrickeDualMF.smul (58281349162697977811876863328396075721974972628147483978766338124406893262510640912549992110506706768421574036634453667788066273109575368831625440272745357667262003758963222222066540398200012735807896506641843306722990170306828699306917045869284516604055319517852833238906357257613620240952232478433430311402500336925842503311908923041095864419688352437801524036992515277988604247964227603741014162203334625179310173332044920061257760858413461222129268079104000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_2).mul thFD_113_12))).add (FrickeDualMF.smul (-44848399718715837345097197401479514594921592595325849869665462750591809919393542735927839176064482749061048802153888733112282357007707796431037357983234089388992333024737653846108956482588668160604749847280251230278617670077940918158642635992558356974022873744889238693094931455316848398357998196226777188167894605658581918895140830089099391205363745098972366412700642908398319689592239908584944209828992213241781945084726549448146606646731769807511755737856000 : ℚ) ((((thFD_113_1).mul thFD_113_1).mul thFD_113_4).mul thFD_113_10))).add (FrickeDualMF.smul (-128457576210913021550703213843000567968693838569161145771048555018154223612746147519943450625848723016853015485359130326471066980546974878866161263579490017600327547714378504685729602548899196927104857324925401604235852757341712712537514603940681122280132356404823569218191366410316799741210949665171634270102550005737821660909446992184762427515763455865278357645768974957865881236596001600399210914254922950924028162880339265775530268234369497646412800 : ℚ) (((FrickeDualMF.E4 113)).mul (FrickeDualMF.E4 113)))).add (FrickeDualMF.smul (-1906181973393738326790884990216285428087447870527782242096589507914390524189540083048440863836969200847081896787244134914504162924336560227494966990256052371171260480533662631031541572223115183201308977844568034405255819066193674941344179207875767173514884036691176943628741686162690991359829282081481880934051739535143535626235283917029689661906413921584865549105565819399771811669848067748323890756628801668761653908981354364843093650329808975575119539200 : ℚ) (((FrickeDualMF.E4 113)).mul (FrickeDualMF.E4N 113)))
def V113_int_fd : FrickeDualMF 113 8 := ((((((((((((((((((((((((((((((((((((((FrickeDualMF.smul (-4288695513734484809449652613173570916725763363113998665190424439507152862268941080261892131892058794401704421308932978326121560773620097502688259071352137740170782614183871620298641938826624328575499928936008072633731729745555872566725131138969503816583191563268211238856690860632172760442308735086739009065036056408448464992115791859453260236004273063766531175148064848780331259430757330962609518264253479958993335271433289054555221945056273819920 : ℚ) ((thFD_113_0).mul (FrickeDualMF.E6 113)))).add (FrickeDualMF.smul (5828820311725338304334014123084734140663805601838010729956735675162722611044069511090958300267389246909917563259791014752148563303694540757662568029142456405492735376505210260325952916878626099209534259339409870454121588552978157032690040133714705415286675558353496492915694189178446699687899703787468674456300577397999471612458261862140303241429300517385344268344385723263674677924098696196596920467500722013414309075582220136878634601333459925986392080 : ℚ) ((thFD_113_0).mul (FrickeDualMF.E6N 113)))).add (FrickeDualMF.smul (35961448397319661351083149481503552770304736504755509280499150379616771936938162315384202564204842432841658443793491485621644660492475616680639066133439093398366161157077695625967270413448778365762179745526383467179436989338212693341713977488337099113003863358374360951459710527433657313108550202684184372471476892449926014372942790037097213619100230641063705789109196996730036919758518337381229740067097808953019564956764635375178559511486871793762488 : ℚ) (((thFD_113_0).mul thFD_113_0).mul (FrickeDualMF.E4 113)))).add (FrickeDualMF.smul (458952409175410451354753442648164970889254933215783819096383626943736875798866626614297784824874999582704876850857197734992056936567449102990621384606442848111722949486399552833003877945003848876672954608950817076138536493198161264699499844103960684774757041492818853603276512970874538466851950510586558698562434614312076222650691656884250713284933412786180528119338396727725275639294886644917710346823092851735842864931786194771005635117024216934876301112 : ℚ) (((thFD_113_0).mul thFD_113_0).mul (FrickeDualMF.E4N 113)))).add (FrickeDualMF.smul (23706284024888222317585193989471715726920223072657986417926401791590664908904146224118562842965992275659426895019125634250619068197399979651061463289323202084063385129701917862992100474020936888550293145018364688545006912904598342040763835799018697643376956831665032083285104596573945962505825983078289757998984681625291501200814199926427069787090942172679918705194526009256323809289191908962540026337333681235070042178291683838280808229013305608723329360 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_0))).add (FrickeDualMF.smul (5004029275911592793363871368590867890530888572918932532916669507908404119506393352263807949971674998199911129864186454624639809047692724197976318776028336286413224438473621516575370786364901359319525539479124106493617202027920542209980326628194256310318126755366779068737977451432406386197407252872669818190533305063419575224758418388819764650854565308273407004518714544649805618559422011847889695609365784863123939630380047931126488283855428937803609520 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_1))).add (FrickeDualMF.smul (14487781404921734221462277057595399677567628812993438063240378194001436221305205680443658732223147294780133387877185931532774598647315772639275376589493751354988531617598021786230184639425454145994843769118282099870712912341283336168647672022339744787975619696487629713089802637954142415951662580596716689828019203446795989133963386413492965120166431221486769461036647685092914313448583941364089687881302938252102174489938463463463094671188168462184804800 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_2))).add (FrickeDualMF.smul (38005814932083320832385972348278229959392929701997066652380323993535310431876558169663531128520841838411697404851693532156396418096834537170777356878542563638084594905306428526187005046578876503852214371734288461050526324942438152768636978270722929169100757764695976687885910452059745644819282807968737164310991891241650640209603638832790054165375720071598880512880787640188110655212464157341265378189892644520041977823791482915437753713273497729827679200 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_4))).add (FrickeDualMF.smul (53593331171280432069115427419713783004413250433785130737461618203293080765732504321709606330749953561717996817766330414051687095619610264824405740492265573139898168600993382242583562620481015850081437296233071549003840201124471841489933552784487390852537106061571055210301524457327355945006600063547064147081356748845711812715001613875076167307920916347116059987437524058317936498631414404663813157369637425009330404757340194558482450184119916906173722720 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_5))).add (FrickeDualMF.smul (-15058062557251286391036762322574003699026512871995635376735793907262392245924565510603402239549767980022911536148601307427142189887956863742809712092697055209320347532679914467980408710881170213166619023260878808295084272903787675543651573337543160416466360267722038371715713773085944238655665054949616965446805095308500721864036367962847164640387189447162746801134693231067517253107323481093372518091324819974005088449732251124581789803575116962129540480 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_7))).add (FrickeDualMF.smul (-45763255246962514718322236812177562888734980286973823521225533432284757277215957281858985724736719506100380672345765534362093613413051609870589937011280363161229712287079294636772516474568296922952043167460840182402464943114513035691555274590989128609103266105627944827828403353855932920468220644117740922918336639246316480194181869088159396871765176542294745844884450964630344074844656706511624786208393611213306174436422052497074365905968956355324028640 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_8))).add (FrickeDualMF.smul (-23683419234338424612682587773954433888819278502801305531223546315925322885496966748002503124526227281507977523335682809790458113411747485663363887425567390394638698688736465912718471410058165666063530494220395795322408603199332543311314105123945454189606638790772253636872679374011261562812072488992651683799768610679058995465493352187702302416492561030441436696016345403276085952287133065244683160748968545187712306284532654871046030835914018724318080 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_10))).add (FrickeDualMF.smul (233801875209147170319225384287622570358835585382366552819854322517715367278728035113164481180908076766891481594625046870282608923596308403774082040231158854292541744120327144317269429638443040719932144040209305494216598598097017323306945146121063226932562968256738223252285306298447208187022033580320525727364508167354074616794669022410730104199390328644221411556822142036192552042767278832105021217648043048145446645830276374177179630163020423209276160 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_11))).add (FrickeDualMF.smul (40416330852157316346712530901990943879011183118785993850194139876114099404420256120288512237421858012710088708246545951559687559720104851822261177123004567319842011394902293575614277208233233905045422229865489245256902015541091566445971145298088937154469145023071772149449030456633125126664455862591197943922945083689176738103294422414636196333219186768496357399178659864263840346417702367713584440647076525420033053910487776838641254410641238686814080 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_0).mul thFD_113_12))).add (FrickeDualMF.smul (69065528301036199378554595599395626414194524029778752106030455596075361482792043667791973866290946019760066433937184030271254049522570887293240990322066867371624799855313512996976023917731567126883809988802657327564816749095701108827187559316209673710811999414549977326583980342151556289684440048462002111109142796668160035844418539464027638625680414090121970242062295169854153246751850260110283782497457544601850495864667927513815202921466755720825986240 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_1))).add (FrickeDualMF.smul (85426563018365854861338512813781162564339451898320019050041384955868680951011590165618202804083163183211952488583534568107677187264820451000134436386095285390522837307304329486634452618559924828283620777965606908045547193238543501844757616330133626792186813604348362135263830846067619066851477996997594845044119624317397614443773880195232416125321333222068007970721638036226265782417942849792077055021863208215993888952550993034753291721032390444254318400 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_2))).add (FrickeDualMF.smul (-35003167110088803272978560582261436506850958244428931085300326492575409181075085335831810223706856524974284454120028999980754120157167048223845969895008193517034224101046145198339340870062474320897482035525326883088032381224862579290412607754481020783840778277915593609751496100397409698271003965383605498750498472235478899124698692527466189719946926003322930438950894818096501316034209073449698803463194385332836962435019304615338252508665899535960112800 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_4))).add (FrickeDualMF.smul (-101806265446551603650536681408392131242681239145312555749652072690389749480992645256377876360530581819439361357592073848672101545138373972362319147939014828240650639622606471437176518796630804558393166392486731466613912064914905404112365438245971300621757430808880669810956898373928558809808618686977302942369429855025794187988270925141740291486379319060887993106999600805356850902252564460165925114759669603673260333769551517832780340814899012792771772640 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_5))).add (FrickeDualMF.smul (35197723211270090378622376315555676128900118534296751151069799538722800627974849982466052530440043684724709238490665148503778808927712917967591650750868659318068935384372629792354521501294160684074674057971713419884763583870834406716549730258612440370717410689334326250730014668781730205524860977460312317807315270028636215329225413469843417818138358636274880294262119176285495325225644388866635571939161975353754606980158390855617156090699596120634879360 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_7))).add (FrickeDualMF.smul (-131060603032556152900389964172603286355080613578214212820477677192600212504934339125933135808131364298023654343877115344296405577359972777270280637743378469642846091030086703532253967222005558550529781539055291740301712393741736363686213609048453032631456318065881136144210265436687169886583639602110166290185005580744235600026265645070181809579215365105570205375544349987755124375404691883488144448210801520177977806063607295803625193894633270927983688160 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_8))).add (FrickeDualMF.smul (540456685561244776129753039037191658338259642943696754223324600831442180254590044021568912691921200499817417993139902082706123572911568119603397259018686854744031214342581068268734852623677227013814175854185825066990024160808567420361165407720903411678874552266330298750992371128127220353699617222314939829754469889961530515054970632089210244965395047419400358646725536531697019521061145256225325089136247351644631774528796999424573372174718010191129600 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_10))).add (FrickeDualMF.smul (-359689428563551087704600338269913353508578799543724840145213497720345753353986634209661248897898096560745134056456627871661965996995971194355029179044868893429248316800345299358512537963174069996226641927044615415856769852460607892943544694914985278663232486830684366595368471739131553144801597190539912722352964223519131002866247499954380113309194274397813303967167253098031401160412145917851218240871507446802697656354389616371528075746113081459861120 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_11))).add (FrickeDualMF.smul (253050647488778931536527292130758986286927385692409547114290594322883141554436972223632773577011589967892378171019252111535107879743131939484027594068588794722312443081294087374013947963620081593208033238634859636405589196058312851601141522124887705268792933633706801484131661232917989790633583759475481040303622849447461647969678279682166237011232083724601580721128252363426708552652544648392887659738309596875785305280561049256484646085858708269130240 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_1).mul thFD_113_12))).add (FrickeDualMF.smul (-113920199027974361001876933950985419147034685063194538734767926874904133875434535689914928650898514623742236630115413975971413466630695156229008101688547913085153194936551588551268095242269840088991464175558292553570265747043180840581129196785729107161796768089079063848252917927842364314232167504740756989021610428345821332253858036813357909238827667314865156937658866769915742535786841693157879492861195831371439310436038595502306555397481947367901611040 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_2))).add (FrickeDualMF.smul (-149667708923601650992391893620457079803656143262495451630380816058964043263268330290174409545583263558666383709530267013143126169955180616513251636679690035528122290854666817620510975290661141784451310663993793929570341973664155577030456649187408543065505774097949193898338612984893740751962660625749184906477978434533246411916783460137563593555205378160731014521673494641318659596053419179831314892395072111589995590741118369131839887319261656237918501120 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_4))).add (FrickeDualMF.smul (-193622950575911778815050089739072273968167466760251076313750968336040539219834783765883313224684328820593626799757713102601865780256235478372232989560700022901742171904455422952751891513464884817237163550408720582743366239037093897559831009731237488199252644588452554723437257875500836745928198212856684461679749485965581887061830981192869718428062700005227890506927556677652909476751951140956599504094782267988676865248951192614639167689403956244727030080 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_5))).add (FrickeDualMF.smul (36352318803297172442643924155481963426389268533097753375881069541738104237280775350649128311799447403865326047166469298561692897723895733599066251647500400110000922588489605669749587838256799601699690127070300547963557115024360431956283436282634064877510825541984237510412933164995610441222086624501803880364865468688210856896490574213993636815875843394465206750329276361844446239653557387787586249592908992805781478697192416254757248315968245913626240 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_10))).add (FrickeDualMF.smul (-584448799334210597448471300384889259862587040039974816332548091010238275396361956592199243255526491142380022218219289672785514421915419956426515443638872160211473670386424696729352649731211508709311748019989623950337338193073272670482778790732730777735073429850254782500471365907180418887229015591969096336754000583093560556828980674208436979632096554122750747259367528447971919422678350225203315590207463753185837155193470456445895563985793616734701440 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_11))).add (FrickeDualMF.smul (275536573279630360078706412188314413623844440781797482560753914730787091250000671140434260256345402388297029999472199807122851144027707669871907316515879125803631003431878720535726693904008316693999325870158421635415052063399420298368028622277065036803705927296716822117766257383489134569565858803311924984500403412864015030659691707224163530110281187723821507063096120748067139363378329407781640735582781654266477700008763850674354854906920287823226240 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_2).mul thFD_113_12))).add (FrickeDualMF.smul (-679692387674448827010860412754301480653375931786887729374961796452980082140886172188418732255768950391194273147666704597172729677091014997255973802989980328548385633204645184911439228659597597205460673753964336558438659045643529246507178501725096395414512753051826456321700392127054964513085440794346757294087715357991010302431147245471307959088696511996806078564278783612439472273747570255461677616819070790726851576677916836053185731753858960850887680 : ℚ) ((((thFD_113_0).mul thFD_113_0).mul thFD_113_4).mul thFD_113_10))).add (FrickeDualMF.smul (-417355686350862835562281840729654135932293560952291736711719060963920695635187201633242428935612068393838999913336434777508327951498213753297335233532170118189026801861375374932358478176066327721954754412061548336879671698007922701356401377678962347828462627372678069145409740095640971195497849944682526765354191217730280955179865136819216618415035972926637288172394564688774653394524674991821294075596881813242649971533118684380816614710868812363672 : ℚ) (((thFD_113_0).mul thFD_113_1).mul (FrickeDualMF.E4 113)))).add (FrickeDualMF.smul (-4107199666721996541443048896641128361339499040257212804395969179683331400290578802645958177446252122783207596183525085668522171837292016800351463779807034325165191031108427789918915367409456887043622827803059785718214287201520779839776938441046909736920369563265365098467118161561743891165687992397018397486093389792639810196680269621073481739977991002028196172376509738447634196769898225608312282493887608541508668864389406970375911920913954188599060088 : ℚ) (((thFD_113_0).mul thFD_113_1).mul (FrickeDualMF.E4N 113)))).add (FrickeDualMF.smul (1697684404809526371999201340054524446932000850788628032322018682236052153181850744073617127293867024352204835990787832580900810938294586218181699688332170103614553235645539950574061166069068926745125714221385262002819252765179649861194452829242698139344142994296255038489381496261688759644921393790764126521792277126487287814638051919929476057603809144635001940560123560148438293402717745298364198826493005815712680427785763768044890292473758639495172800 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_1))).add (FrickeDualMF.smul (363802463139783949353274300949561449086051938558643350979932481224493645769998087427588710734841270673467534254682324707264194377829710557558642164740634058125243770866184174835023951890011967215221579162174816086992272372127945639965272958004806519837495114281880561176504473958516448832446909370735481740217065324240752534015267162315997758903348668587959364249954848141647215123712351741241489665325010586160274580128649906892834456800952291860732160 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_2))).add (FrickeDualMF.smul (-1589156335030610235359808233274605482166784867279974144097550249034611515555206298398031742853882234242876559780457115385444719953624408368502716822357506768652125841571144246505386789539308433854670525633163233855928620894947925977209884564684123590685005529528358670439924927199251245078396366406359728789317307944008290512785272415695401732910316475300973147312348450696758385541701777253597618680960377585049895179546922802807418786950480304975086400 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_4))).add (FrickeDualMF.smul (-1166078536269002378300628010018060810101826245387501838991623131453948909436134149256442905538158637843016140541349890892777361708957749942705335880160588069963278682712926775875682654465680643730361447091672008527240426465662302698989553569186409281415808746653955481228483065316045961710031826973128463970533001366338095604463204706133766402360936265750242841384856192691625876953378739110458421481716894088599551633082402145534768538510656619933472640 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_5))).add (FrickeDualMF.smul (190730928273114135990000380734736214846314197749570563662149391179376239140935680025548565479841229679342644818933384224683637461652275468711844530974939959487389166847246255262134120528944799700714195779882501053634637785782034580375185490091407404402680957814323068011302641969992754452011446949438866181061635850687846741813922482010241693100305260595074836332293215337262980042818076677107259778125652483255333299289370652425585686410627678545665600 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_7))).add (FrickeDualMF.smul (1476503635400938074720782681579537024735226330564960039299288639442465022564223575483273850798163767676936841113563256357542324346341180091414478220178357832220869565785356115610926712425747921299368197844902472674565554945883611377847158293689758563572847344337478533997850661063603943323470687362540997787174575497509255455838777125411006619790744969616024830288004151431398624983979001506009715714274993544088379080372198708393747820162553954000297600 : ℚ) ((((thFD_113_0).mul thFD_113_1).mul thFD_113_1).mul thFD_113_8))
def U113_fd : FrickeDualMF 113 8 := FrickeDualMF.smul (1 / (3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℚ)) U113_int_fd
def V113_fd : FrickeDualMF 113 8 := FrickeDualMF.smul ((12769 : ℚ) / (3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℚ)) V113_int_fd

def U113Z : ℤ⟦X⟧ := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((C 13176226668315879352960861888147112629502882665603368088463416265658857052723056674453067552862584872316842903746060149288480096854581480518398081570698287475091122658907792908882957882474073458547594426421106513085759339916215611441421873246685860144939580826786245429664631502341080842154871279919565530072135591320061123438112621396085215157528077816786096955294298206201381578356967320797945416190314015913309066639087765573261169753091689607541063700 * ((thetaZ g113_0) * e6Z)) + C (-363776685688072165173332835009270653752378546561246291082639125784924226597772023704181478008387310656631253206188703720476813711405871742613895410964088605349754453351950583882289884072760281638202535924389323918066975136868123756040401172136144006099019465135863239899798505551484653818094931781032563048824494862407904616733792366577015029976846305468140873889030042699622450130889752323482482170054241597074905171486600612165686172909839614919375434077988660) * ((thetaZ g113_0) * e6NZ 113)) + C 21496771912637096850436999649342245968350278172869318824196636844737664665255174223354736327147975726677498914637962202777475980766997554029157034744473609190524508670092851540836829412767746904798505336391577208287931083202216684323587998846455778709318157998337601366739882484191892647995206639936267228770021522466492738547331012610169355439744498784649531097852517544533230152219750484648783951080927801451480133194518717836215856169858936990655607493574 * (((thetaZ g113_0) * thetaZ g113_0) * e4Z)) + C 411055046834759343082642643299309261202047989279013616486838289090068987931050503891847917387531568824322718687315926059269065134718601751784218779682267812122392008866547219896013407289060379027365820959666212168490995869672160749982934666933386641819573444133193532411731027728624737525893933598828559071442807957836958081993425449647700977406527274256537785182616654852721968052230894386635708171590933766092652472841124089846236566307639592388167439784719346 * (((thetaZ g113_0) * thetaZ g113_0) * e4NZ 113)) + C 34821608976698153168687638925337926175475860367876479692777874315795860784054403497207503391083453461185742445499199161930522062113670005331018567679355124977933372057399965016211095711638556340997728193293490333676853553107044923738411545902005391160799527183731658305678084964079643144267023873311384387851599143032665663585299839079976011205448128092883773097241000192495028250601283649702904325077540322586735818545121000963339396488407821308943517433560000 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0)) + C 46943014712448552477933264840584162944620388415153359135015994493180192217729874881812736074409643754654614675935018573298418789383098471686028461459383839078011952386434632733204194120677809177915462598433600121125686243936069007636877992681399293415625651373238389414369357708274052989139159033808429253884708611064257438010363935404243942480634210047130214503287296099619833737702584496504932359956415932930642405938755190155691355447317929575625117719983660 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1)) + C (-7629093895067155293451367722827915006711480011786872905003669695912984943819351882179630889016942967701323721108455006352183057147568413126192230671753843073619825713777025698875018557368166785570776661770804007960839182808467322627605312984899740077264725034098654241742315171475351593182008877933247913159652084715976185162906341866131886540604264616076259219776300350647170704423927969425862720304280373759526833731911362364677682111986691448804152683253720) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2)) + C 14270397500976989794756507169102518967085362992964041026492468934783949655038754105778116320971781796128056472367178607764787189411559857079393627428378699514026788286081879216242865680976464896464380025340207831047738432716670326142077753522152503952839848115014061232195945936519751463058070641604252813533753830146047955632801342787806148512878464004382026547254535694841233045025060149907057409323907175352403755073976677421224625387835238920276194932687480 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4)) + C 34937577880622477612791976467680631368909307328435645111067607523187647601991852170305425965599845672046434357947191511339056993539895844654926854971868966114387450618978236329012699560400421802517181940521116857676912108286553230885473819050916343827973097008720673747097530338264807024372325503962504536086429960733195369931719606700923437225428744015027886627733619797780450588631303167631485405537112119880718172599712642135822086044813005779688453766686200 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_5)) + C (-21172736012463585224711702652191431297754864394752585165695067481681246143247336880945053522279682846876954725997008128791783928481808407119210058390999206657425309192017836534603857557448402547513737631721683774827423399957751438343613958835465033500595717333471741954701252554411830083590967476077150427300819862191955564392151736418582087147023731890961647598038485933604827156148939892063420567957063671451378772482509507961350988565660729759089972380404960) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_7)) + C 1834263933192085753174293977768042096907197956568310223108624449949824149817068588472301670696946011468616559116910890028053322063842205103160177021983758418612435146356345340875313294956292454927649592324279558251183167017767571355345225631658450110261842944788292346862863397138349961771199718539525718773606473209731603424918342709172129747883543016128967985796788715489778957764481642241280293485675146996948383297313768658509863999670138628628621855588480 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_8)) + C (-1634100470227698317982465468380459433870439033711718695284847288217880834997169918585534172518072253052175871498813466764392317360902545641973625033075103988629761301425765418098606296390692578909333115401556547065831119258799434215576457369762407496939481119754353996226046575984373070002380244953269397754615314569554272093972021640944073845368106476032574250773482937758686226770784235637816896800848334593260352314434755833994385154319937620035257374994640) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_10)) + C (-45764770184807836719569280050354953249596818947121554648066709800387899116255894423956631041233609310531064829408105123679774937641700570619794556248470863802640594904676192391045290273992798222250012857779752309249543615160866023406382019393086995181618804636934217465859708920215856108316035509921820584866576875417110991240593670987966106651871568472413651604953611341215128252999105099520778038997984321741478057072772022175331565312976205506552500891063280) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_11)) + C 13638110643497174279285475246390131607682451185802512352873731309211113456416106180320735962223939208070896192043567189657014984738553556606798712448065997735576071074677668953486847208618517061531875779372636782909430662055685108506747981065621387913796420680752046662856751774460601001499136585625578805508358252377415282885302024082714798124221641777281068050066126946551323830157152090391176439406416186803437023544791899892790425574420374208836103610508240 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_12)) + C 34688533730990269791389964883061794013249823813756608771586962960920577945596213024128302042453266899798024369580024815317395244072872608972944980695752825781943024058835958092812368611400527749058354621203367052733699073278545641114546187643169756253429081153911871995363606701747249085987936047733890289403427062735311515111750711863495391347524982991473525696419117956824188495692926181444545722218812493543750101948826340292011454414903442624602252419786600 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1)) + C 65932433515276384735326238499542838079417118018921335527149170250487111100200416202894853256024527318704588112652709405258872913283076189511603535173728603515948560173491311785506184389588623870576613901896880439209677137469063008360770394398337257352292231324409955475862534234679769394646344734850091196429457502948658826502044136314648059030068838388830995519908874390788136936748364661833394206787402772448831445014823126222612275156451632819173713587937700 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2)) + C 30620011613964054397098470422073792632478622001448545721063143381278973062476558298561926744483723664780276199411696141307566522411162858216186691624890452199338479601197278478054288318829484735037558066772659379721957015401542879130541275735072203632091102787821490999635069109847942617360579027099629673828772696644113832645086687127926651997036961850537989810090815907072867508206957244014123431131839402241894607366670225311120164375772273737834243542938500 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_4)) + C 57896229499618165882493660294704874430024745223404638809443017993380966982291346646552830861973183898129683034240142571672518747459725052531547564799159501477322112002808825010452463679760631587120264696684449456301113748886570979734786888276307762036854638608967805144828612201258226977142228305534687994817613766169533684700493625578270754327391662797663722483009923256020000127091530895460756314283437111403160544237082565083953270066642966540468522049982840 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_5)) + C 47090200258151696889689668044151464222167990545937222344878785397474522762148497664783620434102520492764458864221302000386000371858686808307452064060990393841659487014538828799200622736077323841189870783822921018357724687773356491441370644344715027320478741874498083577178165837059055904235390179468457966329032329587685076450810893563625035302407802939308616298178545594783153875249511601326151869885330471796932533165718553355404497497865038793834529388562560 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_7)) + C (-214481269375039010976060043847227242180412843065289815525896928249837020374949964655592646920995078668141039683660553421649081605341914963935607264020580187361331865579040023708942713545504150458588680262450279402403832158090564789289734963054237222424757321767870682106126154754392912902373795483761404313076840635569108703502786713695859506723864903303711308521041999648296679045465084720807062570720647071209420005279198965116589730716834867101355981866812100) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_8)) + C (-104264141649343236971297612425282494612793585893739696835112159571195923418810592922443485256656338363471670235972197600075061456131436288357586186544886408173650587630145577453871989555253162719717662026070809260711931734781607622478702984960733680099020407004595408733369688554079718326280554094818590063494343975639686098827568973165964695333122349236449375201872143883983943430891470928077584577769407861431313477066577252849082888659828640649901172204151880) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_10)) + C 63389668461518553520216997894357060456382817985964445215701271462918525626961906098033639609178079056809637630142974258095762776412910945680070957289360088578459697825187155461241180333513700069167062801366288677380377457714217275825457589114672407114629591582147542953427974501975140370949375295717037524310921426151829535827421842231052051632030280586250753265834963255018644942854013202496859612715018241835045136404881830022812241348554455899414899058439640 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_11)) + C (-60631778563249938322505601762984728858336097106797451527469042534920411933965405438241388563693314549365219913818098214714615416214909486201637737333658410045741994903171352979628342314659860052947804164468974286232539111309881336419985046230352188319425002355176687860352773405973762989357508185445401329938215223267979012219610210773282201905708375153177431553026404647686952208149642313301245936025419643889363748314764790363316626021350617350854464571936680) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_12)) + C (-118645805394132976236428198723342634521044518562329281064761987877977115488424591344741331620826272982089835510717123048161041053093364146682751186942881321099355508187856138395207504954625983079120579503911473592951794317902260476824881689613996268026035821691564084006680114000255286102279412605059406059838532792059875295133484139005257686948431263996179407058215861361093069033582680499494791667906150513928913562338888420211203464228272854755254495113917800) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_2)) + C (-125812261709598635814915950390960845622903710483718500724263378971236792933046810056972446348447202326955154829069702946496467691534494114761294049927485384392280290158267601539402440050204618111678261958446775998941052243464716435016053430268232076156341188257602727516627863417040129245445553208055435600704412288496034704802776504447023784391365920717383509845252994711961078551374667772770496237419447613867879212839703670495931608751131906491213248231133120) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_4)) + C (-35373683351685553913382976727977320207037056192982051764369673163209652319550896120155876846053127621848285622623854391905675114743113452965861973946514172957748653071874763490083867303252928385605235669652680433376318354538871374788392451198950095232678712649660576197875911256990663120705317781880809264777172690419488162003984001571068171833952381171728537726077868199544092346951880854260475022709880650248737281325627051968912710152478980122504333704910740) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_5)) + C (-40113042980394686235687877372059551991708719519029482706385451494478067548193186889226445419970516968412195387753048737791918201327554800533393803281584976895937905489289574699940199463905915340568465781123875214300877885122658903404931306584422857894748595391903005657833399483918139326041623155569629884485012400103073002764893902141773926590687607298279054424113497449484532291336547741954556301494295814557021858787614010930376048951706845019257344352782160) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_10)) + C 105368758765172241528287207651386224924302146878121583080150619751827268721403126372426043812076627745845848671176947859525945633349070881001780641356973269882015383256718821817498944145321492807638989720543459885817932976639489684145385050232256030480486498606280192147013453373346804381661440703233330676433542697520865117771308926204922865368223714829575384425631623685791009715116150724477742359765725725793308444071333388070597523892636744693406871281482960 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_11)) + C (-105586219026407948906240592587283961452842033264739985028817099079852720456130144055315186613741354790794285778080251536061183372519634821438637055896960398462118316879147586421093413013315044875600986223826798715191810506116654150465135562051162180474334037207118919804284948970246071287657940340800555238265873209729299050671292091595853743238204322019743278143472098280665778920479164608317649022050932250663989766447360626488304174831512682567511366845255760) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_12)) + C 87197010197537384740148474333496883838589018071285087531610706493370882788754344596687795771800765558503948434754085234618416817074732664161319835024571260009815063724481018048080973183645823925645944719658838400119160952526031353945376848143493581770471093423133083800154649336721319041356608093093447941340109356384761715183043666502306440801270117029039242753316209712361511067250244969159418832668115316141886202563028676383247352837082759595709173024791120 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4) * thetaZ g113_10)) + C (-6148063123779297209363115812887516789485811576199175947320566315908793707621466542170629541923096224682847418416891223585387363939055116725295106374551164033725016442309904667061774592787321244336220879614471359517583221081970117877663497273795332958093688632519470619893110257446231960199270824418929922755635117275168580111798462982134078372510264724645093565222965982102206855229774349830688188575391198152422261488436676292544924006954853627120655117124240) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4) * thetaZ g113_11)) + C 881180624344246447687415207116539203892887489970712266226812186150885534304969915762621207364320113389847991147786576229898043756222763625808344008583017659509865162119572596558502098570217686000350635601900717783548219807647715985183628600556531835651870747754941950903870821645839238701231235070488986194663258189728355747272112523722470438742228481134873212937991414068594489768614223624389078734573055569176524260244751379200149616243852467332312031569 * (((thetaZ g113_0) * thetaZ g113_1) * e4Z)) + C 337911866620178058387558929230126166137966777279377812300911505129811706613229188146319428782005111461914800261757949328954974131248996128247388655992787531783512974192094473044667044399735686440051031381653722121772403046162329697578657098983405791492017847508580418848311173806507519416663436558287720828560263029751488848738891845782968884465399883807974122171807149954313107170740043325423261300561323421918219227427478262319977804056983475332179465886827591 * (((thetaZ g113_0) * thetaZ g113_1) * e4NZ 113)) + C 30900096692678937214021572096551158072750474171686690745169116876853548617870630392731166076047231725424527541190706273744992766526620476401953993497884740981523137670542134477876233528968008643108421014608465620664438981848320278328233329247400394136904952981945430509345652089815093489727065266434854554412723876944634362296715397762136989537010563163709711501419486538080152137459436637480151079157136020047754481403492669525408627938000187499938662253083260 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1)) + C 66692288110073120114871207799341451273897787040922945523676670069123916752621895419020830658957858603179035783639845289892147204787912399461133852454365920938845651713850542688816015717426356724230815008026937292607771564627345497200909751230381260558504779900313116364112852868298857500439396918916011859824980567976724021809817511794662956434683343282047890055376234414394010274373807499778013514406782738632396537584562174432905269384834212678228192425820720 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2)) + C 23973997927655052094433197638672422906971303536198651735711737203156338532065809185517246400211801393530291541554166573594412872831426170951888935144380253236747708692741195806339557817627812640357450497219759305313076094404205865326369818418939432453462948931816066732087930175251324050414818185872569832274330484809906827242313289663339042485799977974872061661330533449943062080942911485345789710797404896178326592461831682879022463776842249165976332465929540 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_4)) + C 55189461374548191527411967145677918288970951549864981648026178005408322738520525391635917528014540285123088307515214063169182011534006880160346760903331372872141704902261015592211853215987214999976397994681171919554121587609938633112831143191557989599650764586387605089014032757152032740461062385783001267125724336666657492119586205160668312500808718329916014569419888093844955692039519563970598397959479984763141886735804134501879368399485320208921600708853060 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_5)) + C (-7332265262945614490742807482129858561048404315953196611149740842177934392493909636384781147504388871115055122365264718379319338499808637695109397501106538271357061515168492615786322044723301249840336717762278462003375766567315218624278703047239355920459299813956937908413275748552419756472134467865150194195879496941147267540414768474681556796257894915726964647892104120346156111568063586655023436135666536883105361267531647614721952352136940622478201834597880) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_7)) + C (-81536617849722787329490491607844781001547535691895402270561905393734981449497249728733362122979215351422031423232770662007200108258435495652574147094652306633932031760143309110346948842149228080935706633129017240904854459284371385665456355494607455191014075456577771995655011296264668595807707914225817083157065449024802294587069676029173811074493432434896077688032882306760497214915677830399330150578178370811952821273397084537441252439970459774247467737705460) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_8)) + C (-126704365041472116696774133640733257512126880856978826595757804575106116253306158935045417509729230765152236257154013989084834075838741060449863036108693141834137898836110803505109213512254962394524682432608132233613110844302342143323933902623698328767214440390186844303665801836890732346456863296875588821362287796346162956212762739010005332217949248249168819010884893740487021031258071722682837910233927524205490344901440834251849168823548317406973944127979080) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_10)) + C 128271602947272732843735754421846102208155312135896058699815717839704885939278824549564781667931713898735364227710998585217678560596192969536762319565595767015570818831092639885901035014771351047253324859082140404028017307093595725814774078747083300143691504121484020709805224529355603808578188718101627305971596836400212980496139931068748467907641796527137549927122245146879350062282041470886332244277678712849617241176521882516385042953570434579652754706893640 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_11)) + C (-61324222364964629658149749822738656559543901314753426412315002123653974036924768417264322186744441634840849219345254596767958742106412083096075923658907291988897102017581998837284901101777260519137773242883908310930596853006398802262525669440532345828009049829950733669111201212517668519691971234331078091305479412939547017718613775895332367875003941285192474292817394044690562175631756127799106579667683211392971712831791262708242527617226708344531114396571680) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_12)) + C (-51431317811023842167657253996224469033074291373706815245248707028137844289711831707983970378163136724537489683017107805274054643760141139685378256755746847665255612036245221580723685277231766370496415237612482920164278478240633972190579532488662285661361585976090278626644127571621176766754662766569693318953820777907386350919294578816586603321126942180340244781565495586400869065217466570230084786282468979681293082844153928712893633826761642179354686463577060) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_2)) + C (-104462904044988034303876177740547824263519162450386908885168334949378841618092686462091684023299315461349178022605844623670724396084092469459425088590999899649601051780054313125742807654556399128144683943332441058808484799366817623414376511751232934299015974446703374546962541177148978056647953927160395004637296630908901398240647866782235757737562916636045610956891493880059786337839055818977387594516451704294480697862305019483780164377295930736793944941432280) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_10)) + C 77424494248141675486068965122498559590247793929711457432473552399475376048668726054194205728224496843982031476758170629835749170662645183000032128225452162481149998626315835641029540886685390678869499048436986189008067472402198612342166709106490779807178294903323724820169343755917395192591351932487242708945901793891395826006743039888711949254775836057366899308755230424653504681091134873290766730601221758093539742471185772799637464518301513128829512075093560 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_11)) + C (-46643647375906294143561482428416838127944718755238187266261224514226393071047847387433637986597492834390517891827895235680170633692653879344345066402296996901618706585512440208008223778860650398868624676984300069087512337821555298476362453424291635968047689974246489287525179251064956944543904498937962162219016086440050760183024124300460390296965771889757928911807516668974229667028731266217093718811384302083119111884933417299453119170331094475291287612426440) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_12)) + C 43965193591416032235585657696419077863689342713613033124472018037300503659920921377186621634877278407064479157941322928796800438814092515179461088939506695740962662321767059513248827189551368582767893446396130665799641594262696855052644480314281522014567077893723840884608250897908128201209900412611500909456202742585586734945329739705185776678494423860460262760594976531523440292249766055647073927729919859311154297730068622293111409430798865728808846581015400 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_4) * thetaZ g113_10)) + C (-5091187761520276919191804040035391777602318064436637247720979941520253416146680004462133706183181162603993788120144220470775089632265274916657405562237336641721320383803144405199068042767154961232756840334119988922003513393526628269130792459635764845030668906402781205424121424351636025351690006140436439682031280786591959470120980174442678706274062800723086716196908547501571285613311807093687823909829149854631062274147066580288318359887229879936160871053320) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_4) * thetaZ g113_11)) + C (-141672574557575536888024826651954402233347405561968123479806730232117986545110278941867163125370905774646196987025946308301698370500789798703838982131974356376393531688210906840380251007084880266094580839988869941652468188502992512205336237114336876955226613084961733713867551217378295134327677433331194662954666510564782691134980272143482019453669079872606436571162487053153453848251140447742171170367928046114454558442832000002512981230679030751239792000) * ((thetaZ g113_1) * e6Z)) + C (-127422707894420477950309112295216131061380659819545150713798985748905564270760479621742198578636146409359313276269748039090093732229454778117597460701852457777762066570635431139975321800123975398754480213720584293238472494339250966506557118119924801476834710303632461304468966225409934217938246037995372434587007760235862478401214633481423543342843799871618210968799495649350175015080218928045999960261854828553131716568741399886022792615580690182643231056528000) * ((thetaZ g113_1) * e6NZ 113)) + C (-5644100230369303874356707987539285908896352779183112309862190115634382349352355437160605236412771187789905214951459506455785787892320586191346959468072043364252914760191093502004194591775088477930181823582687363951282009287679441063004210228393416815066641567142429950336605739964844178747625276692493635658478054557551697906052529022273348413411896873770237957720004722648696238600839457849132092475077527603124661994000661525284122843619531563862063092800) * (((thetaZ g113_1) * thetaZ g113_1) * e4Z)) + C 120436630069345110180608911407941130398455366703682752131629996511975689768576432663254721313951271956986664840678903104568204332913929397072649340357162301287410882746226600738977783043820653141080347728045953343346258453203015702794950877481470676698697211349921189787309361228437692265263866501233140595434770795981418859602202792367780412794784810684186488920450897871084458205997670892354772315154813472452131905266311980562664092560138142130964757387876800 * (((thetaZ g113_1) * thetaZ g113_1) * e4NZ 113)) + C 16647981100091997495559540426455303367503822795159829382862389115916616401280902544376390367309764890960044654668202359798411804166315195215633988912060597418448894787447145317262723043486208023140946245043075485099046089875999788145451402021272733730002780861514541806896992745871583357099340499138223585548581139092765826139655705281037972014126955382809566285650262667289188096541445567978590115622844488838260548389961511612078997319338691481009132715264000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1)) + C 7952483899756886366257319508511318988882031766075066581007282336458978828584217319566253724095698250003268533552037033159335393903042946600122261661159009439547940335896530081799780554526926126381148611200428560321760182329219146286517770999240554484899497613641279771748467935015884461324206889220095404128970410810164069804734360123569728240713071256872057481679946358468940452186573298249128459788701989482686550682556301041652636382310580448715467640832000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2)) + C 1653706727168863614530542028047902589442772067083604071885074047826624475217975327791749292097682199073506389142696552842439956861987661624890570690247124742292882449875464425428234047544589820716160418031421612497615083058933367928124890459963781600613904969588398757747966837593469661137700901783332064711633910268338629507011766879489971607768082972767217400589582516970039200680229624475320518055390702208238280313239794883194806203836775434249055256192000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_4)) + C 15451527325754418489557029073086156788987329399841402496169799841312482977233000716722187097916200034673683354458331265175449232010567537809801376095601354239971272530996608749295377161911513976585823060310122057144814083697434778391158611648744072071053853890904683545803617640688940487594716052397254474979522070325168837803514950870976994259881395874056597270648705421501314525379467000793484026591254207956260894136612607644719404392442188174932609753152000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_5)) + C (-16568664068848240460037334869775574271702936005322609578708201305159508247170739135723909172722193587562917716107310744034876969933167533304169071890600041996250274922264109189801239047977837695776959632082749220374025113542530063118886345602642682170408569927336689513383460181919035309237693520761610049473668658018286153291963993452618378058373858998696273726015054428933651759710630272200482264401650640036091231602052388083922901436270461023948436132288000) * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_7)) + C 9961420856360601638043157849154866388645977813465204925858907451760103203477492888318751763514656889124669516954662139230265601695943670390850678833698746545150295889719638747497153149981385940116551599219416926602451812855251541288275239782564691615781777206751606331167631172732668102617550760594290971646138870992371337406419175142585507673515629432262005929629778087879503009837724911715448008630709088821320110117424603483130562550766432146793901963584000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_8)) + C (-21517548099674952504109778396093223882062256669369247840823500947901642016719918379088056027066171992048878769132604819441295004837265314156976657722571875732604842065628771415043125950005270165393545130296499677890003139945877633196139943566543095589820024409780815144379129139965764715786339521833501907318716383837689433980698840989073559159668692867832518498131749634649647095675436704580411377163421315655185851096868202703984413792878494367551254128128000) * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_10)) + C 17534588181302316500489295715950357412261472295742150216069396464206464647434309397819058688978432262373924588183863791386782035551016476764151433127404386083424771411259037880693933609049385331651744133271067237768494681836330437464460802252487778030754766593850270543721532352170451534074866844957547341838406143715131938109408446043553758531059944845715419082530254391694403479111532745606184637100415316361577849022711262688350291378180105819171415235328000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_11)) + C 12941114982525030979877739114609112008294226479073561374731461466856876119402936913712702188824167106658195280028393501967439001894066089257832324957894853738365854827994141718201211576080297107277207026521469574396593867331401971259587373476228925445908595276741340859764508401946932243960997378364891061305291805065566127107842753218883715464772675942112059381547498671658344878146504094730794834661257011877707794559099979836328180333366995857403305566208000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_12)) + C (-37744666795403208441902367239469819982767435375829992861985073070456492561864483480094013238855969730897687505162071144019304404377218227761549102251203583400086472651546713590224015924543164720045259709852409599079272743813387542182039950966115879105236626583242500916669870451631919679869382871309859169835770192822681519021707578598138313788835077614721346209451934142588563434059862576336534393654651700622453197312225904182986429177342106935242111255360000) * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_2)) + C (-61330432409073046540896457060940768554227700507018087533943553365815505159405228829444744767692088319274120887475587843419657157398408693024956916396187860668317861786430248441479333217403934021018958609310970386204555726177596386928442964257914194601340250308963459362146972822519440687884045102677308947375047375815840095054626879213826987060059984153709168862795547465521597422686158640792228981372162343370580258715559764717285832871017317413565758316544000) * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_10)) + C (-29879329952512539817356313264350516225554299190305173208961570046665067670356134942258991102806057002287870831168219501008007697656138383824745787147939355208959738706537786357857022403345487699157259819406806320079931991530121016667687273793088474927663638230973724083744788809383403040187584303659378030353788797197337056157268611105778920489358797613404237154495507973200687439636916471316489774509146294585549588197015747798585990953091787786273958024960000) * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_11)) + C 58281349162697977811876863328396075721974972628147483978766338124406893262510640912549992110506706768421574036634453667788066273109575368831625440272745357667262003758963222222066540398200012735807896506641843306722990170306828699306917045869284516604055319517852833238906357257613620240952232478433430311402500336925842503311908923041095864419688352437801524036992515277988604247964227603741014162203334625179310173332044920061257760858413461222129268079104000 * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_12)) + C (-44848399718715837345097197401479514594921592595325849869665462750591809919393542735927839176064482749061048802153888733112282357007707796431037357983234089388992333024737653846108956482588668160604749847280251230278617670077940918158642635992558356974022873744889238693094931455316848398357998196226777188167894605658581918895140830089099391205363745098972366412700642908398319689592239908584944209828992213241781945084726549448146606646731769807511755737856000) * ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_4) * thetaZ g113_10)) + C (-128457576210913021550703213843000567968693838569161145771048555018154223612746147519943450625848723016853015485359130326471066980546974878866161263579490017600327547714378504685729602548899196927104857324925401604235852757341712712537514603940681122280132356404823569218191366410316799741210949665171634270102550005737821660909446992184762427515763455865278357645768974957865881236596001600399210914254922950924028162880339265775530268234369497646412800) * ((e4Z) * e4Z)) + C (-1906181973393738326790884990216285428087447870527782242096589507914390524189540083048440863836969200847081896787244134914504162924336560227494966990256052371171260480533662631031541572223115183201308977844568034405255819066193674941344179207875767173514884036691176943628741686162690991359829282081481880934051739535143535626235283917029689661906413921584865549105565819399771811669848067748323890756628801668761653908981354364843093650329808975575119539200) * ((e4Z) * e4NZ 113)
def V113Z : ℤ⟦X⟧ := (((((((((((((((((((((((((((((((((((((C (-4288695513734484809449652613173570916725763363113998665190424439507152862268941080261892131892058794401704421308932978326121560773620097502688259071352137740170782614183871620298641938826624328575499928936008072633731729745555872566725131138969503816583191563268211238856690860632172760442308735086739009065036056408448464992115791859453260236004273063766531175148064848780331259430757330962609518264253479958993335271433289054555221945056273819920) * ((thetaZ g113_0) * e6Z)) + C 5828820311725338304334014123084734140663805601838010729956735675162722611044069511090958300267389246909917563259791014752148563303694540757662568029142456405492735376505210260325952916878626099209534259339409870454121588552978157032690040133714705415286675558353496492915694189178446699687899703787468674456300577397999471612458261862140303241429300517385344268344385723263674677924098696196596920467500722013414309075582220136878634601333459925986392080 * ((thetaZ g113_0) * e6NZ 113)) + C 35961448397319661351083149481503552770304736504755509280499150379616771936938162315384202564204842432841658443793491485621644660492475616680639066133439093398366161157077695625967270413448778365762179745526383467179436989338212693341713977488337099113003863358374360951459710527433657313108550202684184372471476892449926014372942790037097213619100230641063705789109196996730036919758518337381229740067097808953019564956764635375178559511486871793762488 * (((thetaZ g113_0) * thetaZ g113_0) * e4Z)) + C 458952409175410451354753442648164970889254933215783819096383626943736875798866626614297784824874999582704876850857197734992056936567449102990621384606442848111722949486399552833003877945003848876672954608950817076138536493198161264699499844103960684774757041492818853603276512970874538466851950510586558698562434614312076222650691656884250713284933412786180528119338396727725275639294886644917710346823092851735842864931786194771005635117024216934876301112 * (((thetaZ g113_0) * thetaZ g113_0) * e4NZ 113)) + C 23706284024888222317585193989471715726920223072657986417926401791590664908904146224118562842965992275659426895019125634250619068197399979651061463289323202084063385129701917862992100474020936888550293145018364688545006912904598342040763835799018697643376956831665032083285104596573945962505825983078289757998984681625291501200814199926427069787090942172679918705194526009256323809289191908962540026337333681235070042178291683838280808229013305608723329360 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0)) + C 5004029275911592793363871368590867890530888572918932532916669507908404119506393352263807949971674998199911129864186454624639809047692724197976318776028336286413224438473621516575370786364901359319525539479124106493617202027920542209980326628194256310318126755366779068737977451432406386197407252872669818190533305063419575224758418388819764650854565308273407004518714544649805618559422011847889695609365784863123939630380047931126488283855428937803609520 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1)) + C 14487781404921734221462277057595399677567628812993438063240378194001436221305205680443658732223147294780133387877185931532774598647315772639275376589493751354988531617598021786230184639425454145994843769118282099870712912341283336168647672022339744787975619696487629713089802637954142415951662580596716689828019203446795989133963386413492965120166431221486769461036647685092914313448583941364089687881302938252102174489938463463463094671188168462184804800 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2)) + C 38005814932083320832385972348278229959392929701997066652380323993535310431876558169663531128520841838411697404851693532156396418096834537170777356878542563638084594905306428526187005046578876503852214371734288461050526324942438152768636978270722929169100757764695976687885910452059745644819282807968737164310991891241650640209603638832790054165375720071598880512880787640188110655212464157341265378189892644520041977823791482915437753713273497729827679200 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4)) + C 53593331171280432069115427419713783004413250433785130737461618203293080765732504321709606330749953561717996817766330414051687095619610264824405740492265573139898168600993382242583562620481015850081437296233071549003840201124471841489933552784487390852537106061571055210301524457327355945006600063547064147081356748845711812715001613875076167307920916347116059987437524058317936498631414404663813157369637425009330404757340194558482450184119916906173722720 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_5)) + C (-15058062557251286391036762322574003699026512871995635376735793907262392245924565510603402239549767980022911536148601307427142189887956863742809712092697055209320347532679914467980408710881170213166619023260878808295084272903787675543651573337543160416466360267722038371715713773085944238655665054949616965446805095308500721864036367962847164640387189447162746801134693231067517253107323481093372518091324819974005088449732251124581789803575116962129540480) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_7)) + C (-45763255246962514718322236812177562888734980286973823521225533432284757277215957281858985724736719506100380672345765534362093613413051609870589937011280363161229712287079294636772516474568296922952043167460840182402464943114513035691555274590989128609103266105627944827828403353855932920468220644117740922918336639246316480194181869088159396871765176542294745844884450964630344074844656706511624786208393611213306174436422052497074365905968956355324028640) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_8)) + C (-23683419234338424612682587773954433888819278502801305531223546315925322885496966748002503124526227281507977523335682809790458113411747485663363887425567390394638698688736465912718471410058165666063530494220395795322408603199332543311314105123945454189606638790772253636872679374011261562812072488992651683799768610679058995465493352187702302416492561030441436696016345403276085952287133065244683160748968545187712306284532654871046030835914018724318080) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_10)) + C 233801875209147170319225384287622570358835585382366552819854322517715367278728035113164481180908076766891481594625046870282608923596308403774082040231158854292541744120327144317269429638443040719932144040209305494216598598097017323306945146121063226932562968256738223252285306298447208187022033580320525727364508167354074616794669022410730104199390328644221411556822142036192552042767278832105021217648043048145446645830276374177179630163020423209276160 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_11)) + C 40416330852157316346712530901990943879011183118785993850194139876114099404420256120288512237421858012710088708246545951559687559720104851822261177123004567319842011394902293575614277208233233905045422229865489245256902015541091566445971145298088937154469145023071772149449030456633125126664455862591197943922945083689176738103294422414636196333219186768496357399178659864263840346417702367713584440647076525420033053910487776838641254410641238686814080 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_12)) + C 69065528301036199378554595599395626414194524029778752106030455596075361482792043667791973866290946019760066433937184030271254049522570887293240990322066867371624799855313512996976023917731567126883809988802657327564816749095701108827187559316209673710811999414549977326583980342151556289684440048462002111109142796668160035844418539464027638625680414090121970242062295169854153246751850260110283782497457544601850495864667927513815202921466755720825986240 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1)) + C 85426563018365854861338512813781162564339451898320019050041384955868680951011590165618202804083163183211952488583534568107677187264820451000134436386095285390522837307304329486634452618559924828283620777965606908045547193238543501844757616330133626792186813604348362135263830846067619066851477996997594845044119624317397614443773880195232416125321333222068007970721638036226265782417942849792077055021863208215993888952550993034753291721032390444254318400 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2)) + C (-35003167110088803272978560582261436506850958244428931085300326492575409181075085335831810223706856524974284454120028999980754120157167048223845969895008193517034224101046145198339340870062474320897482035525326883088032381224862579290412607754481020783840778277915593609751496100397409698271003965383605498750498472235478899124698692527466189719946926003322930438950894818096501316034209073449698803463194385332836962435019304615338252508665899535960112800) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_4)) + C (-101806265446551603650536681408392131242681239145312555749652072690389749480992645256377876360530581819439361357592073848672101545138373972362319147939014828240650639622606471437176518796630804558393166392486731466613912064914905404112365438245971300621757430808880669810956898373928558809808618686977302942369429855025794187988270925141740291486379319060887993106999600805356850902252564460165925114759669603673260333769551517832780340814899012792771772640) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_5)) + C 35197723211270090378622376315555676128900118534296751151069799538722800627974849982466052530440043684724709238490665148503778808927712917967591650750868659318068935384372629792354521501294160684074674057971713419884763583870834406716549730258612440370717410689334326250730014668781730205524860977460312317807315270028636215329225413469843417818138358636274880294262119176285495325225644388866635571939161975353754606980158390855617156090699596120634879360 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_7)) + C (-131060603032556152900389964172603286355080613578214212820477677192600212504934339125933135808131364298023654343877115344296405577359972777270280637743378469642846091030086703532253967222005558550529781539055291740301712393741736363686213609048453032631456318065881136144210265436687169886583639602110166290185005580744235600026265645070181809579215365105570205375544349987755124375404691883488144448210801520177977806063607295803625193894633270927983688160) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_8)) + C 540456685561244776129753039037191658338259642943696754223324600831442180254590044021568912691921200499817417993139902082706123572911568119603397259018686854744031214342581068268734852623677227013814175854185825066990024160808567420361165407720903411678874552266330298750992371128127220353699617222314939829754469889961530515054970632089210244965395047419400358646725536531697019521061145256225325089136247351644631774528796999424573372174718010191129600 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_10)) + C (-359689428563551087704600338269913353508578799543724840145213497720345753353986634209661248897898096560745134056456627871661965996995971194355029179044868893429248316800345299358512537963174069996226641927044615415856769852460607892943544694914985278663232486830684366595368471739131553144801597190539912722352964223519131002866247499954380113309194274397813303967167253098031401160412145917851218240871507446802697656354389616371528075746113081459861120) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_11)) + C 253050647488778931536527292130758986286927385692409547114290594322883141554436972223632773577011589967892378171019252111535107879743131939484027594068588794722312443081294087374013947963620081593208033238634859636405589196058312851601141522124887705268792933633706801484131661232917989790633583759475481040303622849447461647969678279682166237011232083724601580721128252363426708552652544648392887659738309596875785305280561049256484646085858708269130240 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_12)) + C (-113920199027974361001876933950985419147034685063194538734767926874904133875434535689914928650898514623742236630115413975971413466630695156229008101688547913085153194936551588551268095242269840088991464175558292553570265747043180840581129196785729107161796768089079063848252917927842364314232167504740756989021610428345821332253858036813357909238827667314865156937658866769915742535786841693157879492861195831371439310436038595502306555397481947367901611040) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_2)) + C (-149667708923601650992391893620457079803656143262495451630380816058964043263268330290174409545583263558666383709530267013143126169955180616513251636679690035528122290854666817620510975290661141784451310663993793929570341973664155577030456649187408543065505774097949193898338612984893740751962660625749184906477978434533246411916783460137563593555205378160731014521673494641318659596053419179831314892395072111589995590741118369131839887319261656237918501120) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_4)) + C (-193622950575911778815050089739072273968167466760251076313750968336040539219834783765883313224684328820593626799757713102601865780256235478372232989560700022901742171904455422952751891513464884817237163550408720582743366239037093897559831009731237488199252644588452554723437257875500836745928198212856684461679749485965581887061830981192869718428062700005227890506927556677652909476751951140956599504094782267988676865248951192614639167689403956244727030080) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_5)) + C 36352318803297172442643924155481963426389268533097753375881069541738104237280775350649128311799447403865326047166469298561692897723895733599066251647500400110000922588489605669749587838256799601699690127070300547963557115024360431956283436282634064877510825541984237510412933164995610441222086624501803880364865468688210856896490574213993636815875843394465206750329276361844446239653557387787586249592908992805781478697192416254757248315968245913626240 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_10)) + C (-584448799334210597448471300384889259862587040039974816332548091010238275396361956592199243255526491142380022218219289672785514421915419956426515443638872160211473670386424696729352649731211508709311748019989623950337338193073272670482778790732730777735073429850254782500471365907180418887229015591969096336754000583093560556828980674208436979632096554122750747259367528447971919422678350225203315590207463753185837155193470456445895563985793616734701440) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_11)) + C 275536573279630360078706412188314413623844440781797482560753914730787091250000671140434260256345402388297029999472199807122851144027707669871907316515879125803631003431878720535726693904008316693999325870158421635415052063399420298368028622277065036803705927296716822117766257383489134569565858803311924984500403412864015030659691707224163530110281187723821507063096120748067139363378329407781640735582781654266477700008763850674354854906920287823226240 * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_12)) + C (-679692387674448827010860412754301480653375931786887729374961796452980082140886172188418732255768950391194273147666704597172729677091014997255973802989980328548385633204645184911439228659597597205460673753964336558438659045643529246507178501725096395414512753051826456321700392127054964513085440794346757294087715357991010302431147245471307959088696511996806078564278783612439472273747570255461677616819070790726851576677916836053185731753858960850887680) * ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4) * thetaZ g113_10)) + C (-417355686350862835562281840729654135932293560952291736711719060963920695635187201633242428935612068393838999913336434777508327951498213753297335233532170118189026801861375374932358478176066327721954754412061548336879671698007922701356401377678962347828462627372678069145409740095640971195497849944682526765354191217730280955179865136819216618415035972926637288172394564688774653394524674991821294075596881813242649971533118684380816614710868812363672) * (((thetaZ g113_0) * thetaZ g113_1) * e4Z)) + C (-4107199666721996541443048896641128361339499040257212804395969179683331400290578802645958177446252122783207596183525085668522171837292016800351463779807034325165191031108427789918915367409456887043622827803059785718214287201520779839776938441046909736920369563265365098467118161561743891165687992397018397486093389792639810196680269621073481739977991002028196172376509738447634196769898225608312282493887608541508668864389406970375911920913954188599060088) * (((thetaZ g113_0) * thetaZ g113_1) * e4NZ 113)) + C 1697684404809526371999201340054524446932000850788628032322018682236052153181850744073617127293867024352204835990787832580900810938294586218181699688332170103614553235645539950574061166069068926745125714221385262002819252765179649861194452829242698139344142994296255038489381496261688759644921393790764126521792277126487287814638051919929476057603809144635001940560123560148438293402717745298364198826493005815712680427785763768044890292473758639495172800 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1)) + C 363802463139783949353274300949561449086051938558643350979932481224493645769998087427588710734841270673467534254682324707264194377829710557558642164740634058125243770866184174835023951890011967215221579162174816086992272372127945639965272958004806519837495114281880561176504473958516448832446909370735481740217065324240752534015267162315997758903348668587959364249954848141647215123712351741241489665325010586160274580128649906892834456800952291860732160 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2)) + C (-1589156335030610235359808233274605482166784867279974144097550249034611515555206298398031742853882234242876559780457115385444719953624408368502716822357506768652125841571144246505386789539308433854670525633163233855928620894947925977209884564684123590685005529528358670439924927199251245078396366406359728789317307944008290512785272415695401732910316475300973147312348450696758385541701777253597618680960377585049895179546922802807418786950480304975086400) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_4)) + C (-1166078536269002378300628010018060810101826245387501838991623131453948909436134149256442905538158637843016140541349890892777361708957749942705335880160588069963278682712926775875682654465680643730361447091672008527240426465662302698989553569186409281415808746653955481228483065316045961710031826973128463970533001366338095604463204706133766402360936265750242841384856192691625876953378739110458421481716894088599551633082402145534768538510656619933472640) * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_5)) + C 190730928273114135990000380734736214846314197749570563662149391179376239140935680025548565479841229679342644818933384224683637461652275468711844530974939959487389166847246255262134120528944799700714195779882501053634637785782034580375185490091407404402680957814323068011302641969992754452011446949438866181061635850687846741813922482010241693100305260595074836332293215337262980042818076677107259778125652483255333299289370652425585686410627678545665600 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_7)) + C 1476503635400938074720782681579537024735226330564960039299288639442465022564223575483273850798163767676936841113563256357542324346341180091414478220178357832220869565785356115610926712425747921299368197844902472674565554945883611377847158293689758563572847344337478533997850661063603943323470687362540997787174575497509255455838777125411006619790744969616024830288004151431398624983979001506009715714274993544088379080372198708393747820162553954000297600 * ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_8)
def Part113Z : ℤ⟦X⟧ := ((((((((((((((((((((((((((((C 11250267909 * e4NZ 113) + C 1264131 * e4Z) + C 881763295 * (thetaZ g113_0 * thetaZ g113_0)) + C 1484396250 * (thetaZ g113_0 * thetaZ g113_1)) + C 2697502326 * (thetaZ g113_0 * thetaZ g113_2)) + C 1716115293 * (thetaZ g113_0 * thetaZ g113_4)) + C 2488665331 * (thetaZ g113_0 * thetaZ g113_5)) + C (-1399009947) * (thetaZ g113_0 * thetaZ g113_7)) + C (-975002533) * (thetaZ g113_0 * thetaZ g113_8)) + C 1327554623 * (thetaZ g113_0 * thetaZ g113_13)) + C (-539847782) * (thetaZ g113_0 * thetaZ g113_14)) + C (-865699893) * (thetaZ g113_0 * thetaZ g113_15)) + C 2745079620 * (thetaZ g113_1 * thetaZ g113_1)) + C 949055925 * (thetaZ g113_1 * thetaZ g113_2)) + C (-2597967971) * (thetaZ g113_1 * thetaZ g113_4)) + C (-3107093539) * (thetaZ g113_1 * thetaZ g113_5)) + C 152244787 * (thetaZ g113_1 * thetaZ g113_7)) + C (-3366431929) * (thetaZ g113_1 * thetaZ g113_8)) + C (-2205806443) * (thetaZ g113_1 * thetaZ g113_13)) + C (-1009108532) * (thetaZ g113_1 * thetaZ g113_14)) + C 2469269220 * (thetaZ g113_1 * thetaZ g113_15)) + C (-5833824106) * (thetaZ g113_2 * thetaZ g113_2)) + C (-7557256036) * (thetaZ g113_2 * thetaZ g113_4)) + C (-6636457908) * (thetaZ g113_2 * thetaZ g113_5)) + C (-210496965) * (thetaZ g113_2 * thetaZ g113_13)) + C (-1064538761) * (thetaZ g113_2 * thetaZ g113_14)) + C 2912877049 * (thetaZ g113_2 * thetaZ g113_15)) + C 2724304457 * (thetaZ g113_4 * thetaZ g113_13)) + C (-1322855631) * (thetaZ g113_4 * thetaZ g113_14)
def Part113MF : ModularForm (Γ0N 113) 4 := F113_fd.dual

private theorem qExp_fd_add {k : ℕ} (A B : FrickeDualMF 113 k) :
    qExpansion 1 (A.add B).form = qExpansion 1 A.form + qExpansion 1 B.form := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero A.form one_pos (one_mem_strictPeriods_Gamma0_map 113)
  have hB := ModularFormClass.analyticAt_cuspFunction_zero B.form one_pos (one_mem_strictPeriods_Gamma0_map 113)
  exact UpperHalfPlane.qExpansion_add hA hB

private theorem qExp_fd_smul {k : ℕ} (c : ℚ) (A : FrickeDualMF 113 k) :
    qExpansion 1 (FrickeDualMF.smul c A).form = (c : ℂ) • qExpansion 1 A.form := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero A.form one_pos (one_mem_strictPeriods_Gamma0_map 113)
  exact UpperHalfPlane.qExpansion_smul hA (c : ℂ)

private theorem qExp_thFD_113 (c : EvenQuatGram 113) :
    qExpansion 1 (FrickeDualMF.thetaOfEvenQuat c).form = PowerSeries.map (Int.castRingHom ℂ) (thetaZ c) :=
  (map_thetaZ c).symm

private theorem qExp_E4FD_113 : qExpansion 1 (FrickeDualMF.E4 113).form = PowerSeries.map (Int.castRingHom ℂ) e4Z :=
  (map_e4Z 113).symm
private theorem qExp_E4NFD_113 : qExpansion 1 (FrickeDualMF.E4N 113).form = PowerSeries.map (Int.castRingHom ℂ) (e4NZ 113) :=
  (map_e4NZ 113).symm
private theorem qExp_E6FD_113 : qExpansion 1 (FrickeDualMF.E6 113).form = PowerSeries.map (Int.castRingHom ℂ) e6Z :=
  (map_e6Z 113).symm
private theorem qExp_E6NFD_113 : qExpansion 1 (FrickeDualMF.E6N 113).form = PowerSeries.map (Int.castRingHom ℂ) (e6NZ 113) :=
  (map_e6NZ 113).symm

theorem map_U113Z : PowerSeries.map (Int.castRingHom ℂ) U113Z = qExpansion 1 U113_int_fd.form := by
  rw [U113Z, U113_int_fd]
  simp only [qExp_fd_add, qExp_fd_smul, FrickeDualMF.mul, ModularForm.qExpansion_mcast, qExpansion_mul', thFD_113_0, thFD_113_1, thFD_113_2, thFD_113_4, thFD_113_5, thFD_113_7, thFD_113_8, thFD_113_10, thFD_113_11, thFD_113_12, qExp_thFD_113, qExp_E4FD_113, qExp_E4NFD_113, qExp_E6FD_113, qExp_E6NFD_113, map_add, map_mul, map_C, smul_eq_C_mul]
  simp

theorem map_V113Z : PowerSeries.map (Int.castRingHom ℂ) V113Z = qExpansion 1 V113_int_fd.form := by
  rw [V113Z, V113_int_fd]
  simp only [qExp_fd_add, qExp_fd_smul, FrickeDualMF.mul, ModularForm.qExpansion_mcast, qExpansion_mul', thFD_113_0, thFD_113_1, thFD_113_2, thFD_113_4, thFD_113_5, thFD_113_7, thFD_113_8, thFD_113_10, thFD_113_11, thFD_113_12, qExp_thFD_113, qExp_E4FD_113, qExp_E4NFD_113, qExp_E6FD_113, qExp_E6NFD_113, map_add, map_mul, map_C, smul_eq_C_mul]
  simp

theorem map_Part113Z : PowerSeries.map (Int.castRingHom ℂ) Part113Z = qExpansion 1 Part113MF := by
  have hform : Part113MF = (((((((((((((((((((((((((((((11250267909 : ℂ) • e4NForm 113) + (1264131 : ℂ) • e4Form 113) + (881763295 : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_0.thetaForm)) + (1484396250 : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_1.thetaForm)) + (2697502326 : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_2.thetaForm)) + (1716115293 : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_4.thetaForm)) + (2488665331 : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_5.thetaForm)) + ((-1399009947) : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_7.thetaForm)) + ((-975002533) : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_8.thetaForm)) + (1327554623 : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_13.thetaForm)) + ((-539847782) : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_14.thetaForm)) + ((-865699893) : ℂ) • ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_15.thetaForm)) + (2745079620 : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_1.thetaForm)) + (949055925 : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_2.thetaForm)) + ((-2597967971) : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_4.thetaForm)) + ((-3107093539) : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_5.thetaForm)) + (152244787 : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_7.thetaForm)) + ((-3366431929) : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_8.thetaForm)) + ((-2205806443) : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_13.thetaForm)) + ((-1009108532) : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_14.thetaForm)) + (2469269220 : ℂ) • ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_15.thetaForm)) + ((-5833824106) : ℂ) • ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_2.thetaForm)) + ((-7557256036) : ℂ) • ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_4.thetaForm)) + ((-6636457908) : ℂ) • ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_5.thetaForm)) + ((-210496965) : ℂ) • ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_13.thetaForm)) + ((-1064538761) : ℂ) • ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_14.thetaForm)) + (2912877049 : ℂ) • ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_15.thetaForm)) + (2724304457 : ℂ) • ModularForm.mcast (by norm_num) (g113_4.thetaForm.mul g113_13.thetaForm)) + ((-1322855631) : ℂ) • ModularForm.mcast (by norm_num) (g113_4.thetaForm.mul g113_14.thetaForm) := by
    ext τ
    simp only [Part113MF, F113_fd, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.mul,
      FrickeDualMF.E4, FrickeDualMF.E4N, FrickeDualMF.thetaOfEvenQuat,
      thFD_113_0, thFD_113_1, thFD_113_2, thFD_113_4, thFD_113_5, thFD_113_7, thFD_113_8, thFD_113_10, thFD_113_11, thFD_113_12,
      dual_thetaForm_113_0, dual_thetaForm_113_1, dual_thetaForm_113_2, dual_thetaForm_113_4, dual_thetaForm_113_5, dual_thetaForm_113_7, dual_thetaForm_113_8, dual_thetaForm_113_10, dual_thetaForm_113_11, dual_thetaForm_113_12,
      FunLike.coe_add, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,
      Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    push_cast; ring
  rw [hform, Part113Z, qExpansion_eq_qExpansionAt]
  simp only [map_add, map_mul, map_C, map_smul, ModularForm.qExpansion_mcast, qExpansion_mul',
    map_thetaZ, map_e4Z 113, map_e4NZ 113, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

/-! ## 2. Lift `Bezout_Raw` Kronecker certificate and apply Sturm's theorem in `M₁₂` -/

private theorem agree_thB_113 {k : ℕ} (hk : k < 16) :
    AgreeTo 114 (thetaZ (lat113 k)) (zN (shB_113 k)) := fun n hn ↦ by
  have htake (l : List ℕ) : zN (l.take 115) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 115)]
  simpa [shB_113, htake] using agree113_sturm k hk n (by omega)

private theorem cert_thB_113 {k : ℕ} (hk : k < 16) :
    Cert BBb_113 114 (thetaZ (lat113 k)) (Eb_113 k) (Mb_113 k) :=
  cert_of_agree_pure BBb_113 (agree_thB_113 hk) (length_shB_113 k hk)

private theorem cert_e4B_113 : Cert BBb_113 114 (e4Z) Ee4b_113 Me4b_113 :=
  cert_of_agree_zT_pure BBb_113 (fun n hn ↦ by
    have htake : zT (e4Tab113.take 115) n = zT e4Tab113 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 115)]
    simpa [e4B_113, htake] using agreeZ_e4_113 n (by omega)) length_e4B_113

private theorem cert_e4NB_113 : Cert BBb_113 114 (e4NZ 113) Ee4Nb_113 Me4Nb_113 :=
  cert_of_agree_zT_pure BBb_113 (fun n hn ↦ by
    have htake : zT (e4NTab113.take 115) n = zT e4NTab113 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 115)]
    simpa [e4NB_113, htake] using agreeZ_e4N_113 n (by omega)) length_e4NB_113

private theorem cert_e6B_113 : Cert BBb_113 114 (e6Z) Ee6b_113 Me6b_113 :=
  cert_of_agree_zT_pure BBb_113 (fun n hn ↦ by
    have htake : zT (e6Tab113.take 115) n = zT e6Tab113 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 115)]
    simpa [e6B_113, htake] using agreeZ_e6_113 n (by omega)) length_e6B_113

private theorem cert_e6NB_113 : Cert BBb_113 114 (e6NZ 113) Ee6Nb_113 Me6Nb_113 :=
  cert_of_agree_zT_pure BBb_113 (fun n hn ↦ by
    have htake : zT (e6NTab113.take 115) n = zT e6NTab113 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 115)]
    simpa [e6NB_113, htake] using agreeZ_e6N_113 n (by omega)) length_e6NB_113

private theorem cert_pentB_113 : Cert BBb_113 114 (PowerSeries.pentagonalSeries ℤ) Epentb_113 Mpentb_113 :=
  cert_of_agree_zT_pure BBb_113 (fun n hn ↦ by
    have htake : zT (pentTab113.take 115) n = zT pentTab113 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 115)]
    simpa [pentB_113, htake] using agreeZ_pent113 n (by omega)) length_pentB_113

private theorem cert_pentNB_113 : Cert BBb_113 114 (PowerSeries.expand 113 (by norm_num) (PowerSeries.pentagonalSeries ℤ)) EpentNb_113 MpentNb_113 :=
  cert_of_agree_zT_pure BBb_113 (fun n hn ↦ by
    have htake : zT (pentNTab113.take 115) n = zT pentNTab113 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 115)]
    simpa [pentNB_113, htake] using agreeZ_pentN113 n (by omega)) length_pentNB_113

private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C c * f) (c * e) (c * m) := by
  simpa only [abs_of_nonneg hc] using h.C_mul c

private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by
  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)

private theorem cert_Umon_113_0 : Cert BBb_113 114 ((thetaZ g113_0) * e6Z) eUmon_113_0 mUmon_113_0 :=
  cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) cert_e6B_113
private theorem cert_Umon_113_1 : Cert BBb_113 114 ((thetaZ g113_0) * e6NZ 113) eUmon_113_1 mUmon_113_1 :=
  cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) cert_e6NB_113
private theorem cert_Umon_113_2 : Cert BBb_113 114 (((thetaZ g113_0) * thetaZ g113_0) * e4Z) eUmon_113_2 mUmon_113_2 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) cert_e4B_113
private theorem cert_Umon_113_3 : Cert BBb_113 114 (((thetaZ g113_0) * thetaZ g113_0) * e4NZ 113) eUmon_113_3 mUmon_113_3 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) cert_e4NB_113
private theorem cert_Umon_113_4 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) eUmon_113_4 mUmon_113_4 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))
private theorem cert_Umon_113_5 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) eUmon_113_5 mUmon_113_5 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))
private theorem cert_Umon_113_6 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) eUmon_113_6 mUmon_113_6 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 2) (by decide))
private theorem cert_Umon_113_7 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4) eUmon_113_7 mUmon_113_7 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 4) (by decide))
private theorem cert_Umon_113_8 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_5) eUmon_113_8 mUmon_113_8 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 5) (by decide))
private theorem cert_Umon_113_9 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_7) eUmon_113_9 mUmon_113_9 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 7) (by decide))
private theorem cert_Umon_113_10 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_8) eUmon_113_10 mUmon_113_10 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 8) (by decide))
private theorem cert_Umon_113_11 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_10) eUmon_113_11 mUmon_113_11 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_12 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_11) eUmon_113_12 mUmon_113_12 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_13 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_12) eUmon_113_13 mUmon_113_13 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 12) (by decide))
private theorem cert_Umon_113_14 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) eUmon_113_14 mUmon_113_14 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))
private theorem cert_Umon_113_15 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) eUmon_113_15 mUmon_113_15 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))
private theorem cert_Umon_113_16 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_4) eUmon_113_16 mUmon_113_16 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 4) (by decide))
private theorem cert_Umon_113_17 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_5) eUmon_113_17 mUmon_113_17 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 5) (by decide))
private theorem cert_Umon_113_18 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_7) eUmon_113_18 mUmon_113_18 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 7) (by decide))
private theorem cert_Umon_113_19 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_8) eUmon_113_19 mUmon_113_19 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 8) (by decide))
private theorem cert_Umon_113_20 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_10) eUmon_113_20 mUmon_113_20 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_21 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_11) eUmon_113_21 mUmon_113_21 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_22 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_12) eUmon_113_22 mUmon_113_22 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 12) (by decide))
private theorem cert_Umon_113_23 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_2) eUmon_113_23 mUmon_113_23 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 2) (by decide))
private theorem cert_Umon_113_24 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_4) eUmon_113_24 mUmon_113_24 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 4) (by decide))
private theorem cert_Umon_113_25 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_5) eUmon_113_25 mUmon_113_25 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 5) (by decide))
private theorem cert_Umon_113_26 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_10) eUmon_113_26 mUmon_113_26 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_27 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_11) eUmon_113_27 mUmon_113_27 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_28 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_2) * thetaZ g113_12) eUmon_113_28 mUmon_113_28 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 12) (by decide))
private theorem cert_Umon_113_29 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4) * thetaZ g113_10) eUmon_113_29 mUmon_113_29 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 4) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_30 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_0) * thetaZ g113_4) * thetaZ g113_11) eUmon_113_30 mUmon_113_30 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 4) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_31 : Cert BBb_113 114 (((thetaZ g113_0) * thetaZ g113_1) * e4Z) eUmon_113_31 mUmon_113_31 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) cert_e4B_113
private theorem cert_Umon_113_32 : Cert BBb_113 114 (((thetaZ g113_0) * thetaZ g113_1) * e4NZ 113) eUmon_113_32 mUmon_113_32 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) cert_e4NB_113
private theorem cert_Umon_113_33 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) eUmon_113_33 mUmon_113_33 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))
private theorem cert_Umon_113_34 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) eUmon_113_34 mUmon_113_34 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))
private theorem cert_Umon_113_35 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_4) eUmon_113_35 mUmon_113_35 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 4) (by decide))
private theorem cert_Umon_113_36 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_5) eUmon_113_36 mUmon_113_36 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 5) (by decide))
private theorem cert_Umon_113_37 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_7) eUmon_113_37 mUmon_113_37 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 7) (by decide))
private theorem cert_Umon_113_38 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_8) eUmon_113_38 mUmon_113_38 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 8) (by decide))
private theorem cert_Umon_113_39 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_10) eUmon_113_39 mUmon_113_39 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_40 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_11) eUmon_113_40 mUmon_113_40 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_41 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_12) eUmon_113_41 mUmon_113_41 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 12) (by decide))
private theorem cert_Umon_113_42 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_2) eUmon_113_42 mUmon_113_42 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 2) (by decide))
private theorem cert_Umon_113_43 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_10) eUmon_113_43 mUmon_113_43 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_44 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_11) eUmon_113_44 mUmon_113_44 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_45 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_12) eUmon_113_45 mUmon_113_45 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 12) (by decide))
private theorem cert_Umon_113_46 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_4) * thetaZ g113_10) eUmon_113_46 mUmon_113_46 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 4) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_47 : Cert BBb_113 114 ((((thetaZ g113_0) * thetaZ g113_1) * thetaZ g113_4) * thetaZ g113_11) eUmon_113_47 mUmon_113_47 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 0) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 4) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_48 : Cert BBb_113 114 ((thetaZ g113_1) * e6Z) eUmon_113_48 mUmon_113_48 :=
  cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) cert_e6B_113
private theorem cert_Umon_113_49 : Cert BBb_113 114 ((thetaZ g113_1) * e6NZ 113) eUmon_113_49 mUmon_113_49 :=
  cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) cert_e6NB_113
private theorem cert_Umon_113_50 : Cert BBb_113 114 (((thetaZ g113_1) * thetaZ g113_1) * e4Z) eUmon_113_50 mUmon_113_50 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) cert_e4B_113
private theorem cert_Umon_113_51 : Cert BBb_113 114 (((thetaZ g113_1) * thetaZ g113_1) * e4NZ 113) eUmon_113_51 mUmon_113_51 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) cert_e4NB_113
private theorem cert_Umon_113_52 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) eUmon_113_52 mUmon_113_52 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))
private theorem cert_Umon_113_53 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) eUmon_113_53 mUmon_113_53 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))
private theorem cert_Umon_113_54 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_4) eUmon_113_54 mUmon_113_54 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 4) (by decide))
private theorem cert_Umon_113_55 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_5) eUmon_113_55 mUmon_113_55 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 5) (by decide))
private theorem cert_Umon_113_56 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_7) eUmon_113_56 mUmon_113_56 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 7) (by decide))
private theorem cert_Umon_113_57 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_8) eUmon_113_57 mUmon_113_57 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 8) (by decide))
private theorem cert_Umon_113_58 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_10) eUmon_113_58 mUmon_113_58 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_59 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_11) eUmon_113_59 mUmon_113_59 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_60 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_12) eUmon_113_60 mUmon_113_60 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 12) (by decide))
private theorem cert_Umon_113_61 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_2) eUmon_113_61 mUmon_113_61 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 2) (by decide))
private theorem cert_Umon_113_62 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_10) eUmon_113_62 mUmon_113_62 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_63 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_11) eUmon_113_63 mUmon_113_63 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 11) (by decide))
private theorem cert_Umon_113_64 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_2) * thetaZ g113_12) eUmon_113_64 mUmon_113_64 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 2) (by decide))) (cert_thB_113 (k := 12) (by decide))
private theorem cert_Umon_113_65 : Cert BBb_113 114 ((((thetaZ g113_1) * thetaZ g113_1) * thetaZ g113_4) * thetaZ g113_10) eUmon_113_65 mUmon_113_65 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 1) (by decide))) (cert_thB_113 (k := 4) (by decide))) (cert_thB_113 (k := 10) (by decide))
private theorem cert_Umon_113_66 : Cert BBb_113 114 ((e4Z) * e4Z) eUmon_113_66 mUmon_113_66 :=
  cert_mul_modP (cert_e4B_113) cert_e4B_113
private theorem cert_Umon_113_67 : Cert BBb_113 114 ((e4Z) * e4NZ 113) eUmon_113_67 mUmon_113_67 :=
  cert_mul_modP (cert_e4B_113) cert_e4NB_113

private theorem cert_Bez_113 : Cert BBb_113 114 ((U113Z * F113 + V113Z * Part113Z) - C 3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 * etaSymZ 113) eBez_113 mBez_113 := by
  have hU : Cert BBb_113 114 U113Z eUb_113 mUb_113 := cert_mod_eq (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((cert_cmul_pos (cert_Umon_113_0) 13176226668315879352960861888147112629502882665603368088463416265658857052723056674453067552862584872316842903746060149288480096854581480518398081570698287475091122658907792908882957882474073458547594426421106513085759339916215611441421873246685860144939580826786245429664631502341080842154871279919565530072135591320061123438112621396085215157528077816786096955294298206201381578356967320797945416190314015913309066639087765573261169753091689607541063700 (Int.natCast_nonneg 13176226668315879352960861888147112629502882665603368088463416265658857052723056674453067552862584872316842903746060149288480096854581480518398081570698287475091122658907792908882957882474073458547594426421106513085759339916215611441421873246685860144939580826786245429664631502341080842154871279919565530072135591320061123438112621396085215157528077816786096955294298206201381578356967320797945416190314015913309066639087765573261169753091689607541063700))).add (cert_cmul_neg (cert_Umon_113_1) 363776685688072165173332835009270653752378546561246291082639125784924226597772023704181478008387310656631253206188703720476813711405871742613895410964088605349754453351950583882289884072760281638202535924389323918066975136868123756040401172136144006099019465135863239899798505551484653818094931781032563048824494862407904616733792366577015029976846305468140873889030042699622450130889752323482482170054241597074905171486600612165686172909839614919375434077988660 (Int.natCast_nonneg 363776685688072165173332835009270653752378546561246291082639125784924226597772023704181478008387310656631253206188703720476813711405871742613895410964088605349754453351950583882289884072760281638202535924389323918066975136868123756040401172136144006099019465135863239899798505551484653818094931781032563048824494862407904616733792366577015029976846305468140873889030042699622450130889752323482482170054241597074905171486600612165686172909839614919375434077988660))).add (cert_cmul_pos (cert_Umon_113_2) 21496771912637096850436999649342245968350278172869318824196636844737664665255174223354736327147975726677498914637962202777475980766997554029157034744473609190524508670092851540836829412767746904798505336391577208287931083202216684323587998846455778709318157998337601366739882484191892647995206639936267228770021522466492738547331012610169355439744498784649531097852517544533230152219750484648783951080927801451480133194518717836215856169858936990655607493574 (Int.natCast_nonneg 21496771912637096850436999649342245968350278172869318824196636844737664665255174223354736327147975726677498914637962202777475980766997554029157034744473609190524508670092851540836829412767746904798505336391577208287931083202216684323587998846455778709318157998337601366739882484191892647995206639936267228770021522466492738547331012610169355439744498784649531097852517544533230152219750484648783951080927801451480133194518717836215856169858936990655607493574))).add (cert_cmul_pos (cert_Umon_113_3) 411055046834759343082642643299309261202047989279013616486838289090068987931050503891847917387531568824322718687315926059269065134718601751784218779682267812122392008866547219896013407289060379027365820959666212168490995869672160749982934666933386641819573444133193532411731027728624737525893933598828559071442807957836958081993425449647700977406527274256537785182616654852721968052230894386635708171590933766092652472841124089846236566307639592388167439784719346 (Int.natCast_nonneg 411055046834759343082642643299309261202047989279013616486838289090068987931050503891847917387531568824322718687315926059269065134718601751784218779682267812122392008866547219896013407289060379027365820959666212168490995869672160749982934666933386641819573444133193532411731027728624737525893933598828559071442807957836958081993425449647700977406527274256537785182616654852721968052230894386635708171590933766092652472841124089846236566307639592388167439784719346))).add (cert_cmul_pos (cert_Umon_113_4) 34821608976698153168687638925337926175475860367876479692777874315795860784054403497207503391083453461185742445499199161930522062113670005331018567679355124977933372057399965016211095711638556340997728193293490333676853553107044923738411545902005391160799527183731658305678084964079643144267023873311384387851599143032665663585299839079976011205448128092883773097241000192495028250601283649702904325077540322586735818545121000963339396488407821308943517433560000 (Int.natCast_nonneg 34821608976698153168687638925337926175475860367876479692777874315795860784054403497207503391083453461185742445499199161930522062113670005331018567679355124977933372057399965016211095711638556340997728193293490333676853553107044923738411545902005391160799527183731658305678084964079643144267023873311384387851599143032665663585299839079976011205448128092883773097241000192495028250601283649702904325077540322586735818545121000963339396488407821308943517433560000))).add (cert_cmul_pos (cert_Umon_113_5) 46943014712448552477933264840584162944620388415153359135015994493180192217729874881812736074409643754654614675935018573298418789383098471686028461459383839078011952386434632733204194120677809177915462598433600121125686243936069007636877992681399293415625651373238389414369357708274052989139159033808429253884708611064257438010363935404243942480634210047130214503287296099619833737702584496504932359956415932930642405938755190155691355447317929575625117719983660 (Int.natCast_nonneg 46943014712448552477933264840584162944620388415153359135015994493180192217729874881812736074409643754654614675935018573298418789383098471686028461459383839078011952386434632733204194120677809177915462598433600121125686243936069007636877992681399293415625651373238389414369357708274052989139159033808429253884708611064257438010363935404243942480634210047130214503287296099619833737702584496504932359956415932930642405938755190155691355447317929575625117719983660))).add (cert_cmul_neg (cert_Umon_113_6) 7629093895067155293451367722827915006711480011786872905003669695912984943819351882179630889016942967701323721108455006352183057147568413126192230671753843073619825713777025698875018557368166785570776661770804007960839182808467322627605312984899740077264725034098654241742315171475351593182008877933247913159652084715976185162906341866131886540604264616076259219776300350647170704423927969425862720304280373759526833731911362364677682111986691448804152683253720 (Int.natCast_nonneg 7629093895067155293451367722827915006711480011786872905003669695912984943819351882179630889016942967701323721108455006352183057147568413126192230671753843073619825713777025698875018557368166785570776661770804007960839182808467322627605312984899740077264725034098654241742315171475351593182008877933247913159652084715976185162906341866131886540604264616076259219776300350647170704423927969425862720304280373759526833731911362364677682111986691448804152683253720))).add (cert_cmul_pos (cert_Umon_113_7) 14270397500976989794756507169102518967085362992964041026492468934783949655038754105778116320971781796128056472367178607764787189411559857079393627428378699514026788286081879216242865680976464896464380025340207831047738432716670326142077753522152503952839848115014061232195945936519751463058070641604252813533753830146047955632801342787806148512878464004382026547254535694841233045025060149907057409323907175352403755073976677421224625387835238920276194932687480 (Int.natCast_nonneg 14270397500976989794756507169102518967085362992964041026492468934783949655038754105778116320971781796128056472367178607764787189411559857079393627428378699514026788286081879216242865680976464896464380025340207831047738432716670326142077753522152503952839848115014061232195945936519751463058070641604252813533753830146047955632801342787806148512878464004382026547254535694841233045025060149907057409323907175352403755073976677421224625387835238920276194932687480))).add (cert_cmul_pos (cert_Umon_113_8) 34937577880622477612791976467680631368909307328435645111067607523187647601991852170305425965599845672046434357947191511339056993539895844654926854971868966114387450618978236329012699560400421802517181940521116857676912108286553230885473819050916343827973097008720673747097530338264807024372325503962504536086429960733195369931719606700923437225428744015027886627733619797780450588631303167631485405537112119880718172599712642135822086044813005779688453766686200 (Int.natCast_nonneg 34937577880622477612791976467680631368909307328435645111067607523187647601991852170305425965599845672046434357947191511339056993539895844654926854971868966114387450618978236329012699560400421802517181940521116857676912108286553230885473819050916343827973097008720673747097530338264807024372325503962504536086429960733195369931719606700923437225428744015027886627733619797780450588631303167631485405537112119880718172599712642135822086044813005779688453766686200))).add (cert_cmul_neg (cert_Umon_113_9) 21172736012463585224711702652191431297754864394752585165695067481681246143247336880945053522279682846876954725997008128791783928481808407119210058390999206657425309192017836534603857557448402547513737631721683774827423399957751438343613958835465033500595717333471741954701252554411830083590967476077150427300819862191955564392151736418582087147023731890961647598038485933604827156148939892063420567957063671451378772482509507961350988565660729759089972380404960 (Int.natCast_nonneg 21172736012463585224711702652191431297754864394752585165695067481681246143247336880945053522279682846876954725997008128791783928481808407119210058390999206657425309192017836534603857557448402547513737631721683774827423399957751438343613958835465033500595717333471741954701252554411830083590967476077150427300819862191955564392151736418582087147023731890961647598038485933604827156148939892063420567957063671451378772482509507961350988565660729759089972380404960))).add (cert_cmul_pos (cert_Umon_113_10) 1834263933192085753174293977768042096907197956568310223108624449949824149817068588472301670696946011468616559116910890028053322063842205103160177021983758418612435146356345340875313294956292454927649592324279558251183167017767571355345225631658450110261842944788292346862863397138349961771199718539525718773606473209731603424918342709172129747883543016128967985796788715489778957764481642241280293485675146996948383297313768658509863999670138628628621855588480 (Int.natCast_nonneg 1834263933192085753174293977768042096907197956568310223108624449949824149817068588472301670696946011468616559116910890028053322063842205103160177021983758418612435146356345340875313294956292454927649592324279558251183167017767571355345225631658450110261842944788292346862863397138349961771199718539525718773606473209731603424918342709172129747883543016128967985796788715489778957764481642241280293485675146996948383297313768658509863999670138628628621855588480))).add (cert_cmul_neg (cert_Umon_113_11) 1634100470227698317982465468380459433870439033711718695284847288217880834997169918585534172518072253052175871498813466764392317360902545641973625033075103988629761301425765418098606296390692578909333115401556547065831119258799434215576457369762407496939481119754353996226046575984373070002380244953269397754615314569554272093972021640944073845368106476032574250773482937758686226770784235637816896800848334593260352314434755833994385154319937620035257374994640 (Int.natCast_nonneg 1634100470227698317982465468380459433870439033711718695284847288217880834997169918585534172518072253052175871498813466764392317360902545641973625033075103988629761301425765418098606296390692578909333115401556547065831119258799434215576457369762407496939481119754353996226046575984373070002380244953269397754615314569554272093972021640944073845368106476032574250773482937758686226770784235637816896800848334593260352314434755833994385154319937620035257374994640))).add (cert_cmul_neg (cert_Umon_113_12) 45764770184807836719569280050354953249596818947121554648066709800387899116255894423956631041233609310531064829408105123679774937641700570619794556248470863802640594904676192391045290273992798222250012857779752309249543615160866023406382019393086995181618804636934217465859708920215856108316035509921820584866576875417110991240593670987966106651871568472413651604953611341215128252999105099520778038997984321741478057072772022175331565312976205506552500891063280 (Int.natCast_nonneg 45764770184807836719569280050354953249596818947121554648066709800387899116255894423956631041233609310531064829408105123679774937641700570619794556248470863802640594904676192391045290273992798222250012857779752309249543615160866023406382019393086995181618804636934217465859708920215856108316035509921820584866576875417110991240593670987966106651871568472413651604953611341215128252999105099520778038997984321741478057072772022175331565312976205506552500891063280))).add (cert_cmul_pos (cert_Umon_113_13) 13638110643497174279285475246390131607682451185802512352873731309211113456416106180320735962223939208070896192043567189657014984738553556606798712448065997735576071074677668953486847208618517061531875779372636782909430662055685108506747981065621387913796420680752046662856751774460601001499136585625578805508358252377415282885302024082714798124221641777281068050066126946551323830157152090391176439406416186803437023544791899892790425574420374208836103610508240 (Int.natCast_nonneg 13638110643497174279285475246390131607682451185802512352873731309211113456416106180320735962223939208070896192043567189657014984738553556606798712448065997735576071074677668953486847208618517061531875779372636782909430662055685108506747981065621387913796420680752046662856751774460601001499136585625578805508358252377415282885302024082714798124221641777281068050066126946551323830157152090391176439406416186803437023544791899892790425574420374208836103610508240))).add (cert_cmul_pos (cert_Umon_113_14) 34688533730990269791389964883061794013249823813756608771586962960920577945596213024128302042453266899798024369580024815317395244072872608972944980695752825781943024058835958092812368611400527749058354621203367052733699073278545641114546187643169756253429081153911871995363606701747249085987936047733890289403427062735311515111750711863495391347524982991473525696419117956824188495692926181444545722218812493543750101948826340292011454414903442624602252419786600 (Int.natCast_nonneg 34688533730990269791389964883061794013249823813756608771586962960920577945596213024128302042453266899798024369580024815317395244072872608972944980695752825781943024058835958092812368611400527749058354621203367052733699073278545641114546187643169756253429081153911871995363606701747249085987936047733890289403427062735311515111750711863495391347524982991473525696419117956824188495692926181444545722218812493543750101948826340292011454414903442624602252419786600))).add (cert_cmul_pos (cert_Umon_113_15) 65932433515276384735326238499542838079417118018921335527149170250487111100200416202894853256024527318704588112652709405258872913283076189511603535173728603515948560173491311785506184389588623870576613901896880439209677137469063008360770394398337257352292231324409955475862534234679769394646344734850091196429457502948658826502044136314648059030068838388830995519908874390788136936748364661833394206787402772448831445014823126222612275156451632819173713587937700 (Int.natCast_nonneg 65932433515276384735326238499542838079417118018921335527149170250487111100200416202894853256024527318704588112652709405258872913283076189511603535173728603515948560173491311785506184389588623870576613901896880439209677137469063008360770394398337257352292231324409955475862534234679769394646344734850091196429457502948658826502044136314648059030068838388830995519908874390788136936748364661833394206787402772448831445014823126222612275156451632819173713587937700))).add (cert_cmul_pos (cert_Umon_113_16) 30620011613964054397098470422073792632478622001448545721063143381278973062476558298561926744483723664780276199411696141307566522411162858216186691624890452199338479601197278478054288318829484735037558066772659379721957015401542879130541275735072203632091102787821490999635069109847942617360579027099629673828772696644113832645086687127926651997036961850537989810090815907072867508206957244014123431131839402241894607366670225311120164375772273737834243542938500 (Int.natCast_nonneg 30620011613964054397098470422073792632478622001448545721063143381278973062476558298561926744483723664780276199411696141307566522411162858216186691624890452199338479601197278478054288318829484735037558066772659379721957015401542879130541275735072203632091102787821490999635069109847942617360579027099629673828772696644113832645086687127926651997036961850537989810090815907072867508206957244014123431131839402241894607366670225311120164375772273737834243542938500))).add (cert_cmul_pos (cert_Umon_113_17) 57896229499618165882493660294704874430024745223404638809443017993380966982291346646552830861973183898129683034240142571672518747459725052531547564799159501477322112002808825010452463679760631587120264696684449456301113748886570979734786888276307762036854638608967805144828612201258226977142228305534687994817613766169533684700493625578270754327391662797663722483009923256020000127091530895460756314283437111403160544237082565083953270066642966540468522049982840 (Int.natCast_nonneg 57896229499618165882493660294704874430024745223404638809443017993380966982291346646552830861973183898129683034240142571672518747459725052531547564799159501477322112002808825010452463679760631587120264696684449456301113748886570979734786888276307762036854638608967805144828612201258226977142228305534687994817613766169533684700493625578270754327391662797663722483009923256020000127091530895460756314283437111403160544237082565083953270066642966540468522049982840))).add (cert_cmul_pos (cert_Umon_113_18) 47090200258151696889689668044151464222167990545937222344878785397474522762148497664783620434102520492764458864221302000386000371858686808307452064060990393841659487014538828799200622736077323841189870783822921018357724687773356491441370644344715027320478741874498083577178165837059055904235390179468457966329032329587685076450810893563625035302407802939308616298178545594783153875249511601326151869885330471796932533165718553355404497497865038793834529388562560 (Int.natCast_nonneg 47090200258151696889689668044151464222167990545937222344878785397474522762148497664783620434102520492764458864221302000386000371858686808307452064060990393841659487014538828799200622736077323841189870783822921018357724687773356491441370644344715027320478741874498083577178165837059055904235390179468457966329032329587685076450810893563625035302407802939308616298178545594783153875249511601326151869885330471796932533165718553355404497497865038793834529388562560))).add (cert_cmul_neg (cert_Umon_113_19) 214481269375039010976060043847227242180412843065289815525896928249837020374949964655592646920995078668141039683660553421649081605341914963935607264020580187361331865579040023708942713545504150458588680262450279402403832158090564789289734963054237222424757321767870682106126154754392912902373795483761404313076840635569108703502786713695859506723864903303711308521041999648296679045465084720807062570720647071209420005279198965116589730716834867101355981866812100 (Int.natCast_nonneg 214481269375039010976060043847227242180412843065289815525896928249837020374949964655592646920995078668141039683660553421649081605341914963935607264020580187361331865579040023708942713545504150458588680262450279402403832158090564789289734963054237222424757321767870682106126154754392912902373795483761404313076840635569108703502786713695859506723864903303711308521041999648296679045465084720807062570720647071209420005279198965116589730716834867101355981866812100))).add (cert_cmul_neg (cert_Umon_113_20) 104264141649343236971297612425282494612793585893739696835112159571195923418810592922443485256656338363471670235972197600075061456131436288357586186544886408173650587630145577453871989555253162719717662026070809260711931734781607622478702984960733680099020407004595408733369688554079718326280554094818590063494343975639686098827568973165964695333122349236449375201872143883983943430891470928077584577769407861431313477066577252849082888659828640649901172204151880 (Int.natCast_nonneg 104264141649343236971297612425282494612793585893739696835112159571195923418810592922443485256656338363471670235972197600075061456131436288357586186544886408173650587630145577453871989555253162719717662026070809260711931734781607622478702984960733680099020407004595408733369688554079718326280554094818590063494343975639686098827568973165964695333122349236449375201872143883983943430891470928077584577769407861431313477066577252849082888659828640649901172204151880))).add (cert_cmul_pos (cert_Umon_113_21) 63389668461518553520216997894357060456382817985964445215701271462918525626961906098033639609178079056809637630142974258095762776412910945680070957289360088578459697825187155461241180333513700069167062801366288677380377457714217275825457589114672407114629591582147542953427974501975140370949375295717037524310921426151829535827421842231052051632030280586250753265834963255018644942854013202496859612715018241835045136404881830022812241348554455899414899058439640 (Int.natCast_nonneg 63389668461518553520216997894357060456382817985964445215701271462918525626961906098033639609178079056809637630142974258095762776412910945680070957289360088578459697825187155461241180333513700069167062801366288677380377457714217275825457589114672407114629591582147542953427974501975140370949375295717037524310921426151829535827421842231052051632030280586250753265834963255018644942854013202496859612715018241835045136404881830022812241348554455899414899058439640))).add (cert_cmul_neg (cert_Umon_113_22) 60631778563249938322505601762984728858336097106797451527469042534920411933965405438241388563693314549365219913818098214714615416214909486201637737333658410045741994903171352979628342314659860052947804164468974286232539111309881336419985046230352188319425002355176687860352773405973762989357508185445401329938215223267979012219610210773282201905708375153177431553026404647686952208149642313301245936025419643889363748314764790363316626021350617350854464571936680 (Int.natCast_nonneg 60631778563249938322505601762984728858336097106797451527469042534920411933965405438241388563693314549365219913818098214714615416214909486201637737333658410045741994903171352979628342314659860052947804164468974286232539111309881336419985046230352188319425002355176687860352773405973762989357508185445401329938215223267979012219610210773282201905708375153177431553026404647686952208149642313301245936025419643889363748314764790363316626021350617350854464571936680))).add (cert_cmul_neg (cert_Umon_113_23) 118645805394132976236428198723342634521044518562329281064761987877977115488424591344741331620826272982089835510717123048161041053093364146682751186942881321099355508187856138395207504954625983079120579503911473592951794317902260476824881689613996268026035821691564084006680114000255286102279412605059406059838532792059875295133484139005257686948431263996179407058215861361093069033582680499494791667906150513928913562338888420211203464228272854755254495113917800 (Int.natCast_nonneg 118645805394132976236428198723342634521044518562329281064761987877977115488424591344741331620826272982089835510717123048161041053093364146682751186942881321099355508187856138395207504954625983079120579503911473592951794317902260476824881689613996268026035821691564084006680114000255286102279412605059406059838532792059875295133484139005257686948431263996179407058215861361093069033582680499494791667906150513928913562338888420211203464228272854755254495113917800))).add (cert_cmul_neg (cert_Umon_113_24) 125812261709598635814915950390960845622903710483718500724263378971236792933046810056972446348447202326955154829069702946496467691534494114761294049927485384392280290158267601539402440050204618111678261958446775998941052243464716435016053430268232076156341188257602727516627863417040129245445553208055435600704412288496034704802776504447023784391365920717383509845252994711961078551374667772770496237419447613867879212839703670495931608751131906491213248231133120 (Int.natCast_nonneg 125812261709598635814915950390960845622903710483718500724263378971236792933046810056972446348447202326955154829069702946496467691534494114761294049927485384392280290158267601539402440050204618111678261958446775998941052243464716435016053430268232076156341188257602727516627863417040129245445553208055435600704412288496034704802776504447023784391365920717383509845252994711961078551374667772770496237419447613867879212839703670495931608751131906491213248231133120))).add (cert_cmul_neg (cert_Umon_113_25) 35373683351685553913382976727977320207037056192982051764369673163209652319550896120155876846053127621848285622623854391905675114743113452965861973946514172957748653071874763490083867303252928385605235669652680433376318354538871374788392451198950095232678712649660576197875911256990663120705317781880809264777172690419488162003984001571068171833952381171728537726077868199544092346951880854260475022709880650248737281325627051968912710152478980122504333704910740 (Int.natCast_nonneg 35373683351685553913382976727977320207037056192982051764369673163209652319550896120155876846053127621848285622623854391905675114743113452965861973946514172957748653071874763490083867303252928385605235669652680433376318354538871374788392451198950095232678712649660576197875911256990663120705317781880809264777172690419488162003984001571068171833952381171728537726077868199544092346951880854260475022709880650248737281325627051968912710152478980122504333704910740))).add (cert_cmul_neg (cert_Umon_113_26) 40113042980394686235687877372059551991708719519029482706385451494478067548193186889226445419970516968412195387753048737791918201327554800533393803281584976895937905489289574699940199463905915340568465781123875214300877885122658903404931306584422857894748595391903005657833399483918139326041623155569629884485012400103073002764893902141773926590687607298279054424113497449484532291336547741954556301494295814557021858787614010930376048951706845019257344352782160 (Int.natCast_nonneg 40113042980394686235687877372059551991708719519029482706385451494478067548193186889226445419970516968412195387753048737791918201327554800533393803281584976895937905489289574699940199463905915340568465781123875214300877885122658903404931306584422857894748595391903005657833399483918139326041623155569629884485012400103073002764893902141773926590687607298279054424113497449484532291336547741954556301494295814557021858787614010930376048951706845019257344352782160))).add (cert_cmul_pos (cert_Umon_113_27) 105368758765172241528287207651386224924302146878121583080150619751827268721403126372426043812076627745845848671176947859525945633349070881001780641356973269882015383256718821817498944145321492807638989720543459885817932976639489684145385050232256030480486498606280192147013453373346804381661440703233330676433542697520865117771308926204922865368223714829575384425631623685791009715116150724477742359765725725793308444071333388070597523892636744693406871281482960 (Int.natCast_nonneg 105368758765172241528287207651386224924302146878121583080150619751827268721403126372426043812076627745845848671176947859525945633349070881001780641356973269882015383256718821817498944145321492807638989720543459885817932976639489684145385050232256030480486498606280192147013453373346804381661440703233330676433542697520865117771308926204922865368223714829575384425631623685791009715116150724477742359765725725793308444071333388070597523892636744693406871281482960))).add (cert_cmul_neg (cert_Umon_113_28) 105586219026407948906240592587283961452842033264739985028817099079852720456130144055315186613741354790794285778080251536061183372519634821438637055896960398462118316879147586421093413013315044875600986223826798715191810506116654150465135562051162180474334037207118919804284948970246071287657940340800555238265873209729299050671292091595853743238204322019743278143472098280665778920479164608317649022050932250663989766447360626488304174831512682567511366845255760 (Int.natCast_nonneg 105586219026407948906240592587283961452842033264739985028817099079852720456130144055315186613741354790794285778080251536061183372519634821438637055896960398462118316879147586421093413013315044875600986223826798715191810506116654150465135562051162180474334037207118919804284948970246071287657940340800555238265873209729299050671292091595853743238204322019743278143472098280665778920479164608317649022050932250663989766447360626488304174831512682567511366845255760))).add (cert_cmul_pos (cert_Umon_113_29) 87197010197537384740148474333496883838589018071285087531610706493370882788754344596687795771800765558503948434754085234618416817074732664161319835024571260009815063724481018048080973183645823925645944719658838400119160952526031353945376848143493581770471093423133083800154649336721319041356608093093447941340109356384761715183043666502306440801270117029039242753316209712361511067250244969159418832668115316141886202563028676383247352837082759595709173024791120 (Int.natCast_nonneg 87197010197537384740148474333496883838589018071285087531610706493370882788754344596687795771800765558503948434754085234618416817074732664161319835024571260009815063724481018048080973183645823925645944719658838400119160952526031353945376848143493581770471093423133083800154649336721319041356608093093447941340109356384761715183043666502306440801270117029039242753316209712361511067250244969159418832668115316141886202563028676383247352837082759595709173024791120))).add (cert_cmul_neg (cert_Umon_113_30) 6148063123779297209363115812887516789485811576199175947320566315908793707621466542170629541923096224682847418416891223585387363939055116725295106374551164033725016442309904667061774592787321244336220879614471359517583221081970117877663497273795332958093688632519470619893110257446231960199270824418929922755635117275168580111798462982134078372510264724645093565222965982102206855229774349830688188575391198152422261488436676292544924006954853627120655117124240 (Int.natCast_nonneg 6148063123779297209363115812887516789485811576199175947320566315908793707621466542170629541923096224682847418416891223585387363939055116725295106374551164033725016442309904667061774592787321244336220879614471359517583221081970117877663497273795332958093688632519470619893110257446231960199270824418929922755635117275168580111798462982134078372510264724645093565222965982102206855229774349830688188575391198152422261488436676292544924006954853627120655117124240))).add (cert_cmul_pos (cert_Umon_113_31) 881180624344246447687415207116539203892887489970712266226812186150885534304969915762621207364320113389847991147786576229898043756222763625808344008583017659509865162119572596558502098570217686000350635601900717783548219807647715985183628600556531835651870747754941950903870821645839238701231235070488986194663258189728355747272112523722470438742228481134873212937991414068594489768614223624389078734573055569176524260244751379200149616243852467332312031569 (Int.natCast_nonneg 881180624344246447687415207116539203892887489970712266226812186150885534304969915762621207364320113389847991147786576229898043756222763625808344008583017659509865162119572596558502098570217686000350635601900717783548219807647715985183628600556531835651870747754941950903870821645839238701231235070488986194663258189728355747272112523722470438742228481134873212937991414068594489768614223624389078734573055569176524260244751379200149616243852467332312031569))).add (cert_cmul_pos (cert_Umon_113_32) 337911866620178058387558929230126166137966777279377812300911505129811706613229188146319428782005111461914800261757949328954974131248996128247388655992787531783512974192094473044667044399735686440051031381653722121772403046162329697578657098983405791492017847508580418848311173806507519416663436558287720828560263029751488848738891845782968884465399883807974122171807149954313107170740043325423261300561323421918219227427478262319977804056983475332179465886827591 (Int.natCast_nonneg 337911866620178058387558929230126166137966777279377812300911505129811706613229188146319428782005111461914800261757949328954974131248996128247388655992787531783512974192094473044667044399735686440051031381653722121772403046162329697578657098983405791492017847508580418848311173806507519416663436558287720828560263029751488848738891845782968884465399883807974122171807149954313107170740043325423261300561323421918219227427478262319977804056983475332179465886827591))).add (cert_cmul_pos (cert_Umon_113_33) 30900096692678937214021572096551158072750474171686690745169116876853548617870630392731166076047231725424527541190706273744992766526620476401953993497884740981523137670542134477876233528968008643108421014608465620664438981848320278328233329247400394136904952981945430509345652089815093489727065266434854554412723876944634362296715397762136989537010563163709711501419486538080152137459436637480151079157136020047754481403492669525408627938000187499938662253083260 (Int.natCast_nonneg 30900096692678937214021572096551158072750474171686690745169116876853548617870630392731166076047231725424527541190706273744992766526620476401953993497884740981523137670542134477876233528968008643108421014608465620664438981848320278328233329247400394136904952981945430509345652089815093489727065266434854554412723876944634362296715397762136989537010563163709711501419486538080152137459436637480151079157136020047754481403492669525408627938000187499938662253083260))).add (cert_cmul_pos (cert_Umon_113_34) 66692288110073120114871207799341451273897787040922945523676670069123916752621895419020830658957858603179035783639845289892147204787912399461133852454365920938845651713850542688816015717426356724230815008026937292607771564627345497200909751230381260558504779900313116364112852868298857500439396918916011859824980567976724021809817511794662956434683343282047890055376234414394010274373807499778013514406782738632396537584562174432905269384834212678228192425820720 (Int.natCast_nonneg 66692288110073120114871207799341451273897787040922945523676670069123916752621895419020830658957858603179035783639845289892147204787912399461133852454365920938845651713850542688816015717426356724230815008026937292607771564627345497200909751230381260558504779900313116364112852868298857500439396918916011859824980567976724021809817511794662956434683343282047890055376234414394010274373807499778013514406782738632396537584562174432905269384834212678228192425820720))).add (cert_cmul_pos (cert_Umon_113_35) 23973997927655052094433197638672422906971303536198651735711737203156338532065809185517246400211801393530291541554166573594412872831426170951888935144380253236747708692741195806339557817627812640357450497219759305313076094404205865326369818418939432453462948931816066732087930175251324050414818185872569832274330484809906827242313289663339042485799977974872061661330533449943062080942911485345789710797404896178326592461831682879022463776842249165976332465929540 (Int.natCast_nonneg 23973997927655052094433197638672422906971303536198651735711737203156338532065809185517246400211801393530291541554166573594412872831426170951888935144380253236747708692741195806339557817627812640357450497219759305313076094404205865326369818418939432453462948931816066732087930175251324050414818185872569832274330484809906827242313289663339042485799977974872061661330533449943062080942911485345789710797404896178326592461831682879022463776842249165976332465929540))).add (cert_cmul_pos (cert_Umon_113_36) 55189461374548191527411967145677918288970951549864981648026178005408322738520525391635917528014540285123088307515214063169182011534006880160346760903331372872141704902261015592211853215987214999976397994681171919554121587609938633112831143191557989599650764586387605089014032757152032740461062385783001267125724336666657492119586205160668312500808718329916014569419888093844955692039519563970598397959479984763141886735804134501879368399485320208921600708853060 (Int.natCast_nonneg 55189461374548191527411967145677918288970951549864981648026178005408322738520525391635917528014540285123088307515214063169182011534006880160346760903331372872141704902261015592211853215987214999976397994681171919554121587609938633112831143191557989599650764586387605089014032757152032740461062385783001267125724336666657492119586205160668312500808718329916014569419888093844955692039519563970598397959479984763141886735804134501879368399485320208921600708853060))).add (cert_cmul_neg (cert_Umon_113_37) 7332265262945614490742807482129858561048404315953196611149740842177934392493909636384781147504388871115055122365264718379319338499808637695109397501106538271357061515168492615786322044723301249840336717762278462003375766567315218624278703047239355920459299813956937908413275748552419756472134467865150194195879496941147267540414768474681556796257894915726964647892104120346156111568063586655023436135666536883105361267531647614721952352136940622478201834597880 (Int.natCast_nonneg 7332265262945614490742807482129858561048404315953196611149740842177934392493909636384781147504388871115055122365264718379319338499808637695109397501106538271357061515168492615786322044723301249840336717762278462003375766567315218624278703047239355920459299813956937908413275748552419756472134467865150194195879496941147267540414768474681556796257894915726964647892104120346156111568063586655023436135666536883105361267531647614721952352136940622478201834597880))).add (cert_cmul_neg (cert_Umon_113_38) 81536617849722787329490491607844781001547535691895402270561905393734981449497249728733362122979215351422031423232770662007200108258435495652574147094652306633932031760143309110346948842149228080935706633129017240904854459284371385665456355494607455191014075456577771995655011296264668595807707914225817083157065449024802294587069676029173811074493432434896077688032882306760497214915677830399330150578178370811952821273397084537441252439970459774247467737705460 (Int.natCast_nonneg 81536617849722787329490491607844781001547535691895402270561905393734981449497249728733362122979215351422031423232770662007200108258435495652574147094652306633932031760143309110346948842149228080935706633129017240904854459284371385665456355494607455191014075456577771995655011296264668595807707914225817083157065449024802294587069676029173811074493432434896077688032882306760497214915677830399330150578178370811952821273397084537441252439970459774247467737705460))).add (cert_cmul_neg (cert_Umon_113_39) 126704365041472116696774133640733257512126880856978826595757804575106116253306158935045417509729230765152236257154013989084834075838741060449863036108693141834137898836110803505109213512254962394524682432608132233613110844302342143323933902623698328767214440390186844303665801836890732346456863296875588821362287796346162956212762739010005332217949248249168819010884893740487021031258071722682837910233927524205490344901440834251849168823548317406973944127979080 (Int.natCast_nonneg 126704365041472116696774133640733257512126880856978826595757804575106116253306158935045417509729230765152236257154013989084834075838741060449863036108693141834137898836110803505109213512254962394524682432608132233613110844302342143323933902623698328767214440390186844303665801836890732346456863296875588821362287796346162956212762739010005332217949248249168819010884893740487021031258071722682837910233927524205490344901440834251849168823548317406973944127979080))).add (cert_cmul_pos (cert_Umon_113_40) 128271602947272732843735754421846102208155312135896058699815717839704885939278824549564781667931713898735364227710998585217678560596192969536762319565595767015570818831092639885901035014771351047253324859082140404028017307093595725814774078747083300143691504121484020709805224529355603808578188718101627305971596836400212980496139931068748467907641796527137549927122245146879350062282041470886332244277678712849617241176521882516385042953570434579652754706893640 (Int.natCast_nonneg 128271602947272732843735754421846102208155312135896058699815717839704885939278824549564781667931713898735364227710998585217678560596192969536762319565595767015570818831092639885901035014771351047253324859082140404028017307093595725814774078747083300143691504121484020709805224529355603808578188718101627305971596836400212980496139931068748467907641796527137549927122245146879350062282041470886332244277678712849617241176521882516385042953570434579652754706893640))).add (cert_cmul_neg (cert_Umon_113_41) 61324222364964629658149749822738656559543901314753426412315002123653974036924768417264322186744441634840849219345254596767958742106412083096075923658907291988897102017581998837284901101777260519137773242883908310930596853006398802262525669440532345828009049829950733669111201212517668519691971234331078091305479412939547017718613775895332367875003941285192474292817394044690562175631756127799106579667683211392971712831791262708242527617226708344531114396571680 (Int.natCast_nonneg 61324222364964629658149749822738656559543901314753426412315002123653974036924768417264322186744441634840849219345254596767958742106412083096075923658907291988897102017581998837284901101777260519137773242883908310930596853006398802262525669440532345828009049829950733669111201212517668519691971234331078091305479412939547017718613775895332367875003941285192474292817394044690562175631756127799106579667683211392971712831791262708242527617226708344531114396571680))).add (cert_cmul_neg (cert_Umon_113_42) 51431317811023842167657253996224469033074291373706815245248707028137844289711831707983970378163136724537489683017107805274054643760141139685378256755746847665255612036245221580723685277231766370496415237612482920164278478240633972190579532488662285661361585976090278626644127571621176766754662766569693318953820777907386350919294578816586603321126942180340244781565495586400869065217466570230084786282468979681293082844153928712893633826761642179354686463577060 (Int.natCast_nonneg 51431317811023842167657253996224469033074291373706815245248707028137844289711831707983970378163136724537489683017107805274054643760141139685378256755746847665255612036245221580723685277231766370496415237612482920164278478240633972190579532488662285661361585976090278626644127571621176766754662766569693318953820777907386350919294578816586603321126942180340244781565495586400869065217466570230084786282468979681293082844153928712893633826761642179354686463577060))).add (cert_cmul_neg (cert_Umon_113_43) 104462904044988034303876177740547824263519162450386908885168334949378841618092686462091684023299315461349178022605844623670724396084092469459425088590999899649601051780054313125742807654556399128144683943332441058808484799366817623414376511751232934299015974446703374546962541177148978056647953927160395004637296630908901398240647866782235757737562916636045610956891493880059786337839055818977387594516451704294480697862305019483780164377295930736793944941432280 (Int.natCast_nonneg 104462904044988034303876177740547824263519162450386908885168334949378841618092686462091684023299315461349178022605844623670724396084092469459425088590999899649601051780054313125742807654556399128144683943332441058808484799366817623414376511751232934299015974446703374546962541177148978056647953927160395004637296630908901398240647866782235757737562916636045610956891493880059786337839055818977387594516451704294480697862305019483780164377295930736793944941432280))).add (cert_cmul_pos (cert_Umon_113_44) 77424494248141675486068965122498559590247793929711457432473552399475376048668726054194205728224496843982031476758170629835749170662645183000032128225452162481149998626315835641029540886685390678869499048436986189008067472402198612342166709106490779807178294903323724820169343755917395192591351932487242708945901793891395826006743039888711949254775836057366899308755230424653504681091134873290766730601221758093539742471185772799637464518301513128829512075093560 (Int.natCast_nonneg 77424494248141675486068965122498559590247793929711457432473552399475376048668726054194205728224496843982031476758170629835749170662645183000032128225452162481149998626315835641029540886685390678869499048436986189008067472402198612342166709106490779807178294903323724820169343755917395192591351932487242708945901793891395826006743039888711949254775836057366899308755230424653504681091134873290766730601221758093539742471185772799637464518301513128829512075093560))).add (cert_cmul_neg (cert_Umon_113_45) 46643647375906294143561482428416838127944718755238187266261224514226393071047847387433637986597492834390517891827895235680170633692653879344345066402296996901618706585512440208008223778860650398868624676984300069087512337821555298476362453424291635968047689974246489287525179251064956944543904498937962162219016086440050760183024124300460390296965771889757928911807516668974229667028731266217093718811384302083119111884933417299453119170331094475291287612426440 (Int.natCast_nonneg 46643647375906294143561482428416838127944718755238187266261224514226393071047847387433637986597492834390517891827895235680170633692653879344345066402296996901618706585512440208008223778860650398868624676984300069087512337821555298476362453424291635968047689974246489287525179251064956944543904498937962162219016086440050760183024124300460390296965771889757928911807516668974229667028731266217093718811384302083119111884933417299453119170331094475291287612426440))).add (cert_cmul_pos (cert_Umon_113_46) 43965193591416032235585657696419077863689342713613033124472018037300503659920921377186621634877278407064479157941322928796800438814092515179461088939506695740962662321767059513248827189551368582767893446396130665799641594262696855052644480314281522014567077893723840884608250897908128201209900412611500909456202742585586734945329739705185776678494423860460262760594976531523440292249766055647073927729919859311154297730068622293111409430798865728808846581015400 (Int.natCast_nonneg 43965193591416032235585657696419077863689342713613033124472018037300503659920921377186621634877278407064479157941322928796800438814092515179461088939506695740962662321767059513248827189551368582767893446396130665799641594262696855052644480314281522014567077893723840884608250897908128201209900412611500909456202742585586734945329739705185776678494423860460262760594976531523440292249766055647073927729919859311154297730068622293111409430798865728808846581015400))).add (cert_cmul_neg (cert_Umon_113_47) 5091187761520276919191804040035391777602318064436637247720979941520253416146680004462133706183181162603993788120144220470775089632265274916657405562237336641721320383803144405199068042767154961232756840334119988922003513393526628269130792459635764845030668906402781205424121424351636025351690006140436439682031280786591959470120980174442678706274062800723086716196908547501571285613311807093687823909829149854631062274147066580288318359887229879936160871053320 (Int.natCast_nonneg 5091187761520276919191804040035391777602318064436637247720979941520253416146680004462133706183181162603993788120144220470775089632265274916657405562237336641721320383803144405199068042767154961232756840334119988922003513393526628269130792459635764845030668906402781205424121424351636025351690006140436439682031280786591959470120980174442678706274062800723086716196908547501571285613311807093687823909829149854631062274147066580288318359887229879936160871053320))).add (cert_cmul_neg (cert_Umon_113_48) 141672574557575536888024826651954402233347405561968123479806730232117986545110278941867163125370905774646196987025946308301698370500789798703838982131974356376393531688210906840380251007084880266094580839988869941652468188502992512205336237114336876955226613084961733713867551217378295134327677433331194662954666510564782691134980272143482019453669079872606436571162487053153453848251140447742171170367928046114454558442832000002512981230679030751239792000 (Int.natCast_nonneg 141672574557575536888024826651954402233347405561968123479806730232117986545110278941867163125370905774646196987025946308301698370500789798703838982131974356376393531688210906840380251007084880266094580839988869941652468188502992512205336237114336876955226613084961733713867551217378295134327677433331194662954666510564782691134980272143482019453669079872606436571162487053153453848251140447742171170367928046114454558442832000002512981230679030751239792000))).add (cert_cmul_neg (cert_Umon_113_49) 127422707894420477950309112295216131061380659819545150713798985748905564270760479621742198578636146409359313276269748039090093732229454778117597460701852457777762066570635431139975321800123975398754480213720584293238472494339250966506557118119924801476834710303632461304468966225409934217938246037995372434587007760235862478401214633481423543342843799871618210968799495649350175015080218928045999960261854828553131716568741399886022792615580690182643231056528000 (Int.natCast_nonneg 127422707894420477950309112295216131061380659819545150713798985748905564270760479621742198578636146409359313276269748039090093732229454778117597460701852457777762066570635431139975321800123975398754480213720584293238472494339250966506557118119924801476834710303632461304468966225409934217938246037995372434587007760235862478401214633481423543342843799871618210968799495649350175015080218928045999960261854828553131716568741399886022792615580690182643231056528000))).add (cert_cmul_neg (cert_Umon_113_50) 5644100230369303874356707987539285908896352779183112309862190115634382349352355437160605236412771187789905214951459506455785787892320586191346959468072043364252914760191093502004194591775088477930181823582687363951282009287679441063004210228393416815066641567142429950336605739964844178747625276692493635658478054557551697906052529022273348413411896873770237957720004722648696238600839457849132092475077527603124661994000661525284122843619531563862063092800 (Int.natCast_nonneg 5644100230369303874356707987539285908896352779183112309862190115634382349352355437160605236412771187789905214951459506455785787892320586191346959468072043364252914760191093502004194591775088477930181823582687363951282009287679441063004210228393416815066641567142429950336605739964844178747625276692493635658478054557551697906052529022273348413411896873770237957720004722648696238600839457849132092475077527603124661994000661525284122843619531563862063092800))).add (cert_cmul_pos (cert_Umon_113_51) 120436630069345110180608911407941130398455366703682752131629996511975689768576432663254721313951271956986664840678903104568204332913929397072649340357162301287410882746226600738977783043820653141080347728045953343346258453203015702794950877481470676698697211349921189787309361228437692265263866501233140595434770795981418859602202792367780412794784810684186488920450897871084458205997670892354772315154813472452131905266311980562664092560138142130964757387876800 (Int.natCast_nonneg 120436630069345110180608911407941130398455366703682752131629996511975689768576432663254721313951271956986664840678903104568204332913929397072649340357162301287410882746226600738977783043820653141080347728045953343346258453203015702794950877481470676698697211349921189787309361228437692265263866501233140595434770795981418859602202792367780412794784810684186488920450897871084458205997670892354772315154813472452131905266311980562664092560138142130964757387876800))).add (cert_cmul_pos (cert_Umon_113_52) 16647981100091997495559540426455303367503822795159829382862389115916616401280902544376390367309764890960044654668202359798411804166315195215633988912060597418448894787447145317262723043486208023140946245043075485099046089875999788145451402021272733730002780861514541806896992745871583357099340499138223585548581139092765826139655705281037972014126955382809566285650262667289188096541445567978590115622844488838260548389961511612078997319338691481009132715264000 (Int.natCast_nonneg 16647981100091997495559540426455303367503822795159829382862389115916616401280902544376390367309764890960044654668202359798411804166315195215633988912060597418448894787447145317262723043486208023140946245043075485099046089875999788145451402021272733730002780861514541806896992745871583357099340499138223585548581139092765826139655705281037972014126955382809566285650262667289188096541445567978590115622844488838260548389961511612078997319338691481009132715264000))).add (cert_cmul_pos (cert_Umon_113_53) 7952483899756886366257319508511318988882031766075066581007282336458978828584217319566253724095698250003268533552037033159335393903042946600122261661159009439547940335896530081799780554526926126381148611200428560321760182329219146286517770999240554484899497613641279771748467935015884461324206889220095404128970410810164069804734360123569728240713071256872057481679946358468940452186573298249128459788701989482686550682556301041652636382310580448715467640832000 (Int.natCast_nonneg 7952483899756886366257319508511318988882031766075066581007282336458978828584217319566253724095698250003268533552037033159335393903042946600122261661159009439547940335896530081799780554526926126381148611200428560321760182329219146286517770999240554484899497613641279771748467935015884461324206889220095404128970410810164069804734360123569728240713071256872057481679946358468940452186573298249128459788701989482686550682556301041652636382310580448715467640832000))).add (cert_cmul_pos (cert_Umon_113_54) 1653706727168863614530542028047902589442772067083604071885074047826624475217975327791749292097682199073506389142696552842439956861987661624890570690247124742292882449875464425428234047544589820716160418031421612497615083058933367928124890459963781600613904969588398757747966837593469661137700901783332064711633910268338629507011766879489971607768082972767217400589582516970039200680229624475320518055390702208238280313239794883194806203836775434249055256192000 (Int.natCast_nonneg 1653706727168863614530542028047902589442772067083604071885074047826624475217975327791749292097682199073506389142696552842439956861987661624890570690247124742292882449875464425428234047544589820716160418031421612497615083058933367928124890459963781600613904969588398757747966837593469661137700901783332064711633910268338629507011766879489971607768082972767217400589582516970039200680229624475320518055390702208238280313239794883194806203836775434249055256192000))).add (cert_cmul_pos (cert_Umon_113_55) 15451527325754418489557029073086156788987329399841402496169799841312482977233000716722187097916200034673683354458331265175449232010567537809801376095601354239971272530996608749295377161911513976585823060310122057144814083697434778391158611648744072071053853890904683545803617640688940487594716052397254474979522070325168837803514950870976994259881395874056597270648705421501314525379467000793484026591254207956260894136612607644719404392442188174932609753152000 (Int.natCast_nonneg 15451527325754418489557029073086156788987329399841402496169799841312482977233000716722187097916200034673683354458331265175449232010567537809801376095601354239971272530996608749295377161911513976585823060310122057144814083697434778391158611648744072071053853890904683545803617640688940487594716052397254474979522070325168837803514950870976994259881395874056597270648705421501314525379467000793484026591254207956260894136612607644719404392442188174932609753152000))).add (cert_cmul_neg (cert_Umon_113_56) 16568664068848240460037334869775574271702936005322609578708201305159508247170739135723909172722193587562917716107310744034876969933167533304169071890600041996250274922264109189801239047977837695776959632082749220374025113542530063118886345602642682170408569927336689513383460181919035309237693520761610049473668658018286153291963993452618378058373858998696273726015054428933651759710630272200482264401650640036091231602052388083922901436270461023948436132288000 (Int.natCast_nonneg 16568664068848240460037334869775574271702936005322609578708201305159508247170739135723909172722193587562917716107310744034876969933167533304169071890600041996250274922264109189801239047977837695776959632082749220374025113542530063118886345602642682170408569927336689513383460181919035309237693520761610049473668658018286153291963993452618378058373858998696273726015054428933651759710630272200482264401650640036091231602052388083922901436270461023948436132288000))).add (cert_cmul_pos (cert_Umon_113_57) 9961420856360601638043157849154866388645977813465204925858907451760103203477492888318751763514656889124669516954662139230265601695943670390850678833698746545150295889719638747497153149981385940116551599219416926602451812855251541288275239782564691615781777206751606331167631172732668102617550760594290971646138870992371337406419175142585507673515629432262005929629778087879503009837724911715448008630709088821320110117424603483130562550766432146793901963584000 (Int.natCast_nonneg 9961420856360601638043157849154866388645977813465204925858907451760103203477492888318751763514656889124669516954662139230265601695943670390850678833698746545150295889719638747497153149981385940116551599219416926602451812855251541288275239782564691615781777206751606331167631172732668102617550760594290971646138870992371337406419175142585507673515629432262005929629778087879503009837724911715448008630709088821320110117424603483130562550766432146793901963584000))).add (cert_cmul_neg (cert_Umon_113_58) 21517548099674952504109778396093223882062256669369247840823500947901642016719918379088056027066171992048878769132604819441295004837265314156976657722571875732604842065628771415043125950005270165393545130296499677890003139945877633196139943566543095589820024409780815144379129139965764715786339521833501907318716383837689433980698840989073559159668692867832518498131749634649647095675436704580411377163421315655185851096868202703984413792878494367551254128128000 (Int.natCast_nonneg 21517548099674952504109778396093223882062256669369247840823500947901642016719918379088056027066171992048878769132604819441295004837265314156976657722571875732604842065628771415043125950005270165393545130296499677890003139945877633196139943566543095589820024409780815144379129139965764715786339521833501907318716383837689433980698840989073559159668692867832518498131749634649647095675436704580411377163421315655185851096868202703984413792878494367551254128128000))).add (cert_cmul_pos (cert_Umon_113_59) 17534588181302316500489295715950357412261472295742150216069396464206464647434309397819058688978432262373924588183863791386782035551016476764151433127404386083424771411259037880693933609049385331651744133271067237768494681836330437464460802252487778030754766593850270543721532352170451534074866844957547341838406143715131938109408446043553758531059944845715419082530254391694403479111532745606184637100415316361577849022711262688350291378180105819171415235328000 (Int.natCast_nonneg 17534588181302316500489295715950357412261472295742150216069396464206464647434309397819058688978432262373924588183863791386782035551016476764151433127404386083424771411259037880693933609049385331651744133271067237768494681836330437464460802252487778030754766593850270543721532352170451534074866844957547341838406143715131938109408446043553758531059944845715419082530254391694403479111532745606184637100415316361577849022711262688350291378180105819171415235328000))).add (cert_cmul_pos (cert_Umon_113_60) 12941114982525030979877739114609112008294226479073561374731461466856876119402936913712702188824167106658195280028393501967439001894066089257832324957894853738365854827994141718201211576080297107277207026521469574396593867331401971259587373476228925445908595276741340859764508401946932243960997378364891061305291805065566127107842753218883715464772675942112059381547498671658344878146504094730794834661257011877707794559099979836328180333366995857403305566208000 (Int.natCast_nonneg 12941114982525030979877739114609112008294226479073561374731461466856876119402936913712702188824167106658195280028393501967439001894066089257832324957894853738365854827994141718201211576080297107277207026521469574396593867331401971259587373476228925445908595276741340859764508401946932243960997378364891061305291805065566127107842753218883715464772675942112059381547498671658344878146504094730794834661257011877707794559099979836328180333366995857403305566208000))).add (cert_cmul_neg (cert_Umon_113_61) 37744666795403208441902367239469819982767435375829992861985073070456492561864483480094013238855969730897687505162071144019304404377218227761549102251203583400086472651546713590224015924543164720045259709852409599079272743813387542182039950966115879105236626583242500916669870451631919679869382871309859169835770192822681519021707578598138313788835077614721346209451934142588563434059862576336534393654651700622453197312225904182986429177342106935242111255360000 (Int.natCast_nonneg 37744666795403208441902367239469819982767435375829992861985073070456492561864483480094013238855969730897687505162071144019304404377218227761549102251203583400086472651546713590224015924543164720045259709852409599079272743813387542182039950966115879105236626583242500916669870451631919679869382871309859169835770192822681519021707578598138313788835077614721346209451934142588563434059862576336534393654651700622453197312225904182986429177342106935242111255360000))).add (cert_cmul_neg (cert_Umon_113_62) 61330432409073046540896457060940768554227700507018087533943553365815505159405228829444744767692088319274120887475587843419657157398408693024956916396187860668317861786430248441479333217403934021018958609310970386204555726177596386928442964257914194601340250308963459362146972822519440687884045102677308947375047375815840095054626879213826987060059984153709168862795547465521597422686158640792228981372162343370580258715559764717285832871017317413565758316544000 (Int.natCast_nonneg 61330432409073046540896457060940768554227700507018087533943553365815505159405228829444744767692088319274120887475587843419657157398408693024956916396187860668317861786430248441479333217403934021018958609310970386204555726177596386928442964257914194601340250308963459362146972822519440687884045102677308947375047375815840095054626879213826987060059984153709168862795547465521597422686158640792228981372162343370580258715559764717285832871017317413565758316544000))).add (cert_cmul_neg (cert_Umon_113_63) 29879329952512539817356313264350516225554299190305173208961570046665067670356134942258991102806057002287870831168219501008007697656138383824745787147939355208959738706537786357857022403345487699157259819406806320079931991530121016667687273793088474927663638230973724083744788809383403040187584303659378030353788797197337056157268611105778920489358797613404237154495507973200687439636916471316489774509146294585549588197015747798585990953091787786273958024960000 (Int.natCast_nonneg 29879329952512539817356313264350516225554299190305173208961570046665067670356134942258991102806057002287870831168219501008007697656138383824745787147939355208959738706537786357857022403345487699157259819406806320079931991530121016667687273793088474927663638230973724083744788809383403040187584303659378030353788797197337056157268611105778920489358797613404237154495507973200687439636916471316489774509146294585549588197015747798585990953091787786273958024960000))).add (cert_cmul_pos (cert_Umon_113_64) 58281349162697977811876863328396075721974972628147483978766338124406893262510640912549992110506706768421574036634453667788066273109575368831625440272745357667262003758963222222066540398200012735807896506641843306722990170306828699306917045869284516604055319517852833238906357257613620240952232478433430311402500336925842503311908923041095864419688352437801524036992515277988604247964227603741014162203334625179310173332044920061257760858413461222129268079104000 (Int.natCast_nonneg 58281349162697977811876863328396075721974972628147483978766338124406893262510640912549992110506706768421574036634453667788066273109575368831625440272745357667262003758963222222066540398200012735807896506641843306722990170306828699306917045869284516604055319517852833238906357257613620240952232478433430311402500336925842503311908923041095864419688352437801524036992515277988604247964227603741014162203334625179310173332044920061257760858413461222129268079104000))).add (cert_cmul_neg (cert_Umon_113_65) 44848399718715837345097197401479514594921592595325849869665462750591809919393542735927839176064482749061048802153888733112282357007707796431037357983234089388992333024737653846108956482588668160604749847280251230278617670077940918158642635992558356974022873744889238693094931455316848398357998196226777188167894605658581918895140830089099391205363745098972366412700642908398319689592239908584944209828992213241781945084726549448146606646731769807511755737856000 (Int.natCast_nonneg 44848399718715837345097197401479514594921592595325849869665462750591809919393542735927839176064482749061048802153888733112282357007707796431037357983234089388992333024737653846108956482588668160604749847280251230278617670077940918158642635992558356974022873744889238693094931455316848398357998196226777188167894605658581918895140830089099391205363745098972366412700642908398319689592239908584944209828992213241781945084726549448146606646731769807511755737856000))).add (cert_cmul_neg (cert_Umon_113_66) 128457576210913021550703213843000567968693838569161145771048555018154223612746147519943450625848723016853015485359130326471066980546974878866161263579490017600327547714378504685729602548899196927104857324925401604235852757341712712537514603940681122280132356404823569218191366410316799741210949665171634270102550005737821660909446992184762427515763455865278357645768974957865881236596001600399210914254922950924028162880339265775530268234369497646412800 (Int.natCast_nonneg 128457576210913021550703213843000567968693838569161145771048555018154223612746147519943450625848723016853015485359130326471066980546974878866161263579490017600327547714378504685729602548899196927104857324925401604235852757341712712537514603940681122280132356404823569218191366410316799741210949665171634270102550005737821660909446992184762427515763455865278357645768974957865881236596001600399210914254922950924028162880339265775530268234369497646412800))).add (cert_cmul_neg (cert_Umon_113_67) 1906181973393738326790884990216285428087447870527782242096589507914390524189540083048440863836969200847081896787244134914504162924336560227494966990256052371171260480533662631031541572223115183201308977844568034405255819066193674941344179207875767173514884036691176943628741686162690991359829282081481880934051739535143535626235283917029689661906413921584865549105565819399771811669848067748323890756628801668761653908981354364843093650329808975575119539200 (Int.natCast_nonneg 1906181973393738326790884990216285428087447870527782242096589507914390524189540083048440863836969200847081896787244134914504162924336560227494966990256052371171260480533662631031541572223115183201308977844568034405255819066193674941344179207875767173514884036691176943628741686162690991359829282081481880934051739535143535626235283917029689661906413921584865549105565819399771811669848067748323890756628801668761653908981354364843093650329808975575119539200)))
  have hV : Cert BBb_113 114 V113Z eVb_113 mVb_113 := cert_mod_eq (((((((((((((((((((((((((((((((((((((((cert_cmul_neg (cert_Umon_113_0) 4288695513734484809449652613173570916725763363113998665190424439507152862268941080261892131892058794401704421308932978326121560773620097502688259071352137740170782614183871620298641938826624328575499928936008072633731729745555872566725131138969503816583191563268211238856690860632172760442308735086739009065036056408448464992115791859453260236004273063766531175148064848780331259430757330962609518264253479958993335271433289054555221945056273819920 (Int.natCast_nonneg 4288695513734484809449652613173570916725763363113998665190424439507152862268941080261892131892058794401704421308932978326121560773620097502688259071352137740170782614183871620298641938826624328575499928936008072633731729745555872566725131138969503816583191563268211238856690860632172760442308735086739009065036056408448464992115791859453260236004273063766531175148064848780331259430757330962609518264253479958993335271433289054555221945056273819920))).add (cert_cmul_pos (cert_Umon_113_1) 5828820311725338304334014123084734140663805601838010729956735675162722611044069511090958300267389246909917563259791014752148563303694540757662568029142456405492735376505210260325952916878626099209534259339409870454121588552978157032690040133714705415286675558353496492915694189178446699687899703787468674456300577397999471612458261862140303241429300517385344268344385723263674677924098696196596920467500722013414309075582220136878634601333459925986392080 (Int.natCast_nonneg 5828820311725338304334014123084734140663805601838010729956735675162722611044069511090958300267389246909917563259791014752148563303694540757662568029142456405492735376505210260325952916878626099209534259339409870454121588552978157032690040133714705415286675558353496492915694189178446699687899703787468674456300577397999471612458261862140303241429300517385344268344385723263674677924098696196596920467500722013414309075582220136878634601333459925986392080))).add (cert_cmul_pos (cert_Umon_113_2) 35961448397319661351083149481503552770304736504755509280499150379616771936938162315384202564204842432841658443793491485621644660492475616680639066133439093398366161157077695625967270413448778365762179745526383467179436989338212693341713977488337099113003863358374360951459710527433657313108550202684184372471476892449926014372942790037097213619100230641063705789109196996730036919758518337381229740067097808953019564956764635375178559511486871793762488 (Int.natCast_nonneg 35961448397319661351083149481503552770304736504755509280499150379616771936938162315384202564204842432841658443793491485621644660492475616680639066133439093398366161157077695625967270413448778365762179745526383467179436989338212693341713977488337099113003863358374360951459710527433657313108550202684184372471476892449926014372942790037097213619100230641063705789109196996730036919758518337381229740067097808953019564956764635375178559511486871793762488))).add (cert_cmul_pos (cert_Umon_113_3) 458952409175410451354753442648164970889254933215783819096383626943736875798866626614297784824874999582704876850857197734992056936567449102990621384606442848111722949486399552833003877945003848876672954608950817076138536493198161264699499844103960684774757041492818853603276512970874538466851950510586558698562434614312076222650691656884250713284933412786180528119338396727725275639294886644917710346823092851735842864931786194771005635117024216934876301112 (Int.natCast_nonneg 458952409175410451354753442648164970889254933215783819096383626943736875798866626614297784824874999582704876850857197734992056936567449102990621384606442848111722949486399552833003877945003848876672954608950817076138536493198161264699499844103960684774757041492818853603276512970874538466851950510586558698562434614312076222650691656884250713284933412786180528119338396727725275639294886644917710346823092851735842864931786194771005635117024216934876301112))).add (cert_cmul_pos (cert_Umon_113_4) 23706284024888222317585193989471715726920223072657986417926401791590664908904146224118562842965992275659426895019125634250619068197399979651061463289323202084063385129701917862992100474020936888550293145018364688545006912904598342040763835799018697643376956831665032083285104596573945962505825983078289757998984681625291501200814199926427069787090942172679918705194526009256323809289191908962540026337333681235070042178291683838280808229013305608723329360 (Int.natCast_nonneg 23706284024888222317585193989471715726920223072657986417926401791590664908904146224118562842965992275659426895019125634250619068197399979651061463289323202084063385129701917862992100474020936888550293145018364688545006912904598342040763835799018697643376956831665032083285104596573945962505825983078289757998984681625291501200814199926427069787090942172679918705194526009256323809289191908962540026337333681235070042178291683838280808229013305608723329360))).add (cert_cmul_pos (cert_Umon_113_5) 5004029275911592793363871368590867890530888572918932532916669507908404119506393352263807949971674998199911129864186454624639809047692724197976318776028336286413224438473621516575370786364901359319525539479124106493617202027920542209980326628194256310318126755366779068737977451432406386197407252872669818190533305063419575224758418388819764650854565308273407004518714544649805618559422011847889695609365784863123939630380047931126488283855428937803609520 (Int.natCast_nonneg 5004029275911592793363871368590867890530888572918932532916669507908404119506393352263807949971674998199911129864186454624639809047692724197976318776028336286413224438473621516575370786364901359319525539479124106493617202027920542209980326628194256310318126755366779068737977451432406386197407252872669818190533305063419575224758418388819764650854565308273407004518714544649805618559422011847889695609365784863123939630380047931126488283855428937803609520))).add (cert_cmul_pos (cert_Umon_113_6) 14487781404921734221462277057595399677567628812993438063240378194001436221305205680443658732223147294780133387877185931532774598647315772639275376589493751354988531617598021786230184639425454145994843769118282099870712912341283336168647672022339744787975619696487629713089802637954142415951662580596716689828019203446795989133963386413492965120166431221486769461036647685092914313448583941364089687881302938252102174489938463463463094671188168462184804800 (Int.natCast_nonneg 14487781404921734221462277057595399677567628812993438063240378194001436221305205680443658732223147294780133387877185931532774598647315772639275376589493751354988531617598021786230184639425454145994843769118282099870712912341283336168647672022339744787975619696487629713089802637954142415951662580596716689828019203446795989133963386413492965120166431221486769461036647685092914313448583941364089687881302938252102174489938463463463094671188168462184804800))).add (cert_cmul_pos (cert_Umon_113_7) 38005814932083320832385972348278229959392929701997066652380323993535310431876558169663531128520841838411697404851693532156396418096834537170777356878542563638084594905306428526187005046578876503852214371734288461050526324942438152768636978270722929169100757764695976687885910452059745644819282807968737164310991891241650640209603638832790054165375720071598880512880787640188110655212464157341265378189892644520041977823791482915437753713273497729827679200 (Int.natCast_nonneg 38005814932083320832385972348278229959392929701997066652380323993535310431876558169663531128520841838411697404851693532156396418096834537170777356878542563638084594905306428526187005046578876503852214371734288461050526324942438152768636978270722929169100757764695976687885910452059745644819282807968737164310991891241650640209603638832790054165375720071598880512880787640188110655212464157341265378189892644520041977823791482915437753713273497729827679200))).add (cert_cmul_pos (cert_Umon_113_8) 53593331171280432069115427419713783004413250433785130737461618203293080765732504321709606330749953561717996817766330414051687095619610264824405740492265573139898168600993382242583562620481015850081437296233071549003840201124471841489933552784487390852537106061571055210301524457327355945006600063547064147081356748845711812715001613875076167307920916347116059987437524058317936498631414404663813157369637425009330404757340194558482450184119916906173722720 (Int.natCast_nonneg 53593331171280432069115427419713783004413250433785130737461618203293080765732504321709606330749953561717996817766330414051687095619610264824405740492265573139898168600993382242583562620481015850081437296233071549003840201124471841489933552784487390852537106061571055210301524457327355945006600063547064147081356748845711812715001613875076167307920916347116059987437524058317936498631414404663813157369637425009330404757340194558482450184119916906173722720))).add (cert_cmul_neg (cert_Umon_113_9) 15058062557251286391036762322574003699026512871995635376735793907262392245924565510603402239549767980022911536148601307427142189887956863742809712092697055209320347532679914467980408710881170213166619023260878808295084272903787675543651573337543160416466360267722038371715713773085944238655665054949616965446805095308500721864036367962847164640387189447162746801134693231067517253107323481093372518091324819974005088449732251124581789803575116962129540480 (Int.natCast_nonneg 15058062557251286391036762322574003699026512871995635376735793907262392245924565510603402239549767980022911536148601307427142189887956863742809712092697055209320347532679914467980408710881170213166619023260878808295084272903787675543651573337543160416466360267722038371715713773085944238655665054949616965446805095308500721864036367962847164640387189447162746801134693231067517253107323481093372518091324819974005088449732251124581789803575116962129540480))).add (cert_cmul_neg (cert_Umon_113_10) 45763255246962514718322236812177562888734980286973823521225533432284757277215957281858985724736719506100380672345765534362093613413051609870589937011280363161229712287079294636772516474568296922952043167460840182402464943114513035691555274590989128609103266105627944827828403353855932920468220644117740922918336639246316480194181869088159396871765176542294745844884450964630344074844656706511624786208393611213306174436422052497074365905968956355324028640 (Int.natCast_nonneg 45763255246962514718322236812177562888734980286973823521225533432284757277215957281858985724736719506100380672345765534362093613413051609870589937011280363161229712287079294636772516474568296922952043167460840182402464943114513035691555274590989128609103266105627944827828403353855932920468220644117740922918336639246316480194181869088159396871765176542294745844884450964630344074844656706511624786208393611213306174436422052497074365905968956355324028640))).add (cert_cmul_neg (cert_Umon_113_11) 23683419234338424612682587773954433888819278502801305531223546315925322885496966748002503124526227281507977523335682809790458113411747485663363887425567390394638698688736465912718471410058165666063530494220395795322408603199332543311314105123945454189606638790772253636872679374011261562812072488992651683799768610679058995465493352187702302416492561030441436696016345403276085952287133065244683160748968545187712306284532654871046030835914018724318080 (Int.natCast_nonneg 23683419234338424612682587773954433888819278502801305531223546315925322885496966748002503124526227281507977523335682809790458113411747485663363887425567390394638698688736465912718471410058165666063530494220395795322408603199332543311314105123945454189606638790772253636872679374011261562812072488992651683799768610679058995465493352187702302416492561030441436696016345403276085952287133065244683160748968545187712306284532654871046030835914018724318080))).add (cert_cmul_pos (cert_Umon_113_12) 233801875209147170319225384287622570358835585382366552819854322517715367278728035113164481180908076766891481594625046870282608923596308403774082040231158854292541744120327144317269429638443040719932144040209305494216598598097017323306945146121063226932562968256738223252285306298447208187022033580320525727364508167354074616794669022410730104199390328644221411556822142036192552042767278832105021217648043048145446645830276374177179630163020423209276160 (Int.natCast_nonneg 233801875209147170319225384287622570358835585382366552819854322517715367278728035113164481180908076766891481594625046870282608923596308403774082040231158854292541744120327144317269429638443040719932144040209305494216598598097017323306945146121063226932562968256738223252285306298447208187022033580320525727364508167354074616794669022410730104199390328644221411556822142036192552042767278832105021217648043048145446645830276374177179630163020423209276160))).add (cert_cmul_pos (cert_Umon_113_13) 40416330852157316346712530901990943879011183118785993850194139876114099404420256120288512237421858012710088708246545951559687559720104851822261177123004567319842011394902293575614277208233233905045422229865489245256902015541091566445971145298088937154469145023071772149449030456633125126664455862591197943922945083689176738103294422414636196333219186768496357399178659864263840346417702367713584440647076525420033053910487776838641254410641238686814080 (Int.natCast_nonneg 40416330852157316346712530901990943879011183118785993850194139876114099404420256120288512237421858012710088708246545951559687559720104851822261177123004567319842011394902293575614277208233233905045422229865489245256902015541091566445971145298088937154469145023071772149449030456633125126664455862591197943922945083689176738103294422414636196333219186768496357399178659864263840346417702367713584440647076525420033053910487776838641254410641238686814080))).add (cert_cmul_pos (cert_Umon_113_14) 69065528301036199378554595599395626414194524029778752106030455596075361482792043667791973866290946019760066433937184030271254049522570887293240990322066867371624799855313512996976023917731567126883809988802657327564816749095701108827187559316209673710811999414549977326583980342151556289684440048462002111109142796668160035844418539464027638625680414090121970242062295169854153246751850260110283782497457544601850495864667927513815202921466755720825986240 (Int.natCast_nonneg 69065528301036199378554595599395626414194524029778752106030455596075361482792043667791973866290946019760066433937184030271254049522570887293240990322066867371624799855313512996976023917731567126883809988802657327564816749095701108827187559316209673710811999414549977326583980342151556289684440048462002111109142796668160035844418539464027638625680414090121970242062295169854153246751850260110283782497457544601850495864667927513815202921466755720825986240))).add (cert_cmul_pos (cert_Umon_113_15) 85426563018365854861338512813781162564339451898320019050041384955868680951011590165618202804083163183211952488583534568107677187264820451000134436386095285390522837307304329486634452618559924828283620777965606908045547193238543501844757616330133626792186813604348362135263830846067619066851477996997594845044119624317397614443773880195232416125321333222068007970721638036226265782417942849792077055021863208215993888952550993034753291721032390444254318400 (Int.natCast_nonneg 85426563018365854861338512813781162564339451898320019050041384955868680951011590165618202804083163183211952488583534568107677187264820451000134436386095285390522837307304329486634452618559924828283620777965606908045547193238543501844757616330133626792186813604348362135263830846067619066851477996997594845044119624317397614443773880195232416125321333222068007970721638036226265782417942849792077055021863208215993888952550993034753291721032390444254318400))).add (cert_cmul_neg (cert_Umon_113_16) 35003167110088803272978560582261436506850958244428931085300326492575409181075085335831810223706856524974284454120028999980754120157167048223845969895008193517034224101046145198339340870062474320897482035525326883088032381224862579290412607754481020783840778277915593609751496100397409698271003965383605498750498472235478899124698692527466189719946926003322930438950894818096501316034209073449698803463194385332836962435019304615338252508665899535960112800 (Int.natCast_nonneg 35003167110088803272978560582261436506850958244428931085300326492575409181075085335831810223706856524974284454120028999980754120157167048223845969895008193517034224101046145198339340870062474320897482035525326883088032381224862579290412607754481020783840778277915593609751496100397409698271003965383605498750498472235478899124698692527466189719946926003322930438950894818096501316034209073449698803463194385332836962435019304615338252508665899535960112800))).add (cert_cmul_neg (cert_Umon_113_17) 101806265446551603650536681408392131242681239145312555749652072690389749480992645256377876360530581819439361357592073848672101545138373972362319147939014828240650639622606471437176518796630804558393166392486731466613912064914905404112365438245971300621757430808880669810956898373928558809808618686977302942369429855025794187988270925141740291486379319060887993106999600805356850902252564460165925114759669603673260333769551517832780340814899012792771772640 (Int.natCast_nonneg 101806265446551603650536681408392131242681239145312555749652072690389749480992645256377876360530581819439361357592073848672101545138373972362319147939014828240650639622606471437176518796630804558393166392486731466613912064914905404112365438245971300621757430808880669810956898373928558809808618686977302942369429855025794187988270925141740291486379319060887993106999600805356850902252564460165925114759669603673260333769551517832780340814899012792771772640))).add (cert_cmul_pos (cert_Umon_113_18) 35197723211270090378622376315555676128900118534296751151069799538722800627974849982466052530440043684724709238490665148503778808927712917967591650750868659318068935384372629792354521501294160684074674057971713419884763583870834406716549730258612440370717410689334326250730014668781730205524860977460312317807315270028636215329225413469843417818138358636274880294262119176285495325225644388866635571939161975353754606980158390855617156090699596120634879360 (Int.natCast_nonneg 35197723211270090378622376315555676128900118534296751151069799538722800627974849982466052530440043684724709238490665148503778808927712917967591650750868659318068935384372629792354521501294160684074674057971713419884763583870834406716549730258612440370717410689334326250730014668781730205524860977460312317807315270028636215329225413469843417818138358636274880294262119176285495325225644388866635571939161975353754606980158390855617156090699596120634879360))).add (cert_cmul_neg (cert_Umon_113_19) 131060603032556152900389964172603286355080613578214212820477677192600212504934339125933135808131364298023654343877115344296405577359972777270280637743378469642846091030086703532253967222005558550529781539055291740301712393741736363686213609048453032631456318065881136144210265436687169886583639602110166290185005580744235600026265645070181809579215365105570205375544349987755124375404691883488144448210801520177977806063607295803625193894633270927983688160 (Int.natCast_nonneg 131060603032556152900389964172603286355080613578214212820477677192600212504934339125933135808131364298023654343877115344296405577359972777270280637743378469642846091030086703532253967222005558550529781539055291740301712393741736363686213609048453032631456318065881136144210265436687169886583639602110166290185005580744235600026265645070181809579215365105570205375544349987755124375404691883488144448210801520177977806063607295803625193894633270927983688160))).add (cert_cmul_pos (cert_Umon_113_20) 540456685561244776129753039037191658338259642943696754223324600831442180254590044021568912691921200499817417993139902082706123572911568119603397259018686854744031214342581068268734852623677227013814175854185825066990024160808567420361165407720903411678874552266330298750992371128127220353699617222314939829754469889961530515054970632089210244965395047419400358646725536531697019521061145256225325089136247351644631774528796999424573372174718010191129600 (Int.natCast_nonneg 540456685561244776129753039037191658338259642943696754223324600831442180254590044021568912691921200499817417993139902082706123572911568119603397259018686854744031214342581068268734852623677227013814175854185825066990024160808567420361165407720903411678874552266330298750992371128127220353699617222314939829754469889961530515054970632089210244965395047419400358646725536531697019521061145256225325089136247351644631774528796999424573372174718010191129600))).add (cert_cmul_neg (cert_Umon_113_21) 359689428563551087704600338269913353508578799543724840145213497720345753353986634209661248897898096560745134056456627871661965996995971194355029179044868893429248316800345299358512537963174069996226641927044615415856769852460607892943544694914985278663232486830684366595368471739131553144801597190539912722352964223519131002866247499954380113309194274397813303967167253098031401160412145917851218240871507446802697656354389616371528075746113081459861120 (Int.natCast_nonneg 359689428563551087704600338269913353508578799543724840145213497720345753353986634209661248897898096560745134056456627871661965996995971194355029179044868893429248316800345299358512537963174069996226641927044615415856769852460607892943544694914985278663232486830684366595368471739131553144801597190539912722352964223519131002866247499954380113309194274397813303967167253098031401160412145917851218240871507446802697656354389616371528075746113081459861120))).add (cert_cmul_pos (cert_Umon_113_22) 253050647488778931536527292130758986286927385692409547114290594322883141554436972223632773577011589967892378171019252111535107879743131939484027594068588794722312443081294087374013947963620081593208033238634859636405589196058312851601141522124887705268792933633706801484131661232917989790633583759475481040303622849447461647969678279682166237011232083724601580721128252363426708552652544648392887659738309596875785305280561049256484646085858708269130240 (Int.natCast_nonneg 253050647488778931536527292130758986286927385692409547114290594322883141554436972223632773577011589967892378171019252111535107879743131939484027594068588794722312443081294087374013947963620081593208033238634859636405589196058312851601141522124887705268792933633706801484131661232917989790633583759475481040303622849447461647969678279682166237011232083724601580721128252363426708552652544648392887659738309596875785305280561049256484646085858708269130240))).add (cert_cmul_neg (cert_Umon_113_23) 113920199027974361001876933950985419147034685063194538734767926874904133875434535689914928650898514623742236630115413975971413466630695156229008101688547913085153194936551588551268095242269840088991464175558292553570265747043180840581129196785729107161796768089079063848252917927842364314232167504740756989021610428345821332253858036813357909238827667314865156937658866769915742535786841693157879492861195831371439310436038595502306555397481947367901611040 (Int.natCast_nonneg 113920199027974361001876933950985419147034685063194538734767926874904133875434535689914928650898514623742236630115413975971413466630695156229008101688547913085153194936551588551268095242269840088991464175558292553570265747043180840581129196785729107161796768089079063848252917927842364314232167504740756989021610428345821332253858036813357909238827667314865156937658866769915742535786841693157879492861195831371439310436038595502306555397481947367901611040))).add (cert_cmul_neg (cert_Umon_113_24) 149667708923601650992391893620457079803656143262495451630380816058964043263268330290174409545583263558666383709530267013143126169955180616513251636679690035528122290854666817620510975290661141784451310663993793929570341973664155577030456649187408543065505774097949193898338612984893740751962660625749184906477978434533246411916783460137563593555205378160731014521673494641318659596053419179831314892395072111589995590741118369131839887319261656237918501120 (Int.natCast_nonneg 149667708923601650992391893620457079803656143262495451630380816058964043263268330290174409545583263558666383709530267013143126169955180616513251636679690035528122290854666817620510975290661141784451310663993793929570341973664155577030456649187408543065505774097949193898338612984893740751962660625749184906477978434533246411916783460137563593555205378160731014521673494641318659596053419179831314892395072111589995590741118369131839887319261656237918501120))).add (cert_cmul_neg (cert_Umon_113_25) 193622950575911778815050089739072273968167466760251076313750968336040539219834783765883313224684328820593626799757713102601865780256235478372232989560700022901742171904455422952751891513464884817237163550408720582743366239037093897559831009731237488199252644588452554723437257875500836745928198212856684461679749485965581887061830981192869718428062700005227890506927556677652909476751951140956599504094782267988676865248951192614639167689403956244727030080 (Int.natCast_nonneg 193622950575911778815050089739072273968167466760251076313750968336040539219834783765883313224684328820593626799757713102601865780256235478372232989560700022901742171904455422952751891513464884817237163550408720582743366239037093897559831009731237488199252644588452554723437257875500836745928198212856684461679749485965581887061830981192869718428062700005227890506927556677652909476751951140956599504094782267988676865248951192614639167689403956244727030080))).add (cert_cmul_pos (cert_Umon_113_26) 36352318803297172442643924155481963426389268533097753375881069541738104237280775350649128311799447403865326047166469298561692897723895733599066251647500400110000922588489605669749587838256799601699690127070300547963557115024360431956283436282634064877510825541984237510412933164995610441222086624501803880364865468688210856896490574213993636815875843394465206750329276361844446239653557387787586249592908992805781478697192416254757248315968245913626240 (Int.natCast_nonneg 36352318803297172442643924155481963426389268533097753375881069541738104237280775350649128311799447403865326047166469298561692897723895733599066251647500400110000922588489605669749587838256799601699690127070300547963557115024360431956283436282634064877510825541984237510412933164995610441222086624501803880364865468688210856896490574213993636815875843394465206750329276361844446239653557387787586249592908992805781478697192416254757248315968245913626240))).add (cert_cmul_neg (cert_Umon_113_27) 584448799334210597448471300384889259862587040039974816332548091010238275396361956592199243255526491142380022218219289672785514421915419956426515443638872160211473670386424696729352649731211508709311748019989623950337338193073272670482778790732730777735073429850254782500471365907180418887229015591969096336754000583093560556828980674208436979632096554122750747259367528447971919422678350225203315590207463753185837155193470456445895563985793616734701440 (Int.natCast_nonneg 584448799334210597448471300384889259862587040039974816332548091010238275396361956592199243255526491142380022218219289672785514421915419956426515443638872160211473670386424696729352649731211508709311748019989623950337338193073272670482778790732730777735073429850254782500471365907180418887229015591969096336754000583093560556828980674208436979632096554122750747259367528447971919422678350225203315590207463753185837155193470456445895563985793616734701440))).add (cert_cmul_pos (cert_Umon_113_28) 275536573279630360078706412188314413623844440781797482560753914730787091250000671140434260256345402388297029999472199807122851144027707669871907316515879125803631003431878720535726693904008316693999325870158421635415052063399420298368028622277065036803705927296716822117766257383489134569565858803311924984500403412864015030659691707224163530110281187723821507063096120748067139363378329407781640735582781654266477700008763850674354854906920287823226240 (Int.natCast_nonneg 275536573279630360078706412188314413623844440781797482560753914730787091250000671140434260256345402388297029999472199807122851144027707669871907316515879125803631003431878720535726693904008316693999325870158421635415052063399420298368028622277065036803705927296716822117766257383489134569565858803311924984500403412864015030659691707224163530110281187723821507063096120748067139363378329407781640735582781654266477700008763850674354854906920287823226240))).add (cert_cmul_neg (cert_Umon_113_29) 679692387674448827010860412754301480653375931786887729374961796452980082140886172188418732255768950391194273147666704597172729677091014997255973802989980328548385633204645184911439228659597597205460673753964336558438659045643529246507178501725096395414512753051826456321700392127054964513085440794346757294087715357991010302431147245471307959088696511996806078564278783612439472273747570255461677616819070790726851576677916836053185731753858960850887680 (Int.natCast_nonneg 679692387674448827010860412754301480653375931786887729374961796452980082140886172188418732255768950391194273147666704597172729677091014997255973802989980328548385633204645184911439228659597597205460673753964336558438659045643529246507178501725096395414512753051826456321700392127054964513085440794346757294087715357991010302431147245471307959088696511996806078564278783612439472273747570255461677616819070790726851576677916836053185731753858960850887680))).add (cert_cmul_neg (cert_Umon_113_31) 417355686350862835562281840729654135932293560952291736711719060963920695635187201633242428935612068393838999913336434777508327951498213753297335233532170118189026801861375374932358478176066327721954754412061548336879671698007922701356401377678962347828462627372678069145409740095640971195497849944682526765354191217730280955179865136819216618415035972926637288172394564688774653394524674991821294075596881813242649971533118684380816614710868812363672 (Int.natCast_nonneg 417355686350862835562281840729654135932293560952291736711719060963920695635187201633242428935612068393838999913336434777508327951498213753297335233532170118189026801861375374932358478176066327721954754412061548336879671698007922701356401377678962347828462627372678069145409740095640971195497849944682526765354191217730280955179865136819216618415035972926637288172394564688774653394524674991821294075596881813242649971533118684380816614710868812363672))).add (cert_cmul_neg (cert_Umon_113_32) 4107199666721996541443048896641128361339499040257212804395969179683331400290578802645958177446252122783207596183525085668522171837292016800351463779807034325165191031108427789918915367409456887043622827803059785718214287201520779839776938441046909736920369563265365098467118161561743891165687992397018397486093389792639810196680269621073481739977991002028196172376509738447634196769898225608312282493887608541508668864389406970375911920913954188599060088 (Int.natCast_nonneg 4107199666721996541443048896641128361339499040257212804395969179683331400290578802645958177446252122783207596183525085668522171837292016800351463779807034325165191031108427789918915367409456887043622827803059785718214287201520779839776938441046909736920369563265365098467118161561743891165687992397018397486093389792639810196680269621073481739977991002028196172376509738447634196769898225608312282493887608541508668864389406970375911920913954188599060088))).add (cert_cmul_pos (cert_Umon_113_33) 1697684404809526371999201340054524446932000850788628032322018682236052153181850744073617127293867024352204835990787832580900810938294586218181699688332170103614553235645539950574061166069068926745125714221385262002819252765179649861194452829242698139344142994296255038489381496261688759644921393790764126521792277126487287814638051919929476057603809144635001940560123560148438293402717745298364198826493005815712680427785763768044890292473758639495172800 (Int.natCast_nonneg 1697684404809526371999201340054524446932000850788628032322018682236052153181850744073617127293867024352204835990787832580900810938294586218181699688332170103614553235645539950574061166069068926745125714221385262002819252765179649861194452829242698139344142994296255038489381496261688759644921393790764126521792277126487287814638051919929476057603809144635001940560123560148438293402717745298364198826493005815712680427785763768044890292473758639495172800))).add (cert_cmul_pos (cert_Umon_113_34) 363802463139783949353274300949561449086051938558643350979932481224493645769998087427588710734841270673467534254682324707264194377829710557558642164740634058125243770866184174835023951890011967215221579162174816086992272372127945639965272958004806519837495114281880561176504473958516448832446909370735481740217065324240752534015267162315997758903348668587959364249954848141647215123712351741241489665325010586160274580128649906892834456800952291860732160 (Int.natCast_nonneg 363802463139783949353274300949561449086051938558643350979932481224493645769998087427588710734841270673467534254682324707264194377829710557558642164740634058125243770866184174835023951890011967215221579162174816086992272372127945639965272958004806519837495114281880561176504473958516448832446909370735481740217065324240752534015267162315997758903348668587959364249954848141647215123712351741241489665325010586160274580128649906892834456800952291860732160))).add (cert_cmul_neg (cert_Umon_113_35) 1589156335030610235359808233274605482166784867279974144097550249034611515555206298398031742853882234242876559780457115385444719953624408368502716822357506768652125841571144246505386789539308433854670525633163233855928620894947925977209884564684123590685005529528358670439924927199251245078396366406359728789317307944008290512785272415695401732910316475300973147312348450696758385541701777253597618680960377585049895179546922802807418786950480304975086400 (Int.natCast_nonneg 1589156335030610235359808233274605482166784867279974144097550249034611515555206298398031742853882234242876559780457115385444719953624408368502716822357506768652125841571144246505386789539308433854670525633163233855928620894947925977209884564684123590685005529528358670439924927199251245078396366406359728789317307944008290512785272415695401732910316475300973147312348450696758385541701777253597618680960377585049895179546922802807418786950480304975086400))).add (cert_cmul_neg (cert_Umon_113_36) 1166078536269002378300628010018060810101826245387501838991623131453948909436134149256442905538158637843016140541349890892777361708957749942705335880160588069963278682712926775875682654465680643730361447091672008527240426465662302698989553569186409281415808746653955481228483065316045961710031826973128463970533001366338095604463204706133766402360936265750242841384856192691625876953378739110458421481716894088599551633082402145534768538510656619933472640 (Int.natCast_nonneg 1166078536269002378300628010018060810101826245387501838991623131453948909436134149256442905538158637843016140541349890892777361708957749942705335880160588069963278682712926775875682654465680643730361447091672008527240426465662302698989553569186409281415808746653955481228483065316045961710031826973128463970533001366338095604463204706133766402360936265750242841384856192691625876953378739110458421481716894088599551633082402145534768538510656619933472640))).add (cert_cmul_pos (cert_Umon_113_37) 190730928273114135990000380734736214846314197749570563662149391179376239140935680025548565479841229679342644818933384224683637461652275468711844530974939959487389166847246255262134120528944799700714195779882501053634637785782034580375185490091407404402680957814323068011302641969992754452011446949438866181061635850687846741813922482010241693100305260595074836332293215337262980042818076677107259778125652483255333299289370652425585686410627678545665600 (Int.natCast_nonneg 190730928273114135990000380734736214846314197749570563662149391179376239140935680025548565479841229679342644818933384224683637461652275468711844530974939959487389166847246255262134120528944799700714195779882501053634637785782034580375185490091407404402680957814323068011302641969992754452011446949438866181061635850687846741813922482010241693100305260595074836332293215337262980042818076677107259778125652483255333299289370652425585686410627678545665600))).add (cert_cmul_pos (cert_Umon_113_38) 1476503635400938074720782681579537024735226330564960039299288639442465022564223575483273850798163767676936841113563256357542324346341180091414478220178357832220869565785356115610926712425747921299368197844902472674565554945883611377847158293689758563572847344337478533997850661063603943323470687362540997787174575497509255455838777125411006619790744969616024830288004151431398624983979001506009715714274993544088379080372198708393747820162553954000297600 (Int.natCast_nonneg 1476503635400938074720782681579537024735226330564960039299288639442465022564223575483273850798163767676936841113563256357542324346341180091414478220178357832220869565785356115610926712425747921299368197844902472674565554945883611377847158293689758563572847344337478533997850661063603943323470687362540997787174575497509255455838777125411006619790744969616024830288004151431398624983979001506009715714274993544088379080372198708393747820162553954000297600)))
  have hF : Cert BBb_113 114 F113 eFb_113 mFb_113 := cert_mod_eq ((((((((((((((((((((((((((((((cert_cmul_pos (cert_e4B_113) 69 (Int.natCast_nonneg 69))).add (cert_cmul_pos (cert_e4NB_113) 1264131 (Int.natCast_nonneg 1264131))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 0) (by decide))) 69055 (Int.natCast_nonneg 69055))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 1) (by decide))) 116250 (Int.natCast_nonneg 116250))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 2) (by decide))) 211254 (Int.natCast_nonneg 211254))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 4) (by decide))) 134397 (Int.natCast_nonneg 134397))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 5) (by decide))) 194899 (Int.natCast_nonneg 194899))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 7) (by decide))) 109563 (Int.natCast_nonneg 109563))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 8) (by decide))) 76357 (Int.natCast_nonneg 76357))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 10) (by decide))) 103967 (Int.natCast_nonneg 103967))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 11) (by decide))) 42278 (Int.natCast_nonneg 42278))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 12) (by decide))) 67797 (Int.natCast_nonneg 67797))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 1) (by decide))) 214980 (Int.natCast_nonneg 214980))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 2) (by decide))) 74325 (Int.natCast_nonneg 74325))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 4) (by decide))) 203459 (Int.natCast_nonneg 203459))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 5) (by decide))) 243331 (Int.natCast_nonneg 243331))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 7) (by decide))) 11923 (Int.natCast_nonneg 11923))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 8) (by decide))) 263641 (Int.natCast_nonneg 263641))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 10) (by decide))) 172747 (Int.natCast_nonneg 172747))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 11) (by decide))) 79028 (Int.natCast_nonneg 79028))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 12) (by decide))) 193380 (Int.natCast_nonneg 193380))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 2) (by decide))) 456874 (Int.natCast_nonneg 456874))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 4) (by decide))) 591844 (Int.natCast_nonneg 591844))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 5) (by decide))) 519732 (Int.natCast_nonneg 519732))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 10) (by decide))) 16485 (Int.natCast_nonneg 16485))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 11) (by decide))) 83369 (Int.natCast_nonneg 83369))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 12) (by decide))) 228121 (Int.natCast_nonneg 228121))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 4) (by decide)) (cert_thB_113 (k := 10) (by decide))) 213353 (Int.natCast_nonneg 213353))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 4) (by decide)) (cert_thB_113 (k := 11) (by decide))) 103599 (Int.natCast_nonneg 103599)))
  have hP : Cert BBb_113 114 Part113Z ePartb_113 mPartb_113 := cert_mod_eq ((((((((((((((((((((((((((((((cert_cmul_pos (cert_e4NB_113) 11250267909 (Int.natCast_nonneg 11250267909))).add (cert_cmul_pos (cert_e4B_113) 1264131 (Int.natCast_nonneg 1264131))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 0) (by decide))) 881763295 (Int.natCast_nonneg 881763295))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 1) (by decide))) 1484396250 (Int.natCast_nonneg 1484396250))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 2) (by decide))) 2697502326 (Int.natCast_nonneg 2697502326))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 4) (by decide))) 1716115293 (Int.natCast_nonneg 1716115293))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 5) (by decide))) 2488665331 (Int.natCast_nonneg 2488665331))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 7) (by decide))) 1399009947 (Int.natCast_nonneg 1399009947))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 8) (by decide))) 975002533 (Int.natCast_nonneg 975002533))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 13) (by decide))) 1327554623 (Int.natCast_nonneg 1327554623))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 14) (by decide))) 539847782 (Int.natCast_nonneg 539847782))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 0) (by decide)) (cert_thB_113 (k := 15) (by decide))) 865699893 (Int.natCast_nonneg 865699893))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 1) (by decide))) 2745079620 (Int.natCast_nonneg 2745079620))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 2) (by decide))) 949055925 (Int.natCast_nonneg 949055925))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 4) (by decide))) 2597967971 (Int.natCast_nonneg 2597967971))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 5) (by decide))) 3107093539 (Int.natCast_nonneg 3107093539))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 7) (by decide))) 152244787 (Int.natCast_nonneg 152244787))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 8) (by decide))) 3366431929 (Int.natCast_nonneg 3366431929))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 13) (by decide))) 2205806443 (Int.natCast_nonneg 2205806443))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 14) (by decide))) 1009108532 (Int.natCast_nonneg 1009108532))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 1) (by decide)) (cert_thB_113 (k := 15) (by decide))) 2469269220 (Int.natCast_nonneg 2469269220))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 2) (by decide))) 5833824106 (Int.natCast_nonneg 5833824106))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 4) (by decide))) 7557256036 (Int.natCast_nonneg 7557256036))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 5) (by decide))) 6636457908 (Int.natCast_nonneg 6636457908))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 13) (by decide))) 210496965 (Int.natCast_nonneg 210496965))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 14) (by decide))) 1064538761 (Int.natCast_nonneg 1064538761))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 2) (by decide)) (cert_thB_113 (k := 15) (by decide))) 2912877049 (Int.natCast_nonneg 2912877049))).add (cert_cmul_pos (cert_mul_modP (cert_thB_113 (k := 4) (by decide)) (cert_thB_113 (k := 13) (by decide))) 2724304457 (Int.natCast_nonneg 2724304457))).add (cert_cmul_neg (cert_mul_modP (cert_thB_113 (k := 4) (by decide)) (cert_thB_113 (k := 14) (by decide))) 1322855631 (Int.natCast_nonneg 1322855631)))
  have hE0 : Cert BBb_113 114 (etaSymZ 113) eE0b_113 mE0b_113 :=
    cert_etaSymZ_pure cert_pentB_113 cert_pentNB_113
  exact ((cert_mul_modP hU hF).add (cert_mul_modP hV hP)).sub (cert_cmul_pos (hE0) 3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 (Int.natCast_nonneg 3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000))

theorem sturm_bezout_113 :
    ModularForm.mcast (by norm_num) (U113_int_fd.form.mul F113_fd.form) +
      ModularForm.mcast (by norm_num) (V113_int_fd.form.mul Part113MF) =
    (3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℂ) • etaSymFormN 113 (by norm_num) := by
  have hw : (Γ0N 113).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 113
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_113] at hi
  have hiM : i ≤ 114 := by simpa using hi
  rw [hw]
  let L1 : ModularForm (Γ0N 113) 12 := ModularForm.mcast (by norm_num) (U113_int_fd.form.mul F113_fd.form)
  let L2 : ModularForm (Γ0N 113) 12 := ModularForm.mcast (by norm_num) (V113_int_fd.form.mul Part113MF)
  have ha1 := ModularFormClass.analyticAt_cuspFunction_zero L1 one_pos (one_mem_strictPeriods_Gamma0_map 113)
  have ha2 := ModularFormClass.analyticAt_cuspFunction_zero L2 one_pos (one_mem_strictPeriods_Gamma0_map 113)
  have haE := ModularFormClass.analyticAt_cuspFunction_zero (etaSymFormN 113 (by norm_num)) one_pos (one_mem_strictPeriods_Gamma0_map 113)
  have hL : qExpansion 1 (⇑(L1 + L2)) = PowerSeries.map (Int.castRingHom ℂ) (U113Z * F113 + V113Z * Part113Z) := by
    rw [FunLike.coe_add, UpperHalfPlane.qExpansion_add ha1 ha2,
      show qExpansion 1 ⇑L1 = qExpansion 1 ⇑(U113_int_fd.form.mul F113_fd.form) from ModularForm.qExpansion_mcast _ _ _,
      show qExpansion 1 ⇑L2 = qExpansion 1 ⇑(V113_int_fd.form.mul Part113MF) from ModularForm.qExpansion_mcast _ _ _,
      qExpansion_mul', qExpansion_mul', ← map_U113Z, ← map_V113Z, F113_fd_form, ← map_F113, ← map_Part113Z]
    simp only [map_add, map_mul]
  have hR : qExpansion 1 (⇑((3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℂ) • etaSymFormN 113 (by norm_num))) =
      PowerSeries.map (Int.castRingHom ℂ) (C 3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 * etaSymZ 113) := by
    rw [FunLike.coe_smul, UpperHalfPlane.qExpansion_smul haE, ← map_etaSymZ 113 (by norm_num), map_mul, map_C, smul_eq_C_mul]
    simp only [eq_intCast, Int.cast_ofNat]
  change (coeff i) (qExpansion 1 (⇑(L1 + L2))) = _
  rw [hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map]
  congr 1
  have h0 := (cert_Bez_113).coeff_eq_zero eBez_113_mod mBez_113_lt i hiM
  rw [map_sub, sub_eq_zero] at h0
  exact h0

theorem bezout_113_eq (τ : ℍ) :
    U113_fd.form τ * F113_fd.form τ + V113_fd.form τ * ((113 : ℂ) ^ (-2 : ℤ) * F113_fd.dual τ) =
      etaSymFormN 113 (by norm_num) τ := by
  have h := congrFun (congrArg DFunLike.coe sturm_bezout_113) τ
  change U113_int_fd.form τ * F113_fd.form τ + V113_int_fd.form τ * F113_fd.dual τ =
      (3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℂ) * etaSymFormN 113 (by norm_num) τ at h
  change ((1 / (3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℚ) : ℚ) : ℂ) * U113_int_fd.form τ * F113_fd.form τ +
      (((12769 : ℚ) / (3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℚ) : ℚ) : ℂ) * V113_int_fd.form τ * ((113 : ℂ) ^ (-2 : ℤ) * F113_fd.dual τ) = _
  have hD : (3915633561454953849866811308105235872776288091758084512501440370178975591825839049011114666501070707101872269783478181881064946015674444499608018343528928357291776283225868429550034886527341408796256092589790097668188924881069499566551517156151526714853212077343319651023371775609963864367612870817788542090524321070899820842108890460016553534541300400608945675489718233147671162583420393103240715151445420996230152538665471072228451593898592277698143256576000000 : ℂ) ≠ 0 := by norm_num
  have hN0 : (113 : ℂ) ≠ 0 := by norm_num
  push_cast
  rw [_root_.zpow_neg, _root_.zpow_ofNat]
  field_simp [hD, hN0]
  linear_combination (12769 : ℂ) * h

end TauTrack.Level113
