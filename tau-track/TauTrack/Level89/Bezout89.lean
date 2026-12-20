/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.X089
public import TauTrack.Level89.EtaCert89
public import TauTrack.Level89.Bezout89_Raw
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
# Weight-12 Bézout identity for `89b1` (`wt4_fricke`, Sturm bound 90)
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.Level89

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerBridge.Instances

theorem fact_prime_89_bez : Fact (Nat.Prime 89) := ⟨prime_89⟩
attribute [local instance] fact_prime_89_bez

/-! ## 1. Unimodular Fricke dual lattice isometries and `FrickeDualMF` generators -/

theorem dual_thetaForm_89_0 : g89_0.dual.thetaForm = g89_0.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 1; 0, 1, 0, 0; 1, -1, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_0.G * P = g89_0.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_0 g89_0.dual P hdet hG).symm

theorem dual_thetaForm_89_1 : g89_1.dual.thetaForm = g89_1.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_1.G * P = g89_1.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_1 g89_1.dual P hdet hG).symm

theorem dual_thetaForm_89_2 : g89_2.dual.thetaForm = g89_2.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_2.G * P = g89_2.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_2 g89_2.dual P hdet hG).symm

theorem dual_thetaForm_89_4 : g89_4.dual.thetaForm = g89_4.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_4.G * P = g89_4.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_4 g89_4.dual P hdet hG).symm

theorem dual_thetaForm_89_5 : g89_5.dual.thetaForm = g89_5.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_5.G * P = g89_5.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_5 g89_5.dual P hdet hG).symm

theorem dual_thetaForm_89_6 : g89_6.dual.thetaForm = g89_6.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, -1; 0, -1, 1, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_6.G * P = g89_6.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_6 g89_6.dual P hdet hG).symm

theorem dual_thetaForm_89_7 : g89_7.dual.thetaForm = g89_7.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_7.G * P = g89_7.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_7 g89_7.dual P hdet hG).symm

theorem dual_thetaForm_89_8 : g89_8.dual.thetaForm = g89_9.thetaForm := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    exact this
  have hG : Pᵀ * g89_9.G * P = g89_8.dual.G :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exact (EvenQuatGram.thetaForm_eq_of_isometry g89_9 g89_8.dual P hdet hG).symm

def thFD_89_0 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_0
def thFD_89_1 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_1
def thFD_89_2 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_2
def thFD_89_4 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_4
def thFD_89_5 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_5
def thFD_89_6 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_6
def thFD_89_7 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_7
def thFD_89_8 : FrickeDualMF 89 2 := FrickeDualMF.thetaOfEvenQuat g89_8

def F89_fd : FrickeDualMF 89 4 := (((((((((((((((((((((((FrickeDualMF.smul (21 : ℚ) (FrickeDualMF.E4 89))).add (FrickeDualMF.smul (784179 : ℚ) (FrickeDualMF.E4N 89))).add (FrickeDualMF.smul (-43788 : ℚ) (thFD_89_0.mul thFD_89_0))).add (FrickeDualMF.smul (-4950 : ℚ) (thFD_89_0.mul thFD_89_1))).add (FrickeDualMF.smul (77904 : ℚ) (thFD_89_0.mul thFD_89_2))).add (FrickeDualMF.smul (-124296 : ℚ) (thFD_89_0.mul thFD_89_4))).add (FrickeDualMF.smul (-212779 : ℚ) (thFD_89_0.mul thFD_89_5))).add (FrickeDualMF.smul (41842 : ℚ) (thFD_89_0.mul thFD_89_6))).add (FrickeDualMF.smul (-36425 : ℚ) (thFD_89_0.mul thFD_89_7))).add (FrickeDualMF.smul (90054 : ℚ) (thFD_89_0.mul thFD_89_8))).add (FrickeDualMF.smul (254126 : ℚ) (thFD_89_1.mul thFD_89_1))).add (FrickeDualMF.smul (33492 : ℚ) (thFD_89_1.mul thFD_89_2))).add (FrickeDualMF.smul (-475910 : ℚ) (thFD_89_1.mul thFD_89_4))).add (FrickeDualMF.smul (-162919 : ℚ) (thFD_89_1.mul thFD_89_5))).add (FrickeDualMF.smul (164012 : ℚ) (thFD_89_1.mul thFD_89_6))).add (FrickeDualMF.smul (-35933 : ℚ) (thFD_89_1.mul thFD_89_7))).add (FrickeDualMF.smul (189708 : ℚ) (thFD_89_1.mul thFD_89_8))).add (FrickeDualMF.smul (-40304 : ℚ) (thFD_89_2.mul thFD_89_2))).add (FrickeDualMF.smul (-95238 : ℚ) (thFD_89_2.mul thFD_89_8))).add (FrickeDualMF.smul (-289954 : ℚ) (thFD_89_4.mul thFD_89_8))).add (FrickeDualMF.smul (-135144 : ℚ) (thFD_89_5.mul thFD_89_8))).add (FrickeDualMF.smul (-62624 : ℚ) (thFD_89_6.mul thFD_89_8))).add (FrickeDualMF.smul (84926 : ℚ) (thFD_89_7.mul thFD_89_8))
def G89_fd : FrickeDualMF 89 4 := (((((((((((((((((((((((FrickeDualMF.smul (199 : ℚ) (FrickeDualMF.E4 89))).add (FrickeDualMF.smul (958441 : ℚ) (FrickeDualMF.E4N 89))).add (FrickeDualMF.smul (-53825 : ℚ) (thFD_89_0.mul thFD_89_0))).add (FrickeDualMF.smul (96300 : ℚ) (thFD_89_0.mul thFD_89_1))).add (FrickeDualMF.smul (1822 : ℚ) (thFD_89_0.mul thFD_89_2))).add (FrickeDualMF.smul (-168839 : ℚ) (thFD_89_0.mul thFD_89_4))).add (FrickeDualMF.smul (-130337 : ℚ) (thFD_89_0.mul thFD_89_5))).add (FrickeDualMF.smul (75552 : ℚ) (thFD_89_0.mul thFD_89_6))).add (FrickeDualMF.smul (-160372 : ℚ) (thFD_89_0.mul thFD_89_7))).add (FrickeDualMF.smul (7094 : ℚ) (thFD_89_0.mul thFD_89_8))).add (FrickeDualMF.smul (26703 : ℚ) (thFD_89_1.mul thFD_89_1))).add (FrickeDualMF.smul (-98832 : ℚ) (thFD_89_1.mul thFD_89_2))).add (FrickeDualMF.smul (-64569 : ℚ) (thFD_89_1.mul thFD_89_4))).add (FrickeDualMF.smul (-63033 : ℚ) (thFD_89_1.mul thFD_89_5))).add (FrickeDualMF.smul (-97168 : ℚ) (thFD_89_1.mul thFD_89_6))).add (FrickeDualMF.smul (-64074 : ℚ) (thFD_89_1.mul thFD_89_7))).add (FrickeDualMF.smul (-61090 : ℚ) (thFD_89_1.mul thFD_89_8))).add (FrickeDualMF.smul (34184 : ℚ) (thFD_89_2.mul thFD_89_2))).add (FrickeDualMF.smul (-31302 : ℚ) (thFD_89_2.mul thFD_89_8))).add (FrickeDualMF.smul (-160916 : ℚ) (thFD_89_4.mul thFD_89_8))).add (FrickeDualMF.smul (64582 : ℚ) (thFD_89_5.mul thFD_89_8))).add (FrickeDualMF.smul (-86286 : ℚ) (thFD_89_6.mul thFD_89_8))).add (FrickeDualMF.smul (130206 : ℚ) (thFD_89_7.mul thFD_89_8))

theorem F89_fd_form : F89_fd.form = F89MF := by
  ext τ
  simp only [F89_fd, F89MF, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.mul,
    FrickeDualMF.E4, FrickeDualMF.E4N, FrickeDualMF.thetaOfEvenQuat,
    thFD_89_0, thFD_89_1, thFD_89_2, thFD_89_4, thFD_89_5, thFD_89_6, thFD_89_7, thFD_89_8,
    bMF_89_0, bMF_89_1, bMF_89_2, bMF_89_3, bMF_89_4, bMF_89_5, bMF_89_6, bMF_89_7, bMF_89_8, bMF_89_9, bMF_89_10, bMF_89_11, bMF_89_12, bMF_89_13, bMF_89_14, bMF_89_15, bMF_89_16, bMF_89_17, bMF_89_18, bMF_89_19, bMF_89_20, bMF_89_21, bMF_89_22,
    FunLike.coe_add, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  push_cast; ring

theorem G89_fd_form : G89_fd.form = G89MF := by
  ext τ
  simp only [G89_fd, G89MF, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.mul,
    FrickeDualMF.E4, FrickeDualMF.E4N, FrickeDualMF.thetaOfEvenQuat,
    thFD_89_0, thFD_89_1, thFD_89_2, thFD_89_4, thFD_89_5, thFD_89_6, thFD_89_7, thFD_89_8,
    bMF_89_0, bMF_89_1, bMF_89_2, bMF_89_3, bMF_89_4, bMF_89_5, bMF_89_6, bMF_89_7, bMF_89_8, bMF_89_9, bMF_89_10, bMF_89_11, bMF_89_12, bMF_89_13, bMF_89_14, bMF_89_15, bMF_89_16, bMF_89_17, bMF_89_18, bMF_89_19, bMF_89_20, bMF_89_21, bMF_89_22,
    FunLike.coe_add, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  push_cast; ring

def U89_int_fd : FrickeDualMF 89 8 := ((((((((((((((((((((((((((((((((((((((((((((((((((((((FrickeDualMF.smul (-36011252214612350485200686452088263966603698420722693915445323927634065408892256992370360110665470755037980810349490402181727814260081331188882462538423872076284480347992097019530424180402255812038188851449892470224557712356070285321257413391000301087507376997543499380081529970853372205568815786051319753299601222556963304049851940569415878556463234000 : ℚ) ((thFD_89_0).mul (FrickeDualMF.E6 89)))).add (FrickeDualMF.smul (1309170570714726048315048743663255311727175625947015744742646983935205104393789226020833529328144359422312738825516264003994090975530418719326186840592682848478171978499719135017281589070326968161486270103012006191359445683461612838209986188389252064614385788470162870231306127509820579625315029403472869792919172263684272560459201864610008442641815271866000 : ℚ) ((thFD_89_0).mul (FrickeDualMF.E6N 89)))).add (FrickeDualMF.smul (-2507906558145015759084134717220232255626658296876218404109938823884706895897425102093750156616123048914142322084082138559653852920931082927934925551109839183129415446574711333589003119023443848218637975370221398433356480189164520629025791410795146965659474303446613443608688925489687745188715834969458283154714609845426264597423198221071013421980401158625 : ℚ) (((thFD_89_0).mul thFD_89_0).mul (FrickeDualMF.E4 89)))).add (FrickeDualMF.smul (-14483785506518926822185754934193940875227730647199230943776394134857728608136839496289971183699843002896071194548638559314113292810753072638625080246597318876814555329119589892096163004216074372368464301158217804151376974896411955616326325454703193668048688418267869434675294840794106018399895203413315446751457817096654800572177095310032911808123643507229375 : ℚ) (((thFD_89_0).mul thFD_89_0).mul (FrickeDualMF.E4N 89)))).add (FrickeDualMF.smul (1402219569107436218233534364356742319952948645630235634213969363145954542433142713341113808769091553997944748360475460001194702601227650340100212718683289255846301535733544997395561540690558601792517955350270230586788296038930062313938143643255431187027720648039381453109392461317652867555838689359021505933019818655188635858584169941322191163611392935070024 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_0))).add (FrickeDualMF.smul (-181096061959730779159895492409753051937872920614025893424458292092499804651949711368153160863681198600435338020572784086105453935014679613098835556533281493477707292239707694924210692603875123976081349616629197335853164811188003534443562109414904845503762481877921972144427440551990697356027477372819084237661223574541795216599473593629061061126834773641712 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_1))).add (FrickeDualMF.smul (-9474012813659491420898727446254265121506996062148784845945930259576447979045261172875298089033847961342083537084518559219832928023336882051030354290655509344199078744924845719978767446006580066045423101166341250160612153147806935646184627596913566116753665250491889074614005106151121021748221512401419646612189111919001043040322771986068416239763812612463008 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_2))).add (FrickeDualMF.smul (7479089693927086544885005127700453711177355274289955130916678267009509985454197640981506574478455078025296413002166524006159585724398370687668255739322294836540821189694290264760371211448956519301311109753195102359260661925814424562660279811086258747005019321396657460120960373706352249589853815835125382954278702265953314275849352074532460943897359191669640 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_4))).add (FrickeDualMF.smul (6012199345231346858482334974797607557518536143838696725822959183230203728006997658194574980938230001288886880981416775407434161092834161202432531557899025257502868298323216021705562597702268586117844496097840747082861808381367242326810450420245505021330376503136584216004759595109436084496616397217562810155577851490541530155343212585263429547058839506929320 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_5))).add (FrickeDualMF.smul (1892240947500201814741057217979691433132324806084820852076133912775563598518798365386889194220109086377421528455293561601348437332489204622470400811990761104243542276330771815204604051542375141382335719354776295667053573589611952142938076402113552955743945122238173944676388223308267808563891370124101644207361372709936439104081637592114153280542362507508976 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_6))).add (FrickeDualMF.smul (-2254944166512064126540792057658163517492002320076642531481095418771719991857288466811096747215862626891378839464356220834430392109857893907234764560487345264658440258339893560399174296064197137368847331966320591617064355440361867088249660745676873021229969864253359960639988178207632749913400458124007348746213038978648765976420232601390670225534821994337424 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_7))).add (FrickeDualMF.smul (-110910018177935700154918165053139710459612615363391977265163034738463182368456674342537749377168742178753953502485459247759948910787722701321273168220944689517048628724181634262240437480541558880853507554676165980395760395461291116308835484217934311672420521361460548900446911595314462224618794878846404286431389251602640821048886780623228036653787124440000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_8))).add (FrickeDualMF.smul (3047306301943243129161857343782442831718539111473170013039875379410153222473522847429792858340852705228538661424220102435180906027634251714218031317249867971086133389416536824065449083975099288567266074447253211694556753435098810626219524013705545218599097083009469955095679005859273541119769355814047671255956726854136175722956055284489241980145803217893440 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_1))).add (FrickeDualMF.smul (-4300619836106858667985319084595414384275979987105466673637346855338642777291640541542581182513099333508612293222655088329487882164342105224001281780381336611711462042629290773229638355662616262580294879600913741354908516976838432696723947782614255297570199407449541543675440214695101312740083303680270210939891277737886390268035539529361426139233301676661216 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_2))).add (FrickeDualMF.smul (5001490182680955189276702936164311022138123553614274175894821462285418672646009742000638273303344061430885535158894362159373428565135421775068274868872484594075879773620374690808031435331938822630142573283888597336463868037490841290016900325357848927229144690050653427540309269643291452331000926734469715499164567947049191104885304202875177004624374027726088 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_4))).add (FrickeDualMF.smul (4903675340642390276366671096472887190400207880754340121919768976342815553179234092450423032011279199120097181867281004431088170457103362860246067603433794236030856591969027929528104919149457595347428525766344057067067196163955663869875804220800594278541886988818856762590461389595048177876979423295776236018997452215319159724797554736686226995805746001714144 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_5))).add (FrickeDualMF.smul (4683145405521877531503426559284842513028097150493777850056914773493358628831967935705962405157397100996458951976070178763639094884584456042706927213438901172512426418296379282049136069307754853848292465127655126573043422122523016415978766106228170605057139075371719836609655299731543627916950032102569783548337695373938831718392706411461947442937678771441616 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_6))).add (FrickeDualMF.smul (-1435670449291909654879898282170465132791085029825225093757123589314933472168703771116110581841654328358443329520158328986532536069718088902730050517611266204889639745450400845132003684887584861750245265296400833900237412222357624607059625276057211015544663928160506979655436148306343118512666924349048251007887086878772200650923796485196194783478859202142800 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_7))).add (FrickeDualMF.smul (-4965229592154139973408469617254712122417303713171390815000718561459551220954877206503561591299583527131854155657746168486553586716799370257240060869097181953640558069438002966668632059103075971765154029697900699682554280502379663780217693644916060516544770277915193110186958077662669144209628136481822264442894669305290182155695578625967154059479821201380000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_8))).add (FrickeDualMF.smul (4527768479440016501263477128211229106135397903872169197363836967375158457169861351150862100017873822918576894394228602059675808355725395959548870888450161794188516096391597904528597332854281049011446530054742419074193757056031847385255084299063099744808975217323695359907179943597070247496041081644627479069516259905452705524917317906162321000019715050902912 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_2).mul thFD_89_2))).add (FrickeDualMF.smul (-659871737614977835215766628367158265417852651268458180328227927894387039686056395065158191043721852691822451530317200054329668002484016375930903495754663084876341286492846539786757490796481565690147719124515786199253385802466870212314724427928130990579839151958664392041166415231087022817328604436899173433747527951692656857160774163057854413378986640017000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_2).mul thFD_89_8))).add (FrickeDualMF.smul (2439164364173028342825814889832880867379230246250689723547784694480546677254968279261876167070373845406789519730785076056779533865526668881194419737077063996160281401849054509291879170708734660867938045099844377368088313828610920582802397942098525979670418115242606797696980102509428910095764631311043807528371260795926282121647441809029777105112015705195000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_4).mul thFD_89_8))).add (FrickeDualMF.smul (159678959981147125399912981946925468095629982750588915212558125400581196427699062475170850765855029786395143703773597828836580375462158560665478466893916174007347426359587603754162748388563722144011321828355596405178901117527441037224302628412739972320979018612301831258880662252504397009183856249734147171667915179448763884912256643365921117692935700976000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_5).mul thFD_89_8))).add (FrickeDualMF.smul (-1840088364291746849243764267751748431201998314070382244933703392000281745835961268627233086716420058964709981832918288474747951662827409832056244193986419720562521110313912787683105566594267709229877392002612061273405933971468010306030136780152415779985587718117019827096942130755847047150273987868033256295594571269870391872357417014697483782569800004918000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_6).mul thFD_89_8))).add (FrickeDualMF.smul (-346969237340962360323912776499751569345321308745775766796239541817037197747195754368412509072858094706879463961695471237087774471107679097571582989836897286595985910782826002308343767452193651893931782340370610558648568532786799903552808357687201244075087960760725836842249236719063013774101362534862239594952577187205038652866046570222073198600173274650000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_7).mul thFD_89_8))).add (FrickeDualMF.smul (-1052115270007424382976256051888953777803539338183439978595557271958676799161594715785064908664710717103162262049281682702038910665384122947648309782094927447495687133591665529409699170262578885561307730455532377494671726896215148355910101402271269538811916658903377344915345057004988878664567947262941370006577541079853968509062566630061114941847889747875 : ℚ) (((thFD_89_0).mul thFD_89_1).mul (FrickeDualMF.E4 89)))).add (FrickeDualMF.smul (-1191224018270122882840743582728147144189320070704229944212693114346300984606755366826211414243136248672992231066465719460214134256459650680118237256223403510362354462026282547567367534195640729579509640560228490341826443870430351746539800634706255182715251650171495239911276608165922291766254926879535528069144101313329730761101272921322401342838195058276125 : ℚ) (((thFD_89_0).mul thFD_89_1).mul (FrickeDualMF.E4N 89)))).add (FrickeDualMF.smul (2587636495290033798484764023675164927133786074963910213141600197090857562453882658263049671687037561106080046551422671735576577438570759757090729287377801706569022559756022338544098263366971148094474366285852819518421077587127822434255404010601518051988931421312568718556651835839240804761058870132150753623012971146042882736478721174229332012952204773495000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_1))).add (FrickeDualMF.smul (-1203934451145492170247172056192280324061211367160404139152834254964979730753953522346994208756293286109884352904751766260303262363349781342103283824786723088378708916195331499092055216661147748424598948919909338505741080028332909808175866623836411593196874817696916761945101717341880117854994375712169828733289213992160843895939587459049168243556722403376000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_2))).add (FrickeDualMF.smul (-3103430320328143373121445460766692198406338947260432076185428782587445094746209383760714011475562826947428862300850998060247100271991022616371499949324508222427402392354411944272949442358297718749219663005898930017433769626179851752991829698501445753780775722397499187663246549528391730152103371035964270990109840261019867840459388063506409113467482447632000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_4))).add (FrickeDualMF.smul (-950755792597509092833904838677455584887018759456381103977224726025743470265888480531497150034229651891493736367779297136546242807870440528565699726021359198993014080379847535436310094740313303183715138179203997700078276927773686548649603467413835153071714164791411310782386574281536154419729337632388375387558230392484358358893546185924763897372050663963000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_5))).add (FrickeDualMF.smul (244477215688430444737191614501261752975242680615027921824980371795236404124364801490764481464075646109858791797593873689621622352670095740960434412237181627690287601031350844262623309132026107352330187188549398479430982744717068031366325301174375303193485202385374006484847694031779132747773418977414112893721560374686227809865159363975757848699644765930000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_6))).add (FrickeDualMF.smul (-2464303873848158668248474834899980388137000529581476511986023033910026661471351418027815125144867270030149674688377939654253580053212191725556468688933121684000816503007530493814613238511177439248032986404600320838850834206341130355446515152838740106733306092822160989065068994004902182957038115767485083977290280288102161250754698705744297989155404224660000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_8))).add (FrickeDualMF.smul (2649771671318902161542493227628847241920593764681011235625104289421788994490759037749463999217034399762225409550632586362215916509684166293709400608654218084529505399819225841781835075007746729264483478332227910052580633126477682626270462036018691641223788833440301208794088400991485303032182409736087560758212134272411443918195024427070695126512759347945000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_2).mul thFD_89_8))).add (FrickeDualMF.smul (1397082108872844784512503752444909723910594317370477814709184178471997701724322528845645736205342084460217958991856313607212275487324958843424242288144522008520167674737656487293270699432867053581208437230284760261618547936349613857959549724690120851533051772175779450756532850723560712628290539306225783285767837543092463053940963021330404432175173384825000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_4).mul thFD_89_8))).add (FrickeDualMF.smul (-148176135478352316275405776784154834179157737246269829565730161499864388644518739783235942226637021877858319403730079183530147794600235431347826249174273303559223610956188623144998115030213370831284316793999223441909378810880210464097204440176452755253632283366932960858717139718468502928388034525680441613196279751585369792029029524296943098278953474660000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_5).mul thFD_89_8))).add (FrickeDualMF.smul (-118819494264574777395739650822581061069935452662182639324602866152735899779251579401107606675906555075503555477279157968004316201542530895149416042737622984178156172210706443960901041744652262953944382423951575510579950626120065268271201957640543881465053982737897311224295938004204459168988875948666853421637190279306713334012611936241062643117466270250000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_6).mul thFD_89_8))).add (FrickeDualMF.smul (-435201364677051338989961655769326369512235513531252513148522287370332783208150019831392049164641632062346274616376872569746455349156327630942117022117123785571987450199585912884974047981317742042882939889503998690278568071933501672828277283441923304735062690954610531568079971916243911614337862877024301320993121891607468972124124288466461553863150906250000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_7).mul thFD_89_8))).add (FrickeDualMF.smul (-18160669612215339455972496958891513040299296120684133418196332286207113498646980868854311891741612637834336179287866962842584021518033202506215311717902711436751017472323216356416167680728885713179797090499489641545994654899029153283446177249511881980780379798504299869821188137193813290928967160636020363832636684248512978382671455033644797224811520000 : ℚ) ((thFD_89_1).mul (FrickeDualMF.E6 89)))).add (FrickeDualMF.smul (-2704007004783141704732119977654305843768291754390909799751976013186299306501420695694738678476751155339317822698546972187124670737976120115283269578362116296756659999823450338248760726413631872147544154980894350572967454091406010786925430561603433517315133746781900832686395609577566581739301629677375076777225616299931667894819743138713718926810325776320000 : ℚ) ((thFD_89_1).mul (FrickeDualMF.E6N 89)))).add (FrickeDualMF.smul (187714632296746924762435333052111882038700271639541303841748016797617757617437386084898339099104458353990854694614674343866238969281629201405830060512016309356267898972601160788267604283221680485399306888325093330710196117927691046434377356204776271066411806856604455817463815486597781438932324504168170656263935797783716496511433330247088272984205600000 : ℚ) (((thFD_89_1).mul thFD_89_1).mul (FrickeDualMF.E4 89)))).add (FrickeDualMF.smul (4749106395982649802955285019191922308974461726025533277252413776017046766221843562351568178271674036525388368887631609892022049222356361348075165178485728336285105075851472029110225996204042276923593708093260821738025846852123994920306448404223478984431610597906970872901425145666687680281443538734228923196739917982241732378081963265565994428439935178720000 : ℚ) (((thFD_89_1).mul thFD_89_1).mul (FrickeDualMF.E4N 89)))).add (FrickeDualMF.smul (-2587002203272231389225249299460277204230340792444556366508027138223430720637408412187583440751715161898992186964632316439861348380912148697668329829635806389419434130523243119863729482330039818355389538175533765498843820110621830232200697692932577345806068602206952902068693845002432696043489707404321658681368839341563616177552111758018691309831188641080000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_1).mul thFD_89_1))).add (FrickeDualMF.smul (-2903966057118553788825658332590967491725582087126917574704875300737863114821448916486202284217393209489974594257568644461433237888766445355151047344248415628292526299885939582414906616649620051461193375045016629877457243921441709511266965063582856525430705817714366121648747844598363405256366684427365875082192374753655362768065381972883109742553932071680000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_1).mul thFD_89_2))).add (FrickeDualMF.smul (551366236316804637135155503815013769800253883556624396800744356820737343253906062265785390174251154350341348057507267582875212813657969963848637207698369287724494684221501032489338152491581579814220931613703258536860013417197976831136542468407425606673596728914642475468189183056152288319066180714544457572553494059449949728436127151536279621867177569600000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_1).mul thFD_89_4))).add (FrickeDualMF.smul (-730405827008616636874437212375224950088452798028168556747054522187753282232731226418376580106602342684590102386719856192792279042347273439051231772432936428325494069013118225299285808098274737632617988949204051792240559756421850273506062286315329381278269577590001587566308531009740307320175271163134419784179835711690167961204748728097197617657780797880000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_1).mul thFD_89_5))).add (FrickeDualMF.smul (-2637555779856811492302601998917613237970805158093069452919836785091243379346540061631354173339650419761323695262057943718890805614202326491675683901785951063994699684805891422020991009067748154721288797547555354965624558227197701846625076859647683645861277661308210842687594799653242138390079891362505447442896325090781368749253809128742150048795308255520000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_1).mul thFD_89_6))).add (FrickeDualMF.smul (2262113410482758891471810028356314840796866498544096095448371574348342456323880305818263214435994558437056640914386996251675059193204297996189240708715801081115343214786543753417148869667862454258908953040315177845360025884294009230155613504798324904588910227261746240151791256063537511830429761005705677285533642874529876519312529489185714803747355216000000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_1).mul thFD_89_8))).add (FrickeDualMF.smul (2762890143173101845708208941723139851761910376461882385035522348607130113705499792427038531035608482098418123498096288823630205043416644373219510276421688104980658298334175977615695693088725164639964176886583943810454052925143503137135279233179848470336494081442777476007880552401911145304469967718877951944947063178589152556187104904045773655868007120000000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_2).mul thFD_89_8))).add (FrickeDualMF.smul (-1203133496898549395027669173286460198770192575977137507885499015333363895078601707481850882156575219147162050403671857987066727853731169896416588409600645809052055141788076604463709987376952071273760471005522433585195538252486065374210863112529659425786221936868381600490735653833659150249311860602323488269992542917504833289236653136322579096367243392000000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_4).mul thFD_89_8))).add (FrickeDualMF.smul (246566969752844886350948557185813484346863881984565590140929887266070724610521957612291686439306608340534001748156287152087572323241950826720951343597587904654599689370427873894560212242682636085604949196234146831155084109731596225562710295116955559333279922129419998071402309475306330454671889930985916717762563349931682801051292752694900108962454785600000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_5).mul thFD_89_8))).add (FrickeDualMF.smul (2158293278710064019574872253788365944552769107376985219220951814219815570352720001189516070855848759010315503780708742811749488002722274684107393824536197699273300746377953385832676431537594530856483217760471503405397391965001881930957259851889883044120659206374096562892537632940063704621319980840795666991674775521718003186762048923970047581346072113600000 : ℚ) ((((thFD_89_1).mul thFD_89_1).mul thFD_89_6).mul thFD_89_8))).add (FrickeDualMF.smul (-379721090480769598592151518921137480608453729462552110800537129885437684674932843751928232044945361479432893461897252041230812772006149138898847489171638760494033092733490620924316053100655184414411221618899392388131143640739625573372168704015873876610316771740660839599643724209442180206528710254093244855393602960248743421287243056545884790979200000 : ℚ) (((FrickeDualMF.E4 89)).mul (FrickeDualMF.E4 89)))).add (FrickeDualMF.smul (-3629753903905676592942376369367153177136209199932535627142334424574898827807683053424681970117632710381899028602275832262125339287606779618734083148991694911562462333439436845415537151589162907817356867455059291838145602061830080855864560641687738386518018021068976965732994359718057800594207941318877327572707450697017738364084756377522112716970172800000 : ℚ) (((FrickeDualMF.E4 89)).mul (FrickeDualMF.E4N 89)))
def V89_int_fd : FrickeDualMF 89 8 := ((((((((((((((((((((((((((((((FrickeDualMF.smul (-9230176101441256977921926083153515141581503532411644042975027996849429632780064332961526648370401118516998060396315214419849321859299924362578475169944484030050421253658675799621532155425139845151155203270874806461536214008867913257559428110399763276488638649025535718688881283234063466921460596866250657211183920350615044756365872389566746591000 : ℚ) ((thFD_89_0).mul (FrickeDualMF.E6 89)))).add (FrickeDualMF.smul (19079168944374089239875891150287459972911205834407709243513251711784678457400153980410856562644092725100754299716563761875911682561472595321786124486051090008971079926266841896514757022095990986650549788015397327908412270627233601126875961578800491363598933460429539928538646039990471176502017155572795068995595530890800320654164089627859577223508599000 : ℚ) ((thFD_89_0).mul (FrickeDualMF.E6N 89)))).add (FrickeDualMF.smul (29472390329331299498597837908795815749725470815888107695975878095346954600182892762225172637701488126779716912835435098141703830624176770082762127836901566759813912031973348906669258161489015286926836907988408858404997877309463161904911107389799782723605858780582797883056587204990474479626164601272902558254032708172817805846601367752697667167895000 : ℚ) (((thFD_89_0).mul thFD_89_0).mul (FrickeDualMF.E4 89)))).add (FrickeDualMF.smul (249105806376307020159839520552705988879490105151544450523940515765223622000145905371788187277190287272345468743050804596998118368645995660982836697500165815197629639690278008983009005091080521168729981263471102660135990650931574291256666114172495117988336113437510639526444060193298464719476085169080120627310156531549774578132746230843488253743762113000 : ℚ) (((thFD_89_0).mul thFD_89_0).mul (FrickeDualMF.E4N 89)))).add (FrickeDualMF.smul (-55487245504933116416616413351613560217718351025470091093099974289165455760156209254918895709532193358759609478593314252184217352101640952721190728038070881293838621058532368969940464752577073898835552565013751041640049027578238471989250120906094092982436640617737413705011360087219955936270635138889662285745032524135634826543247478539047986376760379636 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_0))).add (FrickeDualMF.smul (-15447510935965591435231116557357736359099807243732834247331370643294845331748261687358034414910920881620754894958260206190252418455360182797926720502748748157680271709553016566063717851139280030515362681513346764431433185997842912161960607914839716519849305731299756251193611079490663277538302673544246544059983282379544315945824346628626062234826327382 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_1))).add (FrickeDualMF.smul (261784998530855891598139617831751034832333370316587766367937330735865754611016175276099575665027975038935019269974496309522234157149940106233560742470830730409845616181767151786185233539062968748909620597155879217489059129345975763187266987775041138811244631621679700656483150252472004728720351471546796531173620485616677151032838468705090278910304416212 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_2))).add (FrickeDualMF.smul (-163868492050248722196018223934092566409436235211237695699140056121913097449182010770273425973970091895637204924366473168515286328620745492346400969681550527156034690198834261412883169140180386346222672722114347761684581408600418746419263931328482462541175653543269722383599041197650760406393675422195800769525389779206426489238672386156078234922881595460 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_4))).add (FrickeDualMF.smul (-142396434942796644920391199788126597843206914292348691752918105612991352434569792426290206698587888904229971565055340390971827615285999169752589483659307070169044959181443580750359682383536072903283012443323776603290250761666948364915890476701117303111438137848182883054235341864156900557322235373398744972385060902628921236620234133471767127256488298230 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_5))).add (FrickeDualMF.smul (-38669321324757517582949306968091946972100623019622370071958498056905545371823708178949340982682272949195762050696432263264248572082833117239220200728306018121411124010567626009634218068048753046831897181289307582034528287611168281408520734504504888117686553353283314229972846262269284567545786933128508549347171014426106690726339443538019657427645301364 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_6))).add (FrickeDualMF.smul (60180188805635757622304791842620690762411783889333557284896082252114964230510976688771750108316056678866111416235131692529196451564778588221418221950051674637986378296901911415756955373330193822558050096833799287079990522270501557964233098229870384259544104770451503499707734789103302594931967164130847556880868129671872351280565534461256804642648721736 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_7))).add (FrickeDualMF.smul (-1866127125285808798117118494975384802175234099538308061434125924047210344408987146029679918404955862557994135098485805792259556810765347216414397867283693510334206754011141734557370990600563049950765287089991264024426117587935090465685712879317402393592707118472573519221171897581316341541485311346421024247836256686634732520483638182320399810634880000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_0).mul thFD_89_8))).add (FrickeDualMF.smul (69303699966866620825636415745898991219543481559061673076164725970591392147645290242969639268022757381954549227977173337378648423719915276742369923073053485287125703711354700003451018248838902392645152257885481805911637759705061703959632711759931764242089579774189937798452463392667451061613224264256623032403323064749954908226807973425038286303455441840 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_1))).add (FrickeDualMF.smul (205271202120251574901851268414403262155966400518982318230213408997092660877486599129991974976512373131598685271628680626654831499140753555073983243009644641012100796008746615433673801112113078868144951423000626947140374402624144783999554939775431075424036953928516171798214436156959849042665896126912908374807650953887975611811957882029822394153050584724 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_2))).add (FrickeDualMF.smul (-206656171517845079448417182783319686875024549102241779354641473207363469665858004793723877911723602811765332101027725287003494198352806036197431513636854025279730476873101571185637726688418024866703387883701964617850034949250065103135668465267253908118870440121152025893748458471081939231119678633529423783650549966985444732598283671312495096479532560832 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_4))).add (FrickeDualMF.smul (-123868725153081951240752500399399986887436029230917360140291162636763315857764484072240746579770999795177143575749472904001187155669455808091667224578209730566297606094049769883987241430351163608073908627841674434694671663489715984960655538819108359951396608514897407966783645562830541342672129318673809570981840784513851412881815720378283640987930535316 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_5))).add (FrickeDualMF.smul (-30919719259664966452187686309142751390034092377972522325486403717683067052690998168705397257404720547180043725918388082489749482821159454299322261142155423950231103015120175052211352302782065699404313588217387180825461390059732308083295218794436055507456378070609582168690360050844691306850299278102960688419480604791617303198625444727097779224484016324 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_6))).add (FrickeDualMF.smul (44878097366311810148551219573194502825762902128712276057470235657914867556487094859555819368448270963174326803866833557037349499751180211454004335038561147224419702322618778997867054112318486582192539744013950637518433405347696672998515231619488481110974297519796438329701741101731703323148773711698836329490985668254527473469159811187006552135721076200 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_7))).add (FrickeDualMF.smul (-3788257872717903227923056039610956247655564441641789997392291666234811006630032120986533855299405436148178891489874321950993040581430062378713740674870596303851479567081316256000543673731845436510098564423940977970892365793544579659311350379240166851886363020513549106731952262404148784758916422740547284968121328961151151256828409753890256574941560000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_1).mul thFD_89_8))).add (FrickeDualMF.smul (-101960687403055493255270932958919875228874180720618245963676713980616153786518605667555362094126883929162806277996184689166890636069276184350025217933857485380294083248489901951085703101219419765072677337479732831716254228623424735022730970136423241688144392467523633705351110440355547756277249416924484372601747032965330434908307601944362121774834543168 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_2).mul thFD_89_2))).add (FrickeDualMF.smul (6128256538438471931246881934884880192860553218974738883845248646434771526788104933832476761584789229217134423459071659608038184664045696381062688373958656798121019033479351981850608633726840980614059988346604451435830155115822774814254438710837663616810917969726901480825891348720826596475728750699065652636534852136654611428775138569146628017456848000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_2).mul thFD_89_8))).add (FrickeDualMF.smul (-5999667934841497753671973625908551544413092828892106791381345772690300214109271325489907393901454401911638204162923347007361248447125024817973616893180829861058243160872073521898896709398618917108988191319270424077329445349121084695349558944285540031561155009943596676288039346500849702714095690148243161633019200857280786435089424230787637846394020000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_4).mul thFD_89_8))).add (FrickeDualMF.smul (-6761410312714566962112288435358256949114700501904709733768419883906926227934736247103618716057831216621762522352057393541623637989460501274118841859468947447151624940213288118861153335990333602050565327667976691751121384195639275190926859752739831355571002877407164147007347214453096491766724479928979309789543781561026991692030358290992142213442844000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_5).mul thFD_89_8))).add (FrickeDualMF.smul (-2264313064242140364257931593043067961475548798541437548804039702191998245070657695391883335305724602411857105645576226900138325602297890248653882283219785663044860832015019442861146500192856443103138270282869500880534935873157159180050975860848798729502736953450141927731374769947814544512155996577067507712172429651596980826133379106095885109241048000 : ℚ) ((((thFD_89_0).mul thFD_89_0).mul thFD_89_6).mul thFD_89_8))).add (FrickeDualMF.smul (-1853954997454310115837927404251814169565728202189639613340105678549544510460578990625937196614309050729833024975244748150310901929239114697149619961095144365735987182131570724906138457204315371472831641258206291757957960341213475224161533623058806678234347544239631774515416798684277780518576062682986915775949093870729778078101992286457774743597000 : ℚ) (((thFD_89_0).mul thFD_89_1).mul (FrickeDualMF.E4 89)))).add (FrickeDualMF.smul (-41340003952007816341121726774698959772547132507027591633900694165844640480801986207876313619008347443399619510959764021775151524551310449676895535620247498197162872554634895292211671718626263853158370909505984510276843076942902446842108051352822958604149957156882827984169446128082907191143251520311491666657497962254741701692935854361685947940216699000 : ℚ) (((thFD_89_0).mul thFD_89_1).mul (FrickeDualMF.E4N 89)))).add (FrickeDualMF.smul (-6569596246778829832714889979037543180245254581058001138247074242163389067183316964771567804005321785939260195629432118370314750032202829412596576471266809927510367726131481968149632365140694366085238802523294506995074449908544407347676231386317481002991143308487838315189492733969240860760821883747646317268643504778716528674275386699886243502204638750 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_1))).add (FrickeDualMF.smul (9426439382208432129005053075874334901422810962814740319889105910004906713200752540058880191994648157735805213508744230544054917621458495962795330001366153598318272089249734651750926017723910572694218942947497816475708289141731245152440111105202788927694313542573196841435701628127652950401867516843401577000214078624651282914337763632334919152906861000 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_2))).add (FrickeDualMF.smul (14003855492711466690051053371322987238054450160947883829995583628208190703833381871527579343876208372328045885811610464310082569232383486461964597899716157674012052269847147666985844324851234577438067132926368471340059708351179017745734534033088466874448308576989330357292369876269588006263483121968895639275421653540211396445316016254509963795296099500 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_4))).add (FrickeDualMF.smul (8674361871820735433126052511174834811735228080288255679167667551150968911276538298950786467160718061788107237580794448631753116342571751629897757837797882658236283519712657179792524038619157857557150294600381140016149806686723298454403184153306204312648926088652376677255582107973321136352408373399754369626898535430544892949734025576288711278670779250 : ℚ) ((((thFD_89_0).mul thFD_89_1).mul thFD_89_1).mul thFD_89_5))
def U89_fd : FrickeDualMF 89 8 := FrickeDualMF.smul (1 / (39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℚ)) U89_int_fd
def V89_fd : FrickeDualMF 89 8 := FrickeDualMF.smul ((7921 : ℚ) / (39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℚ)) V89_int_fd

def U89Z : ℤ⟦X⟧ := (((((((((((((((((((((((((((((((((((((((((((((((((((((C (-36011252214612350485200686452088263966603698420722693915445323927634065408892256992370360110665470755037980810349490402181727814260081331188882462538423872076284480347992097019530424180402255812038188851449892470224557712356070285321257413391000301087507376997543499380081529970853372205568815786051319753299601222556963304049851940569415878556463234000) * ((thetaZ g89_0) * e6Z)) + C 1309170570714726048315048743663255311727175625947015744742646983935205104393789226020833529328144359422312738825516264003994090975530418719326186840592682848478171978499719135017281589070326968161486270103012006191359445683461612838209986188389252064614385788470162870231306127509820579625315029403472869792919172263684272560459201864610008442641815271866000 * ((thetaZ g89_0) * e6NZ 89)) + C (-2507906558145015759084134717220232255626658296876218404109938823884706895897425102093750156616123048914142322084082138559653852920931082927934925551109839183129415446574711333589003119023443848218637975370221398433356480189164520629025791410795146965659474303446613443608688925489687745188715834969458283154714609845426264597423198221071013421980401158625) * (((thetaZ g89_0) * thetaZ g89_0) * e4Z)) + C (-14483785506518926822185754934193940875227730647199230943776394134857728608136839496289971183699843002896071194548638559314113292810753072638625080246597318876814555329119589892096163004216074372368464301158217804151376974896411955616326325454703193668048688418267869434675294840794106018399895203413315446751457817096654800572177095310032911808123643507229375) * (((thetaZ g89_0) * thetaZ g89_0) * e4NZ 89)) + C 1402219569107436218233534364356742319952948645630235634213969363145954542433142713341113808769091553997944748360475460001194702601227650340100212718683289255846301535733544997395561540690558601792517955350270230586788296038930062313938143643255431187027720648039381453109392461317652867555838689359021505933019818655188635858584169941322191163611392935070024 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0)) + C (-181096061959730779159895492409753051937872920614025893424458292092499804651949711368153160863681198600435338020572784086105453935014679613098835556533281493477707292239707694924210692603875123976081349616629197335853164811188003534443562109414904845503762481877921972144427440551990697356027477372819084237661223574541795216599473593629061061126834773641712) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1)) + C (-9474012813659491420898727446254265121506996062148784845945930259576447979045261172875298089033847961342083537084518559219832928023336882051030354290655509344199078744924845719978767446006580066045423101166341250160612153147806935646184627596913566116753665250491889074614005106151121021748221512401419646612189111919001043040322771986068416239763812612463008) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2)) + C 7479089693927086544885005127700453711177355274289955130916678267009509985454197640981506574478455078025296413002166524006159585724398370687668255739322294836540821189694290264760371211448956519301311109753195102359260661925814424562660279811086258747005019321396657460120960373706352249589853815835125382954278702265953314275849352074532460943897359191669640 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_4)) + C 6012199345231346858482334974797607557518536143838696725822959183230203728006997658194574980938230001288886880981416775407434161092834161202432531557899025257502868298323216021705562597702268586117844496097840747082861808381367242326810450420245505021330376503136584216004759595109436084496616397217562810155577851490541530155343212585263429547058839506929320 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_5)) + C 1892240947500201814741057217979691433132324806084820852076133912775563598518798365386889194220109086377421528455293561601348437332489204622470400811990761104243542276330771815204604051542375141382335719354776295667053573589611952142938076402113552955743945122238173944676388223308267808563891370124101644207361372709936439104081637592114153280542362507508976 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_6)) + C (-2254944166512064126540792057658163517492002320076642531481095418771719991857288466811096747215862626891378839464356220834430392109857893907234764560487345264658440258339893560399174296064197137368847331966320591617064355440361867088249660745676873021229969864253359960639988178207632749913400458124007348746213038978648765976420232601390670225534821994337424) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_7)) + C (-110910018177935700154918165053139710459612615363391977265163034738463182368456674342537749377168742178753953502485459247759948910787722701321273168220944689517048628724181634262240437480541558880853507554676165980395760395461291116308835484217934311672420521361460548900446911595314462224618794878846404286431389251602640821048886780623228036653787124440000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_8)) + C 3047306301943243129161857343782442831718539111473170013039875379410153222473522847429792858340852705228538661424220102435180906027634251714218031317249867971086133389416536824065449083975099288567266074447253211694556753435098810626219524013705545218599097083009469955095679005859273541119769355814047671255956726854136175722956055284489241980145803217893440 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1)) + C (-4300619836106858667985319084595414384275979987105466673637346855338642777291640541542581182513099333508612293222655088329487882164342105224001281780381336611711462042629290773229638355662616262580294879600913741354908516976838432696723947782614255297570199407449541543675440214695101312740083303680270210939891277737886390268035539529361426139233301676661216) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_2)) + C 5001490182680955189276702936164311022138123553614274175894821462285418672646009742000638273303344061430885535158894362159373428565135421775068274868872484594075879773620374690808031435331938822630142573283888597336463868037490841290016900325357848927229144690050653427540309269643291452331000926734469715499164567947049191104885304202875177004624374027726088 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_4)) + C 4903675340642390276366671096472887190400207880754340121919768976342815553179234092450423032011279199120097181867281004431088170457103362860246067603433794236030856591969027929528104919149457595347428525766344057067067196163955663869875804220800594278541886988818856762590461389595048177876979423295776236018997452215319159724797554736686226995805746001714144 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_5)) + C 4683145405521877531503426559284842513028097150493777850056914773493358628831967935705962405157397100996458951976070178763639094884584456042706927213438901172512426418296379282049136069307754853848292465127655126573043422122523016415978766106228170605057139075371719836609655299731543627916950032102569783548337695373938831718392706411461947442937678771441616 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_6)) + C (-1435670449291909654879898282170465132791085029825225093757123589314933472168703771116110581841654328358443329520158328986532536069718088902730050517611266204889639745450400845132003684887584861750245265296400833900237412222357624607059625276057211015544663928160506979655436148306343118512666924349048251007887086878772200650923796485196194783478859202142800) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_7)) + C (-4965229592154139973408469617254712122417303713171390815000718561459551220954877206503561591299583527131854155657746168486553586716799370257240060869097181953640558069438002966668632059103075971765154029697900699682554280502379663780217693644916060516544770277915193110186958077662669144209628136481822264442894669305290182155695578625967154059479821201380000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_8)) + C 4527768479440016501263477128211229106135397903872169197363836967375158457169861351150862100017873822918576894394228602059675808355725395959548870888450161794188516096391597904528597332854281049011446530054742419074193757056031847385255084299063099744808975217323695359907179943597070247496041081644627479069516259905452705524917317906162321000019715050902912 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2) * thetaZ g89_2)) + C (-659871737614977835215766628367158265417852651268458180328227927894387039686056395065158191043721852691822451530317200054329668002484016375930903495754663084876341286492846539786757490796481565690147719124515786199253385802466870212314724427928130990579839151958664392041166415231087022817328604436899173433747527951692656857160774163057854413378986640017000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2) * thetaZ g89_8)) + C 2439164364173028342825814889832880867379230246250689723547784694480546677254968279261876167070373845406789519730785076056779533865526668881194419737077063996160281401849054509291879170708734660867938045099844377368088313828610920582802397942098525979670418115242606797696980102509428910095764631311043807528371260795926282121647441809029777105112015705195000 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_4) * thetaZ g89_8)) + C 159678959981147125399912981946925468095629982750588915212558125400581196427699062475170850765855029786395143703773597828836580375462158560665478466893916174007347426359587603754162748388563722144011321828355596405178901117527441037224302628412739972320979018612301831258880662252504397009183856249734147171667915179448763884912256643365921117692935700976000 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_5) * thetaZ g89_8)) + C (-1840088364291746849243764267751748431201998314070382244933703392000281745835961268627233086716420058964709981832918288474747951662827409832056244193986419720562521110313912787683105566594267709229877392002612061273405933971468010306030136780152415779985587718117019827096942130755847047150273987868033256295594571269870391872357417014697483782569800004918000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_6) * thetaZ g89_8)) + C (-346969237340962360323912776499751569345321308745775766796239541817037197747195754368412509072858094706879463961695471237087774471107679097571582989836897286595985910782826002308343767452193651893931782340370610558648568532786799903552808357687201244075087960760725836842249236719063013774101362534862239594952577187205038652866046570222073198600173274650000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_7) * thetaZ g89_8)) + C (-1052115270007424382976256051888953777803539338183439978595557271958676799161594715785064908664710717103162262049281682702038910665384122947648309782094927447495687133591665529409699170262578885561307730455532377494671726896215148355910101402271269538811916658903377344915345057004988878664567947262941370006577541079853968509062566630061114941847889747875) * (((thetaZ g89_0) * thetaZ g89_1) * e4Z)) + C (-1191224018270122882840743582728147144189320070704229944212693114346300984606755366826211414243136248672992231066465719460214134256459650680118237256223403510362354462026282547567367534195640729579509640560228490341826443870430351746539800634706255182715251650171495239911276608165922291766254926879535528069144101313329730761101272921322401342838195058276125) * (((thetaZ g89_0) * thetaZ g89_1) * e4NZ 89)) + C 2587636495290033798484764023675164927133786074963910213141600197090857562453882658263049671687037561106080046551422671735576577438570759757090729287377801706569022559756022338544098263366971148094474366285852819518421077587127822434255404010601518051988931421312568718556651835839240804761058870132150753623012971146042882736478721174229332012952204773495000 * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1)) + C (-1203934451145492170247172056192280324061211367160404139152834254964979730753953522346994208756293286109884352904751766260303262363349781342103283824786723088378708916195331499092055216661147748424598948919909338505741080028332909808175866623836411593196874817696916761945101717341880117854994375712169828733289213992160843895939587459049168243556722403376000) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_2)) + C (-3103430320328143373121445460766692198406338947260432076185428782587445094746209383760714011475562826947428862300850998060247100271991022616371499949324508222427402392354411944272949442358297718749219663005898930017433769626179851752991829698501445753780775722397499187663246549528391730152103371035964270990109840261019867840459388063506409113467482447632000) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_4)) + C (-950755792597509092833904838677455584887018759456381103977224726025743470265888480531497150034229651891493736367779297136546242807870440528565699726021359198993014080379847535436310094740313303183715138179203997700078276927773686548649603467413835153071714164791411310782386574281536154419729337632388375387558230392484358358893546185924763897372050663963000) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_5)) + C 244477215688430444737191614501261752975242680615027921824980371795236404124364801490764481464075646109858791797593873689621622352670095740960434412237181627690287601031350844262623309132026107352330187188549398479430982744717068031366325301174375303193485202385374006484847694031779132747773418977414112893721560374686227809865159363975757848699644765930000 * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_6)) + C (-2464303873848158668248474834899980388137000529581476511986023033910026661471351418027815125144867270030149674688377939654253580053212191725556468688933121684000816503007530493814613238511177439248032986404600320838850834206341130355446515152838740106733306092822160989065068994004902182957038115767485083977290280288102161250754698705744297989155404224660000) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_8)) + C 2649771671318902161542493227628847241920593764681011235625104289421788994490759037749463999217034399762225409550632586362215916509684166293709400608654218084529505399819225841781835075007746729264483478332227910052580633126477682626270462036018691641223788833440301208794088400991485303032182409736087560758212134272411443918195024427070695126512759347945000 * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_2) * thetaZ g89_8)) + C 1397082108872844784512503752444909723910594317370477814709184178471997701724322528845645736205342084460217958991856313607212275487324958843424242288144522008520167674737656487293270699432867053581208437230284760261618547936349613857959549724690120851533051772175779450756532850723560712628290539306225783285767837543092463053940963021330404432175173384825000 * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_4) * thetaZ g89_8)) + C (-148176135478352316275405776784154834179157737246269829565730161499864388644518739783235942226637021877858319403730079183530147794600235431347826249174273303559223610956188623144998115030213370831284316793999223441909378810880210464097204440176452755253632283366932960858717139718468502928388034525680441613196279751585369792029029524296943098278953474660000) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_5) * thetaZ g89_8)) + C (-118819494264574777395739650822581061069935452662182639324602866152735899779251579401107606675906555075503555477279157968004316201542530895149416042737622984178156172210706443960901041744652262953944382423951575510579950626120065268271201957640543881465053982737897311224295938004204459168988875948666853421637190279306713334012611936241062643117466270250000) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_6) * thetaZ g89_8)) + C (-435201364677051338989961655769326369512235513531252513148522287370332783208150019831392049164641632062346274616376872569746455349156327630942117022117123785571987450199585912884974047981317742042882939889503998690278568071933501672828277283441923304735062690954610531568079971916243911614337862877024301320993121891607468972124124288466461553863150906250000) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_7) * thetaZ g89_8)) + C (-18160669612215339455972496958891513040299296120684133418196332286207113498646980868854311891741612637834336179287866962842584021518033202506215311717902711436751017472323216356416167680728885713179797090499489641545994654899029153283446177249511881980780379798504299869821188137193813290928967160636020363832636684248512978382671455033644797224811520000) * ((thetaZ g89_1) * e6Z)) + C (-2704007004783141704732119977654305843768291754390909799751976013186299306501420695694738678476751155339317822698546972187124670737976120115283269578362116296756659999823450338248760726413631872147544154980894350572967454091406010786925430561603433517315133746781900832686395609577566581739301629677375076777225616299931667894819743138713718926810325776320000) * ((thetaZ g89_1) * e6NZ 89)) + C 187714632296746924762435333052111882038700271639541303841748016797617757617437386084898339099104458353990854694614674343866238969281629201405830060512016309356267898972601160788267604283221680485399306888325093330710196117927691046434377356204776271066411806856604455817463815486597781438932324504168170656263935797783716496511433330247088272984205600000 * (((thetaZ g89_1) * thetaZ g89_1) * e4Z)) + C 4749106395982649802955285019191922308974461726025533277252413776017046766221843562351568178271674036525388368887631609892022049222356361348075165178485728336285105075851472029110225996204042276923593708093260821738025846852123994920306448404223478984431610597906970872901425145666687680281443538734228923196739917982241732378081963265565994428439935178720000 * (((thetaZ g89_1) * thetaZ g89_1) * e4NZ 89)) + C (-2587002203272231389225249299460277204230340792444556366508027138223430720637408412187583440751715161898992186964632316439861348380912148697668329829635806389419434130523243119863729482330039818355389538175533765498843820110621830232200697692932577345806068602206952902068693845002432696043489707404321658681368839341563616177552111758018691309831188641080000) * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1)) + C (-2903966057118553788825658332590967491725582087126917574704875300737863114821448916486202284217393209489974594257568644461433237888766445355151047344248415628292526299885939582414906616649620051461193375045016629877457243921441709511266965063582856525430705817714366121648747844598363405256366684427365875082192374753655362768065381972883109742553932071680000) * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_2)) + C 551366236316804637135155503815013769800253883556624396800744356820737343253906062265785390174251154350341348057507267582875212813657969963848637207698369287724494684221501032489338152491581579814220931613703258536860013417197976831136542468407425606673596728914642475468189183056152288319066180714544457572553494059449949728436127151536279621867177569600000 * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_4)) + C (-730405827008616636874437212375224950088452798028168556747054522187753282232731226418376580106602342684590102386719856192792279042347273439051231772432936428325494069013118225299285808098274737632617988949204051792240559756421850273506062286315329381278269577590001587566308531009740307320175271163134419784179835711690167961204748728097197617657780797880000) * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_5)) + C (-2637555779856811492302601998917613237970805158093069452919836785091243379346540061631354173339650419761323695262057943718890805614202326491675683901785951063994699684805891422020991009067748154721288797547555354965624558227197701846625076859647683645861277661308210842687594799653242138390079891362505447442896325090781368749253809128742150048795308255520000) * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_6)) + C 2262113410482758891471810028356314840796866498544096095448371574348342456323880305818263214435994558437056640914386996251675059193204297996189240708715801081115343214786543753417148869667862454258908953040315177845360025884294009230155613504798324904588910227261746240151791256063537511830429761005705677285533642874529876519312529489185714803747355216000000 * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_8)) + C 2762890143173101845708208941723139851761910376461882385035522348607130113705499792427038531035608482098418123498096288823630205043416644373219510276421688104980658298334175977615695693088725164639964176886583943810454052925143503137135279233179848470336494081442777476007880552401911145304469967718877951944947063178589152556187104904045773655868007120000000 * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_2) * thetaZ g89_8)) + C (-1203133496898549395027669173286460198770192575977137507885499015333363895078601707481850882156575219147162050403671857987066727853731169896416588409600645809052055141788076604463709987376952071273760471005522433585195538252486065374210863112529659425786221936868381600490735653833659150249311860602323488269992542917504833289236653136322579096367243392000000) * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_4) * thetaZ g89_8)) + C 246566969752844886350948557185813484346863881984565590140929887266070724610521957612291686439306608340534001748156287152087572323241950826720951343597587904654599689370427873894560212242682636085604949196234146831155084109731596225562710295116955559333279922129419998071402309475306330454671889930985916717762563349931682801051292752694900108962454785600000 * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_5) * thetaZ g89_8)) + C 2158293278710064019574872253788365944552769107376985219220951814219815570352720001189516070855848759010315503780708742811749488002722274684107393824536197699273300746377953385832676431537594530856483217760471503405397391965001881930957259851889883044120659206374096562892537632940063704621319980840795666991674775521718003186762048923970047581346072113600000 * ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_6) * thetaZ g89_8)) + C (-379721090480769598592151518921137480608453729462552110800537129885437684674932843751928232044945361479432893461897252041230812772006149138898847489171638760494033092733490620924316053100655184414411221618899392388131143640739625573372168704015873876610316771740660839599643724209442180206528710254093244855393602960248743421287243056545884790979200000) * ((e4Z) * e4Z)) + C (-3629753903905676592942376369367153177136209199932535627142334424574898827807683053424681970117632710381899028602275832262125339287606779618734083148991694911562462333439436845415537151589162907817356867455059291838145602061830080855864560641687738386518018021068976965732994359718057800594207941318877327572707450697017738364084756377522112716970172800000) * ((e4Z) * e4NZ 89)
def V89Z : ℤ⟦X⟧ := (((((((((((((((((((((((((((((C (-9230176101441256977921926083153515141581503532411644042975027996849429632780064332961526648370401118516998060396315214419849321859299924362578475169944484030050421253658675799621532155425139845151155203270874806461536214008867913257559428110399763276488638649025535718688881283234063466921460596866250657211183920350615044756365872389566746591000) * ((thetaZ g89_0) * e6Z)) + C 19079168944374089239875891150287459972911205834407709243513251711784678457400153980410856562644092725100754299716563761875911682561472595321786124486051090008971079926266841896514757022095990986650549788015397327908412270627233601126875961578800491363598933460429539928538646039990471176502017155572795068995595530890800320654164089627859577223508599000 * ((thetaZ g89_0) * e6NZ 89)) + C 29472390329331299498597837908795815749725470815888107695975878095346954600182892762225172637701488126779716912835435098141703830624176770082762127836901566759813912031973348906669258161489015286926836907988408858404997877309463161904911107389799782723605858780582797883056587204990474479626164601272902558254032708172817805846601367752697667167895000 * (((thetaZ g89_0) * thetaZ g89_0) * e4Z)) + C 249105806376307020159839520552705988879490105151544450523940515765223622000145905371788187277190287272345468743050804596998118368645995660982836697500165815197629639690278008983009005091080521168729981263471102660135990650931574291256666114172495117988336113437510639526444060193298464719476085169080120627310156531549774578132746230843488253743762113000 * (((thetaZ g89_0) * thetaZ g89_0) * e4NZ 89)) + C (-55487245504933116416616413351613560217718351025470091093099974289165455760156209254918895709532193358759609478593314252184217352101640952721190728038070881293838621058532368969940464752577073898835552565013751041640049027578238471989250120906094092982436640617737413705011360087219955936270635138889662285745032524135634826543247478539047986376760379636) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0)) + C (-15447510935965591435231116557357736359099807243732834247331370643294845331748261687358034414910920881620754894958260206190252418455360182797926720502748748157680271709553016566063717851139280030515362681513346764431433185997842912161960607914839716519849305731299756251193611079490663277538302673544246544059983282379544315945824346628626062234826327382) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1)) + C 261784998530855891598139617831751034832333370316587766367937330735865754611016175276099575665027975038935019269974496309522234157149940106233560742470830730409845616181767151786185233539062968748909620597155879217489059129345975763187266987775041138811244631621679700656483150252472004728720351471546796531173620485616677151032838468705090278910304416212 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2)) + C (-163868492050248722196018223934092566409436235211237695699140056121913097449182010770273425973970091895637204924366473168515286328620745492346400969681550527156034690198834261412883169140180386346222672722114347761684581408600418746419263931328482462541175653543269722383599041197650760406393675422195800769525389779206426489238672386156078234922881595460) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_4)) + C (-142396434942796644920391199788126597843206914292348691752918105612991352434569792426290206698587888904229971565055340390971827615285999169752589483659307070169044959181443580750359682383536072903283012443323776603290250761666948364915890476701117303111438137848182883054235341864156900557322235373398744972385060902628921236620234133471767127256488298230) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_5)) + C (-38669321324757517582949306968091946972100623019622370071958498056905545371823708178949340982682272949195762050696432263264248572082833117239220200728306018121411124010567626009634218068048753046831897181289307582034528287611168281408520734504504888117686553353283314229972846262269284567545786933128508549347171014426106690726339443538019657427645301364) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_6)) + C 60180188805635757622304791842620690762411783889333557284896082252114964230510976688771750108316056678866111416235131692529196451564778588221418221950051674637986378296901911415756955373330193822558050096833799287079990522270501557964233098229870384259544104770451503499707734789103302594931967164130847556880868129671872351280565534461256804642648721736 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_7)) + C (-1866127125285808798117118494975384802175234099538308061434125924047210344408987146029679918404955862557994135098485805792259556810765347216414397867283693510334206754011141734557370990600563049950765287089991264024426117587935090465685712879317402393592707118472573519221171897581316341541485311346421024247836256686634732520483638182320399810634880000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_8)) + C 69303699966866620825636415745898991219543481559061673076164725970591392147645290242969639268022757381954549227977173337378648423719915276742369923073053485287125703711354700003451018248838902392645152257885481805911637759705061703959632711759931764242089579774189937798452463392667451061613224264256623032403323064749954908226807973425038286303455441840 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1)) + C 205271202120251574901851268414403262155966400518982318230213408997092660877486599129991974976512373131598685271628680626654831499140753555073983243009644641012100796008746615433673801112113078868144951423000626947140374402624144783999554939775431075424036953928516171798214436156959849042665896126912908374807650953887975611811957882029822394153050584724 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_2)) + C (-206656171517845079448417182783319686875024549102241779354641473207363469665858004793723877911723602811765332101027725287003494198352806036197431513636854025279730476873101571185637726688418024866703387883701964617850034949250065103135668465267253908118870440121152025893748458471081939231119678633529423783650549966985444732598283671312495096479532560832) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_4)) + C (-123868725153081951240752500399399986887436029230917360140291162636763315857764484072240746579770999795177143575749472904001187155669455808091667224578209730566297606094049769883987241430351163608073908627841674434694671663489715984960655538819108359951396608514897407966783645562830541342672129318673809570981840784513851412881815720378283640987930535316) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_5)) + C (-30919719259664966452187686309142751390034092377972522325486403717683067052690998168705397257404720547180043725918388082489749482821159454299322261142155423950231103015120175052211352302782065699404313588217387180825461390059732308083295218794436055507456378070609582168690360050844691306850299278102960688419480604791617303198625444727097779224484016324) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_6)) + C 44878097366311810148551219573194502825762902128712276057470235657914867556487094859555819368448270963174326803866833557037349499751180211454004335038561147224419702322618778997867054112318486582192539744013950637518433405347696672998515231619488481110974297519796438329701741101731703323148773711698836329490985668254527473469159811187006552135721076200 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_7)) + C (-3788257872717903227923056039610956247655564441641789997392291666234811006630032120986533855299405436148178891489874321950993040581430062378713740674870596303851479567081316256000543673731845436510098564423940977970892365793544579659311350379240166851886363020513549106731952262404148784758916422740547284968121328961151151256828409753890256574941560000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_8)) + C (-101960687403055493255270932958919875228874180720618245963676713980616153786518605667555362094126883929162806277996184689166890636069276184350025217933857485380294083248489901951085703101219419765072677337479732831716254228623424735022730970136423241688144392467523633705351110440355547756277249416924484372601747032965330434908307601944362121774834543168) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2) * thetaZ g89_2)) + C 6128256538438471931246881934884880192860553218974738883845248646434771526788104933832476761584789229217134423459071659608038184664045696381062688373958656798121019033479351981850608633726840980614059988346604451435830155115822774814254438710837663616810917969726901480825891348720826596475728750699065652636534852136654611428775138569146628017456848000 * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2) * thetaZ g89_8)) + C (-5999667934841497753671973625908551544413092828892106791381345772690300214109271325489907393901454401911638204162923347007361248447125024817973616893180829861058243160872073521898896709398618917108988191319270424077329445349121084695349558944285540031561155009943596676288039346500849702714095690148243161633019200857280786435089424230787637846394020000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_4) * thetaZ g89_8)) + C (-6761410312714566962112288435358256949114700501904709733768419883906926227934736247103618716057831216621762522352057393541623637989460501274118841859468947447151624940213288118861153335990333602050565327667976691751121384195639275190926859752739831355571002877407164147007347214453096491766724479928979309789543781561026991692030358290992142213442844000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_5) * thetaZ g89_8)) + C (-2264313064242140364257931593043067961475548798541437548804039702191998245070657695391883335305724602411857105645576226900138325602297890248653882283219785663044860832015019442861146500192856443103138270282869500880534935873157159180050975860848798729502736953450141927731374769947814544512155996577067507712172429651596980826133379106095885109241048000) * ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_6) * thetaZ g89_8)) + C (-1853954997454310115837927404251814169565728202189639613340105678549544510460578990625937196614309050729833024975244748150310901929239114697149619961095144365735987182131570724906138457204315371472831641258206291757957960341213475224161533623058806678234347544239631774515416798684277780518576062682986915775949093870729778078101992286457774743597000) * (((thetaZ g89_0) * thetaZ g89_1) * e4Z)) + C (-41340003952007816341121726774698959772547132507027591633900694165844640480801986207876313619008347443399619510959764021775151524551310449676895535620247498197162872554634895292211671718626263853158370909505984510276843076942902446842108051352822958604149957156882827984169446128082907191143251520311491666657497962254741701692935854361685947940216699000) * (((thetaZ g89_0) * thetaZ g89_1) * e4NZ 89)) + C (-6569596246778829832714889979037543180245254581058001138247074242163389067183316964771567804005321785939260195629432118370314750032202829412596576471266809927510367726131481968149632365140694366085238802523294506995074449908544407347676231386317481002991143308487838315189492733969240860760821883747646317268643504778716528674275386699886243502204638750) * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1)) + C 9426439382208432129005053075874334901422810962814740319889105910004906713200752540058880191994648157735805213508744230544054917621458495962795330001366153598318272089249734651750926017723910572694218942947497816475708289141731245152440111105202788927694313542573196841435701628127652950401867516843401577000214078624651282914337763632334919152906861000 * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_2)) + C 14003855492711466690051053371322987238054450160947883829995583628208190703833381871527579343876208372328045885811610464310082569232383486461964597899716157674012052269847147666985844324851234577438067132926368471340059708351179017745734534033088466874448308576989330357292369876269588006263483121968895639275421653540211396445316016254509963795296099500 * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_4)) + C 8674361871820735433126052511174834811735228080288255679167667551150968911276538298950786467160718061788107237580794448631753116342571751629897757837797882658236283519712657179792524038619157857557150294600381140016149806686723298454403184153306204312648926088652376677255582107973321136352408373399754369626898535430544892949734025576288711278670779250 * ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_5)
def Part89Z : ℤ⟦X⟧ := ((((((((((((((((((((((C 1317587061 * e4NZ 89) + C 784179 * e4Z) + C (-346844748) * (thetaZ g89_0 * thetaZ g89_0)) + C (-39208950) * (thetaZ g89_0 * thetaZ g89_1)) + C 617077584 * (thetaZ g89_0 * thetaZ g89_2)) + C (-984548616) * (thetaZ g89_0 * thetaZ g89_4)) + C (-1685422459) * (thetaZ g89_0 * thetaZ g89_5)) + C 331430482 * (thetaZ g89_0 * thetaZ g89_6)) + C (-288522425) * (thetaZ g89_0 * thetaZ g89_7)) + C 713317734 * (thetaZ g89_0 * thetaZ g89_9)) + C 2012932046 * (thetaZ g89_1 * thetaZ g89_1)) + C 265290132 * (thetaZ g89_1 * thetaZ g89_2)) + C (-3769683110) * (thetaZ g89_1 * thetaZ g89_4)) + C (-1290481399) * (thetaZ g89_1 * thetaZ g89_5)) + C 1299139052 * (thetaZ g89_1 * thetaZ g89_6)) + C (-284625293) * (thetaZ g89_1 * thetaZ g89_7)) + C 1502677068 * (thetaZ g89_1 * thetaZ g89_9)) + C (-319247984) * (thetaZ g89_2 * thetaZ g89_2)) + C (-754380198) * (thetaZ g89_2 * thetaZ g89_9)) + C (-2296725634) * (thetaZ g89_4 * thetaZ g89_9)) + C (-1070475624) * (thetaZ g89_5 * thetaZ g89_9)) + C (-496044704) * (thetaZ g89_6 * thetaZ g89_9)) + C 672698846 * (thetaZ g89_7 * thetaZ g89_9)
def Part89MF : ModularForm (Γ0N 89) 4 := F89_fd.dual

private theorem qExp_fd_add {k : ℕ} (A B : FrickeDualMF 89 k) :
    qExpansion 1 (A.add B).form = qExpansion 1 A.form + qExpansion 1 B.form := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero A.form one_pos (one_mem_strictPeriods_Gamma0_map 89)
  have hB := ModularFormClass.analyticAt_cuspFunction_zero B.form one_pos (one_mem_strictPeriods_Gamma0_map 89)
  exact UpperHalfPlane.qExpansion_add hA hB

private theorem qExp_fd_smul {k : ℕ} (c : ℚ) (A : FrickeDualMF 89 k) :
    qExpansion 1 (FrickeDualMF.smul c A).form = (c : ℂ) • qExpansion 1 A.form := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero A.form one_pos (one_mem_strictPeriods_Gamma0_map 89)
  exact UpperHalfPlane.qExpansion_smul hA (c : ℂ)

private theorem qExp_thFD_89 (c : EvenQuatGram 89) :
    qExpansion 1 (FrickeDualMF.thetaOfEvenQuat c).form = PowerSeries.map (Int.castRingHom ℂ) (thetaZ c) :=
  (map_thetaZ c).symm

private theorem qExp_E4FD_89 : qExpansion 1 (FrickeDualMF.E4 89).form = PowerSeries.map (Int.castRingHom ℂ) e4Z :=
  (map_e4Z 89).symm
private theorem qExp_E4NFD_89 : qExpansion 1 (FrickeDualMF.E4N 89).form = PowerSeries.map (Int.castRingHom ℂ) (e4NZ 89) :=
  (map_e4NZ 89).symm
private theorem qExp_E6FD_89 : qExpansion 1 (FrickeDualMF.E6 89).form = PowerSeries.map (Int.castRingHom ℂ) e6Z :=
  (map_e6Z 89).symm
private theorem qExp_E6NFD_89 : qExpansion 1 (FrickeDualMF.E6N 89).form = PowerSeries.map (Int.castRingHom ℂ) (e6NZ 89) :=
  (map_e6NZ 89).symm

theorem map_U89Z : PowerSeries.map (Int.castRingHom ℂ) U89Z = qExpansion 1 U89_int_fd.form := by
  rw [U89Z, U89_int_fd]
  simp only [qExp_fd_add, qExp_fd_smul, FrickeDualMF.mul, ModularForm.qExpansion_mcast, qExpansion_mul', thFD_89_0, thFD_89_1, thFD_89_2, thFD_89_4, thFD_89_5, thFD_89_6, thFD_89_7, thFD_89_8, qExp_thFD_89, qExp_E4FD_89, qExp_E4NFD_89, qExp_E6FD_89, qExp_E6NFD_89, map_add, map_mul, map_C, smul_eq_C_mul]
  simp

theorem map_V89Z : PowerSeries.map (Int.castRingHom ℂ) V89Z = qExpansion 1 V89_int_fd.form := by
  rw [V89Z, V89_int_fd]
  simp only [qExp_fd_add, qExp_fd_smul, FrickeDualMF.mul, ModularForm.qExpansion_mcast, qExpansion_mul', thFD_89_0, thFD_89_1, thFD_89_2, thFD_89_4, thFD_89_5, thFD_89_6, thFD_89_7, thFD_89_8, qExp_thFD_89, qExp_E4FD_89, qExp_E4NFD_89, qExp_E6FD_89, qExp_E6NFD_89, map_add, map_mul, map_C, smul_eq_C_mul]
  simp

theorem map_Part89Z : PowerSeries.map (Int.castRingHom ℂ) Part89Z = qExpansion 1 Part89MF := by
  have hform : Part89MF = (((((((((((((((((((((((1317587061 : ℂ) • e4NForm 89) + (784179 : ℂ) • e4Form 89) + ((-346844748) : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_0.thetaForm)) + ((-39208950) : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_1.thetaForm)) + (617077584 : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_2.thetaForm)) + ((-984548616) : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_4.thetaForm)) + ((-1685422459) : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_5.thetaForm)) + (331430482 : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_6.thetaForm)) + ((-288522425) : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_7.thetaForm)) + (713317734 : ℂ) • ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_9.thetaForm)) + (2012932046 : ℂ) • ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_1.thetaForm)) + (265290132 : ℂ) • ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_2.thetaForm)) + ((-3769683110) : ℂ) • ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_4.thetaForm)) + ((-1290481399) : ℂ) • ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_5.thetaForm)) + (1299139052 : ℂ) • ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_6.thetaForm)) + ((-284625293) : ℂ) • ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_7.thetaForm)) + (1502677068 : ℂ) • ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_9.thetaForm)) + ((-319247984) : ℂ) • ModularForm.mcast (by norm_num) (g89_2.thetaForm.mul g89_2.thetaForm)) + ((-754380198) : ℂ) • ModularForm.mcast (by norm_num) (g89_2.thetaForm.mul g89_9.thetaForm)) + ((-2296725634) : ℂ) • ModularForm.mcast (by norm_num) (g89_4.thetaForm.mul g89_9.thetaForm)) + ((-1070475624) : ℂ) • ModularForm.mcast (by norm_num) (g89_5.thetaForm.mul g89_9.thetaForm)) + ((-496044704) : ℂ) • ModularForm.mcast (by norm_num) (g89_6.thetaForm.mul g89_9.thetaForm)) + (672698846 : ℂ) • ModularForm.mcast (by norm_num) (g89_7.thetaForm.mul g89_9.thetaForm) := by
    ext τ
    simp only [Part89MF, F89_fd, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.mul,
      FrickeDualMF.E4, FrickeDualMF.E4N, FrickeDualMF.thetaOfEvenQuat,
      thFD_89_0, thFD_89_1, thFD_89_2, thFD_89_4, thFD_89_5, thFD_89_6, thFD_89_7, thFD_89_8,
      dual_thetaForm_89_0, dual_thetaForm_89_1, dual_thetaForm_89_2, dual_thetaForm_89_4, dual_thetaForm_89_5, dual_thetaForm_89_6, dual_thetaForm_89_7, dual_thetaForm_89_8,
      FunLike.coe_add, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,
      Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    push_cast; ring
  rw [hform, Part89Z, qExpansion_eq_qExpansionAt]
  simp only [map_add, map_mul, map_C, map_smul, ModularForm.qExpansion_mcast, qExpansion_mul',
    map_thetaZ, map_e4Z 89, map_e4NZ 89, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

/-! ## 2. Lift `Bezout_Raw` Kronecker certificate and apply Sturm's theorem in `M₁₂` -/

private theorem agree_thB_89 {k : ℕ} (hk : k < 10) :
    AgreeTo 90 (thetaZ (lat89 k)) (zN (shB_89 k)) := fun n hn ↦ by
  have htake (l : List ℕ) : zN (l.take 91) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 91)]
  simpa [shB_89, htake] using agree89_sturm k hk n (by omega)

private theorem cert_thB_89 {k : ℕ} (hk : k < 10) :
    Cert BBb_89 90 (thetaZ (lat89 k)) (Eb_89 k) (Mb_89 k) :=
  cert_of_agree_pure BBb_89 (agree_thB_89 hk) (length_shB_89 k hk)

private theorem cert_e4B_89 : Cert BBb_89 90 (e4Z) Ee4b_89 Me4b_89 :=
  cert_of_agree_zT_pure BBb_89 (fun n hn ↦ by
    have htake : zT (e4Tab89.take 91) n = zT e4Tab89 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 91)]
    simpa [e4B_89, htake] using agreeZ_e4_89 n (by omega)) length_e4B_89

private theorem cert_e4NB_89 : Cert BBb_89 90 (e4NZ 89) Ee4Nb_89 Me4Nb_89 :=
  cert_of_agree_zT_pure BBb_89 (fun n hn ↦ by
    have htake : zT (e4NTab89.take 91) n = zT e4NTab89 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 91)]
    simpa [e4NB_89, htake] using agreeZ_e4N_89 n (by omega)) length_e4NB_89

private theorem cert_e6B_89 : Cert BBb_89 90 (e6Z) Ee6b_89 Me6b_89 :=
  cert_of_agree_zT_pure BBb_89 (fun n hn ↦ by
    have htake : zT (e6Tab89.take 91) n = zT e6Tab89 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 91)]
    simpa [e6B_89, htake] using agreeZ_e6_89 n (by omega)) length_e6B_89

private theorem cert_e6NB_89 : Cert BBb_89 90 (e6NZ 89) Ee6Nb_89 Me6Nb_89 :=
  cert_of_agree_zT_pure BBb_89 (fun n hn ↦ by
    have htake : zT (e6NTab89.take 91) n = zT e6NTab89 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 91)]
    simpa [e6NB_89, htake] using agreeZ_e6N_89 n (by omega)) length_e6NB_89

private theorem cert_pentB_89 : Cert BBb_89 90 (PowerSeries.pentagonalSeries ℤ) Epentb_89 Mpentb_89 :=
  cert_of_agree_zT_pure BBb_89 (fun n hn ↦ by
    have htake : zT (pentTab89.take 91) n = zT pentTab89 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 91)]
    simpa [pentB_89, htake] using agreeZ_pent89 n (by omega)) length_pentB_89

private theorem cert_pentNB_89 : Cert BBb_89 90 (PowerSeries.expand 89 (by norm_num) (PowerSeries.pentagonalSeries ℤ)) EpentNb_89 MpentNb_89 :=
  cert_of_agree_zT_pure BBb_89 (fun n hn ↦ by
    have htake : zT (pentNTab89.take 91) n = zT pentNTab89 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 91)]
    simpa [pentNB_89, htake] using agreeZ_pentN89 n (by omega)) length_pentNB_89

private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C c * f) (c * e) (c * m) := by
  simpa only [abs_of_nonneg hc] using h.C_mul c

private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by
  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)

private theorem cert_Umon_89_0 : Cert BBb_89 90 ((thetaZ g89_0) * e6Z) eUmon_89_0 mUmon_89_0 :=
  cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) cert_e6B_89
private theorem cert_Umon_89_1 : Cert BBb_89 90 ((thetaZ g89_0) * e6NZ 89) eUmon_89_1 mUmon_89_1 :=
  cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) cert_e6NB_89
private theorem cert_Umon_89_2 : Cert BBb_89 90 (((thetaZ g89_0) * thetaZ g89_0) * e4Z) eUmon_89_2 mUmon_89_2 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) cert_e4B_89
private theorem cert_Umon_89_3 : Cert BBb_89 90 (((thetaZ g89_0) * thetaZ g89_0) * e4NZ 89) eUmon_89_3 mUmon_89_3 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) cert_e4NB_89
private theorem cert_Umon_89_4 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) eUmon_89_4 mUmon_89_4 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))
private theorem cert_Umon_89_5 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) eUmon_89_5 mUmon_89_5 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))
private theorem cert_Umon_89_6 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2) eUmon_89_6 mUmon_89_6 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 2) (by decide))
private theorem cert_Umon_89_7 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_4) eUmon_89_7 mUmon_89_7 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 4) (by decide))
private theorem cert_Umon_89_8 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_5) eUmon_89_8 mUmon_89_8 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 5) (by decide))
private theorem cert_Umon_89_9 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_6) eUmon_89_9 mUmon_89_9 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 6) (by decide))
private theorem cert_Umon_89_10 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_7) eUmon_89_10 mUmon_89_10 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 7) (by decide))
private theorem cert_Umon_89_11 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_8) eUmon_89_11 mUmon_89_11 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_12 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) eUmon_89_12 mUmon_89_12 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))
private theorem cert_Umon_89_13 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_2) eUmon_89_13 mUmon_89_13 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 2) (by decide))
private theorem cert_Umon_89_14 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_4) eUmon_89_14 mUmon_89_14 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 4) (by decide))
private theorem cert_Umon_89_15 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_5) eUmon_89_15 mUmon_89_15 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 5) (by decide))
private theorem cert_Umon_89_16 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_6) eUmon_89_16 mUmon_89_16 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 6) (by decide))
private theorem cert_Umon_89_17 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_7) eUmon_89_17 mUmon_89_17 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 7) (by decide))
private theorem cert_Umon_89_18 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_8) eUmon_89_18 mUmon_89_18 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_19 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2) * thetaZ g89_2) eUmon_89_19 mUmon_89_19 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 2) (by decide))) (cert_thB_89 (k := 2) (by decide))
private theorem cert_Umon_89_20 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_2) * thetaZ g89_8) eUmon_89_20 mUmon_89_20 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 2) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_21 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_4) * thetaZ g89_8) eUmon_89_21 mUmon_89_21 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 4) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_22 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_5) * thetaZ g89_8) eUmon_89_22 mUmon_89_22 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 5) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_23 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_6) * thetaZ g89_8) eUmon_89_23 mUmon_89_23 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 6) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_24 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_0) * thetaZ g89_7) * thetaZ g89_8) eUmon_89_24 mUmon_89_24 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 7) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_25 : Cert BBb_89 90 (((thetaZ g89_0) * thetaZ g89_1) * e4Z) eUmon_89_25 mUmon_89_25 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) cert_e4B_89
private theorem cert_Umon_89_26 : Cert BBb_89 90 (((thetaZ g89_0) * thetaZ g89_1) * e4NZ 89) eUmon_89_26 mUmon_89_26 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) cert_e4NB_89
private theorem cert_Umon_89_27 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) eUmon_89_27 mUmon_89_27 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))
private theorem cert_Umon_89_28 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_2) eUmon_89_28 mUmon_89_28 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 2) (by decide))
private theorem cert_Umon_89_29 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_4) eUmon_89_29 mUmon_89_29 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 4) (by decide))
private theorem cert_Umon_89_30 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_5) eUmon_89_30 mUmon_89_30 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 5) (by decide))
private theorem cert_Umon_89_31 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_6) eUmon_89_31 mUmon_89_31 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 6) (by decide))
private theorem cert_Umon_89_32 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_8) eUmon_89_32 mUmon_89_32 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_33 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_2) * thetaZ g89_8) eUmon_89_33 mUmon_89_33 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 2) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_34 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_4) * thetaZ g89_8) eUmon_89_34 mUmon_89_34 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 4) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_35 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_5) * thetaZ g89_8) eUmon_89_35 mUmon_89_35 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 5) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_36 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_6) * thetaZ g89_8) eUmon_89_36 mUmon_89_36 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 6) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_37 : Cert BBb_89 90 ((((thetaZ g89_0) * thetaZ g89_1) * thetaZ g89_7) * thetaZ g89_8) eUmon_89_37 mUmon_89_37 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 0) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 7) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_38 : Cert BBb_89 90 ((thetaZ g89_1) * e6Z) eUmon_89_38 mUmon_89_38 :=
  cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) cert_e6B_89
private theorem cert_Umon_89_39 : Cert BBb_89 90 ((thetaZ g89_1) * e6NZ 89) eUmon_89_39 mUmon_89_39 :=
  cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) cert_e6NB_89
private theorem cert_Umon_89_40 : Cert BBb_89 90 (((thetaZ g89_1) * thetaZ g89_1) * e4Z) eUmon_89_40 mUmon_89_40 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) cert_e4B_89
private theorem cert_Umon_89_41 : Cert BBb_89 90 (((thetaZ g89_1) * thetaZ g89_1) * e4NZ 89) eUmon_89_41 mUmon_89_41 :=
  cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) cert_e4NB_89
private theorem cert_Umon_89_42 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) eUmon_89_42 mUmon_89_42 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))
private theorem cert_Umon_89_43 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_2) eUmon_89_43 mUmon_89_43 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 2) (by decide))
private theorem cert_Umon_89_44 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_4) eUmon_89_44 mUmon_89_44 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 4) (by decide))
private theorem cert_Umon_89_45 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_5) eUmon_89_45 mUmon_89_45 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 5) (by decide))
private theorem cert_Umon_89_46 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_6) eUmon_89_46 mUmon_89_46 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 6) (by decide))
private theorem cert_Umon_89_47 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_8) eUmon_89_47 mUmon_89_47 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_48 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_2) * thetaZ g89_8) eUmon_89_48 mUmon_89_48 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 2) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_49 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_4) * thetaZ g89_8) eUmon_89_49 mUmon_89_49 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 4) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_50 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_5) * thetaZ g89_8) eUmon_89_50 mUmon_89_50 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 5) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_51 : Cert BBb_89 90 ((((thetaZ g89_1) * thetaZ g89_1) * thetaZ g89_6) * thetaZ g89_8) eUmon_89_51 mUmon_89_51 :=
  cert_mul_modP (cert_mul_modP (cert_mul_modP ((cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 1) (by decide))) (cert_thB_89 (k := 6) (by decide))) (cert_thB_89 (k := 8) (by decide))
private theorem cert_Umon_89_52 : Cert BBb_89 90 ((e4Z) * e4Z) eUmon_89_52 mUmon_89_52 :=
  cert_mul_modP (cert_e4B_89) cert_e4B_89
private theorem cert_Umon_89_53 : Cert BBb_89 90 ((e4Z) * e4NZ 89) eUmon_89_53 mUmon_89_53 :=
  cert_mul_modP (cert_e4B_89) cert_e4NB_89

private theorem cert_Bez_89 : Cert BBb_89 90 ((U89Z * F89 + V89Z * Part89Z) - C 39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 * etaSymZ 89) eBez_89 mBez_89 := by
  have hU : Cert BBb_89 90 U89Z eUb_89 mUb_89 := cert_mod_eq (((((((((((((((((((((((((((((((((((((((((((((((((((((((cert_cmul_neg (cert_Umon_89_0) 36011252214612350485200686452088263966603698420722693915445323927634065408892256992370360110665470755037980810349490402181727814260081331188882462538423872076284480347992097019530424180402255812038188851449892470224557712356070285321257413391000301087507376997543499380081529970853372205568815786051319753299601222556963304049851940569415878556463234000 (Int.natCast_nonneg 36011252214612350485200686452088263966603698420722693915445323927634065408892256992370360110665470755037980810349490402181727814260081331188882462538423872076284480347992097019530424180402255812038188851449892470224557712356070285321257413391000301087507376997543499380081529970853372205568815786051319753299601222556963304049851940569415878556463234000))).add (cert_cmul_pos (cert_Umon_89_1) 1309170570714726048315048743663255311727175625947015744742646983935205104393789226020833529328144359422312738825516264003994090975530418719326186840592682848478171978499719135017281589070326968161486270103012006191359445683461612838209986188389252064614385788470162870231306127509820579625315029403472869792919172263684272560459201864610008442641815271866000 (Int.natCast_nonneg 1309170570714726048315048743663255311727175625947015744742646983935205104393789226020833529328144359422312738825516264003994090975530418719326186840592682848478171978499719135017281589070326968161486270103012006191359445683461612838209986188389252064614385788470162870231306127509820579625315029403472869792919172263684272560459201864610008442641815271866000))).add (cert_cmul_neg (cert_Umon_89_2) 2507906558145015759084134717220232255626658296876218404109938823884706895897425102093750156616123048914142322084082138559653852920931082927934925551109839183129415446574711333589003119023443848218637975370221398433356480189164520629025791410795146965659474303446613443608688925489687745188715834969458283154714609845426264597423198221071013421980401158625 (Int.natCast_nonneg 2507906558145015759084134717220232255626658296876218404109938823884706895897425102093750156616123048914142322084082138559653852920931082927934925551109839183129415446574711333589003119023443848218637975370221398433356480189164520629025791410795146965659474303446613443608688925489687745188715834969458283154714609845426264597423198221071013421980401158625))).add (cert_cmul_neg (cert_Umon_89_3) 14483785506518926822185754934193940875227730647199230943776394134857728608136839496289971183699843002896071194548638559314113292810753072638625080246597318876814555329119589892096163004216074372368464301158217804151376974896411955616326325454703193668048688418267869434675294840794106018399895203413315446751457817096654800572177095310032911808123643507229375 (Int.natCast_nonneg 14483785506518926822185754934193940875227730647199230943776394134857728608136839496289971183699843002896071194548638559314113292810753072638625080246597318876814555329119589892096163004216074372368464301158217804151376974896411955616326325454703193668048688418267869434675294840794106018399895203413315446751457817096654800572177095310032911808123643507229375))).add (cert_cmul_pos (cert_Umon_89_4) 1402219569107436218233534364356742319952948645630235634213969363145954542433142713341113808769091553997944748360475460001194702601227650340100212718683289255846301535733544997395561540690558601792517955350270230586788296038930062313938143643255431187027720648039381453109392461317652867555838689359021505933019818655188635858584169941322191163611392935070024 (Int.natCast_nonneg 1402219569107436218233534364356742319952948645630235634213969363145954542433142713341113808769091553997944748360475460001194702601227650340100212718683289255846301535733544997395561540690558601792517955350270230586788296038930062313938143643255431187027720648039381453109392461317652867555838689359021505933019818655188635858584169941322191163611392935070024))).add (cert_cmul_neg (cert_Umon_89_5) 181096061959730779159895492409753051937872920614025893424458292092499804651949711368153160863681198600435338020572784086105453935014679613098835556533281493477707292239707694924210692603875123976081349616629197335853164811188003534443562109414904845503762481877921972144427440551990697356027477372819084237661223574541795216599473593629061061126834773641712 (Int.natCast_nonneg 181096061959730779159895492409753051937872920614025893424458292092499804651949711368153160863681198600435338020572784086105453935014679613098835556533281493477707292239707694924210692603875123976081349616629197335853164811188003534443562109414904845503762481877921972144427440551990697356027477372819084237661223574541795216599473593629061061126834773641712))).add (cert_cmul_neg (cert_Umon_89_6) 9474012813659491420898727446254265121506996062148784845945930259576447979045261172875298089033847961342083537084518559219832928023336882051030354290655509344199078744924845719978767446006580066045423101166341250160612153147806935646184627596913566116753665250491889074614005106151121021748221512401419646612189111919001043040322771986068416239763812612463008 (Int.natCast_nonneg 9474012813659491420898727446254265121506996062148784845945930259576447979045261172875298089033847961342083537084518559219832928023336882051030354290655509344199078744924845719978767446006580066045423101166341250160612153147806935646184627596913566116753665250491889074614005106151121021748221512401419646612189111919001043040322771986068416239763812612463008))).add (cert_cmul_pos (cert_Umon_89_7) 7479089693927086544885005127700453711177355274289955130916678267009509985454197640981506574478455078025296413002166524006159585724398370687668255739322294836540821189694290264760371211448956519301311109753195102359260661925814424562660279811086258747005019321396657460120960373706352249589853815835125382954278702265953314275849352074532460943897359191669640 (Int.natCast_nonneg 7479089693927086544885005127700453711177355274289955130916678267009509985454197640981506574478455078025296413002166524006159585724398370687668255739322294836540821189694290264760371211448956519301311109753195102359260661925814424562660279811086258747005019321396657460120960373706352249589853815835125382954278702265953314275849352074532460943897359191669640))).add (cert_cmul_pos (cert_Umon_89_8) 6012199345231346858482334974797607557518536143838696725822959183230203728006997658194574980938230001288886880981416775407434161092834161202432531557899025257502868298323216021705562597702268586117844496097840747082861808381367242326810450420245505021330376503136584216004759595109436084496616397217562810155577851490541530155343212585263429547058839506929320 (Int.natCast_nonneg 6012199345231346858482334974797607557518536143838696725822959183230203728006997658194574980938230001288886880981416775407434161092834161202432531557899025257502868298323216021705562597702268586117844496097840747082861808381367242326810450420245505021330376503136584216004759595109436084496616397217562810155577851490541530155343212585263429547058839506929320))).add (cert_cmul_pos (cert_Umon_89_9) 1892240947500201814741057217979691433132324806084820852076133912775563598518798365386889194220109086377421528455293561601348437332489204622470400811990761104243542276330771815204604051542375141382335719354776295667053573589611952142938076402113552955743945122238173944676388223308267808563891370124101644207361372709936439104081637592114153280542362507508976 (Int.natCast_nonneg 1892240947500201814741057217979691433132324806084820852076133912775563598518798365386889194220109086377421528455293561601348437332489204622470400811990761104243542276330771815204604051542375141382335719354776295667053573589611952142938076402113552955743945122238173944676388223308267808563891370124101644207361372709936439104081637592114153280542362507508976))).add (cert_cmul_neg (cert_Umon_89_10) 2254944166512064126540792057658163517492002320076642531481095418771719991857288466811096747215862626891378839464356220834430392109857893907234764560487345264658440258339893560399174296064197137368847331966320591617064355440361867088249660745676873021229969864253359960639988178207632749913400458124007348746213038978648765976420232601390670225534821994337424 (Int.natCast_nonneg 2254944166512064126540792057658163517492002320076642531481095418771719991857288466811096747215862626891378839464356220834430392109857893907234764560487345264658440258339893560399174296064197137368847331966320591617064355440361867088249660745676873021229969864253359960639988178207632749913400458124007348746213038978648765976420232601390670225534821994337424))).add (cert_cmul_neg (cert_Umon_89_11) 110910018177935700154918165053139710459612615363391977265163034738463182368456674342537749377168742178753953502485459247759948910787722701321273168220944689517048628724181634262240437480541558880853507554676165980395760395461291116308835484217934311672420521361460548900446911595314462224618794878846404286431389251602640821048886780623228036653787124440000 (Int.natCast_nonneg 110910018177935700154918165053139710459612615363391977265163034738463182368456674342537749377168742178753953502485459247759948910787722701321273168220944689517048628724181634262240437480541558880853507554676165980395760395461291116308835484217934311672420521361460548900446911595314462224618794878846404286431389251602640821048886780623228036653787124440000))).add (cert_cmul_pos (cert_Umon_89_12) 3047306301943243129161857343782442831718539111473170013039875379410153222473522847429792858340852705228538661424220102435180906027634251714218031317249867971086133389416536824065449083975099288567266074447253211694556753435098810626219524013705545218599097083009469955095679005859273541119769355814047671255956726854136175722956055284489241980145803217893440 (Int.natCast_nonneg 3047306301943243129161857343782442831718539111473170013039875379410153222473522847429792858340852705228538661424220102435180906027634251714218031317249867971086133389416536824065449083975099288567266074447253211694556753435098810626219524013705545218599097083009469955095679005859273541119769355814047671255956726854136175722956055284489241980145803217893440))).add (cert_cmul_neg (cert_Umon_89_13) 4300619836106858667985319084595414384275979987105466673637346855338642777291640541542581182513099333508612293222655088329487882164342105224001281780381336611711462042629290773229638355662616262580294879600913741354908516976838432696723947782614255297570199407449541543675440214695101312740083303680270210939891277737886390268035539529361426139233301676661216 (Int.natCast_nonneg 4300619836106858667985319084595414384275979987105466673637346855338642777291640541542581182513099333508612293222655088329487882164342105224001281780381336611711462042629290773229638355662616262580294879600913741354908516976838432696723947782614255297570199407449541543675440214695101312740083303680270210939891277737886390268035539529361426139233301676661216))).add (cert_cmul_pos (cert_Umon_89_14) 5001490182680955189276702936164311022138123553614274175894821462285418672646009742000638273303344061430885535158894362159373428565135421775068274868872484594075879773620374690808031435331938822630142573283888597336463868037490841290016900325357848927229144690050653427540309269643291452331000926734469715499164567947049191104885304202875177004624374027726088 (Int.natCast_nonneg 5001490182680955189276702936164311022138123553614274175894821462285418672646009742000638273303344061430885535158894362159373428565135421775068274868872484594075879773620374690808031435331938822630142573283888597336463868037490841290016900325357848927229144690050653427540309269643291452331000926734469715499164567947049191104885304202875177004624374027726088))).add (cert_cmul_pos (cert_Umon_89_15) 4903675340642390276366671096472887190400207880754340121919768976342815553179234092450423032011279199120097181867281004431088170457103362860246067603433794236030856591969027929528104919149457595347428525766344057067067196163955663869875804220800594278541886988818856762590461389595048177876979423295776236018997452215319159724797554736686226995805746001714144 (Int.natCast_nonneg 4903675340642390276366671096472887190400207880754340121919768976342815553179234092450423032011279199120097181867281004431088170457103362860246067603433794236030856591969027929528104919149457595347428525766344057067067196163955663869875804220800594278541886988818856762590461389595048177876979423295776236018997452215319159724797554736686226995805746001714144))).add (cert_cmul_pos (cert_Umon_89_16) 4683145405521877531503426559284842513028097150493777850056914773493358628831967935705962405157397100996458951976070178763639094884584456042706927213438901172512426418296379282049136069307754853848292465127655126573043422122523016415978766106228170605057139075371719836609655299731543627916950032102569783548337695373938831718392706411461947442937678771441616 (Int.natCast_nonneg 4683145405521877531503426559284842513028097150493777850056914773493358628831967935705962405157397100996458951976070178763639094884584456042706927213438901172512426418296379282049136069307754853848292465127655126573043422122523016415978766106228170605057139075371719836609655299731543627916950032102569783548337695373938831718392706411461947442937678771441616))).add (cert_cmul_neg (cert_Umon_89_17) 1435670449291909654879898282170465132791085029825225093757123589314933472168703771116110581841654328358443329520158328986532536069718088902730050517611266204889639745450400845132003684887584861750245265296400833900237412222357624607059625276057211015544663928160506979655436148306343118512666924349048251007887086878772200650923796485196194783478859202142800 (Int.natCast_nonneg 1435670449291909654879898282170465132791085029825225093757123589314933472168703771116110581841654328358443329520158328986532536069718088902730050517611266204889639745450400845132003684887584861750245265296400833900237412222357624607059625276057211015544663928160506979655436148306343118512666924349048251007887086878772200650923796485196194783478859202142800))).add (cert_cmul_neg (cert_Umon_89_18) 4965229592154139973408469617254712122417303713171390815000718561459551220954877206503561591299583527131854155657746168486553586716799370257240060869097181953640558069438002966668632059103075971765154029697900699682554280502379663780217693644916060516544770277915193110186958077662669144209628136481822264442894669305290182155695578625967154059479821201380000 (Int.natCast_nonneg 4965229592154139973408469617254712122417303713171390815000718561459551220954877206503561591299583527131854155657746168486553586716799370257240060869097181953640558069438002966668632059103075971765154029697900699682554280502379663780217693644916060516544770277915193110186958077662669144209628136481822264442894669305290182155695578625967154059479821201380000))).add (cert_cmul_pos (cert_Umon_89_19) 4527768479440016501263477128211229106135397903872169197363836967375158457169861351150862100017873822918576894394228602059675808355725395959548870888450161794188516096391597904528597332854281049011446530054742419074193757056031847385255084299063099744808975217323695359907179943597070247496041081644627479069516259905452705524917317906162321000019715050902912 (Int.natCast_nonneg 4527768479440016501263477128211229106135397903872169197363836967375158457169861351150862100017873822918576894394228602059675808355725395959548870888450161794188516096391597904528597332854281049011446530054742419074193757056031847385255084299063099744808975217323695359907179943597070247496041081644627479069516259905452705524917317906162321000019715050902912))).add (cert_cmul_neg (cert_Umon_89_20) 659871737614977835215766628367158265417852651268458180328227927894387039686056395065158191043721852691822451530317200054329668002484016375930903495754663084876341286492846539786757490796481565690147719124515786199253385802466870212314724427928130990579839151958664392041166415231087022817328604436899173433747527951692656857160774163057854413378986640017000 (Int.natCast_nonneg 659871737614977835215766628367158265417852651268458180328227927894387039686056395065158191043721852691822451530317200054329668002484016375930903495754663084876341286492846539786757490796481565690147719124515786199253385802466870212314724427928130990579839151958664392041166415231087022817328604436899173433747527951692656857160774163057854413378986640017000))).add (cert_cmul_pos (cert_Umon_89_21) 2439164364173028342825814889832880867379230246250689723547784694480546677254968279261876167070373845406789519730785076056779533865526668881194419737077063996160281401849054509291879170708734660867938045099844377368088313828610920582802397942098525979670418115242606797696980102509428910095764631311043807528371260795926282121647441809029777105112015705195000 (Int.natCast_nonneg 2439164364173028342825814889832880867379230246250689723547784694480546677254968279261876167070373845406789519730785076056779533865526668881194419737077063996160281401849054509291879170708734660867938045099844377368088313828610920582802397942098525979670418115242606797696980102509428910095764631311043807528371260795926282121647441809029777105112015705195000))).add (cert_cmul_pos (cert_Umon_89_22) 159678959981147125399912981946925468095629982750588915212558125400581196427699062475170850765855029786395143703773597828836580375462158560665478466893916174007347426359587603754162748388563722144011321828355596405178901117527441037224302628412739972320979018612301831258880662252504397009183856249734147171667915179448763884912256643365921117692935700976000 (Int.natCast_nonneg 159678959981147125399912981946925468095629982750588915212558125400581196427699062475170850765855029786395143703773597828836580375462158560665478466893916174007347426359587603754162748388563722144011321828355596405178901117527441037224302628412739972320979018612301831258880662252504397009183856249734147171667915179448763884912256643365921117692935700976000))).add (cert_cmul_neg (cert_Umon_89_23) 1840088364291746849243764267751748431201998314070382244933703392000281745835961268627233086716420058964709981832918288474747951662827409832056244193986419720562521110313912787683105566594267709229877392002612061273405933971468010306030136780152415779985587718117019827096942130755847047150273987868033256295594571269870391872357417014697483782569800004918000 (Int.natCast_nonneg 1840088364291746849243764267751748431201998314070382244933703392000281745835961268627233086716420058964709981832918288474747951662827409832056244193986419720562521110313912787683105566594267709229877392002612061273405933971468010306030136780152415779985587718117019827096942130755847047150273987868033256295594571269870391872357417014697483782569800004918000))).add (cert_cmul_neg (cert_Umon_89_24) 346969237340962360323912776499751569345321308745775766796239541817037197747195754368412509072858094706879463961695471237087774471107679097571582989836897286595985910782826002308343767452193651893931782340370610558648568532786799903552808357687201244075087960760725836842249236719063013774101362534862239594952577187205038652866046570222073198600173274650000 (Int.natCast_nonneg 346969237340962360323912776499751569345321308745775766796239541817037197747195754368412509072858094706879463961695471237087774471107679097571582989836897286595985910782826002308343767452193651893931782340370610558648568532786799903552808357687201244075087960760725836842249236719063013774101362534862239594952577187205038652866046570222073198600173274650000))).add (cert_cmul_neg (cert_Umon_89_25) 1052115270007424382976256051888953777803539338183439978595557271958676799161594715785064908664710717103162262049281682702038910665384122947648309782094927447495687133591665529409699170262578885561307730455532377494671726896215148355910101402271269538811916658903377344915345057004988878664567947262941370006577541079853968509062566630061114941847889747875 (Int.natCast_nonneg 1052115270007424382976256051888953777803539338183439978595557271958676799161594715785064908664710717103162262049281682702038910665384122947648309782094927447495687133591665529409699170262578885561307730455532377494671726896215148355910101402271269538811916658903377344915345057004988878664567947262941370006577541079853968509062566630061114941847889747875))).add (cert_cmul_neg (cert_Umon_89_26) 1191224018270122882840743582728147144189320070704229944212693114346300984606755366826211414243136248672992231066465719460214134256459650680118237256223403510362354462026282547567367534195640729579509640560228490341826443870430351746539800634706255182715251650171495239911276608165922291766254926879535528069144101313329730761101272921322401342838195058276125 (Int.natCast_nonneg 1191224018270122882840743582728147144189320070704229944212693114346300984606755366826211414243136248672992231066465719460214134256459650680118237256223403510362354462026282547567367534195640729579509640560228490341826443870430351746539800634706255182715251650171495239911276608165922291766254926879535528069144101313329730761101272921322401342838195058276125))).add (cert_cmul_pos (cert_Umon_89_27) 2587636495290033798484764023675164927133786074963910213141600197090857562453882658263049671687037561106080046551422671735576577438570759757090729287377801706569022559756022338544098263366971148094474366285852819518421077587127822434255404010601518051988931421312568718556651835839240804761058870132150753623012971146042882736478721174229332012952204773495000 (Int.natCast_nonneg 2587636495290033798484764023675164927133786074963910213141600197090857562453882658263049671687037561106080046551422671735576577438570759757090729287377801706569022559756022338544098263366971148094474366285852819518421077587127822434255404010601518051988931421312568718556651835839240804761058870132150753623012971146042882736478721174229332012952204773495000))).add (cert_cmul_neg (cert_Umon_89_28) 1203934451145492170247172056192280324061211367160404139152834254964979730753953522346994208756293286109884352904751766260303262363349781342103283824786723088378708916195331499092055216661147748424598948919909338505741080028332909808175866623836411593196874817696916761945101717341880117854994375712169828733289213992160843895939587459049168243556722403376000 (Int.natCast_nonneg 1203934451145492170247172056192280324061211367160404139152834254964979730753953522346994208756293286109884352904751766260303262363349781342103283824786723088378708916195331499092055216661147748424598948919909338505741080028332909808175866623836411593196874817696916761945101717341880117854994375712169828733289213992160843895939587459049168243556722403376000))).add (cert_cmul_neg (cert_Umon_89_29) 3103430320328143373121445460766692198406338947260432076185428782587445094746209383760714011475562826947428862300850998060247100271991022616371499949324508222427402392354411944272949442358297718749219663005898930017433769626179851752991829698501445753780775722397499187663246549528391730152103371035964270990109840261019867840459388063506409113467482447632000 (Int.natCast_nonneg 3103430320328143373121445460766692198406338947260432076185428782587445094746209383760714011475562826947428862300850998060247100271991022616371499949324508222427402392354411944272949442358297718749219663005898930017433769626179851752991829698501445753780775722397499187663246549528391730152103371035964270990109840261019867840459388063506409113467482447632000))).add (cert_cmul_neg (cert_Umon_89_30) 950755792597509092833904838677455584887018759456381103977224726025743470265888480531497150034229651891493736367779297136546242807870440528565699726021359198993014080379847535436310094740313303183715138179203997700078276927773686548649603467413835153071714164791411310782386574281536154419729337632388375387558230392484358358893546185924763897372050663963000 (Int.natCast_nonneg 950755792597509092833904838677455584887018759456381103977224726025743470265888480531497150034229651891493736367779297136546242807870440528565699726021359198993014080379847535436310094740313303183715138179203997700078276927773686548649603467413835153071714164791411310782386574281536154419729337632388375387558230392484358358893546185924763897372050663963000))).add (cert_cmul_pos (cert_Umon_89_31) 244477215688430444737191614501261752975242680615027921824980371795236404124364801490764481464075646109858791797593873689621622352670095740960434412237181627690287601031350844262623309132026107352330187188549398479430982744717068031366325301174375303193485202385374006484847694031779132747773418977414112893721560374686227809865159363975757848699644765930000 (Int.natCast_nonneg 244477215688430444737191614501261752975242680615027921824980371795236404124364801490764481464075646109858791797593873689621622352670095740960434412237181627690287601031350844262623309132026107352330187188549398479430982744717068031366325301174375303193485202385374006484847694031779132747773418977414112893721560374686227809865159363975757848699644765930000))).add (cert_cmul_neg (cert_Umon_89_32) 2464303873848158668248474834899980388137000529581476511986023033910026661471351418027815125144867270030149674688377939654253580053212191725556468688933121684000816503007530493814613238511177439248032986404600320838850834206341130355446515152838740106733306092822160989065068994004902182957038115767485083977290280288102161250754698705744297989155404224660000 (Int.natCast_nonneg 2464303873848158668248474834899980388137000529581476511986023033910026661471351418027815125144867270030149674688377939654253580053212191725556468688933121684000816503007530493814613238511177439248032986404600320838850834206341130355446515152838740106733306092822160989065068994004902182957038115767485083977290280288102161250754698705744297989155404224660000))).add (cert_cmul_pos (cert_Umon_89_33) 2649771671318902161542493227628847241920593764681011235625104289421788994490759037749463999217034399762225409550632586362215916509684166293709400608654218084529505399819225841781835075007746729264483478332227910052580633126477682626270462036018691641223788833440301208794088400991485303032182409736087560758212134272411443918195024427070695126512759347945000 (Int.natCast_nonneg 2649771671318902161542493227628847241920593764681011235625104289421788994490759037749463999217034399762225409550632586362215916509684166293709400608654218084529505399819225841781835075007746729264483478332227910052580633126477682626270462036018691641223788833440301208794088400991485303032182409736087560758212134272411443918195024427070695126512759347945000))).add (cert_cmul_pos (cert_Umon_89_34) 1397082108872844784512503752444909723910594317370477814709184178471997701724322528845645736205342084460217958991856313607212275487324958843424242288144522008520167674737656487293270699432867053581208437230284760261618547936349613857959549724690120851533051772175779450756532850723560712628290539306225783285767837543092463053940963021330404432175173384825000 (Int.natCast_nonneg 1397082108872844784512503752444909723910594317370477814709184178471997701724322528845645736205342084460217958991856313607212275487324958843424242288144522008520167674737656487293270699432867053581208437230284760261618547936349613857959549724690120851533051772175779450756532850723560712628290539306225783285767837543092463053940963021330404432175173384825000))).add (cert_cmul_neg (cert_Umon_89_35) 148176135478352316275405776784154834179157737246269829565730161499864388644518739783235942226637021877858319403730079183530147794600235431347826249174273303559223610956188623144998115030213370831284316793999223441909378810880210464097204440176452755253632283366932960858717139718468502928388034525680441613196279751585369792029029524296943098278953474660000 (Int.natCast_nonneg 148176135478352316275405776784154834179157737246269829565730161499864388644518739783235942226637021877858319403730079183530147794600235431347826249174273303559223610956188623144998115030213370831284316793999223441909378810880210464097204440176452755253632283366932960858717139718468502928388034525680441613196279751585369792029029524296943098278953474660000))).add (cert_cmul_neg (cert_Umon_89_36) 118819494264574777395739650822581061069935452662182639324602866152735899779251579401107606675906555075503555477279157968004316201542530895149416042737622984178156172210706443960901041744652262953944382423951575510579950626120065268271201957640543881465053982737897311224295938004204459168988875948666853421637190279306713334012611936241062643117466270250000 (Int.natCast_nonneg 118819494264574777395739650822581061069935452662182639324602866152735899779251579401107606675906555075503555477279157968004316201542530895149416042737622984178156172210706443960901041744652262953944382423951575510579950626120065268271201957640543881465053982737897311224295938004204459168988875948666853421637190279306713334012611936241062643117466270250000))).add (cert_cmul_neg (cert_Umon_89_37) 435201364677051338989961655769326369512235513531252513148522287370332783208150019831392049164641632062346274616376872569746455349156327630942117022117123785571987450199585912884974047981317742042882939889503998690278568071933501672828277283441923304735062690954610531568079971916243911614337862877024301320993121891607468972124124288466461553863150906250000 (Int.natCast_nonneg 435201364677051338989961655769326369512235513531252513148522287370332783208150019831392049164641632062346274616376872569746455349156327630942117022117123785571987450199585912884974047981317742042882939889503998690278568071933501672828277283441923304735062690954610531568079971916243911614337862877024301320993121891607468972124124288466461553863150906250000))).add (cert_cmul_neg (cert_Umon_89_38) 18160669612215339455972496958891513040299296120684133418196332286207113498646980868854311891741612637834336179287866962842584021518033202506215311717902711436751017472323216356416167680728885713179797090499489641545994654899029153283446177249511881980780379798504299869821188137193813290928967160636020363832636684248512978382671455033644797224811520000 (Int.natCast_nonneg 18160669612215339455972496958891513040299296120684133418196332286207113498646980868854311891741612637834336179287866962842584021518033202506215311717902711436751017472323216356416167680728885713179797090499489641545994654899029153283446177249511881980780379798504299869821188137193813290928967160636020363832636684248512978382671455033644797224811520000))).add (cert_cmul_neg (cert_Umon_89_39) 2704007004783141704732119977654305843768291754390909799751976013186299306501420695694738678476751155339317822698546972187124670737976120115283269578362116296756659999823450338248760726413631872147544154980894350572967454091406010786925430561603433517315133746781900832686395609577566581739301629677375076777225616299931667894819743138713718926810325776320000 (Int.natCast_nonneg 2704007004783141704732119977654305843768291754390909799751976013186299306501420695694738678476751155339317822698546972187124670737976120115283269578362116296756659999823450338248760726413631872147544154980894350572967454091406010786925430561603433517315133746781900832686395609577566581739301629677375076777225616299931667894819743138713718926810325776320000))).add (cert_cmul_pos (cert_Umon_89_40) 187714632296746924762435333052111882038700271639541303841748016797617757617437386084898339099104458353990854694614674343866238969281629201405830060512016309356267898972601160788267604283221680485399306888325093330710196117927691046434377356204776271066411806856604455817463815486597781438932324504168170656263935797783716496511433330247088272984205600000 (Int.natCast_nonneg 187714632296746924762435333052111882038700271639541303841748016797617757617437386084898339099104458353990854694614674343866238969281629201405830060512016309356267898972601160788267604283221680485399306888325093330710196117927691046434377356204776271066411806856604455817463815486597781438932324504168170656263935797783716496511433330247088272984205600000))).add (cert_cmul_pos (cert_Umon_89_41) 4749106395982649802955285019191922308974461726025533277252413776017046766221843562351568178271674036525388368887631609892022049222356361348075165178485728336285105075851472029110225996204042276923593708093260821738025846852123994920306448404223478984431610597906970872901425145666687680281443538734228923196739917982241732378081963265565994428439935178720000 (Int.natCast_nonneg 4749106395982649802955285019191922308974461726025533277252413776017046766221843562351568178271674036525388368887631609892022049222356361348075165178485728336285105075851472029110225996204042276923593708093260821738025846852123994920306448404223478984431610597906970872901425145666687680281443538734228923196739917982241732378081963265565994428439935178720000))).add (cert_cmul_neg (cert_Umon_89_42) 2587002203272231389225249299460277204230340792444556366508027138223430720637408412187583440751715161898992186964632316439861348380912148697668329829635806389419434130523243119863729482330039818355389538175533765498843820110621830232200697692932577345806068602206952902068693845002432696043489707404321658681368839341563616177552111758018691309831188641080000 (Int.natCast_nonneg 2587002203272231389225249299460277204230340792444556366508027138223430720637408412187583440751715161898992186964632316439861348380912148697668329829635806389419434130523243119863729482330039818355389538175533765498843820110621830232200697692932577345806068602206952902068693845002432696043489707404321658681368839341563616177552111758018691309831188641080000))).add (cert_cmul_neg (cert_Umon_89_43) 2903966057118553788825658332590967491725582087126917574704875300737863114821448916486202284217393209489974594257568644461433237888766445355151047344248415628292526299885939582414906616649620051461193375045016629877457243921441709511266965063582856525430705817714366121648747844598363405256366684427365875082192374753655362768065381972883109742553932071680000 (Int.natCast_nonneg 2903966057118553788825658332590967491725582087126917574704875300737863114821448916486202284217393209489974594257568644461433237888766445355151047344248415628292526299885939582414906616649620051461193375045016629877457243921441709511266965063582856525430705817714366121648747844598363405256366684427365875082192374753655362768065381972883109742553932071680000))).add (cert_cmul_pos (cert_Umon_89_44) 551366236316804637135155503815013769800253883556624396800744356820737343253906062265785390174251154350341348057507267582875212813657969963848637207698369287724494684221501032489338152491581579814220931613703258536860013417197976831136542468407425606673596728914642475468189183056152288319066180714544457572553494059449949728436127151536279621867177569600000 (Int.natCast_nonneg 551366236316804637135155503815013769800253883556624396800744356820737343253906062265785390174251154350341348057507267582875212813657969963848637207698369287724494684221501032489338152491581579814220931613703258536860013417197976831136542468407425606673596728914642475468189183056152288319066180714544457572553494059449949728436127151536279621867177569600000))).add (cert_cmul_neg (cert_Umon_89_45) 730405827008616636874437212375224950088452798028168556747054522187753282232731226418376580106602342684590102386719856192792279042347273439051231772432936428325494069013118225299285808098274737632617988949204051792240559756421850273506062286315329381278269577590001587566308531009740307320175271163134419784179835711690167961204748728097197617657780797880000 (Int.natCast_nonneg 730405827008616636874437212375224950088452798028168556747054522187753282232731226418376580106602342684590102386719856192792279042347273439051231772432936428325494069013118225299285808098274737632617988949204051792240559756421850273506062286315329381278269577590001587566308531009740307320175271163134419784179835711690167961204748728097197617657780797880000))).add (cert_cmul_neg (cert_Umon_89_46) 2637555779856811492302601998917613237970805158093069452919836785091243379346540061631354173339650419761323695262057943718890805614202326491675683901785951063994699684805891422020991009067748154721288797547555354965624558227197701846625076859647683645861277661308210842687594799653242138390079891362505447442896325090781368749253809128742150048795308255520000 (Int.natCast_nonneg 2637555779856811492302601998917613237970805158093069452919836785091243379346540061631354173339650419761323695262057943718890805614202326491675683901785951063994699684805891422020991009067748154721288797547555354965624558227197701846625076859647683645861277661308210842687594799653242138390079891362505447442896325090781368749253809128742150048795308255520000))).add (cert_cmul_pos (cert_Umon_89_47) 2262113410482758891471810028356314840796866498544096095448371574348342456323880305818263214435994558437056640914386996251675059193204297996189240708715801081115343214786543753417148869667862454258908953040315177845360025884294009230155613504798324904588910227261746240151791256063537511830429761005705677285533642874529876519312529489185714803747355216000000 (Int.natCast_nonneg 2262113410482758891471810028356314840796866498544096095448371574348342456323880305818263214435994558437056640914386996251675059193204297996189240708715801081115343214786543753417148869667862454258908953040315177845360025884294009230155613504798324904588910227261746240151791256063537511830429761005705677285533642874529876519312529489185714803747355216000000))).add (cert_cmul_pos (cert_Umon_89_48) 2762890143173101845708208941723139851761910376461882385035522348607130113705499792427038531035608482098418123498096288823630205043416644373219510276421688104980658298334175977615695693088725164639964176886583943810454052925143503137135279233179848470336494081442777476007880552401911145304469967718877951944947063178589152556187104904045773655868007120000000 (Int.natCast_nonneg 2762890143173101845708208941723139851761910376461882385035522348607130113705499792427038531035608482098418123498096288823630205043416644373219510276421688104980658298334175977615695693088725164639964176886583943810454052925143503137135279233179848470336494081442777476007880552401911145304469967718877951944947063178589152556187104904045773655868007120000000))).add (cert_cmul_neg (cert_Umon_89_49) 1203133496898549395027669173286460198770192575977137507885499015333363895078601707481850882156575219147162050403671857987066727853731169896416588409600645809052055141788076604463709987376952071273760471005522433585195538252486065374210863112529659425786221936868381600490735653833659150249311860602323488269992542917504833289236653136322579096367243392000000 (Int.natCast_nonneg 1203133496898549395027669173286460198770192575977137507885499015333363895078601707481850882156575219147162050403671857987066727853731169896416588409600645809052055141788076604463709987376952071273760471005522433585195538252486065374210863112529659425786221936868381600490735653833659150249311860602323488269992542917504833289236653136322579096367243392000000))).add (cert_cmul_pos (cert_Umon_89_50) 246566969752844886350948557185813484346863881984565590140929887266070724610521957612291686439306608340534001748156287152087572323241950826720951343597587904654599689370427873894560212242682636085604949196234146831155084109731596225562710295116955559333279922129419998071402309475306330454671889930985916717762563349931682801051292752694900108962454785600000 (Int.natCast_nonneg 246566969752844886350948557185813484346863881984565590140929887266070724610521957612291686439306608340534001748156287152087572323241950826720951343597587904654599689370427873894560212242682636085604949196234146831155084109731596225562710295116955559333279922129419998071402309475306330454671889930985916717762563349931682801051292752694900108962454785600000))).add (cert_cmul_pos (cert_Umon_89_51) 2158293278710064019574872253788365944552769107376985219220951814219815570352720001189516070855848759010315503780708742811749488002722274684107393824536197699273300746377953385832676431537594530856483217760471503405397391965001881930957259851889883044120659206374096562892537632940063704621319980840795666991674775521718003186762048923970047581346072113600000 (Int.natCast_nonneg 2158293278710064019574872253788365944552769107376985219220951814219815570352720001189516070855848759010315503780708742811749488002722274684107393824536197699273300746377953385832676431537594530856483217760471503405397391965001881930957259851889883044120659206374096562892537632940063704621319980840795666991674775521718003186762048923970047581346072113600000))).add (cert_cmul_neg (cert_Umon_89_52) 379721090480769598592151518921137480608453729462552110800537129885437684674932843751928232044945361479432893461897252041230812772006149138898847489171638760494033092733490620924316053100655184414411221618899392388131143640739625573372168704015873876610316771740660839599643724209442180206528710254093244855393602960248743421287243056545884790979200000 (Int.natCast_nonneg 379721090480769598592151518921137480608453729462552110800537129885437684674932843751928232044945361479432893461897252041230812772006149138898847489171638760494033092733490620924316053100655184414411221618899392388131143640739625573372168704015873876610316771740660839599643724209442180206528710254093244855393602960248743421287243056545884790979200000))).add (cert_cmul_neg (cert_Umon_89_53) 3629753903905676592942376369367153177136209199932535627142334424574898827807683053424681970117632710381899028602275832262125339287606779618734083148991694911562462333439436845415537151589162907817356867455059291838145602061830080855864560641687738386518018021068976965732994359718057800594207941318877327572707450697017738364084756377522112716970172800000 (Int.natCast_nonneg 3629753903905676592942376369367153177136209199932535627142334424574898827807683053424681970117632710381899028602275832262125339287606779618734083148991694911562462333439436845415537151589162907817356867455059291838145602061830080855864560641687738386518018021068976965732994359718057800594207941318877327572707450697017738364084756377522112716970172800000)))
  have hV : Cert BBb_89 90 V89Z eVb_89 mVb_89 := cert_mod_eq (((((((((((((((((((((((((((((((cert_cmul_neg (cert_Umon_89_0) 9230176101441256977921926083153515141581503532411644042975027996849429632780064332961526648370401118516998060396315214419849321859299924362578475169944484030050421253658675799621532155425139845151155203270874806461536214008867913257559428110399763276488638649025535718688881283234063466921460596866250657211183920350615044756365872389566746591000 (Int.natCast_nonneg 9230176101441256977921926083153515141581503532411644042975027996849429632780064332961526648370401118516998060396315214419849321859299924362578475169944484030050421253658675799621532155425139845151155203270874806461536214008867913257559428110399763276488638649025535718688881283234063466921460596866250657211183920350615044756365872389566746591000))).add (cert_cmul_pos (cert_Umon_89_1) 19079168944374089239875891150287459972911205834407709243513251711784678457400153980410856562644092725100754299716563761875911682561472595321786124486051090008971079926266841896514757022095990986650549788015397327908412270627233601126875961578800491363598933460429539928538646039990471176502017155572795068995595530890800320654164089627859577223508599000 (Int.natCast_nonneg 19079168944374089239875891150287459972911205834407709243513251711784678457400153980410856562644092725100754299716563761875911682561472595321786124486051090008971079926266841896514757022095990986650549788015397327908412270627233601126875961578800491363598933460429539928538646039990471176502017155572795068995595530890800320654164089627859577223508599000))).add (cert_cmul_pos (cert_Umon_89_2) 29472390329331299498597837908795815749725470815888107695975878095346954600182892762225172637701488126779716912835435098141703830624176770082762127836901566759813912031973348906669258161489015286926836907988408858404997877309463161904911107389799782723605858780582797883056587204990474479626164601272902558254032708172817805846601367752697667167895000 (Int.natCast_nonneg 29472390329331299498597837908795815749725470815888107695975878095346954600182892762225172637701488126779716912835435098141703830624176770082762127836901566759813912031973348906669258161489015286926836907988408858404997877309463161904911107389799782723605858780582797883056587204990474479626164601272902558254032708172817805846601367752697667167895000))).add (cert_cmul_pos (cert_Umon_89_3) 249105806376307020159839520552705988879490105151544450523940515765223622000145905371788187277190287272345468743050804596998118368645995660982836697500165815197629639690278008983009005091080521168729981263471102660135990650931574291256666114172495117988336113437510639526444060193298464719476085169080120627310156531549774578132746230843488253743762113000 (Int.natCast_nonneg 249105806376307020159839520552705988879490105151544450523940515765223622000145905371788187277190287272345468743050804596998118368645995660982836697500165815197629639690278008983009005091080521168729981263471102660135990650931574291256666114172495117988336113437510639526444060193298464719476085169080120627310156531549774578132746230843488253743762113000))).add (cert_cmul_neg (cert_Umon_89_4) 55487245504933116416616413351613560217718351025470091093099974289165455760156209254918895709532193358759609478593314252184217352101640952721190728038070881293838621058532368969940464752577073898835552565013751041640049027578238471989250120906094092982436640617737413705011360087219955936270635138889662285745032524135634826543247478539047986376760379636 (Int.natCast_nonneg 55487245504933116416616413351613560217718351025470091093099974289165455760156209254918895709532193358759609478593314252184217352101640952721190728038070881293838621058532368969940464752577073898835552565013751041640049027578238471989250120906094092982436640617737413705011360087219955936270635138889662285745032524135634826543247478539047986376760379636))).add (cert_cmul_neg (cert_Umon_89_5) 15447510935965591435231116557357736359099807243732834247331370643294845331748261687358034414910920881620754894958260206190252418455360182797926720502748748157680271709553016566063717851139280030515362681513346764431433185997842912161960607914839716519849305731299756251193611079490663277538302673544246544059983282379544315945824346628626062234826327382 (Int.natCast_nonneg 15447510935965591435231116557357736359099807243732834247331370643294845331748261687358034414910920881620754894958260206190252418455360182797926720502748748157680271709553016566063717851139280030515362681513346764431433185997842912161960607914839716519849305731299756251193611079490663277538302673544246544059983282379544315945824346628626062234826327382))).add (cert_cmul_pos (cert_Umon_89_6) 261784998530855891598139617831751034832333370316587766367937330735865754611016175276099575665027975038935019269974496309522234157149940106233560742470830730409845616181767151786185233539062968748909620597155879217489059129345975763187266987775041138811244631621679700656483150252472004728720351471546796531173620485616677151032838468705090278910304416212 (Int.natCast_nonneg 261784998530855891598139617831751034832333370316587766367937330735865754611016175276099575665027975038935019269974496309522234157149940106233560742470830730409845616181767151786185233539062968748909620597155879217489059129345975763187266987775041138811244631621679700656483150252472004728720351471546796531173620485616677151032838468705090278910304416212))).add (cert_cmul_neg (cert_Umon_89_7) 163868492050248722196018223934092566409436235211237695699140056121913097449182010770273425973970091895637204924366473168515286328620745492346400969681550527156034690198834261412883169140180386346222672722114347761684581408600418746419263931328482462541175653543269722383599041197650760406393675422195800769525389779206426489238672386156078234922881595460 (Int.natCast_nonneg 163868492050248722196018223934092566409436235211237695699140056121913097449182010770273425973970091895637204924366473168515286328620745492346400969681550527156034690198834261412883169140180386346222672722114347761684581408600418746419263931328482462541175653543269722383599041197650760406393675422195800769525389779206426489238672386156078234922881595460))).add (cert_cmul_neg (cert_Umon_89_8) 142396434942796644920391199788126597843206914292348691752918105612991352434569792426290206698587888904229971565055340390971827615285999169752589483659307070169044959181443580750359682383536072903283012443323776603290250761666948364915890476701117303111438137848182883054235341864156900557322235373398744972385060902628921236620234133471767127256488298230 (Int.natCast_nonneg 142396434942796644920391199788126597843206914292348691752918105612991352434569792426290206698587888904229971565055340390971827615285999169752589483659307070169044959181443580750359682383536072903283012443323776603290250761666948364915890476701117303111438137848182883054235341864156900557322235373398744972385060902628921236620234133471767127256488298230))).add (cert_cmul_neg (cert_Umon_89_9) 38669321324757517582949306968091946972100623019622370071958498056905545371823708178949340982682272949195762050696432263264248572082833117239220200728306018121411124010567626009634218068048753046831897181289307582034528287611168281408520734504504888117686553353283314229972846262269284567545786933128508549347171014426106690726339443538019657427645301364 (Int.natCast_nonneg 38669321324757517582949306968091946972100623019622370071958498056905545371823708178949340982682272949195762050696432263264248572082833117239220200728306018121411124010567626009634218068048753046831897181289307582034528287611168281408520734504504888117686553353283314229972846262269284567545786933128508549347171014426106690726339443538019657427645301364))).add (cert_cmul_pos (cert_Umon_89_10) 60180188805635757622304791842620690762411783889333557284896082252114964230510976688771750108316056678866111416235131692529196451564778588221418221950051674637986378296901911415756955373330193822558050096833799287079990522270501557964233098229870384259544104770451503499707734789103302594931967164130847556880868129671872351280565534461256804642648721736 (Int.natCast_nonneg 60180188805635757622304791842620690762411783889333557284896082252114964230510976688771750108316056678866111416235131692529196451564778588221418221950051674637986378296901911415756955373330193822558050096833799287079990522270501557964233098229870384259544104770451503499707734789103302594931967164130847556880868129671872351280565534461256804642648721736))).add (cert_cmul_neg (cert_Umon_89_11) 1866127125285808798117118494975384802175234099538308061434125924047210344408987146029679918404955862557994135098485805792259556810765347216414397867283693510334206754011141734557370990600563049950765287089991264024426117587935090465685712879317402393592707118472573519221171897581316341541485311346421024247836256686634732520483638182320399810634880000 (Int.natCast_nonneg 1866127125285808798117118494975384802175234099538308061434125924047210344408987146029679918404955862557994135098485805792259556810765347216414397867283693510334206754011141734557370990600563049950765287089991264024426117587935090465685712879317402393592707118472573519221171897581316341541485311346421024247836256686634732520483638182320399810634880000))).add (cert_cmul_pos (cert_Umon_89_12) 69303699966866620825636415745898991219543481559061673076164725970591392147645290242969639268022757381954549227977173337378648423719915276742369923073053485287125703711354700003451018248838902392645152257885481805911637759705061703959632711759931764242089579774189937798452463392667451061613224264256623032403323064749954908226807973425038286303455441840 (Int.natCast_nonneg 69303699966866620825636415745898991219543481559061673076164725970591392147645290242969639268022757381954549227977173337378648423719915276742369923073053485287125703711354700003451018248838902392645152257885481805911637759705061703959632711759931764242089579774189937798452463392667451061613224264256623032403323064749954908226807973425038286303455441840))).add (cert_cmul_pos (cert_Umon_89_13) 205271202120251574901851268414403262155966400518982318230213408997092660877486599129991974976512373131598685271628680626654831499140753555073983243009644641012100796008746615433673801112113078868144951423000626947140374402624144783999554939775431075424036953928516171798214436156959849042665896126912908374807650953887975611811957882029822394153050584724 (Int.natCast_nonneg 205271202120251574901851268414403262155966400518982318230213408997092660877486599129991974976512373131598685271628680626654831499140753555073983243009644641012100796008746615433673801112113078868144951423000626947140374402624144783999554939775431075424036953928516171798214436156959849042665896126912908374807650953887975611811957882029822394153050584724))).add (cert_cmul_neg (cert_Umon_89_14) 206656171517845079448417182783319686875024549102241779354641473207363469665858004793723877911723602811765332101027725287003494198352806036197431513636854025279730476873101571185637726688418024866703387883701964617850034949250065103135668465267253908118870440121152025893748458471081939231119678633529423783650549966985444732598283671312495096479532560832 (Int.natCast_nonneg 206656171517845079448417182783319686875024549102241779354641473207363469665858004793723877911723602811765332101027725287003494198352806036197431513636854025279730476873101571185637726688418024866703387883701964617850034949250065103135668465267253908118870440121152025893748458471081939231119678633529423783650549966985444732598283671312495096479532560832))).add (cert_cmul_neg (cert_Umon_89_15) 123868725153081951240752500399399986887436029230917360140291162636763315857764484072240746579770999795177143575749472904001187155669455808091667224578209730566297606094049769883987241430351163608073908627841674434694671663489715984960655538819108359951396608514897407966783645562830541342672129318673809570981840784513851412881815720378283640987930535316 (Int.natCast_nonneg 123868725153081951240752500399399986887436029230917360140291162636763315857764484072240746579770999795177143575749472904001187155669455808091667224578209730566297606094049769883987241430351163608073908627841674434694671663489715984960655538819108359951396608514897407966783645562830541342672129318673809570981840784513851412881815720378283640987930535316))).add (cert_cmul_neg (cert_Umon_89_16) 30919719259664966452187686309142751390034092377972522325486403717683067052690998168705397257404720547180043725918388082489749482821159454299322261142155423950231103015120175052211352302782065699404313588217387180825461390059732308083295218794436055507456378070609582168690360050844691306850299278102960688419480604791617303198625444727097779224484016324 (Int.natCast_nonneg 30919719259664966452187686309142751390034092377972522325486403717683067052690998168705397257404720547180043725918388082489749482821159454299322261142155423950231103015120175052211352302782065699404313588217387180825461390059732308083295218794436055507456378070609582168690360050844691306850299278102960688419480604791617303198625444727097779224484016324))).add (cert_cmul_pos (cert_Umon_89_17) 44878097366311810148551219573194502825762902128712276057470235657914867556487094859555819368448270963174326803866833557037349499751180211454004335038561147224419702322618778997867054112318486582192539744013950637518433405347696672998515231619488481110974297519796438329701741101731703323148773711698836329490985668254527473469159811187006552135721076200 (Int.natCast_nonneg 44878097366311810148551219573194502825762902128712276057470235657914867556487094859555819368448270963174326803866833557037349499751180211454004335038561147224419702322618778997867054112318486582192539744013950637518433405347696672998515231619488481110974297519796438329701741101731703323148773711698836329490985668254527473469159811187006552135721076200))).add (cert_cmul_neg (cert_Umon_89_18) 3788257872717903227923056039610956247655564441641789997392291666234811006630032120986533855299405436148178891489874321950993040581430062378713740674870596303851479567081316256000543673731845436510098564423940977970892365793544579659311350379240166851886363020513549106731952262404148784758916422740547284968121328961151151256828409753890256574941560000 (Int.natCast_nonneg 3788257872717903227923056039610956247655564441641789997392291666234811006630032120986533855299405436148178891489874321950993040581430062378713740674870596303851479567081316256000543673731845436510098564423940977970892365793544579659311350379240166851886363020513549106731952262404148784758916422740547284968121328961151151256828409753890256574941560000))).add (cert_cmul_neg (cert_Umon_89_19) 101960687403055493255270932958919875228874180720618245963676713980616153786518605667555362094126883929162806277996184689166890636069276184350025217933857485380294083248489901951085703101219419765072677337479732831716254228623424735022730970136423241688144392467523633705351110440355547756277249416924484372601747032965330434908307601944362121774834543168 (Int.natCast_nonneg 101960687403055493255270932958919875228874180720618245963676713980616153786518605667555362094126883929162806277996184689166890636069276184350025217933857485380294083248489901951085703101219419765072677337479732831716254228623424735022730970136423241688144392467523633705351110440355547756277249416924484372601747032965330434908307601944362121774834543168))).add (cert_cmul_pos (cert_Umon_89_20) 6128256538438471931246881934884880192860553218974738883845248646434771526788104933832476761584789229217134423459071659608038184664045696381062688373958656798121019033479351981850608633726840980614059988346604451435830155115822774814254438710837663616810917969726901480825891348720826596475728750699065652636534852136654611428775138569146628017456848000 (Int.natCast_nonneg 6128256538438471931246881934884880192860553218974738883845248646434771526788104933832476761584789229217134423459071659608038184664045696381062688373958656798121019033479351981850608633726840980614059988346604451435830155115822774814254438710837663616810917969726901480825891348720826596475728750699065652636534852136654611428775138569146628017456848000))).add (cert_cmul_neg (cert_Umon_89_21) 5999667934841497753671973625908551544413092828892106791381345772690300214109271325489907393901454401911638204162923347007361248447125024817973616893180829861058243160872073521898896709398618917108988191319270424077329445349121084695349558944285540031561155009943596676288039346500849702714095690148243161633019200857280786435089424230787637846394020000 (Int.natCast_nonneg 5999667934841497753671973625908551544413092828892106791381345772690300214109271325489907393901454401911638204162923347007361248447125024817973616893180829861058243160872073521898896709398618917108988191319270424077329445349121084695349558944285540031561155009943596676288039346500849702714095690148243161633019200857280786435089424230787637846394020000))).add (cert_cmul_neg (cert_Umon_89_22) 6761410312714566962112288435358256949114700501904709733768419883906926227934736247103618716057831216621762522352057393541623637989460501274118841859468947447151624940213288118861153335990333602050565327667976691751121384195639275190926859752739831355571002877407164147007347214453096491766724479928979309789543781561026991692030358290992142213442844000 (Int.natCast_nonneg 6761410312714566962112288435358256949114700501904709733768419883906926227934736247103618716057831216621762522352057393541623637989460501274118841859468947447151624940213288118861153335990333602050565327667976691751121384195639275190926859752739831355571002877407164147007347214453096491766724479928979309789543781561026991692030358290992142213442844000))).add (cert_cmul_neg (cert_Umon_89_23) 2264313064242140364257931593043067961475548798541437548804039702191998245070657695391883335305724602411857105645576226900138325602297890248653882283219785663044860832015019442861146500192856443103138270282869500880534935873157159180050975860848798729502736953450141927731374769947814544512155996577067507712172429651596980826133379106095885109241048000 (Int.natCast_nonneg 2264313064242140364257931593043067961475548798541437548804039702191998245070657695391883335305724602411857105645576226900138325602297890248653882283219785663044860832015019442861146500192856443103138270282869500880534935873157159180050975860848798729502736953450141927731374769947814544512155996577067507712172429651596980826133379106095885109241048000))).add (cert_cmul_neg (cert_Umon_89_25) 1853954997454310115837927404251814169565728202189639613340105678549544510460578990625937196614309050729833024975244748150310901929239114697149619961095144365735987182131570724906138457204315371472831641258206291757957960341213475224161533623058806678234347544239631774515416798684277780518576062682986915775949093870729778078101992286457774743597000 (Int.natCast_nonneg 1853954997454310115837927404251814169565728202189639613340105678549544510460578990625937196614309050729833024975244748150310901929239114697149619961095144365735987182131570724906138457204315371472831641258206291757957960341213475224161533623058806678234347544239631774515416798684277780518576062682986915775949093870729778078101992286457774743597000))).add (cert_cmul_neg (cert_Umon_89_26) 41340003952007816341121726774698959772547132507027591633900694165844640480801986207876313619008347443399619510959764021775151524551310449676895535620247498197162872554634895292211671718626263853158370909505984510276843076942902446842108051352822958604149957156882827984169446128082907191143251520311491666657497962254741701692935854361685947940216699000 (Int.natCast_nonneg 41340003952007816341121726774698959772547132507027591633900694165844640480801986207876313619008347443399619510959764021775151524551310449676895535620247498197162872554634895292211671718626263853158370909505984510276843076942902446842108051352822958604149957156882827984169446128082907191143251520311491666657497962254741701692935854361685947940216699000))).add (cert_cmul_neg (cert_Umon_89_27) 6569596246778829832714889979037543180245254581058001138247074242163389067183316964771567804005321785939260195629432118370314750032202829412596576471266809927510367726131481968149632365140694366085238802523294506995074449908544407347676231386317481002991143308487838315189492733969240860760821883747646317268643504778716528674275386699886243502204638750 (Int.natCast_nonneg 6569596246778829832714889979037543180245254581058001138247074242163389067183316964771567804005321785939260195629432118370314750032202829412596576471266809927510367726131481968149632365140694366085238802523294506995074449908544407347676231386317481002991143308487838315189492733969240860760821883747646317268643504778716528674275386699886243502204638750))).add (cert_cmul_pos (cert_Umon_89_28) 9426439382208432129005053075874334901422810962814740319889105910004906713200752540058880191994648157735805213508744230544054917621458495962795330001366153598318272089249734651750926017723910572694218942947497816475708289141731245152440111105202788927694313542573196841435701628127652950401867516843401577000214078624651282914337763632334919152906861000 (Int.natCast_nonneg 9426439382208432129005053075874334901422810962814740319889105910004906713200752540058880191994648157735805213508744230544054917621458495962795330001366153598318272089249734651750926017723910572694218942947497816475708289141731245152440111105202788927694313542573196841435701628127652950401867516843401577000214078624651282914337763632334919152906861000))).add (cert_cmul_pos (cert_Umon_89_29) 14003855492711466690051053371322987238054450160947883829995583628208190703833381871527579343876208372328045885811610464310082569232383486461964597899716157674012052269847147666985844324851234577438067132926368471340059708351179017745734534033088466874448308576989330357292369876269588006263483121968895639275421653540211396445316016254509963795296099500 (Int.natCast_nonneg 14003855492711466690051053371322987238054450160947883829995583628208190703833381871527579343876208372328045885811610464310082569232383486461964597899716157674012052269847147666985844324851234577438067132926368471340059708351179017745734534033088466874448308576989330357292369876269588006263483121968895639275421653540211396445316016254509963795296099500))).add (cert_cmul_pos (cert_Umon_89_30) 8674361871820735433126052511174834811735228080288255679167667551150968911276538298950786467160718061788107237580794448631753116342571751629897757837797882658236283519712657179792524038619157857557150294600381140016149806686723298454403184153306204312648926088652376677255582107973321136352408373399754369626898535430544892949734025576288711278670779250 (Int.natCast_nonneg 8674361871820735433126052511174834811735228080288255679167667551150968911276538298950786467160718061788107237580794448631753116342571751629897757837797882658236283519712657179792524038619157857557150294600381140016149806686723298454403184153306204312648926088652376677255582107973321136352408373399754369626898535430544892949734025576288711278670779250)))
  have hF : Cert BBb_89 90 F89 eFb_89 mFb_89 := cert_mod_eq ((((((((((((((((((((((((cert_cmul_pos (cert_e4B_89) 21 (Int.natCast_nonneg 21))).add (cert_cmul_pos (cert_e4NB_89) 784179 (Int.natCast_nonneg 784179))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 0) (by decide))) 43788 (Int.natCast_nonneg 43788))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 1) (by decide))) 4950 (Int.natCast_nonneg 4950))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 2) (by decide))) 77904 (Int.natCast_nonneg 77904))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 4) (by decide))) 124296 (Int.natCast_nonneg 124296))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 5) (by decide))) 212779 (Int.natCast_nonneg 212779))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 6) (by decide))) 41842 (Int.natCast_nonneg 41842))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 7) (by decide))) 36425 (Int.natCast_nonneg 36425))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 8) (by decide))) 90054 (Int.natCast_nonneg 90054))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 1) (by decide))) 254126 (Int.natCast_nonneg 254126))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 2) (by decide))) 33492 (Int.natCast_nonneg 33492))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 4) (by decide))) 475910 (Int.natCast_nonneg 475910))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 5) (by decide))) 162919 (Int.natCast_nonneg 162919))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 6) (by decide))) 164012 (Int.natCast_nonneg 164012))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 7) (by decide))) 35933 (Int.natCast_nonneg 35933))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 8) (by decide))) 189708 (Int.natCast_nonneg 189708))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 2) (by decide)) (cert_thB_89 (k := 2) (by decide))) 40304 (Int.natCast_nonneg 40304))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 2) (by decide)) (cert_thB_89 (k := 8) (by decide))) 95238 (Int.natCast_nonneg 95238))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 4) (by decide)) (cert_thB_89 (k := 8) (by decide))) 289954 (Int.natCast_nonneg 289954))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 5) (by decide)) (cert_thB_89 (k := 8) (by decide))) 135144 (Int.natCast_nonneg 135144))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 6) (by decide)) (cert_thB_89 (k := 8) (by decide))) 62624 (Int.natCast_nonneg 62624))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 7) (by decide)) (cert_thB_89 (k := 8) (by decide))) 84926 (Int.natCast_nonneg 84926)))
  have hP : Cert BBb_89 90 Part89Z ePartb_89 mPartb_89 := cert_mod_eq ((((((((((((((((((((((((cert_cmul_pos (cert_e4NB_89) 1317587061 (Int.natCast_nonneg 1317587061))).add (cert_cmul_pos (cert_e4B_89) 784179 (Int.natCast_nonneg 784179))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 0) (by decide))) 346844748 (Int.natCast_nonneg 346844748))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 1) (by decide))) 39208950 (Int.natCast_nonneg 39208950))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 2) (by decide))) 617077584 (Int.natCast_nonneg 617077584))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 4) (by decide))) 984548616 (Int.natCast_nonneg 984548616))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 5) (by decide))) 1685422459 (Int.natCast_nonneg 1685422459))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 6) (by decide))) 331430482 (Int.natCast_nonneg 331430482))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 7) (by decide))) 288522425 (Int.natCast_nonneg 288522425))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 0) (by decide)) (cert_thB_89 (k := 9) (by decide))) 713317734 (Int.natCast_nonneg 713317734))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 1) (by decide))) 2012932046 (Int.natCast_nonneg 2012932046))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 2) (by decide))) 265290132 (Int.natCast_nonneg 265290132))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 4) (by decide))) 3769683110 (Int.natCast_nonneg 3769683110))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 5) (by decide))) 1290481399 (Int.natCast_nonneg 1290481399))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 6) (by decide))) 1299139052 (Int.natCast_nonneg 1299139052))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 7) (by decide))) 284625293 (Int.natCast_nonneg 284625293))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 1) (by decide)) (cert_thB_89 (k := 9) (by decide))) 1502677068 (Int.natCast_nonneg 1502677068))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 2) (by decide)) (cert_thB_89 (k := 2) (by decide))) 319247984 (Int.natCast_nonneg 319247984))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 2) (by decide)) (cert_thB_89 (k := 9) (by decide))) 754380198 (Int.natCast_nonneg 754380198))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 4) (by decide)) (cert_thB_89 (k := 9) (by decide))) 2296725634 (Int.natCast_nonneg 2296725634))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 5) (by decide)) (cert_thB_89 (k := 9) (by decide))) 1070475624 (Int.natCast_nonneg 1070475624))).add (cert_cmul_neg (cert_mul_modP (cert_thB_89 (k := 6) (by decide)) (cert_thB_89 (k := 9) (by decide))) 496044704 (Int.natCast_nonneg 496044704))).add (cert_cmul_pos (cert_mul_modP (cert_thB_89 (k := 7) (by decide)) (cert_thB_89 (k := 9) (by decide))) 672698846 (Int.natCast_nonneg 672698846)))
  have hE0 : Cert BBb_89 90 (etaSymZ 89) eE0b_89 mE0b_89 :=
    cert_etaSymZ_pure cert_pentB_89 cert_pentNB_89
  exact ((cert_mul_modP hU hF).add (cert_mul_modP hV hP)).sub (cert_cmul_pos (hE0) 39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 (Int.natCast_nonneg 39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000))

theorem sturm_bezout_89 :
    ModularForm.mcast (by norm_num) (U89_int_fd.form.mul F89_fd.form) +
      ModularForm.mcast (by norm_num) (V89_int_fd.form.mul Part89MF) =
    (39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℂ) • etaSymFormN 89 (by norm_num) := by
  have hw : (Γ0N 89).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 89
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_89] at hi
  have hiM : i ≤ 90 := by simpa using hi
  rw [hw]
  let L1 : ModularForm (Γ0N 89) 12 := ModularForm.mcast (by norm_num) (U89_int_fd.form.mul F89_fd.form)
  let L2 : ModularForm (Γ0N 89) 12 := ModularForm.mcast (by norm_num) (V89_int_fd.form.mul Part89MF)
  have ha1 := ModularFormClass.analyticAt_cuspFunction_zero L1 one_pos (one_mem_strictPeriods_Gamma0_map 89)
  have ha2 := ModularFormClass.analyticAt_cuspFunction_zero L2 one_pos (one_mem_strictPeriods_Gamma0_map 89)
  have haE := ModularFormClass.analyticAt_cuspFunction_zero (etaSymFormN 89 (by norm_num)) one_pos (one_mem_strictPeriods_Gamma0_map 89)
  have hL : qExpansion 1 (⇑(L1 + L2)) = PowerSeries.map (Int.castRingHom ℂ) (U89Z * F89 + V89Z * Part89Z) := by
    rw [FunLike.coe_add, UpperHalfPlane.qExpansion_add ha1 ha2,
      show qExpansion 1 ⇑L1 = qExpansion 1 ⇑(U89_int_fd.form.mul F89_fd.form) from ModularForm.qExpansion_mcast _ _ _,
      show qExpansion 1 ⇑L2 = qExpansion 1 ⇑(V89_int_fd.form.mul Part89MF) from ModularForm.qExpansion_mcast _ _ _,
      qExpansion_mul', qExpansion_mul', ← map_U89Z, ← map_V89Z, F89_fd_form, ← map_F89, ← map_Part89Z]
    simp only [map_add, map_mul]
  have hR : qExpansion 1 (⇑((39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℂ) • etaSymFormN 89 (by norm_num))) =
      PowerSeries.map (Int.castRingHom ℂ) (C 39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 * etaSymZ 89) := by
    rw [FunLike.coe_smul, UpperHalfPlane.qExpansion_smul haE, ← map_etaSymZ 89 (by norm_num), map_mul, map_C, smul_eq_C_mul]
    simp only [eq_intCast, Int.cast_ofNat]
  change (coeff i) (qExpansion 1 (⇑(L1 + L2))) = _
  rw [hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map]
  congr 1
  have h0 := (cert_Bez_89).coeff_eq_zero eBez_89_mod mBez_89_lt i hiM
  rw [map_sub, sub_eq_zero] at h0
  exact h0

theorem bezout_89_eq (τ : ℍ) :
    U89_fd.form τ * F89_fd.form τ + V89_fd.form τ * ((89 : ℂ) ^ (-2 : ℤ) * F89_fd.dual τ) =
      etaSymFormN 89 (by norm_num) τ := by
  have h := congrFun (congrArg DFunLike.coe sturm_bezout_89) τ
  change U89_int_fd.form τ * F89_fd.form τ + V89_int_fd.form τ * F89_fd.dual τ =
      (39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℂ) * etaSymFormN 89 (by norm_num) τ at h
  change ((1 / (39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℚ) : ℚ) : ℂ) * U89_int_fd.form τ * F89_fd.form τ +
      (((7921 : ℚ) / (39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℚ) : ℚ) : ℂ) * V89_int_fd.form τ * ((89 : ℂ) ^ (-2 : ℤ) * F89_fd.dual τ) = _
  have hD : (39920655418300838669782749254487943465337265428066886487668885281293489655156395761562717965797814169282228827647320190917698017556419908319126962784797923781653649969372823883517151622872592533367361633851753848840657090289290760759487621549618924776335049894588719871586736184599454757226277232652409053379709677487449973969928219144114817820525584384000000000 : ℂ) ≠ 0 := by norm_num
  have hN0 : (89 : ℂ) ≠ 0 := by norm_num
  push_cast
  rw [_root_.zpow_neg, _root_.zpow_ofNat]
  field_simp [hD, hN0]
  linear_combination (7921 : ℂ) * h

end TauTrack.Level89
