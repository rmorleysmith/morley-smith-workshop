module

public import TauTrack.Kolyvagin.HeegnerLocal
public import TauTrack.Kolyvagin.UnramifiedEvaluation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.LocalField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel.ValuativeExtension
public import Mathlib.FieldTheory.Normal.Closure
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Algebra.Hom
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import all Mathlib.Data.Fintype.Card
import all Mathlib.Data.Fintype.Defs
import all Mathlib.FieldTheory.Finite.Basic
import all Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all Mathlib.RingTheory.Valuation.ValuationSubring
import all Mathlib.SetTheory.ZFC.PSet
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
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
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Group.Finset.Attach
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Module
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.CharP.Unipotent
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.CubicDiscriminant
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.CompatibleRoots
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Algebra.Group.Subgroup.ModularLaw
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
import TauCeti.Algebra.Module.ZLattice.BaseChange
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
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Field.SquareGap
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Monoid.Unbundled.Pow
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Prime.Basic
import TauCeti.Algebra.QuadraticDiscriminant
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Four
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Three
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.FiniteExtension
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
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Invariance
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
import TauCeti.Analysis.AbsoluteValue.FiniteOrder
import TauCeti.Analysis.AbsoluteValue.Rpow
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
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive
import TauCeti.Analysis.Complex.UpperHalfPlane.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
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
import TauCeti.CategoryTheory.Linear.Yoneda
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.DFinsupp.Basic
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
import TauCeti.Data.Int.DivMod
import TauCeti.Data.Int.Interval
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
import TauCeti.Data.Nat.Pow
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Set.Finite
import TauCeti.Data.Set.Lattice
import TauCeti.Data.Set.Prod
import TauCeti.Data.Set.Restrict
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.BinaryQuadraticForm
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
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import TauCeti.FieldTheory.Galois.Cyclic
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
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.DoubleCoset.Cover
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Comp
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
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.Order
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Reverse
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
import TauCeti.LinearAlgebra.FreeModule.PID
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
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.OfReal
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
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.LinearAlgebra.QuadraticForm.Even
import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.FourSquares
import TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Prod.Index
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.Nilpotent
import TauCeti.LinearAlgebra.Trace.Nondegenerate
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
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.Chebotarev.Crossing.CrossingConstant
import TauCeti.NumberTheory.Chebotarev.Crossing.TaggedFibres
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.NumberTheory.Chebotarev.Density.Cyclotomic
import TauCeti.NumberTheory.Chebotarev.Density.FixedField
import TauCeti.NumberTheory.Chebotarev.Density.Ramification
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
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
import TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Compositum
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Global.FrobeniusGeneration
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.HerbrandQuotient
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SecondInequality
import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Norm
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ProductFormula
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Existence
import TauCeti.NumberTheory.Cyclotomic.AbsoluteGaloisGroup
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.PrimePower
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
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
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.DiscreteValuationRing
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.TotallyRamified
import TauCeti.NumberTheory.LocalField.UnitFiltration.Map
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
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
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
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SplitPrime
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Cyclotomic.CyclicSubextension
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.NumberField.Cyclotomic.NormValuation
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.Frobenius.FiberCount
import TauCeti.NumberTheory.NumberField.Frobenius.SplitBasis
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Counting.Ray.Ideal.Count
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.LatticeCount
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.MainTerm
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Support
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
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
import TauCeti.NumberTheory.NumberField.Units.Conjugate
import TauCeti.NumberTheory.NumberField.Units.Elimination.GoldenRatio
import TauCeti.NumberTheory.NumberField.Units.Normalization
import TauCeti.NumberTheory.NumberField.Units.PrimeDegree
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.Padics.AbsoluteValue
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
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.PrimeFactors.Bounds
import TauCeti.NumberTheory.QuadraticForm.GaussSum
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
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
import TauCeti.RingTheory.DedekindDomain.Totient
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.DiscreteValuationRing.Monogenic
import TauCeti.RingTheory.DiscreteValuationRing.Norm
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.Henselian.Factorization
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Radical
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.Henselization.Section
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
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
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.Ideal.Span
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Nakayama
import TauCeti.RingTheory.Idempotents.Polynomial
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.IntegralClosure.LinearSeparation
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.PurelyInseparable
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.IntegralClosure.TensorProduct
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
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.Module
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
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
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
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.Unramified.Section.Idempotent
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.EqMod
import TauCeti.RingTheory.Valuation.FrobeniusElement
import TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Orthogonality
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
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Real.TSupport
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Bounded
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
# The finite-singular relation: group, finite-field, and local core (B7)

This file supplies the three non-modular components of Kolyvagin's finite-singular relation (step
B7 of `docs/CS-KOLYVAGIN-K1.md`):

1. **Finite abelian groups** (`range_nsmul_eq_ker_nsmul_of_card_eq_mul`,
   `exists_nsmul_eq_of_involution`). If a finite abelian group `H` has order `p * c` and `#H[p] ≤ p`
   (cyclic `p`-Sylow part), then `c • h = 0 ↔ h ∈ p H`: the `p`-Sylow torsion satisfies
   `#H[p^j d] ≤ p^j d` by induction on `j`, forcing `#H[c] ≤ c ≤ #pH` with `pH ≤ H[c]`. For an
   involution `F` on a finite abelian group `G` and an odd prime `p` with `#G^± = p (m' ∓ a')` and
   `#G^±[p] ≤ p`, `m' • F x - a' • x = 0` therefore forces `x ∈ p G`.
2. **Elliptic curves over quadratic finite fields** (`natCard_ker_frob_sub_id`,
   `natCard_ker_frob_add_id`, `exists_nsmul_eq_of_frob_combo`). For an elliptic curve `C/F` over a
   finite field of order `q` and a quadratic extension `F₂/F`, the `q`-power Frobenius `Fr` on
   `C(F₂)` is an involution whose `±1`-eigenspaces have orders `q + 1 ∓ a_q` (by Tau Ceti's
   `ncard_fixedPoints_zsmul_ofIsogeny_baseChangeFrobenius` at `r = ±1`). When `Fr` acts on
   `C(F₂)[p]` neither as `+1` nor as `−1`, both eigenspaces have `p`-rank `≤ 1`, so
   `((q + 1)/p) • Fr P − (a_q/p) • P = 0` forces `P ∈ p C(F₂)`.
3. **Local lift and inertia reduction** (`kummerMap_eq_zero_of_reductionHom_mem_nsmul`,
   `DescentDatum.reductionHom_Q_eq_zero_of_mem_unramified`). At good reduction away from `p`,
   `red(P) ∈ p Ẽ(𝓀[L])` lifts to `P ∈ p E(L)` (so `kummerMap P = 0`), by `reductionHom_surjective`
   and `nsmul_ker_nonsingularReductionHom_bijective_of_localField`. Conversely, if a descent class
   `κ(P)` is unramified at `L`, its cocycle vanishes on inertia `I_L`, so for every `g ∈ I_L` the
   point `Q(g) = g R - R` reduces to `0` over any finite extension `F/L` where it is defined.

Classical: Gross, *Kolyvagin's work on modular elliptic curves* (1991), Propositions 3.7 and 6.2;
Kolyvagin, *Euler systems* (1990).
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.Isogeny ValuativeRel IsLocalRing

section FiniteAbelian

variable {H : Type*} [AddCommGroup H] [Finite H]

/-- In a finite abelian group of order `p^(k+1) * d` with `p ∤ d`, the `d`-torsion has order
at most `d`. -/
theorem natCard_ker_nsmul_le_of_coprime {p : ℕ} [Fact p.Prime] {k d : ℕ}
    (hcard : Nat.card H = p ^ (k + 1) * d) (hpd : ¬ p ∣ d) :
    Nat.card (nsmulAddMonoidHom (α := H) d).ker ≤ d := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcard; omega
  have hdvd : Nat.card (nsmulAddMonoidHom (α := H) d).ker ∣ p ^ (k + 1) * d := by
    rw [← hcard]
    exact ⟨(nsmulAddMonoidHom (α := H) d).ker.index, by rw [mul_comm, AddSubgroup.index_mul_card]⟩
  have hnot : ¬ p ∣ Nat.card (nsmulAddMonoidHom (α := H) d).ker := by
    intro hdiv
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdiv
    have hpx : p • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have hdx : d • x = 0 := Subtype.ext x.2
    have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
    have hx0 : x = 0 := by
      have h1 : addOrderOf x ∣ Nat.gcd p d :=
        Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hpx) (addOrderOf_dvd_of_nsmul_eq_zero hdx)
      rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
      exact h1
    rw [hx0, addOrderOf_zero] at hx
    exact hp.ne_one hx.symm
  have hcop : (Nat.card (nsmulAddMonoidHom (α := H) d).ker).Coprime (p ^ (k + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right _
  exact Nat.le_of_dvd hdpos (hcop.dvd_of_dvd_mul_left hdvd)

/-- If `#H[p] ≤ p` and `#H[d] ≤ d`, then `#H[p^j * d] ≤ p^j * d` for all `j`. -/
theorem natCard_ker_nsmul_pow_mul_le {p d : ℕ}
    (htors : Nat.card (nsmulAddMonoidHom (α := H) p).ker ≤ p)
    (hd : Nat.card (nsmulAddMonoidHom (α := H) d).ker ≤ d) (j : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := H) (p ^ j * d)).ker ≤ p ^ j * d := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    let f : (nsmulAddMonoidHom (α := H) (p ^ (j + 1) * d)).ker →+
        (nsmulAddMonoidHom (α := H) (p ^ j * d)).ker :=
      { toFun := fun x => ⟨p • x.1, by
          change (p ^ j * d) • (p • x.1) = 0
          rw [← mul_smul, show p ^ j * d * p = p ^ (j + 1) * d by ring]
          exact x.2⟩
        map_zero' := Subtype.ext (nsmul_zero p)
        map_add' := fun x y => Subtype.ext (smul_add p x.1 y.1) }
    have hker : Nat.card f.ker ≤ p := by
      let g : f.ker → (nsmulAddMonoidHom (α := H) p).ker :=
        fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      have hinj : Function.Injective g := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : (nsmulAddMonoidHom (α := H) p).ker => z.1) h))
      exact (Nat.card_le_card_of_injective g hinj).trans htors
    have hrange : Nat.card f.range ≤ p ^ j * d :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ih
    have hmul : Nat.card (nsmulAddMonoidHom (α := H) (p ^ (j + 1) * d)).ker =
        Nat.card f.range * Nat.card f.ker := by
      rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker]
    calc Nat.card (nsmulAddMonoidHom (α := H) (p ^ (j + 1) * d)).ker
        = Nat.card f.range * Nat.card f.ker := hmul
      _ ≤ (p ^ j * d) * p := Nat.mul_le_mul hrange hker
      _ = p ^ (j + 1) * d := by ring

/-- **Cyclic `p`-Sylow divisibility criterion**: if `#H = p * c` and `#H[p] ≤ p`, then
`p H = H[c]`, i.e., `c • h = 0 ↔ ∃ y, p • y = h`. -/
theorem range_nsmul_eq_ker_nsmul_of_card_eq_mul {p : ℕ} [Fact p.Prime] {c : ℕ}
    (hcard : Nat.card H = p * c) (htors : Nat.card (nsmulAddMonoidHom (α := H) p).ker ≤ p) :
    (nsmulAddMonoidHom (α := H) p).range = (nsmulAddMonoidHom (α := H) c).ker := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hcard; omega
  set k := c.factorization p
  set d := ordCompl[p] c
  have hcd : p ^ k * d = c := Nat.ordProj_mul_ordCompl_eq_self c p
  have hpd : ¬ p ∣ d := Nat.not_dvd_ordCompl hp hc0
  have hcard' : Nat.card H = p ^ (k + 1) * d := by rw [hcard, ← hcd]; ring
  have hker_le : Nat.card (nsmulAddMonoidHom (α := H) c).ker ≤ c := by
    rw [← hcd]
    exact natCard_ker_nsmul_pow_mul_le htors (natCard_ker_nsmul_le_of_coprime hcard' hpd) k
  have hle : (nsmulAddMonoidHom (α := H) p).range ≤ (nsmulAddMonoidHom (α := H) c).ker := by
    rintro _ ⟨y, rfl⟩
    change c • (p • y) = 0
    rw [← mul_smul, mul_comm, ← hcard]
    exact card_nsmul_eq_zero'
  have hmul : Nat.card (nsmulAddMonoidHom (α := H) p).range *
      Nat.card (nsmulAddMonoidHom (α := H) p).ker = p * c := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
        (nsmulAddMonoidHom (α := H) p)).toEquiv,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, hcard]
  have hrange_ge : c ≤ Nat.card (nsmulAddMonoidHom (α := H) p).range := by
    have hker_pos : 0 < Nat.card (nsmulAddMonoidHom (α := H) p).ker := Nat.card_pos
    nlinarith
  exact AddSubgroup.eq_of_le_of_card_ge hle (hker_le.trans hrange_ge)

/-- **Involution criterion (finite-group core of B7)**: on a finite abelian group `G` with an
involution `F` and an odd prime `p`, if `#G^± = p (m' ∓ a')` and `#G^±[p] ≤ p`, then
`m' • F x - a' • x = 0` implies `x ∈ p G`. -/
theorem exists_nsmul_eq_of_involution {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (F : G →+ G) (hF2 : ∀ x, F (F x) = x)
    {m' a' : ℤ}
    (hplus : (Nat.card (F - AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (m' - a'))
    (hminus : (Nat.card (F + AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (m' + a'))
    (htplus : Nat.card (nsmulAddMonoidHom (α := (F - AddMonoidHom.id G).ker) p).ker ≤ p)
    (htminus : Nat.card (nsmulAddMonoidHom (α := (F + AddMonoidHom.id G).ker) p).ker ≤ p)
    {x : G} (hx : m' • F x - a' • x = 0) : ∃ y : G, p • y = x := by
  have hp : p.Prime := Fact.out
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcplus_pos : 0 ≤ m' - a' := by
    have h1 : (0 : ℤ) ≤ (Nat.card (F - AddMonoidHom.id G).ker : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hcminus_pos : 0 ≤ m' + a' := by
    have h1 : (0 : ℤ) ≤ (Nat.card (F + AddMonoidHom.id G).ker : ℤ) := Nat.cast_nonneg _
    nlinarith
  set cp := (m' - a').toNat
  set cm := (m' + a').toNat
  have hcp : (cp : ℤ) = m' - a' := Int.toNat_of_nonneg hcplus_pos
  have hcm : (cm : ℤ) = m' + a' := Int.toNat_of_nonneg hcminus_pos
  have hcardp : Nat.card (F - AddMonoidHom.id G).ker = p * cp := by
    exact_mod_cast (show (Nat.card (F - AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (cp : ℤ) by
      rw [hcp, hplus])
  have hcardm : Nat.card (F + AddMonoidHom.id G).ker = p * cm := by
    exact_mod_cast (show (Nat.card (F + AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (cm : ℤ) by
      rw [hcm, hminus])
  let xplus : (F - AddMonoidHom.id G).ker := ⟨x + F x, by
    change F (x + F x) - (x + F x) = 0
    rw [map_add, hF2]; abel⟩
  let xminus : (F + AddMonoidHom.id G).ker := ⟨x - F x, by
    change F (x - F x) + (x - F x) = 0
    rw [map_sub, hF2]; abel⟩
  have hxplus_ker : xplus ∈ (nsmulAddMonoidHom (α := (F - AddMonoidHom.id G).ker) cp).ker := by
    apply Subtype.ext
    change cp • (x + F x) = 0
    rw [← natCast_zsmul, hcp]
    have hFx := congrArg F hx
    rw [map_sub, map_zsmul, map_zsmul, hF2, map_zero] at hFx
    have hsum : (m' - a') • (x + F x) = (m' • F x - a' • x) + (m' • x - a' • F x) := by
      rw [sub_smul, smul_add, smul_add]; abel
    rw [hsum, hx, hFx, add_zero]
  have hxminus_ker : xminus ∈ (nsmulAddMonoidHom (α := (F + AddMonoidHom.id G).ker) cm).ker := by
    apply Subtype.ext
    change cm • (x - F x) = 0
    rw [← natCast_zsmul, hcm]
    have hFx := congrArg F hx
    rw [map_sub, map_zsmul, map_zsmul, hF2, map_zero] at hFx
    have hdiff : (m' + a') • (x - F x) = (m' • x - a' • F x) - (m' • F x - a' • x) := by
      rw [add_smul, smul_sub, smul_sub]; abel
    rw [hdiff, hFx, hx, sub_self]
  rw [← range_nsmul_eq_ker_nsmul_of_card_eq_mul hcardp htplus] at hxplus_ker
  rw [← range_nsmul_eq_ker_nsmul_of_card_eq_mul hcardm htminus] at hxminus_ker
  obtain ⟨yp, hyp⟩ := hxplus_ker
  obtain ⟨ym, hym⟩ := hxminus_ker
  have h2x : p • (yp.1 + ym.1) = 2 • x := by
    have hp1 : p • yp.1 = x + F x := congrArg Subtype.val hyp
    have hm1 : p • ym.1 = x - F x := congrArg Subtype.val hym
    rw [nsmul_add, hp1, hm1, two_nsmul]; abel
  have hcop2 : Nat.Coprime 2 p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq
      Nat.prime_two hp).mp h).symm)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop2
  push_cast at huv
  refine ⟨u • (yp.1 + ym.1) + v • x, ?_⟩
  calc p • (u • (yp.1 + ym.1) + v • x)
      = u • (p • (yp.1 + ym.1)) + (v * (p : ℤ)) • x := by
        rw [nsmul_add, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm (p : ℤ) u,
          mul_comm (p : ℤ) v, ← smul_smul, natCast_zsmul]
    _ = (u * (2 : ℤ) + v * (p : ℤ)) • x := by
        rw [h2x, ← natCast_zsmul, smul_smul, add_smul]
        norm_cast
    _ = x := by rw [huv, one_smul]

end FiniteAbelian

section QuadraticFiniteField

variable {F F₂ : Type*} [Field F] [Fintype F] [Field F₂] [Fintype F₂] [Algebra F F₂]
  [DecidableEq F₂] (C : WeierstrassCurve F) [C.IsElliptic]

/-- The `q`-power Frobenius endomorphism on `C(F₂)`, where `q = #F`. -/
noncomputable def quadFrob : (C⁄F₂).toAffine.Point →+ (C⁄F₂).toAffine.Point :=
  Affine.Point.map (FiniteField.frobeniusAlgHom F F₂)

omit [C.IsElliptic] in
/-- Over a quadratic extension `F₂/F`, `Fr ∘ Fr = id` on `C(F₂)`. -/
theorem quadFrob_quadFrob (hdeg : Module.finrank F F₂ = 2) (P : (C⁄F₂).toAffine.Point) :
    quadFrob C (quadFrob C P) = P := by
  have hcard : Fintype.card F₂ = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := F₂), hdeg]
  have hf : ∀ x : F₂, FiniteField.frobeniusAlgHom F F₂ (FiniteField.frobeniusAlgHom F F₂ x) = x :=
    fun x => by
      simp only [FiniteField.frobeniusAlgHom_apply, ← pow_mul, ← sq, ← hcard]
      exact FiniteField.pow_card x
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · simp only [quadFrob, Affine.Point.map_some, hf]

omit [DecidableEq F₂] in
/-- In any field extension of a finite field `F₂`, the solutions of `z ^ #F₂ = z` are precisely the
elements of `F₂`. -/
theorem mem_range_algebraMap_of_pow_card_eq {K : Type*} [Field K] [Algebra F₂ K]
    {z : K} (hz : z ^ Fintype.card F₂ = z) : z ∈ Set.range (algebraMap F₂ K) := by
  classical
  let f : Polynomial K := Polynomial.X ^ Fintype.card F₂ - Polynomial.X
  have hf : f ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff 1) h0
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
      Polynomial.coeff_zero] at hcoeff
    have h1 : 1 ≠ Fintype.card F₂ := Fintype.one_lt_card.ne
    simp [h1] at hcoeff
  have hdeg : f.natDegree ≤ Fintype.card F₂ := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) ?_)
    exact Polynomial.natDegree_X_le.trans Fintype.one_lt_card.le
  have himg_sub : (Finset.univ.image (algebraMap F₂ K)).val ⊆ f.roots := by
    intro w hw
    rw [Finset.mem_val, Finset.mem_image] at hw
    obtain ⟨a, -, rfl⟩ := hw
    rw [Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hle : Fintype.card F₂ ≤ f.roots.card := by
    have hinj : (Finset.univ.image (algebraMap F₂ K)).card = Fintype.card F₂ := by
      rw [Finset.card_image_of_injective _ (algebraMap F₂ K).injective, Finset.card_univ]
    rw [← hinj]
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr himg_sub)
  have hroots_le : f.roots.card ≤ Fintype.card F₂ := (Polynomial.card_roots' f).trans hdeg
  have hcard_eq : (Finset.univ.image (algebraMap F₂ K)).val.card = f.roots.card := by
    have hinj : (Finset.univ.image (algebraMap F₂ K)).card = Fintype.card F₂ := by
      rw [Finset.card_image_of_injective _ (algebraMap F₂ K).injective, Finset.card_univ]
    change (Finset.univ.image (algebraMap F₂ K)).card = f.roots.card
    omega
  have heq := Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset (Finset.nodup _)).mpr himg_sub) hcard_eq.ge
  have hzroot : z ∈ f.roots := by
    rw [Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hz, sub_self]
  rw [← heq, Finset.mem_val, Finset.mem_image] at hzroot
  obtain ⟨a, -, rfl⟩ := hzroot
  exact ⟨a, rfl⟩

/-- **`#C(F₂)^{Fr = ε} = q + 1 − ε a_q`** for `ε = ±1` and `[F₂ : F] = 2`. -/
theorem natCard_fixedPoints_quadFrob (hdeg : Module.finrank F F₂ = 2) {ε : ℤ} (hε : ε * ε = 1) :
    (Nat.card {P : (C⁄F₂).toAffine.Point // ε • quadFrob C P = P} : ℤ) =
      (Nat.card F : ℤ) + 1 - ε * C.frobeniusTrace := by
  classical
  let K := AlgebraicClosure F₂
  let ι : F₂ →ₐ[F] K := IsScalarTower.toAlgHom F F₂ K
  have hcard2 : Fintype.card F₂ = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := F₂), hdeg]
  have hcomm : ∀ P : (C⁄F₂).toAffine.Point,
      Affine.Point.map (FiniteField.frobeniusAlgHom F K) (Affine.Point.map ι P) =
        Affine.Point.map ι (quadFrob C P) := by
    intro P
    rw [quadFrob, Affine.Point.map_map, Affine.Point.map_map]
    congr 1
    ext x
    simp [ι]
  let S : Set (C⁄K).toAffine.Point :=
    {P | (ε • Hom.ofIsogeny (baseChangeFrobenius K C.toAffine)).pointMap P = P}
  have hmemS : ∀ P : (C⁄K).toAffine.Point,
      P ∈ S ↔ ε • Affine.Point.map (FiniteField.frobeniusAlgHom F K) P = P := fun P => by
    simp only [S, Set.mem_ofPred_eq, Hom.zsmul_pointMap,
      Hom.pointMap_ofIsogeny_baseChangeFrobenius]
  let e : {P : (C⁄F₂).toAffine.Point // ε • quadFrob C P = P} ≃ S :=
    Equiv.ofBijective
      (fun P => ⟨Affine.Point.map ι P.1, by
        rw [hmemS, hcomm, ← map_zsmul, P.2]⟩)
      ⟨fun P Q h => Subtype.ext (Affine.Point.map_injective ι (congrArg Subtype.val h)),
       fun ⟨P, hP⟩ => by
         rw [hmemS] at hP
         have hfr2 : Affine.Point.map (FiniteField.frobeniusAlgHom F K)
             (Affine.Point.map (FiniteField.frobeniusAlgHom F K) P) = P := by
           have h1 := congrArg (fun Q => ε • Affine.Point.map (FiniteField.frobeniusAlgHom F K) Q)
             hP
           rw [map_zsmul, smul_smul, hε, one_smul] at h1
           exact h1.trans hP
         rcases P with _ | ⟨x, y, hxy⟩
         · exact ⟨⟨0, by simp only [quadFrob, map_zero, smul_zero]⟩,
             Subtype.ext (by dsimp only; rw [← Affine.Point.zero_def, map_zero])⟩
         · simp only [Affine.Point.map_some, FiniteField.frobeniusAlgHom_apply, ← pow_mul, ← sq,
             ← hcard2, WeierstrassCurve.Affine.Point.some.injEq] at hfr2
           obtain ⟨x₀, rfl⟩ := mem_range_algebraMap_of_pow_card_eq hfr2.1
           obtain ⟨y₀, rfl⟩ := mem_range_algebraMap_of_pow_card_eq hfr2.2
           have hns : (C⁄F₂).toAffine.Nonsingular x₀ y₀ :=
             (C.toAffine.baseChange_nonsingular ι.injective x₀ y₀).mp hxy
           refine ⟨⟨Affine.Point.some x₀ y₀ hns, Affine.Point.map_injective ι ?_⟩,
             Subtype.ext (by simp [ι, Affine.Point.map_some])⟩
           rw [map_zsmul, ← hcomm]
           exact hP⟩
  have h1 := Hom.ncard_fixedPoints_zsmul_ofIsogeny_baseChangeFrobenius (K := K) C.toAffine ε
  rw [Nat.card_congr e, Nat.card_coe_set_eq]
  change (S.ncard : ℤ) = _
  rw [h1]
  have hε2 : ε ^ 2 = 1 := by rw [sq, hε]
  rw [hε2, mul_one]
  ring

/-- **`#C(F₂)^{Fr = 1} = q + 1 − a_q`**. -/
theorem natCard_ker_quadFrob_sub_id (hdeg : Module.finrank F F₂ = 2) :
    (Nat.card (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker : ℤ) =
      (Nat.card F : ℤ) + 1 - C.frobeniusTrace := by
  have heq : (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker ≃
      {P : (C⁄F₂).toAffine.Point // (1 : ℤ) • quadFrob C P = P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨P, by rw [one_smul]; exact sub_eq_zero.mp hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨P, sub_eq_zero.mpr (by rwa [one_smul] at hP)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, natCard_fixedPoints_quadFrob C hdeg (by norm_num), one_mul]

/-- **`#C(F₂)^{Fr = -1} = q + 1 + a_q`**. -/
theorem natCard_ker_quadFrob_add_id (hdeg : Module.finrank F F₂ = 2) :
    (Nat.card (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker : ℤ) =
      (Nat.card F : ℤ) + 1 + C.frobeniusTrace := by
  have heq : (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker ≃
      {P : (C⁄F₂).toAffine.Point // (-1 : ℤ) • quadFrob C P = P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨P, by
        rw [neg_one_smul]
        exact neg_eq_iff_add_eq_zero.mpr hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨P, by
        rw [neg_one_smul] at hP
        exact neg_eq_iff_add_eq_zero.mp hP⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, natCard_fixedPoints_quadFrob C hdeg (by norm_num)]
  ring

/-- If `Fr` acts on `C(F₂)[p]` neither as `+1` nor as `−1`, both `±1`-eigenspaces of `C(F₂)[p]`
have order at most `p`. -/
theorem natCard_torsion_quadFrob_le (hdeg : Module.finrank F F₂ = 2) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hpF : (p : F₂) ≠ 0)
    (hne1 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ P)
    (hne2 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ -P) :
    Nat.card (nsmulAddMonoidHom
      (α := (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker ≤ p ∧
      Nat.card (nsmulAddMonoidHom
        (α := (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker ≤ p := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite (C⁄F₂).toAffine.Point :=
    Finite.of_injective (fun Q : (C⁄F₂).toAffine.Point => match Q with
      | .zero => (none : Option (F₂ × F₂))
      | .some x y _ => some (x, y))
      (fun a b h => by cases a <;> cases b <;> simp_all)
  set Tp := (nsmulAddMonoidHom
    (α := (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker
  set Tm := (nsmulAddMonoidHom
    (α := (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker
  have hTcard : Nat.card (AddSubgroup.torsionBy (C⁄F₂).toAffine.Point p) ≤ p ^ 2 := by
    rw [← (C⁄F₂).natCard_torsionCoeff hpF.isUnit]
    exact Nat.card_le_card_of_injective _ ((C⁄F₂).baseTorsionCoeff_injective p)
  have h2cop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hadd_inj : Function.Injective (fun ab : Tp × Tm =>
      (⟨ab.1.1.1 + ab.2.1.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, smul_add]
        have h1 : p • ab.1.1.1 = 0 := congrArg Subtype.val ab.1.2
        have h2 : p • ab.2.1.1 = 0 := congrArg Subtype.val ab.2.2
        rw [h1, h2, add_zero]⟩ : AddSubgroup.torsionBy (C⁄F₂).toAffine.Point p)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have heq : a₁.1.1 + b₁.1.1 = a₂.1.1 + b₂.1.1 := congrArg Subtype.val h
    have hd : a₁.1.1 - a₂.1.1 = b₂.1.1 - b₁.1.1 :=
      eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, heq, add_sub_cancel_left])
    have hfp : quadFrob C (a₁.1.1 - a₂.1.1) = a₁.1.1 - a₂.1.1 := by
      rw [map_sub, sub_eq_zero.mp a₁.1.2, sub_eq_zero.mp a₂.1.2]
      rfl
    have hfm : quadFrob C (b₂.1.1 - b₁.1.1) = -(b₂.1.1 - b₁.1.1) := by
      rw [map_sub, eq_neg_of_add_eq_zero_left b₂.1.2, eq_neg_of_add_eq_zero_left b₁.1.2]; abel
    have h2z : 2 • (a₁.1.1 - a₂.1.1) = 0 := by
      rw [two_nsmul]
      calc (a₁.1.1 - a₂.1.1) + (a₁.1.1 - a₂.1.1)
          = quadFrob C (a₁.1.1 - a₂.1.1) + (a₁.1.1 - a₂.1.1) := by rw [hfp]
        _ = quadFrob C (b₂.1.1 - b₁.1.1) + (b₂.1.1 - b₁.1.1) := by rw [hd]
        _ = 0 := by rw [hfm, neg_add_cancel]
    have hpz : p • (a₁.1.1 - a₂.1.1) = 0 := by
      have h1 : p • a₁.1.1 = 0 := congrArg Subtype.val a₁.2
      have h2 : p • a₂.1.1 = 0 := congrArg Subtype.val a₂.2
      rw [smul_sub, h1, h2, sub_self]
    have hz : a₁.1.1 - a₂.1.1 = 0 := by
      have h1 : addOrderOf (a₁.1.1 - a₂.1.1) ∣ Nat.gcd 2 p :=
        Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2z) (addOrderOf_dvd_of_nsmul_eq_zero hpz)
      rwa [h2cop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
    have ha : a₁ = a₂ := Subtype.ext (Subtype.ext (sub_eq_zero.mp hz))
    have hb : b₁ = b₂ := Subtype.ext (Subtype.ext (sub_eq_zero.mp (hz ▸ hd).symm).symm)
    exact Prod.ext ha hb
  have hprod : Nat.card Tp * Nat.card Tm ≤ p ^ 2 := by
    rw [← Nat.card_prod]
    exact (Nat.card_le_card_of_injective _ hadd_inj).trans hTcard
  have hTp_ge : p ≤ Nat.card Tp := by
    obtain ⟨P, hP, hne⟩ := hne2
    let x : Tp := ⟨⟨P + quadFrob C P, by
      change quadFrob C (P + quadFrob C P) - (P + quadFrob C P) = 0
      rw [map_add, quadFrob_quadFrob C hdeg]; abel⟩, Subtype.ext <| by
        change p • (P + quadFrob C P) = 0
        rw [smul_add, hP, ← map_nsmul, hP, map_zero, add_zero]⟩
    have hxne : x ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_right (congrArg (fun z => z.1.1) h0))
    have hpx : p • x = 0 := Subtype.ext (Subtype.ext (congrArg Subtype.val x.2))
    have hord : addOrderOf x = p :=
      ((hp.dvd_iff_eq (AddMonoid.addOrderOf_eq_one_iff.not.mpr hxne)).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hpx)).symm
    exact Nat.le_of_dvd Nat.card_pos (hord ▸ addOrderOf_dvd_natCard x)
  have hTm_ge : p ≤ Nat.card Tm := by
    obtain ⟨P, hP, hne⟩ := hne1
    let x : Tm := ⟨⟨P - quadFrob C P, by
      change quadFrob C (P - quadFrob C P) + (P - quadFrob C P) = 0
      rw [map_sub, quadFrob_quadFrob C hdeg]; abel⟩, Subtype.ext <| by
        change p • (P - quadFrob C P) = 0
        rw [smul_sub, hP, ← map_nsmul, hP, map_zero, sub_self]⟩
    have hxne : x ≠ 0 := fun h0 => hne (sub_eq_zero.mp (congrArg (fun z => z.1.1) h0)).symm
    have hpx : p • x = 0 := Subtype.ext (Subtype.ext (congrArg Subtype.val x.2))
    have hord : addOrderOf x = p :=
      ((hp.dvd_iff_eq (AddMonoid.addOrderOf_eq_one_iff.not.mpr hxne)).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hpx)).symm
    exact Nat.le_of_dvd Nat.card_pos (hord ▸ addOrderOf_dvd_natCard x)
  have hppos : 0 < p := hp.pos
  constructor <;> nlinarith

omit [Fintype F] [DecidableEq F₂] [C.IsElliptic] in
private theorem finite_point_baseChange : Finite (C⁄F₂).toAffine.Point :=
  Finite.of_injective (fun Q : (C⁄F₂).toAffine.Point => match Q with
    | .zero => (none : Option (F₂ × F₂))
    | .some x y _ => some (x, y))
    (fun a b h => by
      cases a with
      | zero => cases b with | zero => rfl | some => cases h
      | some x₁ y₁ h₁ => cases b with
        | zero => cases h
        | some x₂ y₂ h₂ =>
          cases h
          rfl)

/-- **Finite-field core of B7**: over a quadratic extension `F₂/F`, if `p` is an odd prime
dividing `#F + 1` and `a_q`, with `Fr` neither `+1` nor `−1` on `C(F₂)[p]`, then
`m' • Fr P - a' • P = 0` forces `P ∈ p C(F₂)`. -/
theorem exists_nsmul_eq_of_quadFrob_combo (hdeg : Module.finrank F F₂ = 2) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hpF : (p : F₂) ≠ 0) {m' a' : ℤ}
    (hm : (p : ℤ) * m' = (Nat.card F : ℤ) + 1) (ha : (p : ℤ) * a' = C.frobeniusTrace)
    (hne1 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ P)
    (hne2 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ -P)
    {P : (C⁄F₂).toAffine.Point} (hP : m' • quadFrob C P - a' • P = 0) :
    ∃ Y : (C⁄F₂).toAffine.Point, p • Y = P := by
  have ⟨htp, htm⟩ := natCard_torsion_quadFrob_le C hdeg hp2 hpF hne1 hne2
  refine @exists_nsmul_eq_of_involution (C⁄F₂).toAffine.Point _ (finite_point_baseChange C)
    p _ hp2 (quadFrob C) (quadFrob_quadFrob C hdeg) m' a' ?_ ?_ htp htm P hP
  · rw [natCard_ker_quadFrob_sub_id C hdeg, ← hm, ← ha]; ring
  · rw [natCard_ker_quadFrob_add_id C hdeg, ← hm, ← ha]; ring

end QuadraticFiniteField

section LocalCore

/-- **Local lift from the reduced curve**: at good reduction away from `p`, if `red(P) ∈ p Ẽ(𝓀[L])`
then `P ∈ p E(L)`. -/
theorem exists_nsmul_eq_of_reductionHom_mem_nsmul {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {p : ℕ} (hp : (p : 𝓀[L]) ≠ 0) {P : E.toAffine.Point}
    (hred : letI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
        inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
      ∃ y, p • y = Affine.Point.reductionHom (valuation L) P) :
    ∃ Y : E.toAffine.Point, p • Y = P := by
  have : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
  have : E.IsElliptic := by rw [← baseChange_integralModel_eq 𝒪[L] E]; infer_instance
  obtain ⟨y, hy⟩ := hred
  obtain ⟨Y₀, hY₀⟩ := Affine.Point.reductionHom_surjective (valuation L) (W := E.toAffine) y
  have hmem : P - p • Y₀ ∈ E.toAffine.nonsingularReduction (valuation L) := by simp
  have hker : (⟨P - p • Y₀, hmem⟩ : E.toAffine.nonsingularReduction (valuation L)) ∈
      (E.toAffine.nonsingularReductionHom (valuation L)).ker := by
    change E.toAffine.nonsingularReductionHom (valuation L) ⟨P - p • Y₀, hmem⟩ = 0
    rw [← Affine.Point.reductionHom_apply (valuation L), map_sub, map_nsmul, hY₀, hy, sub_self]
  obtain ⟨z, hz⟩ :=
    (Affine.nsmul_ker_nonsingularReductionHom_bijective_of_localField E.toAffine hp).2
      ⟨⟨P - p • Y₀, hmem⟩, hker⟩
  refine ⟨Y₀ + z.1.1, ?_⟩
  have hZeq : p • z.1.1 = P - p • Y₀ := congrArg (fun w => w.1.1) hz
  rw [smul_add, hZeq, add_sub_cancel]

/-- **Kummer vanishing from the reduced curve**: at good reduction away from `p`, if
`red(P) ∈ p Ẽ(𝓀[L])` then `kummerMap p P = 0`. -/
theorem kummerMap_eq_zero_of_reductionHom_mem_nsmul {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {p : ℕ} (hp : (p : 𝓀[L]) ≠ 0) (hpL : IsUnit (p : L)) {P : E.toAffine.Point}
    (hred : letI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
        inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
      ∃ y, p • y = Affine.Point.reductionHom (valuation L) P) :
    haveI : E.IsElliptic := by rw [← baseChange_integralModel_eq 𝒪[L] E]; infer_instance
    E.kummerMap p hpL P = 0 := by
  have : E.IsElliptic := by rw [← baseChange_integralModel_eq 𝒪[L] E]; infer_instance
  exact (E.kummerMap_eq_zero_iff hpL).mpr (exists_nsmul_eq_of_reductionHom_mem_nsmul E hp hred)

/-- An integral elliptic model over `𝒪[L]` stays elliptic after base change along a compatible
valuation extension `M/L`. -/
theorem isElliptic_integralModel_baseChange {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

/-- **Inertia reduction of a descent cocycle**: if `κ(P)` is unramified at a local field `L` of
good reduction away from `p`, then for every `g ∈ I_L` the point `Q(g)` reduces to `0` over any
finite extension `F/L` inside `L^{alg}` where `Q(g)` is defined. -/
theorem DescentDatum.reductionHom_Q_eq_zero_of_mem_unramified
    {K L : Type*} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {W : WeierstrassCurve K} [IsIntegral 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
    {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)
    {R : W.PointCoeff} (hR : p • R = P) (hp : (p : 𝓀[L]) ≠ 0)
    (hu : W.torsionRes ρ p (D.descentClass hR) ∈ (W⁄L).unramifiedTorsionCohomology p)
    {g : AbsoluteGaloisGroup L} (hg : g ∈ separableClosureInertiaSubgroup L)
    (F : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L F]
    [DecidableEq F]
    (Q_F : ((W⁄L)⁄F).toAffine.Point)
    (hQF : letI := Classical.decEq (AlgebraicClosure L)
      Affine.Point.map F.val Q_F =
        Affine.Point.map (separableClosure L (AlgebraicClosure L)).val
          ((W⁄L).pointCoeffEquiv.symm
            (W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g))))) :
    letI := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
    letI := finiteIntermediateFieldTopology L (AlgebraicClosure L) F
    haveI := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) F
    haveI := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
    haveI := isElliptic_integralModel_baseChange (M := F) (W⁄L)
    letI := Classical.decEq 𝓀[F]
    Affine.Point.reductionHom (valuation F) Q_F = 0 := by
  classical
  -- Step 1: `g • ρ(R) - ρ(R) = ρ(Q(φ(g)))` since `κ` is unramified and `I_L` fixes `E[p]`.
  have hI : ∀ i ∈ separableClosureInertiaSubgroup L, ∀ T : (W⁄L).TorsionCoeff p, i • T = T :=
    fun i hi T => smul_torsionCoeff_eq_self_of_mem_inertia (W⁄L) hp hi T
  rw [mem_unramifiedTorsionCohomology_iff, DescentDatum.descentClass,
    W.torsionRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk] at hu
  have hcoc := apply_eq_zero_of_explicitRes1_eq_zero (separableClosureInertiaSubgroup L) hI _ hu hg
  have hQeq : g • W.pointCoeffBaseChange ρ R - W.pointCoeffBaseChange ρ R =
      W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g)) := by
    have h0 := congrArg Subtype.val hcoc
    rw [cocyclesMap1_apply, coe_torsionCoeffBaseChange, D.coe_descentCocycle, map_sub, map_sub,
      W.pointCoeffBaseChange_smul] at h0
    exact sub_eq_zero.mp h0
  -- Step 2: lift `g` to `σ ∈ inertiaSubgroup L` and pass to a finite normal `M ≥ F` containing `R`.
  rw [separableClosureInertiaSubgroup_def] at hg
  obtain ⟨σ, hσ, rfl⟩ := hg
  let i : SeparableClosure L →ₐ[L] AlgebraicClosure L :=
    (separableClosure L (AlgebraicClosure L)).val
  let R_alg := Affine.Point.map i ((W⁄L).pointCoeffEquiv.symm (W.pointCoeffBaseChange ρ R))
  obtain ⟨M₀, _, _, hM₀⟩ := Affine.Point.exists_finiteDimensional_normal_map_val_eq R_alg
  obtain ⟨R₀, hR₀⟩ := hM₀
  let N : IntermediateField L (AlgebraicClosure L) := F ⊔ M₀
  have : FiniteDimensional L N := IntermediateField.finiteDimensional_sup F M₀
  let M : IntermediateField L (AlgebraicClosure L) :=
    IntermediateField.normalClosure L N (AlgebraicClosure L)
  have : FiniteDimensional L M := normalClosure.is_finiteDimensional L N (AlgebraicClosure L)
  have : Normal L M := normalClosure.normal L N (AlgebraicClosure L)
  have hFM : F ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure N)
  have hM₀M : M₀ ≤ M := le_sup_right.trans (IntermediateField.le_normalClosure N)
  let ιF : F →ₐ[L] M := IntermediateField.inclusion hFM
  let ιM₀ : M₀ →ₐ[L] M := IntermediateField.inclusion hM₀M
  let R_M : ((W⁄L)⁄M).toAffine.Point := Affine.Point.map ιM₀ R₀
  let Q_M : ((W⁄L)⁄M).toAffine.Point := Affine.Point.map ιF Q_F
  have hRM : Affine.Point.map M.val R_M = R_alg := by
    rw [← hR₀, Affine.Point.map_map]; rfl
  have hQM : Affine.Point.map M.val Q_M =
      Affine.Point.map i ((W⁄L).pointCoeffEquiv.symm
        (W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ
          (absoluteGaloisGroupRestrictEquiv L σ))))) := by
    rw [Affine.Point.map_map]
    exact hQF
  -- Step 3: `Q_M = σ_M(R_M) - R_M` in `E(M)`.
  change (absoluteGaloisGroupRestrictEquiv L σ) • W.pointCoeffBaseChange ρ R -
      W.pointCoeffBaseChange ρ R =
    W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ
      (absoluteGaloisGroupRestrictEquiv L σ))) at hQeq
  let σ' : Gal(AlgebraicClosure L/L) := σ
  let σ_M : Gal(M/L) := AlgEquiv.restrictNormal σ' M
  have hQM_eq : Q_M = Affine.Point.map σ_M.toAlgHom R_M - R_M := by
    apply Affine.Point.map_injective M.val
    have h1 := Affine.Point.map_map_val_eq_map_val_map_restrictNormal (W := W⁄L) (σ := σ') (M := M)
      R_M
    rw [map_sub, ← h1, hRM, hQM, ← hQeq, map_sub, map_sub, pointCoeffEquiv_symm_smul]
    have h2 := Affine.Point.map_map_separableClosure_val (W := W⁄L) (σ := σ')
      ((W⁄L).pointCoeffEquiv.symm (W.pointCoeffBaseChange ρ R))
    exact congrArg (· - R_alg) h2.symm
  -- Step 4: `σ_M` lies in the inertia group of `M/L`, so `red_M(Q_M) = 0`.
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) M
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) M
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) M
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) M
  have := isElliptic_integralModel_baseChange (M := M) (W⁄L)
  have hσM : σ_M ∈ LocalFieldsRamification.lowerRamificationGroup L M 0 :=
    restrictNormal_mem_lowerRamificationGroup_zero M hσ
  have hdec : σ_M ∈ (valuation M).valuationSubring.decompositionSubgroup L := by
    rw [TauCeti.decompositionSubgroup_valuationSubring_eq_top]
    exact Subgroup.mem_top σ_M
  have hinert : (⟨σ_M, hdec⟩ : (valuation M).valuationSubring.decompositionSubgroup L) ∈
      (valuation M).valuationSubring.inertiaSubgroup L := by
    rw [← TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertiaSubgroup,
      TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff]
    rintro ⟨x, hx⟩
    rw [LocalFieldsRamification.lowerRamificationGroup_def,
      TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff] at hσM
    have h := hσM ⟨x, hx⟩
    rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
    exact (Valuation.mem_maximalIdeal_iff _ _).mpr h
  have hredM : Affine.Point.reductionHom (valuation M) Q_M = 0 := by
    rw [hQM_eq, map_sub, Affine.Point.reductionHom_map_of_mem_inertiaSubgroup (valuation M) hinert,
      sub_self]
  -- Step 5: descend `red_M(ιF(Q_F)) = 0` to `red_F(Q_F) = 0` via the valuation extension `F ≤ M`.
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) F
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) F
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  rw [Affine.Point.reductionHom_eq_zero_iff] at hredM ⊢
  rcases hredM with h0 | hpole
  · exact Or.inl (Affine.Point.map_injective ιF (h0.trans (map_zero _).symm))
  · refine Or.inr ?_
    have hval_eq : ∀ x : F, 1 < valuation M (ιF x) ↔ 1 < valuation F x := by
      intro x
      let : Algebra F M := ιF.toRingHom.toAlgebra
      have : IsScalarTower L F M := IsScalarTower.of_algebraMap_eq fun c => (ιF.commutes c).symm
      have : ValuativeExtension F M := ValuativeExtension.of_isScalarTower (K := L)
      exact (ValuativeRel.isEquiv (valuation F)
        ((valuation M).comap (algebraMap F M))).one_lt_iff_one_lt.symm
    have hx : Q_M.xCoord = ιF Q_F.xCoord := Affine.Point.xCoord_map ιF Q_F
    rw [hx] at hpole
    exact (hval_eq Q_F.xCoord).mp hpole

end LocalCore

end TauTrack.Kolyvagin
