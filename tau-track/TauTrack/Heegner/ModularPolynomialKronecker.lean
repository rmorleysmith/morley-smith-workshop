module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
public import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import all Mathlib.Analysis.Meromorphic.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.Analysis.Contour.PolarPart.Decomposition
import all TauCeti.Algebra.Module.Primitive.Basic
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Laurent
import all TauCeti.Analysis.Complex.RiemannSurface.Degree
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Data.ZMod.FinEquiv
import all TauCeti.NumberTheory.BinaryQuadraticForm.Content
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import all TauCeti.RingTheory.HahnSeries.Map
import all TauCeti.RingTheory.LaurentSeries.Ramified
import all TauCeti.RingTheory.LaurentSeries.Rescale
import all TauCeti.Topology.PathComponent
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
import Batteries.Control.ForInStep.Lemmas
import Batteries.Control.Lemmas
import Batteries.Data.Fin.Fold
import Batteries.Data.List.Count
import Batteries.Data.UInt
import Batteries.Lean.HashSet
import Batteries.Lean.Meta.DiscrTree
import Batteries.Lean.PersistentHashSet
import ImportGraph.Lean.Environment
import ImportGraph.Lean.List
import ImportGraph.Lean.PHashSet
import ImportGraph.Lean.Syntax
import ImportGraph.Util.Modules
import ImportGraph.WorkspaceModel.Summary.Cache
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Antidiag.Tendsto
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.GroupWithZero.Bounds
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Basic.Real.Embedding
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Rat.Squarefree
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Coprime
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.FieldTheory.PrimeField
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import Mathlib.GroupTheory.Perm.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.QExpansionInjective
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Monotone.Extension
import Mathlib.Order.Monotone.Odd
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring.NamePolyVars
import Mathlib.Tactic.Ring.NamePowerVars
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.TransferInstance
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.ExtrClosure
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Prime.Basic
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Algebra.Ring.Invertible
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.ModularForms.LevelOne.ModularInvariantBound
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Cauchy.Goursat
import TauCeti.Analysis.Contour.Cauchy.IntegralFormula
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.Curve.IntegralBound
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import TauCeti.Analysis.Contour.Dixon.H1Diff
import TauCeti.Analysis.Contour.Dixon.H2.Bound
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.Dixon.Liouville
import TauCeti.Analysis.Contour.HigherOrder.Asymptotics
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.RegularPart
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Continuity
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Analysis.Contour.Winding.Vanishing
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Polynomial.CoeffBound
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Exp.NegPiMulSqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Basic.Real.Sign
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.Int.DivMod
import TauCeti.Data.Int.MulPred
import TauCeti.Data.Int.Progression
import TauCeti.Data.Int.Round
import TauCeti.Data.Int.Sign
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Multiset.Filter
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorization.GcdSplit
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Rat.PrimitiveDenominator
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Units
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.Normal.Embeddings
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
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.JorgensenSequence
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Extend
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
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
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.Bernoulli.Basic
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Reflection
import TauCeti.NumberTheory.BinaryQuadraticForm.PositiveRepresentative
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.SquareClass
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.EllipticPoints
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Examples
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SplitPrime
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.Padics.AbsoluteValue
import TauCeti.NumberTheory.QuadraticOrder.NormOne
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.Order.Filter.AtTopBot.Finset
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.WithBot
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.ClassGroup.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.CoprimeCoset
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.Ideal.Span
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.Valuation.Discrete.Normalize
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValueGroupTransport
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Maps.LocalSections
import TauCeti.Topology.OpenPartialHomeomorph.Box
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all Mathlib.Basic.Real.Basic

/-!
# The Modular Polynomial `Φ_p ∈ ℤ[X, Y]` and the Kronecker Congruence

For every prime `p`, this file constructs the classical bivariate modular polynomial
`modularPoly p : (ℤ[X])[X]` (with inner variable `X` and outer variable `Y`), and proves:

1. **Evaluation at `j(τ)`**: evaluating the inner variable at `j τ` yields TauCeti's
   `cyclicIsogenyPolynomial p j τ = ∏ A ∈ primitiveReps p, (Y - j(A • τ))`
   (`modularPoly_map_eval_j`, `evalModularPoly_j`, `modularPoly_eval_eq_zero_iff`).
2. **Monicity and degree**: `modularPoly p` is monic of degree `p + 1` in `Y`
   (`monic_modularPoly`, `natDegree_modularPoly`), and its constant term in `Y` is monic of
   degree `p + 1` in `X` while all higher `Y`-coefficients have `X`-degree at most `p`.
3. **Symmetry**: `modularPoly p` is symmetric in `X` and `Y` (`modularPoly_symm`,
   `evalModularPolyRing_symm`, `evalModularPoly_symm`).
4. **Kronecker congruence modulo `p`**: in `(ZMod p)[X][Y]`,
   `Φ_p(X, Y) ≡ (Y - X ^ p) * (Y ^ p - X) (mod p)` (`modularPoly_map_zmod`), and hence
   `evalModularPolyRing p x y = (y - x ^ p) * (y ^ p - x)` in every commutative ring of
   characteristic `p` (`evalModularPolyRing_charP`).
5. **Lattice isogeny corollaries**: if two complex period lattices `L₁, L₂ : PeriodPair` are
   related by a sublattice or overlattice inclusion of prime index `p` (up to homothety), then
   `evalModularPoly p L₁.weierstrassCurve.j L₂.weierstrassCurve.j = 0`
   (`modularPoly_eval_j_isogeny_smul`, `modularPoly_eval_j_isogeny`).
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane Filter
open TauCeti TauCeti.ModularForm FixedDetMatrices
open scoped MatrixGroups Manifold LaurentSeries Classical

local notation "𝕢" => Function.Periodic.qParam

namespace TauTrack.Heegner.ModularPolynomial

/-! ### Bivariate polynomial evaluation and variable swap -/

/-- Swap the two variables of a bivariate polynomial in `R[X][Y]`. -/
noncomputable def swapBivariate {R : Type*} [CommRing R] : (R[X])[X] →+* (R[X])[X] :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

private lemma swapBivariate_C {R : Type*} [CommRing R] (p : R[X]) :
    swapBivariate (C p) = p.eval₂ (C.comp C) X := by
  simp [swapBivariate]

private lemma swapBivariate_X {R : Type*} [CommRing R] :
    swapBivariate (X : (R[X])[X]) = C X := by
  simp [swapBivariate]

private lemma eval₂_swapBivariate {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : S) (P : (R[X])[X]) :
    (swapBivariate P).eval₂ (Polynomial.eval₂RingHom f x) y =
      P.eval₂ (Polynomial.eval₂RingHom f y) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, eval₂_add, hP, hQ]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, eval₂_mul, eval₂_pow,
      eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, swapBivariate_C, swapBivariate_X, eval₂_C]
    have hinner : (p.eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X).eval₂
        (Polynomial.eval₂RingHom f x) y = p.eval₂ f y := by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [eval₂_add, ha, hb]
      | monomial m r =>
        simp [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    rw [hinner]
    simp

private lemma map_eval₂_swapBivariate_C {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : S) (p : R[X]) :
    (swapBivariate (C p)).map (Polynomial.eval₂RingHom f x) = p.map f := by
  rw [swapBivariate_C]
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [eval₂_add, Polynomial.map_add, ha, hb]
  | monomial m r =>
    simp [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

/-! ### Explicit `primitiveReps` for a prime `p` -/

private abbrev pPNat {p : ℕ} (hp : p.Prime) : ℕ+ := ⟨p, hp.pos⟩

private abbrev pSqPNat {p : ℕ} (hp : p.Prime) : ℕ+ := ⟨p ^ 2, pow_pos hp.pos 2⟩

/-- The upper-triangular matrix `diag(p, 1)` of determinant `p`. -/
private def matInfty (p : ℕ) : FixedDetMatrix (Fin 2) ℤ p :=
  ⟨!![(p : ℤ), 0; 0, 1], by simp⟩

/-- The upper-triangular matrix `[[1, b], [0, p]]` of determinant `p` for `b : Fin p`. -/
private def matShift (p : ℕ) (b : Fin p) : FixedDetMatrix (Fin 2) ℤ p :=
  ⟨!![1, (b : ℤ); 0, (p : ℤ)], by simp⟩

private lemma isPrimitive_of_det_prime {p : ℕ} (hp : p.Prime)
    (A : FixedDetMatrix (Fin 2) ℤ p) : IsPrimitive A.val := by
  let d₁ : ℕ := Int.gcd (A.val 0 0) (A.val 0 1)
  let d₂ : ℕ := Int.gcd (A.val 1 0) (A.val 1 1)
  let g : ℕ := Int.gcd (d₁ : ℤ) (d₂ : ℤ)
  have hg00 : (g : ℤ) ∣ A.val 0 0 :=
    dvd_trans (Int.gcd_dvd_left (d₁ : ℤ) (d₂ : ℤ)) (Int.gcd_dvd_left (A.val 0 0) (A.val 0 1))
  have hg01 : (g : ℤ) ∣ A.val 0 1 :=
    dvd_trans (Int.gcd_dvd_left (d₁ : ℤ) (d₂ : ℤ)) (Int.gcd_dvd_right (A.val 0 0) (A.val 0 1))
  have hg10 : (g : ℤ) ∣ A.val 1 0 :=
    dvd_trans (Int.gcd_dvd_right (d₁ : ℤ) (d₂ : ℤ)) (Int.gcd_dvd_left (A.val 1 0) (A.val 1 1))
  have hg11 : (g : ℤ) ∣ A.val 1 1 :=
    dvd_trans (Int.gcd_dvd_right (d₁ : ℤ) (d₂ : ℤ)) (Int.gcd_dvd_right (A.val 1 0) (A.val 1 1))
  have hdet : (g : ℤ) * (g : ℤ) ∣ (p : ℤ) := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    rw [← h]
    exact dvd_sub (mul_dvd_mul hg00 hg11) (mul_dvd_mul hg01 hg10)
  have hg1 : g = 1 := by
    have hnat : g * g ∣ p := by
      have := Int.natAbs_dvd_natAbs.mpr hdet
      simpa [Int.natAbs_mul] using this
    rcases (Nat.dvd_prime hp).mp (dvd_trans (dvd_mul_right _ _) hnat) with h1 | hp'
    · exact h1
    · rw [hp'] at hnat
      have hle := Nat.le_of_dvd hp.pos hnat
      nlinarith [hp.two_le]
  have hd₁ : (d₁ : ℤ) =
      A.val 0 0 * Int.gcdA (A.val 0 0) (A.val 0 1) +
        A.val 0 1 * Int.gcdB (A.val 0 0) (A.val 0 1) := Int.gcd_eq_gcd_ab _ _
  have hd₂ : (d₂ : ℤ) =
      A.val 1 0 * Int.gcdA (A.val 1 0) (A.val 1 1) +
        A.val 1 1 * Int.gcdB (A.val 1 0) (A.val 1 1) := Int.gcd_eq_gcd_ab _ _
  have hd12 : (1 : ℤ) =
      (d₁ : ℤ) * Int.gcdA (d₁ : ℤ) (d₂ : ℤ) + (d₂ : ℤ) * Int.gcdB (d₁ : ℤ) (d₂ : ℤ) := by
    have := Int.gcd_eq_gcd_ab (d₁ : ℤ) (d₂ : ℤ)
    simpa [g, hg1] using this
  let c00 := Int.gcdA (A.val 0 0) (A.val 0 1) * Int.gcdA (d₁ : ℤ) (d₂ : ℤ)
  let c01 := Int.gcdB (A.val 0 0) (A.val 0 1) * Int.gcdA (d₁ : ℤ) (d₂ : ℤ)
  let c10 := Int.gcdA (A.val 1 0) (A.val 1 1) * Int.gcdB (d₁ : ℤ) (d₂ : ℤ)
  let c11 := Int.gcdB (A.val 1 0) (A.val 1 1) * Int.gcdB (d₁ : ℤ) (d₂ : ℤ)
  let φ : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ :=
    c00 • (Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap +
    c01 • (Matrix.entryAddMonoidHom ℤ 0 1).toIntLinearMap +
    c10 • (Matrix.entryAddMonoidHom ℤ 1 0).toIntLinearMap +
    c11 • (Matrix.entryAddMonoidHom ℤ 1 1).toIntLinearMap
  rw [isPrimitive_def]
  refine ⟨φ, ?_⟩
  simp only [φ, LinearMap.add_apply, LinearMap.smul_apply, AddMonoidHom.coe_toIntLinearMap,
    Matrix.entryAddMonoidHom_apply, Int.zsmul_eq_mul, c00, c01, c10, c11]
  linear_combination -hd12 - Int.gcdA (d₁ : ℤ) (d₂ : ℤ) * hd₁ -
    Int.gcdB (d₁ : ℤ) (d₂ : ℤ) * hd₂

private lemma matInfty_mem_reps {p : ℕ} (hp : p.Prime) :
    matInfty p ∈ reps (p : ℤ) := by
  refine ⟨rfl, ?_, le_rfl, ?_⟩
  · change (0 : ℤ) < p
    exact_mod_cast hp.pos
  · change (0 : ℤ) < |(1 : ℤ)|
    norm_num

private lemma matShift_mem_reps {p : ℕ} (b : Fin p) :
    matShift p b ∈ reps (p : ℤ) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (0 : ℤ) < 1
    norm_num
  · change (0 : ℤ) ≤ (b : ℤ)
    exact Int.natCast_nonneg _
  · change |(b : ℤ)| < |(p : ℤ)|
    rw [Int.abs_natCast, Int.abs_natCast]
    exact_mod_cast b.isLt

private lemma matInfty_mem_primitiveReps {p : ℕ} (hp : p.Prime) :
    matInfty p ∈ primitiveReps (p : ℤ) :=
  mem_primitiveReps.mpr ⟨matInfty_mem_reps hp, isPrimitive_of_det_prime hp _⟩

private lemma matShift_mem_primitiveReps {p : ℕ} (hp : p.Prime) (b : Fin p) :
    matShift p b ∈ primitiveReps (p : ℤ) :=
  mem_primitiveReps.mpr ⟨matShift_mem_reps b, isPrimitive_of_det_prime hp _⟩

private lemma matShift_injective (p : ℕ) : Function.Injective (matShift p) := by
  intro b₁ b₂ h
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp only [matShift, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h01
  exact Fin.ext (by exact_mod_cast h01)

private lemma matInfty_notMem_image_matShift {p : ℕ} (hp : p.Prime) :
    matInfty p ∉ Finset.univ.image (matShift p) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro b h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp only [matShift, matInfty, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero] at h00
  have : p = 1 := by exact_mod_cast h00.symm
  exact hp.ne_one this

private lemma primitiveReps_prime_eq {p : ℕ} (hp : p.Prime) :
    primitiveReps (p : ℤ) = insert (matInfty p) (Finset.univ.image (matShift p)) := by
  ext A
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hA
    have hrep : A ∈ reps (p : ℤ) := (mem_primitiveReps.mp hA).1
    obtain ⟨h10, h00, h01, hlt⟩ := hrep
    have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h11 : 0 < A.val 1 1 := pos_val_one_one_of_mem_reps hpos ⟨h10, h00, h01, hlt⟩
    have hprod : A.val 0 0 * A.val 1 1 = p := apply_zero_zero_mul_apply_one_one h10
    have hnat : (A.val 0 0).natAbs * (A.val 1 1).natAbs = p := by
      have := congrArg Int.natAbs hprod
      simpa [Int.natAbs_mul] using this
    rcases (Nat.dvd_prime hp).mp ⟨(A.val 1 1).natAbs, hnat.symm⟩ with h1 | hp'
    · right
      have ha : A.val 0 0 = 1 := by omega
      have hd : A.val 1 1 = p := by rw [ha, one_mul] at hprod; exact hprod
      have hb_lt : A.val 0 1 < p := by
        rw [hd, Int.abs_natCast, abs_of_nonneg h01] at hlt
        exact hlt
      refine ⟨⟨(A.val 0 1).toNat, by omega⟩, Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matShift, ha, hd, h10]
      omega
    · left
      have ha : A.val 0 0 = p := by omega
      have hd : A.val 1 1 = 1 := by
        have : (p : ℤ) * A.val 1 1 = (p : ℤ) * 1 := by simpa [ha] using hprod
        exact mul_left_cancel₀ hpos.ne' this
      have hb : A.val 0 1 = 0 := by
        rw [hd, abs_of_nonneg h01] at hlt
        simp only [abs_one] at hlt
        omega
      refine Subtype.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matInfty, ha, hb, hd, h10]
  · rintro (rfl | ⟨b, rfl⟩)
    · exact matInfty_mem_primitiveReps hp
    · exact matShift_mem_primitiveReps hp b

private lemma card_primitiveReps_prime {p : ℕ} (hp : p.Prime) :
    (primitiveReps (p : ℤ)).card = p + 1 := by
  rw [primitiveReps_prime_eq hp, Finset.card_insert_of_notMem (matInfty_notMem_image_matShift hp),
    Finset.card_image_of_injective _ (matShift_injective p), Finset.card_fin]

/-! ### Elementary cyclotomic ring `CycRing p = ℤ[T] / (1 + T + ⋯ + T^{p-1})` -/

/-- The `p`-th cyclotomic polynomial `∑_{i < p} X ^ i` over `ℤ`. -/
private noncomputable def cycGeom (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, X ^ i

private lemma cycGeom_natDegree {p : ℕ} (hp : p.Prime) :
    (cycGeom p).natDegree = p - 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have hsplit : cycGeom p = (∑ i ∈ Finset.range (p - 1), X ^ i) + X ^ (p - 1) := by
    rw [cycGeom, ← Finset.sum_range_succ, Nat.sub_add_cancel hp1]
  have hlt : (∑ i ∈ Finset.range (p - 1), (X : ℤ[X]) ^ i).natDegree <
      (X ^ (p - 1) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    rcases eq_or_ne (p - 1) 1 with h1 | hne1
    · rw [h1]
      simp
    · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p - 2) fun i hi ↦ ?_)
        (by omega)
      rw [natDegree_X_pow]
      have := Finset.mem_range.mp hi
      omega
  rw [hsplit, natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]

private lemma cycGeom_monic {p : ℕ} (hp : p.Prime) : (cycGeom p).Monic := by
  have hp1 : 1 ≤ p := hp.one_le
  have hsplit : cycGeom p = (∑ i ∈ Finset.range (p - 1), X ^ i) + X ^ (p - 1) := by
    rw [cycGeom, ← Finset.sum_range_succ, Nat.sub_add_cancel hp1]
  rw [Monic, leadingCoeff, cycGeom_natDegree hp, hsplit, coeff_add]
  have hsum : (∑ i ∈ Finset.range (p - 1), (X : ℤ[X]) ^ i).coeff (p - 1) = 0 := by
    rw [show (∑ i ∈ Finset.range (p - 1), (X : ℤ[X]) ^ i).coeff (p - 1) =
        Polynomial.lcoeff ℤ (p - 1) (∑ i ∈ Finset.range (p - 1), (X : ℤ[X]) ^ i) from rfl,
      map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    change ((X : ℤ[X]) ^ i).coeff (p - 1) = 0
    rw [coeff_X_pow, ite_eq_right (Finset.mem_range.mp hi).ne']
  rw [hsum, zero_add, coeff_X_pow_self]

private lemma X_sub_one_mul_cycGeom (p : ℕ) :
    (X - 1 : ℤ[X]) * cycGeom p = X ^ p - 1 := by
  rw [cycGeom, mul_comm, geom_sum_mul]

/-- The cyclotomic integer ring `ℤ[T] / (1 + T + ⋯ + T^{p-1})`. -/
private abbrev CycRing (p : ℕ) := AdjoinRoot (cycGeom p)

/-- The canonical root `ζ̄` in `CycRing p`. -/
private noncomputable abbrev cycZeta (p : ℕ) : CycRing p := AdjoinRoot.root (cycGeom p)

private lemma cycZeta_sum_eq_zero (p : ℕ) :
    ∑ i ∈ Finset.range p, cycZeta p ^ i = 0 := by
  have h : aeval (cycZeta p) (cycGeom p) = 0 := AdjoinRoot.aeval_eq (cycGeom p) ▸
    by simp [AdjoinRoot.mk_self]
  simpa [cycGeom, map_sum, map_pow] using h

private lemma cycZeta_pow_eq_one (p : ℕ) : cycZeta p ^ p = 1 := by
  have h := congrArg (aeval (cycZeta p)) (X_sub_one_mul_cycGeom p)
  have h0 : aeval (cycZeta p) (cycGeom p) = 0 := by
    simpa [cycGeom, map_sum, map_pow] using cycZeta_sum_eq_zero p
  simp only [map_mul, map_sub, map_pow, map_one, aeval_X, h0, mul_zero] at h
  exact sub_eq_zero.mp h.symm

private lemma cycZeta_pow_mod (p : ℕ) (n : ℕ) :
    cycZeta p ^ n = cycZeta p ^ (n % p) := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, cycZeta_pow_eq_one, one_pow, mul_one]

/-- The root `ζ̄` as a unit of `CycRing p`. -/
private noncomputable def cycZetaUnit {p : ℕ} (hp : p.Prime) : (CycRing p)ˣ :=
  Units.ofPowEqOne (cycZeta p) p (cycZeta_pow_eq_one p) hp.ne_zero

private lemma coe_cycZetaUnit {p : ℕ} (hp : p.Prime) :
    ((cycZetaUnit hp : (CycRing p)ˣ) : CycRing p) = cycZeta p := rfl

/-- Multiplication by `r` modulo `p` as a bijection on `Fin p`, for `0 < r < p`. -/
private noncomputable def mulModEquiv {p : ℕ} (hp : p.Prime) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p) :
    Fin p ≃ Fin p :=
  Equiv.ofBijective (fun b : Fin p ↦ ⟨(r * (b : ℕ)) % p, Nat.mod_lt _ hp.pos⟩) <| by
    have : Fact p.Prime := ⟨hp⟩
    rw [← Finite.injective_iff_bijective]
    intro b₁ b₂ h
    have hval : (r * (b₁ : ℕ)) % p = (r * (b₂ : ℕ)) % p := congrArg Fin.val h
    have hzmod : (r : ZMod p) * ((b₁ : ℕ) : ZMod p) = (r : ZMod p) * ((b₂ : ℕ) : ZMod p) := by
      have h1 : (((r * (b₁ : ℕ)) % p : ℕ) : ZMod p) = (((r * (b₂ : ℕ)) % p : ℕ) : ZMod p) := by
        rw [hval]
      simpa only [ZMod.natCast_mod, Nat.cast_mul] using h1
    have hr0 : (r : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hrp)
    have hbeq : ((b₁ : ℕ) : ZMod p) = ((b₂ : ℕ) : ZMod p) := mul_left_cancel₀ hr0 hzmod
    have hmod : (b₁ : ℕ) % p = (b₂ : ℕ) % p := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hbeq
    rw [Nat.mod_eq_of_lt b₁.isLt, Nat.mod_eq_of_lt b₂.isLt] at hmod
    exact Fin.ext hmod

private lemma val_mulModEquiv {p : ℕ} (hp : p.Prime) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p)
    (b : Fin p) : ((mulModEquiv hp hr1 hrp b : Fin p) : ℕ) = (r * (b : ℕ)) % p := rfl

private lemma cycZeta_pow_eval_cycGeom {p : ℕ} (hp : p.Prime) {r : ℕ}
    (hr1 : 1 ≤ r) (hrp : r < p) :
    (cycGeom p).eval₂ (Int.castRingHom (CycRing p)) (cycZeta p ^ r) = 0 := by
  change Polynomial.eval₂RingHom (Int.castRingHom (CycRing p)) (cycZeta p ^ r)
      (∑ i ∈ Finset.range p, X ^ i) = 0
  rw [map_sum]
  simp only [Polynomial.coe_eval₂RingHom, eval₂_X_pow, ← pow_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ cycZeta p ^ (r * i))]
  calc
    ∑ b : Fin p, cycZeta p ^ (r * (b : ℕ))
      = ∑ b : Fin p, cycZeta p ^ ((mulModEquiv hp hr1 hrp b : Fin p) : ℕ) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [val_mulModEquiv hp hr1 hrp, cycZeta_pow_mod]
    _ = ∑ j : Fin p, cycZeta p ^ (j : ℕ) :=
          Fintype.sum_equiv (mulModEquiv hp hr1 hrp) _ _ fun _ ↦ rfl
    _ = ∑ i ∈ Finset.range p, cycZeta p ^ i :=
          Fin.sum_univ_eq_sum_range (fun i ↦ cycZeta p ^ i) p
    _ = 0 := cycZeta_sum_eq_zero p

/-- The Galois endomorphism `σ_r : ζ̄ ↦ ζ̄ ^ r` on `CycRing p` for `1 ≤ r < p`. -/
private noncomputable def cycGalEnd {p : ℕ} (hp : p.Prime) {r : ℕ}
    (hr1 : 1 ≤ r) (hrp : r < p) : CycRing p →+* CycRing p :=
  AdjoinRoot.lift (Int.castRingHom (CycRing p)) (cycZeta p ^ r)
    (cycZeta_pow_eval_cycGeom hp hr1 hrp)

private lemma cycGalEnd_zeta {p : ℕ} (hp : p.Prime) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p) :
    cycGalEnd hp hr1 hrp (cycZeta p) = cycZeta p ^ r :=
  AdjoinRoot.lift_root (cycZeta_pow_eval_cycGeom hp hr1 hrp)

private lemma cycGalEnd_intCast {p : ℕ} (hp : p.Prime) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p)
    (z : ℤ) : cycGalEnd hp hr1 hrp (z : CycRing p) = (z : CycRing p) :=
  map_intCast _ z

/-- **Galois-free descent to `ℤ`**: an element of `CycRing p` fixed by all endomorphisms
`σ_r` (`1 ≤ r < p`) is an integer. -/
private lemma exists_intCast_of_forall_cycGalEnd {p : ℕ} (hp : p.Prime) {x : CycRing p}
    (hx : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p), cycGalEnd hp hr1 hrp x = x) :
    ∃ z : ℤ, (z : CycRing p) = x := by
  let pb := AdjoinRoot.powerBasis' (cycGeom_monic hp)
  have hdim : pb.dim = p - 1 := by simp [pb, cycGeom_natDegree hp]
  let c : Fin pb.dim → ℤ := fun i ↦ pb.basis.repr x i
  have hx_eq : x = ∑ i : Fin pb.dim, (c i : CycRing p) * cycZeta p ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul, pb.basis_eq_pow]
    rfl
  have hsum_lhs : ∑ r ∈ (Finset.Ico 1 p).attach,
      cycGalEnd hp (Finset.mem_Ico.mp r.2).1 (Finset.mem_Ico.mp r.2).2 x =
      ((p - 1 : ℕ) : CycRing p) * x := by
    have : ∀ r ∈ (Finset.Ico 1 p).attach,
        cycGalEnd hp (Finset.mem_Ico.mp r.2).1 (Finset.mem_Ico.mp r.2).2 x = x :=
      fun r _ ↦ hx r.1 (Finset.mem_Ico.mp r.2).1 (Finset.mem_Ico.mp r.2).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_attach, Nat.card_Ico,
      nsmul_eq_mul]
  have hsum_zeta (i : Fin pb.dim) (hi : (i : ℕ) ≠ 0) :
      ∑ r ∈ Finset.Ico 1 p, cycZeta p ^ ((r : ℕ) * (i : ℕ)) = (-1 : CycRing p) := by
    have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr hi
    have hip : (i : ℕ) < p := by
      have := i.isLt
      omega
    have hfull : ∑ b : Fin p, cycZeta p ^ ((b : ℕ) * (i : ℕ)) = 0 := by
      calc
        ∑ b : Fin p, cycZeta p ^ ((b : ℕ) * (i : ℕ))
          = ∑ b : Fin p, cycZeta p ^ ((mulModEquiv hp hi1 hip b : Fin p) : ℕ) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [val_mulModEquiv hp hi1 hip, mul_comm, cycZeta_pow_mod]
        _ = ∑ j : Fin p, cycZeta p ^ (j : ℕ) :=
              Fintype.sum_equiv (mulModEquiv hp hi1 hip) _ _ fun _ ↦ rfl
        _ = ∑ j ∈ Finset.range p, cycZeta p ^ j :=
              Fin.sum_univ_eq_sum_range _ p
        _ = 0 := cycZeta_sum_eq_zero p
    have hrange : ∑ r ∈ Finset.range p, cycZeta p ^ (r * (i : ℕ)) = 0 := by
      rwa [← Fin.sum_univ_eq_sum_range]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hp.pos
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at hrange
    simp only [zero_mul, pow_zero] at hrange
    exact eq_neg_of_add_eq_zero_right hrange
  have hsum_rhs : ∑ r ∈ (Finset.Ico 1 p).attach,
      cycGalEnd hp (Finset.mem_Ico.mp r.2).1 (Finset.mem_Ico.mp r.2).2 x =
      ∑ i : Fin pb.dim, (c i : CycRing p) *
        (if (i : ℕ) = 0 then ((p - 1 : ℕ) : CycRing p) else (-1 : CycRing p)) := by
    calc
      ∑ r ∈ (Finset.Ico 1 p).attach,
          cycGalEnd hp (Finset.mem_Ico.mp r.2).1 (Finset.mem_Ico.mp r.2).2 x
        = ∑ r ∈ (Finset.Ico 1 p).attach, ∑ i : Fin pb.dim,
            (c i : CycRing p) * cycZeta p ^ (r.1 * (i : ℕ)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            conv_lhs => rw [hx_eq]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, map_pow, cycGalEnd_intCast, cycGalEnd_zeta, ← pow_mul]
      _ = ∑ i : Fin pb.dim, (c i : CycRing p) *
            ∑ r ∈ (Finset.Ico 1 p).attach, cycZeta p ^ (r.1 * (i : ℕ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin pb.dim, (c i : CycRing p) *
            (if (i : ℕ) = 0 then ((p - 1 : ℕ) : CycRing p) else (-1 : CycRing p)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            rw [Finset.sum_attach (Finset.Ico 1 p) (fun r ↦ cycZeta p ^ (r * (i : ℕ)))]
            split_ifs with hi
            · simp [hi, Nat.card_Ico]
            · exact hsum_zeta i hi
  have hdim_pos : 0 < pb.dim := by have := hp.two_le; omega
  let i0 : Fin pb.dim := ⟨0, hdim_pos⟩
  let M : ℤ := ∑ i : Fin pb.dim, c i * (if (i : ℕ) = 0 then ((p - 1 : ℕ) : ℤ) else -1)
  have hMeq : ((p - 1 : ℕ) : ℤ) • x = M • pb.basis i0 := by
    have hMcast : (M : CycRing p) = ((p - 1 : ℕ) : CycRing p) * x := by
      rw [← hsum_lhs, hsum_rhs]
      simp [M]
    rw [zsmul_eq_mul, zsmul_eq_mul, pb.basis_eq_pow]
    simpa [i0] using hMcast.symm
  have hc_zero : ∀ i : Fin pb.dim, (i : ℕ) ≠ 0 → c i = 0 := by
    intro i hi
    have hrepr := congrArg (fun y ↦ pb.basis.repr y i) hMeq
    simp only [map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at hrepr
    have hne : i0 ≠ i := fun h ↦ hi (by simpa [i0] using congrArg Fin.val h.symm)
    rw [ite_eq_right hne, mul_zero] at hrepr
    have hp1_ne : (((p - 1 : ℕ) : ℤ)) ≠ 0 := by have := hp.two_le; omega
    exact (mul_eq_zero.mp hrepr).resolve_left hp1_ne
  refine ⟨c i0, ?_⟩
  rw [hx_eq, Finset.sum_eq_single i0]
  · simp [i0]
  · intro i _ hne
    have hval : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
    rw [hc_zero i hval, Int.cast_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i0) h

private lemma eval_cycGeom_qParam {p : ℕ} (hp : p.Prime) :
    (cycGeom p).eval₂ (Int.castRingHom ℂ) (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ)) = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpow : (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ)) ^ p = 1 := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul,
      ← Complex.exp_int_mul_two_pi_mul_I 1]
    congr 1
    push_cast
    field_simp
  have hne : 𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ) ≠ 1 := by
    intro h
    rw [Function.Periodic.qParam, Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ((1 / (p : ℝ) : ℝ) : ℂ) = n := by
      apply mul_left_cancel₀ h2piI
      calc
        2 * Real.pi * Complex.I * ((1 / (p : ℝ) : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I * ((1 / (p : ℝ) : ℝ) : ℂ) / 1 := by rw [div_one]
        _ = n * (2 * Real.pi * Complex.I) := by simpa using hn
        _ = 2 * Real.pi * Complex.I * n := by ring
    have h2 : (1 : ℂ) = (p : ℂ) * n := by
      push_cast at h1
      field_simp at h1
      exact h1
    have h3 : (1 : ℤ) = (p : ℤ) * n := by exact_mod_cast h2
    have hdvd : (p : ℤ) ∣ 1 := ⟨n, h3⟩
    have : p ∣ 1 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd
    exact hp.not_dvd_one this
  have hmul := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ)
    (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ))) (X_sub_one_mul_cycGeom p)
  simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_one, eval₂_X_pow, hpow, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- The complex embedding `CycRing p →+* ℂ` sending `ζ̄ ↦ exp(2πi / p)`. -/
private noncomputable def cycToComplex {p : ℕ} (hp : p.Prime) : CycRing p →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ)) (eval_cycGeom_qParam hp)

private lemma cycToComplex_zeta {p : ℕ} (hp : p.Prime) :
    cycToComplex hp (cycZeta p) = 𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ) :=
  AdjoinRoot.lift_root (eval_cycGeom_qParam hp)

private lemma cycToComplex_zeta_pow {p : ℕ} (hp : p.Prime) (b : ℕ) :
    cycToComplex hp (cycZeta p ^ b) = 𝕢 1 (((b : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
  rw [map_pow, cycToComplex_zeta, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma eval_cycGeom_zmod_one (p : ℕ) :
    (cycGeom p).eval₂ (Int.castRingHom (ZMod p)) (1 : ZMod p) = 0 := by
  change Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) (1 : ZMod p)
      (∑ i ∈ Finset.range p, X ^ i) = 0
  rw [map_sum]
  simp

/-- The reduction homomorphism `CycRing p →+* ZMod p` sending `ζ̄ ↦ 1`. -/
private noncomputable def cycToZMod (p : ℕ) : CycRing p →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) (1 : ZMod p) (eval_cycGeom_zmod_one p)

private lemma cycToZMod_zeta (p : ℕ) : cycToZMod p (cycZeta p) = 1 :=
  AdjoinRoot.lift_root (eval_cycGeom_zmod_one p)

/-! ### Integral Laurent `q`-expansion of `j` and `qModularPoly p` -/

private lemma exists_jLaurentInt :
    ∃ J : LaurentSeries ℤ,
      HahnSeries.mapRingHom (Int.castRingHom ℂ) J = UpperHalfPlane.laurentQExpansion 1 j := by
  have hmem : UpperHalfPlane.laurentQExpansion 1 j ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) : LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS :=
    HahnSeries.mem_map_rangeS.mpr fun n ↦ by
      obtain ⟨m, hm⟩ := exists_laurentQExpansion_j_coeff_eq_intCast n
      exact ⟨m, hm.symm⟩
  exact hmem

/-- The integral Laurent `q`-expansion of `j` in `ℤ⸨q⸩`. -/
private noncomputable def jLaurentInt : LaurentSeries ℤ :=
  exists_jLaurentInt.choose

private lemma map_jLaurentInt_complex :
    HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt =
      UpperHalfPlane.laurentQExpansion 1 j :=
  exists_jLaurentInt.choose_spec

private lemma jLaurentInt_coeff_neg_one : jLaurentInt.coeff (-1) = 1 := by
  apply Int.cast_injective (α := ℂ)
  change (Int.castRingHom ℂ) (jLaurentInt.coeff (-1)) = 1
  rw [← HahnSeries.coeff_mapRingHom (Int.castRingHom ℂ), map_jLaurentInt_complex,
    laurentQExpansion_j_coeff_neg_one]

private lemma jLaurentInt_orderTop : jLaurentInt.orderTop = (-1 : ℤ) := by
  rw [← HahnSeries.orderTop_mapRingHom_of_injective jLaurentInt
      (f := Int.castRingHom ℂ) Int.cast_injective,
    map_jLaurentInt_complex, orderTop_laurentQExpansion_j]
  rfl

private lemma jLaurentInt_coeff_of_lt {n : ℤ} (hn : n < -1) : jLaurentInt.coeff n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [jLaurentInt_orderTop]
  exact WithTop.coe_lt_coe.mpr hn

/-- The Laurent `q`-expansion of `j` viewed over `CycRing p`. -/
private noncomputable def jLaurentCyc (p : ℕ) : LaurentSeries (CycRing p) :=
  HahnSeries.mapRingHom (Int.castRingHom (CycRing p)) jLaurentInt

/-- The Laurent `q`-expansion of `j` reduced modulo `p` in `(ZMod p)⸨q⸩`. -/
private noncomputable def jLaurentZMod (p : ℕ) : LaurentSeries (ZMod p) :=
  HahnSeries.mapRingHom (Int.castRingHom (ZMod p)) jLaurentInt

private lemma mapRingHom_rescale {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (u : Rˣ) (f : LaurentSeries R) :
    HahnSeries.mapRingHom φ (TauCeti.LaurentSeries.rescale u f) =
      TauCeti.LaurentSeries.rescale (Units.map φ.toMonoidHom u) (HahnSeries.mapRingHom φ f) := by
  ext n
  simp only [HahnSeries.coeff_mapRingHom, TauCeti.LaurentSeries.coeff_rescale, map_mul]
  congr 1
  rw [← map_zpow (Units.map φ.toMonoidHom) u n, Units.coe_map]
  rfl

/-- The formal `q^{1/p}`-expansion of `Φ_p(j(τ), Y)` in `(CycRing p)⸨t⸩[Y]`. -/
private noncomputable def qModularPoly (p : ℕ) (hp : p.Prime) :
    (LaurentSeries (CycRing p))[X] :=
  (X - C (LaurentSeries.expand (CycRing p) (pSqPNat hp) (jLaurentCyc p))) *
    ∏ b : Fin p,
      (X - C (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (b : ℕ)) (jLaurentCyc p)))

private lemma map_cycGalEnd_jLaurentCyc {p : ℕ} (hp : p.Prime) {r : ℕ}
    (hr1 : 1 ≤ r) (hrp : r < p) :
    HahnSeries.mapRingHom (cycGalEnd hp hr1 hrp) (jLaurentCyc p) = jLaurentCyc p := by
  rw [jLaurentCyc, ← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp,
    RingHom.ext_int ((cycGalEnd hp hr1 hrp).comp (Int.castRingHom (CycRing p)))
      (Int.castRingHom (CycRing p))]

private lemma map_cycGalEnd_qModularPoly {p : ℕ} (hp : p.Prime) {r : ℕ}
    (hr1 : 1 ≤ r) (hrp : r < p) :
    (qModularPoly p hp).map (HahnSeries.mapRingHom (cycGalEnd hp hr1 hrp)) =
      qModularPoly p hp := by
  let ψ := HahnSeries.mapRingHom (Γ := ℤ) (cycGalEnd hp hr1 hrp)
  rw [qModularPoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_prod]
  congr 1
  · congr 1
    rw [LaurentSeries.mapRingHom_expand, map_cycGalEnd_jLaurentCyc hp hr1 hrp]
  · calc
      ∏ b : Fin p,
          (X - C (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (b : ℕ))
            (jLaurentCyc p))).map ψ
        = ∏ b : Fin p,
            (X - C (TauCeti.LaurentSeries.rescale
              (cycZetaUnit hp ^ ((mulModEquiv hp hr1 hrp b : Fin p) : ℕ))
              (jLaurentCyc p))) := by
            refine Finset.prod_congr rfl fun b _ ↦ ?_
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            congr 2
            change ψ (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (b : ℕ)) (jLaurentCyc p)) = _
            rw [mapRingHom_rescale, map_cycGalEnd_jLaurentCyc hp hr1 hrp]
            congr 2
            apply Units.ext
            change cycGalEnd hp hr1 hrp (cycZeta p ^ (b : ℕ)) =
              cycZeta p ^ ((mulModEquiv hp hr1 hrp b : Fin p) : ℕ)
            rw [map_pow, cycGalEnd_zeta, ← pow_mul, val_mulModEquiv hp hr1 hrp, cycZeta_pow_mod]
      _ = ∏ j : Fin p,
            (X - C (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (j : ℕ))
              (jLaurentCyc p))) :=
            Fintype.prod_equiv (mulModEquiv hp hr1 hrp) _ _ fun _ ↦ rfl

/-- Every `Y`-coefficient of `qModularPoly p hp` is the image of an integral Laurent series
in `ℤ⸨t⸩`. -/
private lemma exists_int_laurent_coeff_qModularPoly {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ G : LaurentSeries ℤ,
      HahnSeries.mapRingHom (Int.castRingHom (CycRing p)) G = (qModularPoly p hp).coeff k := by
  have hmem : (qModularPoly p hp).coeff k ∈
      (HahnSeries.mapRingHom (Int.castRingHom (CycRing p)) :
        LaurentSeries ℤ →+* LaurentSeries (CycRing p)).rangeS := by
    rw [HahnSeries.mem_map_rangeS]
    intro m
    refine exists_intCast_of_forall_cycGalEnd hp fun r hr1 hrp ↦ ?_
    have hcoeff := congrArg (fun P ↦ (P.coeff k).coeff m) (map_cycGalEnd_qModularPoly hp hr1 hrp)
    simpa only [Polynomial.coeff_map, HahnSeries.coeff_mapRingHom] using hcoeff
  exact hmem

/-! ### Connecting `laurentQExpansion p` of the coefficients of `cyclicIsogenyPolynomial` -/

private lemma coeff_X_sub_C_mul {R : Type*} [CommRing R] (a : R) (Q : R[X]) (k : ℕ) :
    ((X - C a) * Q).coeff k =
      match k with
      | 0 => -(a * Q.coeff 0)
      | k' + 1 => Q.coeff k' - a * Q.coeff (k' + 1) := by
  cases k with
  | zero => simp [sub_mul]
  | succ k' => simp [sub_mul, coeff_X_mul]

/-- General induction computing `MeromorphicAt` and `laurentQExpansion` for each coefficient of
a finite product `∏ i ∈ s, (X - C (F i τ))`. -/
private lemma meromorphicAt_and_laurentQExpansion_coeff_prod_X_sub_C
    {ι : Type*} {h : ℝ} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) :
    ∀ k : ℕ,
      MeromorphicAt (cuspFunction h fun τ ↦
        (∏ i ∈ s, (X - C (F i τ))).coeff k) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion h
        (fun τ ↦ (∏ i ∈ s, (X - C (F i τ))).coeff k) =
        (∏ i ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (F i)))).coeff k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    split_ifs with hk
    · exact ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 1, by simp⟩
    · exact ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 0, by simp⟩
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, MeromorphicAt (cuspFunction h (F j)) 0 :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hFi : MeromorphicAt (cuspFunction h (F i)) 0 := hF i (Finset.mem_insert_self i s)
    intro k
    simp only [Finset.prod_insert hi]
    cases k with
    | zero =>
      have hfun : (fun τ ↦ ((X - C (F i τ)) * ∏ j ∈ s, (X - C (F j τ))).coeff 0) =
          -(F i * fun τ ↦ (∏ j ∈ s, (X - C (F j τ))).coeff 0) := by
        funext τ
        exact coeff_X_sub_C_mul (F i τ) (∏ j ∈ s, (X - C (F j τ))) 0
      have h0 := ih hs 0
      rw [hfun]
      refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_neg
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hFi h0.1), ?_⟩
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_neg
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hFi h0.1),
        TauCeti.UpperHalfPlane.laurentQExpansion_mul hFi h0.1, h0.2]
      exact (coeff_X_sub_C_mul (TauCeti.UpperHalfPlane.laurentQExpansion h (F i))
        (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (F j)))) 0).symm
    | succ k' =>
      have hfun : (fun τ ↦ ((X - C (F i τ)) * ∏ j ∈ s, (X - C (F j τ))).coeff (k' + 1)) =
          (fun τ ↦ (∏ j ∈ s, (X - C (F j τ))).coeff k') -
            (F i * fun τ ↦ (∏ j ∈ s, (X - C (F j τ))).coeff (k' + 1)) := by
        funext τ
        simpa using coeff_X_sub_C_mul (F i τ) (∏ j ∈ s, (X - C (F j τ))) (k' + 1)
      have hk' := ih hs k'
      have hk1 := ih hs (k' + 1)
      rw [hfun]
      refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hk'.1
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hFi hk1.1), ?_⟩
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub hk'.1
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hFi hk1.1),
        TauCeti.UpperHalfPlane.laurentQExpansion_mul hFi hk1.1, hk'.2, hk1.2]
      exact (coeff_X_sub_C_mul (TauCeti.UpperHalfPlane.laurentQExpansion h (F i))
        (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (F j)))) (k' + 1)).symm

private lemma map_cycToComplex_jLaurentCyc {p : ℕ} (hp : p.Prime) :
    HahnSeries.mapRingHom (cycToComplex hp) (jLaurentCyc p) =
      UpperHalfPlane.laurentQExpansion 1 j := by
  rw [jLaurentCyc, ← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp,
    RingHom.ext_int ((cycToComplex hp).comp (Int.castRingHom (CycRing p))) (Int.castRingHom ℂ),
    map_jLaurentInt_complex]

private lemma laurentQExpansion_j_matInfty {p : ℕ} [NeZero p] (hp : p.Prime) :
    TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ j (toGLReal (NeZero.ne (p : ℤ)) (matInfty p) • τ)) =
      HahnSeries.mapRingHom (cycToComplex hp)
        (LaurentSeries.expand (CycRing p) (pSqPNat hp) (jLaurentCyc p)) := by
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h := TauCeti.UpperHalfPlane.laurentQExpansion_comp_toGLReal_smul hpos
    (matInfty_mem_reps hp) periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j
  have h1 : (((matInfty p).val 0 0).natAbs ^ 2).toPNat' = pSqPNat hp := by
    apply Subtype.ext
    change ((p ^ 2).toPNat' : ℕ) = p ^ 2
    exact PNat.toPNat'_coe (pow_pos hp.pos 2)
  have h2 : Units.mk0
      (𝕢 1 ((((matInfty p).val 0 1 : ℝ) / ((matInfty p).val 1 1 : ℝ) : ℝ) : ℂ))
      (Function.Periodic.qParam_ne_zero _) = 1 := by
    apply Units.ext
    change 𝕢 1 (((((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) : ℝ) : ℂ)) = 1
    simp [Function.Periodic.qParam]
  rw [LaurentSeries.mapRingHom_expand, map_cycToComplex_jLaurentCyc hp]
  rw [h1, h2, map_one, AlgEquiv.one_apply] at h
  simpa using h

private lemma laurentQExpansion_j_matShift {p : ℕ} [NeZero p] (hp : p.Prime) (b : Fin p) :
    TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ j (toGLReal (NeZero.ne (p : ℤ)) (matShift p b) • τ)) =
      HahnSeries.mapRingHom (cycToComplex hp)
        (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (b : ℕ)) (jLaurentCyc p)) := by
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h := TauCeti.UpperHalfPlane.laurentQExpansion_comp_toGLReal_smul hpos
    (matShift_mem_reps b) periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j
  have h1 : (((matShift p b).val 0 0).natAbs ^ 2).toPNat' = 1 := by
    apply Subtype.ext
    change ((1 : ℕ).toPNat' : ℕ) = 1
    exact PNat.toPNat'_coe one_pos
  have h2 : Units.mk0
      (𝕢 1 ((((matShift p b).val 0 1 : ℝ) / ((matShift p b).val 1 1 : ℝ) : ℝ) : ℂ))
      (Function.Periodic.qParam_ne_zero _) =
      Units.map (cycToComplex hp).toMonoidHom (cycZetaUnit hp ^ (b : ℕ)) := by
    apply Units.ext
    change 𝕢 1 (((((b : ℤ) : ℝ) / ((p : ℤ) : ℝ) : ℝ) : ℂ)) =
      cycToComplex hp (cycZeta p ^ (b : ℕ))
    rw [cycToComplex_zeta_pow hp]
    push_cast
    rfl
  rw [mapRingHom_rescale, map_cycToComplex_jLaurentCyc hp, ← h2]
  rw [h1, LaurentSeries.expand_one, AlgHom.id_apply] at h
  simpa using h

private lemma meromorphicAt_and_laurentQExpansion_p_coeff_cyclicIsogenyPolynomial
    {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) :
    MeromorphicAt (cuspFunction p fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion p
        (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
        HahnSeries.mapRingHom (cycToComplex hp) ((qModularPoly p hp).coeff k) := by
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hF : ∀ A ∈ primitiveReps (p : ℤ),
      MeromorphicAt (cuspFunction p fun τ ↦ j (toGLReal (NeZero.ne (p : ℤ)) A • τ)) 0 :=
    fun A hA ↦ TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_comp_toGLReal_smul hpos
      (mem_primitiveReps.mp hA).1 periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j
  have hmain := meromorphicAt_and_laurentQExpansion_coeff_prod_X_sub_C
    (h := (p : ℝ)) (primitiveReps (p : ℤ))
    (fun A τ ↦ j (toGLReal (NeZero.ne (p : ℤ)) A • τ)) hF k
  refine ⟨hmain.1, ?_⟩
  rw [show (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
      (fun τ ↦ (∏ A ∈ primitiveReps (p : ℤ),
        (X - C (j (toGLReal (NeZero.ne (p : ℤ)) A • τ)))).coeff k) from rfl, hmain.2]
  rw [← Polynomial.coeff_map]
  refine congrArg (fun P : (LaurentSeries ℂ)[X] ↦ P.coeff k) ?_
  rw [primitiveReps_prime_eq hp, Finset.prod_insert (matInfty_notMem_image_matShift hp),
    Finset.prod_image (fun _ _ _ _ h ↦ matShift_injective p h),
    qModularPoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_prod, laurentQExpansion_j_matInfty hp]
  refine congrArg (fun R : (LaurentSeries ℂ)[X] ↦
    (X - C (HahnSeries.mapRingHom (cycToComplex hp)
      (LaurentSeries.expand (CycRing p) (pSqPNat hp) (jLaurentCyc p)))) * R) ?_
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, laurentQExpansion_j_matShift hp b]

private lemma meromorphicAt_one_coeff_cyclicIsogenyPolynomial
    {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) :
    MeromorphicAt (cuspFunction 1 fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) 0 := by
  have hper : Function.Periodic
      ((fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) ∘ ofComplex) 1 := by
    refine TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ ?_
    rw [← modular_T_smul, cyclicIsogenyPolynomial_smul j_smul_SL2Z]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_pnat_mul one_pos hper
    (mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k) (pPNat hp)
    (by simpa [pPNat] using
      (meromorphicAt_and_laurentQExpansion_p_coeff_cyclicIsogenyPolynomial hp k).1)

private lemma laurentQExpansion_p_eq_expand_one_coeff_cyclicIsogenyPolynomial
    {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) :
    TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
      LaurentSeries.expand ℂ (pPNat hp)
        (TauCeti.UpperHalfPlane.laurentQExpansion 1
          fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) := by
  have hper : Function.Periodic
      ((fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) ∘ ofComplex) 1 := by
    refine TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ ?_
    rw [← modular_T_smul, cyclicIsogenyPolynomial_smul j_smul_SL2Z]
  simpa [pPNat] using TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hper
    (meromorphicAt_one_coeff_cyclicIsogenyPolynomial hp k) (pPNat hp)

/-- Each coefficient `τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k` is a polynomial in `j(τ)`
with rational integer coefficients `ℤ`. -/
lemma exists_int_poly_coeff_cyclicIsogenyPolynomial
    {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) :
    ∃ P : ℤ[X], ∀ τ : ℍ, aeval (j τ) P = (cyclicIsogenyPolynomial p j τ).coeff k := by
  obtain ⟨G, hG⟩ := exists_int_laurent_coeff_qModularPoly hp k
  have hG_complex : TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
      HahnSeries.mapRingHom (Int.castRingHom ℂ) G := by
    rw [(meromorphicAt_and_laurentQExpansion_p_coeff_cyclicIsogenyPolynomial hp k).2, ← hG,
      ← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp,
      RingHom.ext_int ((cycToComplex hp).comp (Int.castRingHom (CycRing p))) (Int.castRingHom ℂ)]
  refine exists_aeval_j_eq (R := ℤ)
    (mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k)
    (fun γ τ ↦ by rw [cyclicIsogenyPolynomial_smul j_smul_SL2Z])
    (meromorphicAt_one_coeff_cyclicIsogenyPolynomial hp k) fun m _ ↦ ?_
  refine ⟨G.coeff ((pPNat hp : ℤ) * m), ?_⟩
  have hcoeff := congrArg (fun S ↦ S.coeff ((pPNat hp : ℤ) * m))
    ((laurentQExpansion_p_eq_expand_one_coeff_cyclicIsogenyPolynomial hp k).symm.trans hG_complex)
  rw [LaurentSeries.coeff_expand_mul, HahnSeries.coeff_mapRingHom] at hcoeff
  exact hcoeff.symm

/-! ### Construction of `modularPoly p : (ℤ[X])[X]` -/

/-- The `k`-th coefficient in `ℤ[X]` of `modularPoly p` (for prime `p`). -/
noncomputable def modularPolyCoeff {p : ℕ} (hp : p.Prime) (k : ℕ) : ℤ[X] :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  (exists_int_poly_coeff_cyclicIsogenyPolynomial hp k).choose

private lemma aeval_j_modularPolyCoeff {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) (τ : ℍ) :
    aeval (j τ) (modularPolyCoeff hp k) = (cyclicIsogenyPolynomial p j τ).coeff k := by
  unfold modularPolyCoeff
  exact (exists_int_poly_coeff_cyclicIsogenyPolynomial (p := p) hp k).choose_spec τ

private lemma modularPolyCoeff_top {p : ℕ} (hp : p.Prime) :
    modularPolyCoeff hp (p + 1) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply aeval_j_injective (R := ℤ) Int.cast_injective
  funext τ
  dsimp only
  rw [aeval_j_modularPolyCoeff hp (p + 1) τ, map_one]
  have hdeg : (cyclicIsogenyPolynomial p j τ).natDegree = p + 1 := by
    rw [natDegree_cyclicIsogenyPolynomial, card_primitiveReps_prime hp]
  rw [← hdeg, ← leadingCoeff, (monic_cyclicIsogenyPolynomial j τ).leadingCoeff]

private lemma modularPolyCoeff_eq_zero_of_gt {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : p + 1 < k) :
    modularPolyCoeff hp k = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply aeval_j_injective (R := ℤ) Int.cast_injective
  funext τ
  dsimp only
  rw [aeval_j_modularPolyCoeff hp k τ, map_zero]
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_cyclicIsogenyPolynomial, card_primitiveReps_prime hp]
  exact hk

/-- **The classical bivariate modular polynomial `Φ_p(X, Y) ∈ ℤ[X][Y]`** for a prime `p`.
The inner variable `X` represents `j(τ)` and the outer variable `Y` represents `j(τ')`,
so specializing `X ↦ j(τ)` recovers `∏ A ∈ primitiveReps p, (Y - j(A • τ))`.
(For non-prime `p`, the definition takes the junk value `0`.) -/
noncomputable def modularPoly (p : ℕ) : (ℤ[X])[X] :=
  if hp : p.Prime then
    ∑ k ∈ Finset.range (p + 2), Polynomial.C (modularPolyCoeff hp k) * Polynomial.X ^ k
  else 0

/-- Evaluation of the modular polynomial `Φ_p(X, Y)` at `(x, y)` in any commutative ring `R`:
inner variable `X ↦ x`, outer variable `Y ↦ y`. -/
noncomputable def evalModularPolyRing (p : ℕ) {R : Type*} [CommRing R] (x y : R) : R :=
  (modularPoly p).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y

/-- Complex evaluation of `Φ_p(X, Y)` at `(x, y) ∈ ℂ × ℂ`. -/
noncomputable abbrev evalModularPoly (p : ℕ) (x y : ℂ) : ℂ :=
  evalModularPolyRing p x y

/-- Ring homomorphisms commute with evaluating `modularPoly p`. -/
theorem map_evalModularPolyRing {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : ℕ) (x y : R) :
    f (evalModularPolyRing p x y) = evalModularPolyRing p (f x) (f y) := by
  rw [evalModularPolyRing, evalModularPolyRing, Polynomial.hom_eval₂]
  congr 1
  ext
  · simp
  · simp

private lemma coeff_modularPoly {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (modularPoly p).coeff k = modularPolyCoeff hp k := by
  rw [modularPoly, dite_eq_left hp]
  change Polynomial.lcoeff ℤ[X] k
      (∑ i ∈ Finset.range (p + 2), C (modularPolyCoeff hp i) * X ^ i) = modularPolyCoeff hp k
  rw [map_sum]
  by_cases hk : k < p + 2
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      change (C (modularPolyCoeff hp i) * X ^ i).coeff k = 0
      simp [hik.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · rw [modularPolyCoeff_eq_zero_of_gt hp (by omega)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    change (C (modularPolyCoeff hp i) * X ^ i).coeff k = 0
    simp [show k ≠ i by omega]

/-- **`modularPoly p` has `Y`-degree `p + 1`.** -/
theorem natDegree_modularPoly {p : ℕ} (hp : p.Prime) :
    (modularPoly p).natDegree = p + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_modularPoly hp k, modularPolyCoeff_eq_zero_of_gt hp hk]
  · rw [coeff_modularPoly hp (p + 1), modularPolyCoeff_top hp]
    exact one_ne_zero

/-- **`modularPoly p` is monic in `Y`.** -/
theorem monic_modularPoly {p : ℕ} (hp : p.Prime) : (modularPoly p).Monic := by
  rw [Monic, leadingCoeff, natDegree_modularPoly hp, coeff_modularPoly hp (p + 1),
    modularPolyCoeff_top hp]

/-- **Evaluation at `j(τ)`**: specializing the inner variable `X` of `modularPoly p` to `j τ`
equals TauCeti's `cyclicIsogenyPolynomial p j τ`. -/
theorem modularPoly_map_eval_j {p : ℕ} [NeZero p] (hp : p.Prime) (τ : ℍ) :
    (modularPoly p).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) =
      cyclicIsogenyPolynomial p j τ := by
  ext k
  rw [Polynomial.coeff_map, coeff_modularPoly hp k]
  simpa [aeval_def] using aeval_j_modularPolyCoeff hp k τ

/-- Evaluating `modularPoly p` at `(j τ, y)` equals `(cyclicIsogenyPolynomial p j τ).eval y`. -/
theorem evalModularPoly_j {p : ℕ} [NeZero p] (hp : p.Prime) (τ : ℍ) (y : ℂ) :
    evalModularPoly p (j τ) y = (cyclicIsogenyPolynomial p j τ).eval y := by
  rw [evalModularPoly, evalModularPolyRing, ← eval_map, modularPoly_map_eval_j hp τ]

/-- **Root characterization of `Φ_p(j(τ), j(τ')) = 0`**: it vanishes if and only if
`j(τ') = j(A • τ)` for some primitive upper-triangular representative `A` of determinant `p`. -/
theorem modularPoly_eval_eq_zero_iff {p : ℕ} (hp : p.Prime) (τ τ' : ℍ) :
    evalModularPoly p (j τ) (j τ') = 0 ↔
      ∃ A ∈ primitiveReps (p : ℤ),
        j τ' = j (toGLReal (Nat.cast_ne_zero.mpr hp.ne_zero) A • τ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [evalModularPoly_j hp τ (j τ'), cyclicIsogenyPolynomial_def, eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero]

/-- For every integral `2 × 2` matrix `A` of prime determinant `p` and every `τ : ℍ`,
`Φ_p(j(τ), j(A • τ)) = 0`. -/
theorem modularPoly_eval_j_toGLReal_smul {p : ℕ} (hp : p.Prime)
    (A : FixedDetMatrix (Fin 2) ℤ p) (τ : ℍ) :
    evalModularPoly p (j τ)
      (j (toGLReal (Nat.cast_ne_zero.mpr hp.ne_zero) A • τ)) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [evalModularPoly_j hp τ]
  exact isRoot_cyclicIsogenyPolynomial j_smul_SL2Z (isPrimitive_of_det_prime hp A) τ

/-- For every prime `p` and `τ : ℍ`, `Φ_p(j(τ), j(p τ)) = 0`. -/
theorem modularPoly_eval_j_scaleGL {p : ℕ} [NeZero p] (hp : p.Prime) (τ : ℍ) :
    evalModularPoly p (j τ) (j (scaleGL p • τ)) = 0 := by
  rw [evalModularPoly_j hp τ]
  exact isRoot_cyclicIsogenyPolynomial_scaleGL_smul j_smul_SL2Z τ

/-! ### Exact `q^{1/p}`-expansion identity in `(CycRing p)⸨t⸩[Y]` -/

/-- The `Y`-coefficients of `modularPoly p` evaluated at `expand p jLaurentCyc` match
`qModularPoly p hp` identically in `(CycRing p)⸨t⸩[Y]`. -/
private lemma modularPoly_map_eval_jLaurentCyc {p : ℕ} (hp : p.Prime) :
    (modularPoly p).map
      (Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom (CycRing p)))
        (LaurentSeries.expand (CycRing p) (pPNat hp) (jLaurentCyc p))) =
      qModularPoly p hp := by
  have : NeZero p := ⟨hp.ne_zero⟩
  ext k
  rw [Polynomial.coeff_map, coeff_modularPoly hp k, Polynomial.coe_eval₂RingHom]
  obtain ⟨G, hG⟩ := exists_int_laurent_coeff_qModularPoly hp k
  have h1 : TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
      HahnSeries.mapRingHom (Int.castRingHom ℂ) G := by
    rw [(meromorphicAt_and_laurentQExpansion_p_coeff_cyclicIsogenyPolynomial hp k).2, ← hG,
      ← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp,
      RingHom.ext_int ((cycToComplex hp).comp (Int.castRingHom (CycRing p))) (Int.castRingHom ℂ)]
  have h2 : TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
      HahnSeries.mapRingHom (Int.castRingHom ℂ)
        ((modularPolyCoeff hp k).eval₂ HahnSeries.C
          (LaurentSeries.expand ℤ (pPNat hp) jLaurentInt)) := by
    rw [laurentQExpansion_p_eq_expand_one_coeff_cyclicIsogenyPolynomial hp k]
    have hfun : (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
        fun τ ↦ aeval (j τ) (modularPolyCoeff hp k) :=
      funext fun τ ↦ (aeval_j_modularPolyCoeff hp k τ).symm
    rw [hfun, Polynomial.laurentQExpansion_aeval_j, ← map_jLaurentInt_complex]
    change (LaurentSeries.expand ℂ (pPNat hp)).toRingHom
        ((modularPolyCoeff hp k).eval₂ (HahnSeries.C.comp (algebraMap ℤ ℂ))
          (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt)) =
      HahnSeries.mapRingHom (Int.castRingHom ℂ)
        ((modularPolyCoeff hp k).eval₂ HahnSeries.C
          (LaurentSeries.expand ℤ (pPNat hp) jLaurentInt))
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, LaurentSeries.mapRingHom_expand]
    congr 1
    exact RingHom.ext_int _ _
  have hG_eq : G = (modularPolyCoeff hp k).eval₂ HahnSeries.C
      (LaurentSeries.expand ℤ (pPNat hp) jLaurentInt) :=
    HahnSeries.mapRingHom_injective Int.cast_injective (h1.symm.trans h2)
  rw [← hG, hG_eq, Polynomial.hom_eval₂, LaurentSeries.mapRingHom_expand, jLaurentCyc]
  rw [RingHom.ext_int (HahnSeries.C.comp (Int.castRingHom (CycRing p)))
    ((HahnSeries.mapRingHom (Int.castRingHom (CycRing p))).comp (HahnSeries.C (Γ := ℤ)))]

/-! ### Exact `X`-degrees and leading coefficient of `modularPoly p` -/

private lemma orderTop_coeff_prod_rescale {p : ℕ} (hp : p.Prime) (s : Finset (Fin p)) :
    ∀ k : ℕ,
      ((-((s.card - k : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        ((∏ b ∈ s, (X - C (TauCeti.LaurentSeries.rescale
          (Units.map (cycToComplex hp).toMonoidHom (cycZetaUnit hp ^ (b : ℕ)))
          (UpperHalfPlane.laurentQExpansion 1 j)))).coeff k).orderTop := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.card_empty, Nat.zero_sub, Nat.cast_zero, neg_zero, Finset.prod_empty,
      coeff_one]
    split_ifs <;> simp
  | insert b s hb ih =>
    intro k
    rw [Finset.card_insert_of_notMem hb, Finset.prod_insert hb]
    set r : LaurentSeries ℂ := TauCeti.LaurentSeries.rescale
      (Units.map (cycToComplex hp).toMonoidHom (cycZetaUnit hp ^ (b : ℕ)))
      (UpperHalfPlane.laurentQExpansion 1 j)
    set Q : (LaurentSeries ℂ)[X] := ∏ c ∈ s, (X - C (TauCeti.LaurentSeries.rescale
      (Units.map (cycToComplex hp).toMonoidHom (cycZetaUnit hp ^ (c : ℕ)))
      (UpperHalfPlane.laurentQExpansion 1 j)))
    have hr : r.orderTop = (-1 : ℤ) := by
      rw [TauCeti.LaurentSeries.orderTop_rescale, orderTop_laurentQExpansion_j]
      rfl
    cases k with
    | zero =>
      simp only [Nat.sub_zero, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub,
        HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, hr]
      have h0 := ih 0
      simp only [Nat.sub_zero] at h0
      calc
        ((-(s.card + 1 : ℕ) : ℤ) : WithTop ℤ)
          = ((-1 : ℤ) : WithTop ℤ) + ((-(s.card : ℤ) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]
              congr 1
              omega
        _ ≤ ((-1 : ℤ) : WithTop ℤ) + (Q.coeff 0).orderTop := add_le_add_right h0 _
    | succ k' =>
      rw [Nat.succ_sub_succ_eq_sub]
      simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
      refine le_min (ih k') ?_
      by_cases hk : k' < s.card
      · rw [HahnSeries.orderTop_mul, hr]
        have h1 := ih (k' + 1)
        have hnat : s.card - k' = 1 + (s.card - (k' + 1)) := by omega
        have hle : ((-(s.card - k' : ℕ) : ℤ) : WithTop ℤ) =
            ((-1 : ℤ) : WithTop ℤ) + ((-(s.card - (k' + 1) : ℕ) : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, hnat]
          congr 1
          push_cast
          ring
        rw [hle]
        exact add_le_add_right h1 _
      · have hQ0 : Q.coeff (k' + 1) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [natDegree_finsetProd_X_sub_C_eq_card]
          omega
        rw [hQ0, mul_zero, HahnSeries.orderTop_zero]
        exact le_top

private lemma orderTop_prod_laurent {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ) :
    (∏ i ∈ s, f i).orderTop = ∑ i ∈ s, (f i).orderTop := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, HahnSeries.orderTop_mul, ih]

/-- Every coefficient `((modularPoly p).coeff k)` for `k ≥ 1` has `X`-degree at most `p`. -/
theorem natDegree_coeff_modularPoly_le {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    ((modularPoly p).coeff k).natDegree ≤ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [coeff_modularPoly hp k]
  set P := modularPolyCoeff hp k
  rcases eq_or_ne P 0 with hP0 | hPne
  · simp [hP0]
  have hfun : (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) = fun τ ↦ aeval (j τ) P :=
    funext fun τ ↦ (aeval_j_modularPolyCoeff hp k τ).symm
  have hLo : (UpperHalfPlane.laurentQExpansion 1 j).orderTop < 0 := by
    rw [orderTop_laurentQExpansion_j]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hPmap : P.map (algebraMap ℤ ℂ) ≠ 0 := by
    intro h
    exact hPne (Polynomial.map_injective _ Int.cast_injective (by simpa using h))
  have hP_ord : (TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k)).orderTop =
      ((-((p * P.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [laurentQExpansion_p_eq_expand_one_coeff_cyclicIsogenyPolynomial hp k, hfun,
      Polynomial.laurentQExpansion_aeval_j, ← eval₂_map, LaurentSeries.orderTop_expand,
      TauCeti.LaurentSeries.orderTop_eval₂_C hLo hPmap,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, orderTop_laurentQExpansion_j,
      show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl]
    simp only [pPNat, PNat.mk_coe, ← WithTop.coe_nsmul, smul_neg, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  set rInfty : LaurentSeries ℂ :=
    LaurentSeries.expand ℂ (pSqPNat hp) (UpperHalfPlane.laurentQExpansion 1 j)
  set Q : (LaurentSeries ℂ)[X] := ∏ b : Fin p, (X - C (TauCeti.LaurentSeries.rescale
    (Units.map (cycToComplex hp).toMonoidHom (cycZetaUnit hp ^ (b : ℕ)))
    (UpperHalfPlane.laurentQExpansion 1 j)))
  have hF_eq : TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) = ((X - C rInfty) * Q).coeff k := by
    rw [(meromorphicAt_and_laurentQExpansion_p_coeff_cyclicIsogenyPolynomial hp k).2,
      ← Polynomial.coeff_map]
    refine congrArg (fun R : (LaurentSeries ℂ)[X] ↦ R.coeff k) ?_
    rw [qModularPoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, LaurentSeries.mapRingHom_expand, map_cycToComplex_jLaurentCyc hp]
    refine congrArg ((X - C rInfty) * ·) ?_
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mapRingHom_rescale,
      map_cycToComplex_jLaurentCyc hp]
  have hrInfty : rInfty.orderTop = ((-(p ^ 2 : ℕ) : ℤ) : WithTop ℤ) := by
    rw [LaurentSeries.orderTop_expand, orderTop_laurentQExpansion_j,
      show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_nsmul]
    congr 1
    simp [pSqPNat]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hbound : ((-((p ^ 2 + (p - (k' + 1)) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (((X - C rInfty) * Q).coeff (k' + 1)).orderTop := by
    rw [coeff_X_sub_C_mul]
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
    refine le_min ?_ ?_
    · refine le_trans ?_ (orderTop_coeff_prod_rescale hp Finset.univ k')
      rw [Finset.card_univ, Fintype.card_fin, WithTop.coe_le_coe]
      have h1 : p - k' ≤ p := Nat.sub_le p k'
      have h2 : p ≤ p ^ 2 := by nlinarith [hp.two_le]
      have hnat : p - k' ≤ p ^ 2 + (p - (k' + 1)) := by omega
      have hz : ((p - k' : ℕ) : ℤ) ≤ ((p ^ 2 + (p - (k' + 1)) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      linarith
    · rw [HahnSeries.orderTop_mul, hrInfty]
      have hQ1 := orderTop_coeff_prod_rescale hp Finset.univ (k' + 1)
      rw [Finset.card_univ, Fintype.card_fin] at hQ1
      calc
        ((-((p ^ 2 + (p - (k' + 1)) : ℕ) : ℤ) : ℤ) : WithTop ℤ)
          = ((-(p ^ 2 : ℕ) : ℤ) : WithTop ℤ) + ((-(p - (k' + 1) : ℕ) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]
              congr 1
              omega
        _ ≤ ((-(p ^ 2 : ℕ) : ℤ) : WithTop ℤ) + (Q.coeff (k' + 1)).orderTop :=
              add_le_add_right hQ1 _
  rw [← hF_eq, hP_ord] at hbound
  have hint : -((p ^ 2 + (p - (k' + 1)) : ℕ) : ℤ) ≤ -((p * P.natDegree : ℕ) : ℤ) :=
    WithTop.coe_le_coe.mp hbound
  have hnat : p * P.natDegree ≤ p ^ 2 + (p - (k' + 1)) := by omega
  have hlt : p * P.natDegree < p * (p + 1) := by
    have := hp.pos
    nlinarith [Nat.sub_lt hp.pos (Nat.succ_pos k')]
  have : P.natDegree < p + 1 := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Product of `(-ζ^{-b})` over `b : Fin p` equals `-1` for any prime `p`. -/
private lemma prod_neg_zeta_inv_pow {p : ℕ} (hp : p.Prime) :
    ∏ b : Fin p, -(𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ))⁻¹ ^ (b : ℕ) = -1 := by
  let ζ : ℂ := 𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ)
  have hprim : IsPrimitiveRoot ζ⁻¹ p := by
    have hζ_prim : IsPrimitiveRoot ζ p := by
      have harg : ζ = Complex.exp (2 * Real.pi * Complex.I / p) := by
        simp only [ζ, Function.Periodic.qParam]
        congr 1
        push_cast
        ring
      rw [harg]
      exact Complex.isPrimitiveRoot_exp p hp.ne_zero
    exact hζ_prim.inv
  have hpoly : (X : ℂ[X]) ^ p - 1 = ∏ b : Fin p, (X - C (ζ⁻¹ ^ (b : ℕ))) := by
    set A : ℂ[X] := X ^ p - 1
    set B : ℂ[X] := ∏ b : Fin p, (X - C (ζ⁻¹ ^ (b : ℕ)))
    have hA_deg : A.natDegree = p := by
      simpa [A] using (natDegree_X_pow_sub_C (n := p) (a := (1 : ℂ)))
    have hA_mon : A.Monic := monic_X_pow_sub_C 1 hp.ne_zero
    have hB_deg : B.natDegree = p := by
      rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hB_mon : B.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    apply sub_eq_zero.mp
    by_contra hne
    let S : Finset ℂ := Finset.univ.image (fun b : Fin p ↦ ζ⁻¹ ^ (b : ℕ))
    have hinj : Function.Injective (fun b : Fin p ↦ ζ⁻¹ ^ (b : ℕ)) := fun b₁ b₂ h ↦
      Fin.ext (hprim.pow_inj b₁.isLt b₂.isLt h)
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : S.val ≤ (A - B).roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨b, -, rfl⟩ := hz
      rw [mem_roots hne, IsRoot, eval_sub, sub_eq_zero]
      have hA0 : A.eval (ζ⁻¹ ^ (b : ℕ)) = 0 := by
        rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul,
          hprim.pow_eq_one, one_pow, sub_self]
      have hB0 : B.eval (ζ⁻¹ ^ (b : ℕ)) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
      rw [hA0, hB0]
    have hcard_le : p ≤ (A - B).natDegree :=
      hScard ▸ (Multiset.card_le_card hsub).trans (card_roots' (A - B))
    have hdeg_lt : (A - B).natDegree < p := by
      have hle : (A - B).natDegree ≤ p := by
        simpa using natDegree_sub_le_of_le hA_deg.le hB_deg.le
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hlc : (A - B).coeff p = 0 := by
        rw [coeff_sub, show A.coeff p = 1 from hA_deg ▸ hA_mon.leadingCoeff,
          show B.coeff p = 1 from hB_deg ▸ hB_mon.leadingCoeff, sub_self]
      have hlc_ne : (A - B).coeff p ≠ 0 := by
        rw [← heq]
        exact leadingCoeff_ne_zero.mpr hne
      exact hlc_ne hlc
    omega
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp only [eval_sub, eval_pow, eval_X, eval_one, zero_pow hp.ne_zero, zero_sub,
    eval_prod, eval_C] at hev
  exact hev.symm

/-- The constant `Y`-coefficient `((modularPoly p).coeff 0)` is monic of degree `p + 1` in `X`. -/
private lemma monic_and_natDegree_coeff_zero_modularPoly {p : ℕ} (hp : p.Prime) :
    ((modularPoly p).coeff 0).Monic ∧ ((modularPoly p).coeff 0).natDegree = p + 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set P := modularPolyCoeff hp 0
  rw [coeff_modularPoly hp 0]
  set rInfty : LaurentSeries ℂ :=
    LaurentSeries.expand ℂ (pSqPNat hp) (UpperHalfPlane.laurentQExpansion 1 j)
  set rShift : Fin p → LaurentSeries ℂ := fun b ↦
    TauCeti.LaurentSeries.rescale
      (Units.map (cycToComplex hp).toMonoidHom (cycZetaUnit hp ^ (b : ℕ)))
      (UpperHalfPlane.laurentQExpansion 1 j)
  have hF0 : TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff 0) =
      (-rInfty) * ∏ b : Fin p, (-rShift b) := by
    rw [(meromorphicAt_and_laurentQExpansion_p_coeff_cyclicIsogenyPolynomial hp 0).2,
      ← Polynomial.coeff_map, qModularPoly, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod]
    have hprod_coeff0 : ∀ (s : Finset (Fin p)) (g : Fin p → LaurentSeries ℂ),
        (∏ b ∈ s, (X - C (g b))).coeff 0 = ∏ b ∈ s, (-g b) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih =>
        rw [Finset.prod_insert hb, Finset.prod_insert hb, mul_coeff_zero, ih]
        simp
    rw [mul_coeff_zero]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, LaurentSeries.mapRingHom_expand,
      map_cycToComplex_jLaurentCyc hp]
    congr 1
    have hmap : ∏ b : Fin p,
        (X - C (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (b : ℕ)) (jLaurentCyc p))).map
          (HahnSeries.mapRingHom (cycToComplex hp)) =
        ∏ b : Fin p, (X - C (rShift b)) := by
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mapRingHom_rescale,
        map_cycToComplex_jLaurentCyc hp]
    rw [hmap, hprod_coeff0 Finset.univ rShift]
  have hord_F0 : (TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff 0)).orderTop =
      ((-((p * (p + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hF0, HahnSeries.orderTop_mul, HahnSeries.orderTop_neg, orderTop_prod_laurent]
    have h1 : rInfty.orderTop = ((-(p ^ 2 : ℕ) : ℤ) : WithTop ℤ) := by
      rw [LaurentSeries.orderTop_expand, orderTop_laurentQExpansion_j,
        show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_nsmul]
      simp only [pSqPNat, PNat.mk_coe, smul_neg, nsmul_eq_mul, mul_one]
    have h2 : ∀ b : Fin p, (-rShift b).orderTop = ((-1 : ℤ) : WithTop ℤ) := fun b ↦ by
      rw [HahnSeries.orderTop_neg, TauCeti.LaurentSeries.orderTop_rescale,
        orderTop_laurentQExpansion_j]
      rfl
    rw [h1, Finset.sum_congr rfl fun b _ ↦ h2 b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← WithTop.coe_nsmul, ← WithTop.coe_add]
    congr 1
    push_cast
    ring
  have hlead_F0 : (TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff 0)).leadingCoeff = 1 := by
    rw [hF0, HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_neg,
      HahnSeries.leadingCoeff_prod]
    have h1 : rInfty.leadingCoeff = 1 := by
      simp [rInfty, LaurentSeries.leadingCoeff_expand, leadingCoeff_laurentQExpansion_j]
    have h2 : ∀ b : Fin p, (-rShift b).leadingCoeff =
        -(𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ))⁻¹ ^ (b : ℕ) := fun b ↦ by
      rw [HahnSeries.leadingCoeff_neg, TauCeti.LaurentSeries.leadingCoeff_rescale,
        order_laurentQExpansion_j, leadingCoeff_laurentQExpansion_j, mul_one,
        Units.val_zpow_eq_zpow_val, _root_.zpow_neg_one]
      change -(cycToComplex hp (cycZeta p ^ (b : ℕ)))⁻¹ = _
      rw [map_pow, cycToComplex_zeta, inv_pow]
    rw [h1, Finset.prod_congr rfl fun b _ ↦ h2 b, prod_neg_zeta_inv_pow hp]
    norm_num
  have hfun : (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff 0) = fun τ ↦ aeval (j τ) P :=
    funext fun τ ↦ (aeval_j_modularPolyCoeff hp 0 τ).symm
  have hLo : (UpperHalfPlane.laurentQExpansion 1 j).orderTop < 0 := by
    rw [orderTop_laurentQExpansion_j]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hPne : P ≠ 0 := by
    intro h0
    have hzero : TauCeti.UpperHalfPlane.laurentQExpansion p
        (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff 0) = 0 := by
      rw [hfun, h0]
      simp
    rw [hzero, HahnSeries.orderTop_zero] at hord_F0
    exact WithTop.top_ne_coe hord_F0
  have hPmap : P.map (algebraMap ℤ ℂ) ≠ 0 := fun h ↦
    hPne (Polynomial.map_injective _ Int.cast_injective (by simpa using h))
  have hP_ord : (TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff 0)).orderTop =
      ((-((p * P.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [laurentQExpansion_p_eq_expand_one_coeff_cyclicIsogenyPolynomial hp 0, hfun,
      Polynomial.laurentQExpansion_aeval_j, ← eval₂_map, LaurentSeries.orderTop_expand,
      TauCeti.LaurentSeries.orderTop_eval₂_C hLo hPmap,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, orderTop_laurentQExpansion_j,
      show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl]
    simp only [pPNat, PNat.mk_coe, ← WithTop.coe_nsmul, smul_neg, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hdeg : P.natDegree = p + 1 := by
    have h := WithTop.coe_injective (hP_ord.symm.trans hord_F0)
    have hmul : p * P.natDegree = p * (p + 1) := by omega
    exact mul_left_cancel₀ hp.ne_zero hmul
  have hP_lead : (TauCeti.UpperHalfPlane.laurentQExpansion p
      (fun τ ↦ (cyclicIsogenyPolynomial p j τ).coeff 0)).leadingCoeff =
      (P.leadingCoeff : ℂ) := by
    rw [laurentQExpansion_p_eq_expand_one_coeff_cyclicIsogenyPolynomial hp 0, hfun,
      Polynomial.laurentQExpansion_aeval_j, ← eval₂_map, LaurentSeries.leadingCoeff_expand,
      TauCeti.LaurentSeries.leadingCoeff_eval₂_C hLo, leadingCoeff_laurentQExpansion_j,
      one_pow, mul_one, Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    rfl
  have hmonic : P.Monic := by
    rw [Monic]
    apply Int.cast_injective (α := ℂ)
    rw [← hP_lead, hlead_F0, Int.cast_one]
  exact ⟨hmonic, hdeg⟩

/-- The constant `Y`-coefficient of `modularPoly p` is monic in `X`. -/
theorem monic_coeff_zero_modularPoly {p : ℕ} (hp : p.Prime) :
    ((modularPoly p).coeff 0).Monic :=
  (monic_and_natDegree_coeff_zero_modularPoly hp).1

/-- The constant `Y`-coefficient of `modularPoly p` has degree `p + 1` in `X`. -/
theorem natDegree_coeff_zero_modularPoly {p : ℕ} (hp : p.Prime) :
    ((modularPoly p).coeff 0).natDegree = p + 1 :=
  (monic_and_natDegree_coeff_zero_modularPoly hp).2

/-! ### Symmetry of `modularPoly p` -/

private lemma monic_and_natDegree_map_swapBivariate_modularPoly {p : ℕ} (hp : p.Prime) (x : ℂ) :
    ((swapBivariate (modularPoly p)).map
        (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x)).Monic ∧
    ((swapBivariate (modularPoly p)).map
        (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x)).natDegree = p + 1 := by
  let ψ : (ℤ[X])[X] →+* ℂ[X] :=
    Polynomial.mapRingHom (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x)
  have hψ_eval (P : (ℤ[X])[X]) :
      ψ (swapBivariate P) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k).map (Int.castRingHom ℂ) * C (x ^ k) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, map_mul, map_pow, swapBivariate_X]
    congr 1
    · exact map_eval₂_swapBivariate_C (Int.castRingHom ℂ) x (P.coeff k)
    · simp [ψ]
  have hsplit : ψ (swapBivariate (modularPoly p)) =
      ((modularPoly p).coeff 0).map (Int.castRingHom ℂ) +
        ∑ k ∈ Finset.Ico 1 (p + 2),
          ((modularPoly p).coeff k).map (Int.castRingHom ℂ) * C (x ^ k) := by
    rw [hψ_eval, natDegree_modularPoly hp]
    have hrange : Finset.range (p + 1 + 1) = insert 0 (Finset.Ico 1 (p + 2)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero, map_one, mul_one]
  set Q0 : ℂ[X] := ((modularPoly p).coeff 0).map (Int.castRingHom ℂ)
  set Qrest : ℂ[X] := ∑ k ∈ Finset.Ico 1 (p + 2),
      ((modularPoly p).coeff k).map (Int.castRingHom ℂ) * C (x ^ k)
  have hQ0_monic : Q0.Monic := (monic_coeff_zero_modularPoly hp).map (Int.castRingHom ℂ)
  have hQ0_deg : Q0.natDegree = p + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_coeff_zero_modularPoly hp]
  have hQrest_deg : Qrest.natDegree < Q0.natDegree := by
    rw [hQ0_deg]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p) fun k hk ↦ ?_)
      (Nat.lt_succ_self p)
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_C, add_zero, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact natDegree_coeff_modularPoly_le hp hk1
  have hQrest_deg' : Qrest.degree < Q0.degree := by
    rcases eq_or_ne Qrest 0 with h0 | hne
    · rw [h0, degree_zero, degree_eq_natDegree hQ0_monic.ne_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hne, degree_eq_natDegree hQ0_monic.ne_zero]
      exact WithBot.coe_lt_coe.mpr hQrest_deg
  rw [show ((swapBivariate (modularPoly p)).map
      (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x)) = ψ (swapBivariate (modularPoly p))
      from rfl, hsplit]
  refine ⟨?_, ?_⟩
  · rw [Monic, leadingCoeff_add_of_degree_lt' hQrest_deg']
    exact hQ0_monic.leadingCoeff
  · rw [natDegree_add_eq_left_of_natDegree_lt hQrest_deg, hQ0_deg]

/-- The adjugate of a `2 × 2` integral matrix of determinant `p` has determinant `p`. -/
private def adjugateFixedDet {p : ℕ} (A : FixedDetMatrix (Fin 2) ℤ p) :
    FixedDetMatrix (Fin 2) ℤ p :=
  ⟨!![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0], by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h⟩

private lemma toGLReal_adjugate_smul_smul {p : ℕ} (hp : p.Prime)
    (A : FixedDetMatrix (Fin 2) ℤ p) (τ : ℍ) :
    toGLReal (Nat.cast_ne_zero.mpr hp.ne_zero) (adjugateFixedDet A) •
      (toGLReal (Nat.cast_ne_zero.mpr hp.ne_zero) A • τ) = τ := by
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← mul_smul]
  have hmul : (toGLReal hn (adjugateFixedDet A) * toGLReal hn A : GL (Fin 2) ℝ).val =
      (p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = p := by
      simpa [Matrix.det_fin_two] using A.property
    ext i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, toGLReal_apply, toGLReal_apply,
      toGLReal_apply, toGLReal_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [adjugateFixedDet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] <;> norm_num
    · exact_mod_cast (by linear_combination hdet :
        A.val 1 1 * A.val 0 0 + -(A.val 0 1 * A.val 1 0) = p)
    · ring
    · ring
    · exact_mod_cast (by linear_combination hdet :
        -(A.val 1 0 * A.val 0 1) + A.val 0 0 * A.val 1 1 = p)
  have hpos : (0 : ℝ) < (toGLReal hn (adjugateFixedDet A) * toGLReal hn A).det.val := by
    rw [map_mul, Units.val_mul, det_toGLReal, det_toGLReal]
    positivity
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos hpos]
  simp only [num, denom, hmul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hpR : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp [hpR]

private lemma eventually_injOn_j_primitiveReps {p : ℕ} (hp : p.Prime) :
    ∀ᶠ τ : ℍ in atImInfty,
      Set.InjOn (fun A : FixedDetMatrix (Fin 2) ℤ p ↦
          j (toGLReal (Nat.cast_ne_zero.mpr hp.ne_zero) A • τ))
        (primitiveReps (p : ℤ) : Set (FixedDetMatrix (Fin 2) ℤ p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpair : ∀ A ∈ primitiveReps (p : ℤ), ∀ B ∈ primitiveReps (p : ℤ), A ≠ B →
      ∀ᶠ τ : ℍ in atImInfty, j (toGLReal hn A • τ) ≠ j (toGLReal hn B • τ) := by
    intro A hA B hB hAB
    set fA : ℍ → ℂ := fun τ ↦ j (toGLReal hn A • τ)
    set fB : ℍ → ℂ := fun τ ↦ j (toGLReal hn B • τ)
    have hmA : MeromorphicAt (cuspFunction p fA) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_comp_toGLReal_smul hpos
        (mem_primitiveReps.mp hA).1 periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j
    have hmB : MeromorphicAt (cuspFunction p fB) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_comp_toGLReal_smul hpos
        (mem_primitiveReps.mp hB).1 periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j
    have hLne : TauCeti.UpperHalfPlane.laurentQExpansion p fA ≠
        TauCeti.UpperHalfPlane.laurentQExpansion p fB := by
      have hA' := (primitiveReps_prime_eq hp ▸ hA)
      have hB' := (primitiveReps_prime_eq hp ▸ hB)
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hA' hB'
      have hord_inf : (TauCeti.UpperHalfPlane.laurentQExpansion p
          (fun τ ↦ j (toGLReal hn (matInfty p) • τ))).orderTop =
          ((-(p ^ 2 : ℕ) : ℤ) : WithTop ℤ) := by
        rw [laurentQExpansion_j_matInfty hp, LaurentSeries.mapRingHom_expand,
          map_cycToComplex_jLaurentCyc hp, LaurentSeries.orderTop_expand,
          orderTop_laurentQExpansion_j, show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
          ← WithTop.coe_nsmul]
        simp only [pSqPNat, PNat.mk_coe, smul_neg, nsmul_eq_mul, mul_one]
      have hord_sh (b : Fin p) : (TauCeti.UpperHalfPlane.laurentQExpansion p
          (fun τ ↦ j (toGLReal hn (matShift p b) • τ))).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
        rw [laurentQExpansion_j_matShift hp b, mapRingHom_rescale, map_cycToComplex_jLaurentCyc hp,
          TauCeti.LaurentSeries.orderTop_rescale, orderTop_laurentQExpansion_j]
        rfl
      have hne_ord : ((-(p ^ 2 : ℕ) : ℤ) : WithTop ℤ) ≠ ((-1 : ℤ) : WithTop ℤ) := by
        intro h
        have := WithTop.coe_injective h
        have : p ^ 2 = 1 := by omega
        nlinarith [hp.two_le]
      rcases hA' with rfl | ⟨b₁, rfl⟩ <;> rcases hB' with rfl | ⟨b₂, rfl⟩
      · exact absurd rfl hAB
      · intro heq
        exact hne_ord (hord_inf.symm.trans ((congrArg HahnSeries.orderTop heq).trans (hord_sh b₂)))
      · intro heq
        exact hne_ord.symm
          ((hord_sh b₁).symm.trans ((congrArg HahnSeries.orderTop heq).trans hord_inf))
      · intro heq
        have hcoeff := congrArg (fun S ↦ S.coeff (-1)) heq
        rw [laurentQExpansion_j_matShift hp b₁, laurentQExpansion_j_matShift hp b₂,
          HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom,
          TauCeti.LaurentSeries.coeff_rescale, TauCeti.LaurentSeries.coeff_rescale,
          jLaurentCyc, HahnSeries.coeff_mapRingHom, jLaurentInt_coeff_neg_one, map_one,
          mul_one, mul_one] at hcoeff
        have hunit (b : Fin p) :
            cycToComplex hp ↑((cycZetaUnit hp ^ (b : ℕ)) ^ (-1 : ℤ)) =
              (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ) ^ (b : ℕ))⁻¹ := by
          have h1 : cycToComplex hp ↑((cycZetaUnit hp ^ (b : ℕ)) ^ (-1 : ℤ)) =
              ↑((Units.map (cycToComplex hp).toMonoidHom
                (cycZetaUnit hp ^ (b : ℕ))) ^ (-1 : ℤ)) := by
            rw [← map_zpow (Units.map (cycToComplex hp).toMonoidHom), Units.coe_map]
            rfl
          rw [h1, Units.val_zpow_eq_zpow_val, _root_.zpow_neg_one]
          change (cycToComplex hp (cycZeta p ^ (b : ℕ)))⁻¹ = _
          rw [map_pow, cycToComplex_zeta]
        have hcoeff' : (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ) ^ (b₁ : ℕ))⁻¹ =
            (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ) ^ (b₂ : ℕ))⁻¹ := by
          rw [← hunit b₁, ← hunit b₂]
          exact hcoeff
        have hprim : IsPrimitiveRoot (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ)) p := by
          have harg : 𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p) := by
            simp only [Function.Periodic.qParam]
            congr 1
            push_cast
            ring
          rw [harg]
          exact Complex.isPrimitiveRoot_exp p hp.ne_zero
        have hpow_eq : (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ)) ^ (b₁ : ℕ) =
            (𝕢 1 ((1 / (p : ℝ) : ℝ) : ℂ)) ^ (b₂ : ℕ) :=
          inv_injective hcoeff'
        have hmod := hprim.pow_inj b₁.isLt b₂.isLt hpow_eq
        exact hAB (congrArg (matShift p) (Fin.ext hmod))
    have hdiff_ne : TauCeti.UpperHalfPlane.laurentQExpansion p (fA - fB) ≠ 0 := by
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub hmA hmB]
      exact sub_ne_zero.mpr hLne
    have hord_ne : meromorphicOrderAt (cuspFunction p (fA - fB)) 0 ≠ ⊤ := by
      rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hmA hmB)]
      exact HahnSeries.orderTop_ne_top.mpr hdiff_ne
    have hev_cusp := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hmA hmB)).mp hord_ne
    have hper_rep : ∀ (C : FixedDetMatrix (Fin 2) ℤ p), C ∈ reps (p : ℤ) →
        Function.Periodic ((fun τ ↦ j (toGLReal hn C • τ)) ∘ ofComplex) p := by
      intro C hrepC
      refine TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ ?_
      have hscale : (toGLReal hn C • ((p : ℝ) +ᵥ τ)) =
          (((C.val 0 0 ^ 2 : ℤ) : ℝ) +ᵥ (toGLReal hn C • τ)) := by
        rw [toGLReal_smul_eq_vadd_smul hpos hrepC, toGLReal_smul_eq_vadd_smul hpos hrepC]
        apply UpperHalfPlane.ext
        simp only [coe_vadd, coe_pos_real_smul, coe_repsScale, Complex.real_smul,
          Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, Int.cast_pow]
        have hprod : (C.val 0 0 : ℂ) * C.val 1 1 = p := by
          exact_mod_cast apply_zero_zero_mul_apply_one_one hrepC.1
        have hd0 : (C.val 1 1 : ℂ) ≠ 0 := by
          exact_mod_cast (pos_val_one_one_of_mem_reps hpos hrepC).ne'
        push_cast
        field_simp
        linear_combination -(C.val 0 0 : ℂ) * hprod
      rw [hscale]
      have hT : (((C.val 0 0 ^ 2 : ℤ) : ℝ) +ᵥ (toGLReal hn C • τ)) =
          ModularGroup.T ^ (C.val 0 0 ^ 2) • (toGLReal hn C • τ) := by
        rw [modular_T_zpow_smul]
      rw [hT, j_smul_SL2Z]
    have hper : Function.Periodic ((fA - fB) ∘ ofComplex) p :=
      (hper_rep A (mem_primitiveReps.mp hA).1).sub (hper_rep B (mem_primitiveReps.mp hB).1)
    have hq : Tendsto (fun τ : ℍ ↦ 𝕢 p τ) atImInfty (nhdsWithin 0 {(0 : ℂ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨qParam_tendsto_atImInfty (by exact_mod_cast hp.pos),
          .of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
    filter_upwards [hq.eventually hev_cusp] with τ hτ
    rw [eq_cuspFunction τ (by exact_mod_cast hp.ne_zero) hper, Pi.sub_apply, sub_ne_zero] at hτ
    exact hτ
  let pairs := (primitiveReps (p : ℤ) ×ˢ primitiveReps (p : ℤ)).filter fun ab ↦ ab.1 ≠ ab.2
  have hall : ∀ᶠ τ : ℍ in atImInfty,
      ∀ ab ∈ pairs, j (toGLReal hn ab.1 • τ) ≠ j (toGLReal hn ab.2 • τ) := by
    rw [Filter.eventually_all_finset]
    intro ab hab
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hab
    exact hpair ab.1 hab.1.1 ab.2 hab.1.2 hab.2
  filter_upwards [hall] with τ hτ A hA B hB hjeq
  by_contra hne
  exact hτ (A, B) (by simp [pairs, Finset.mem_coe.mp hA, Finset.mem_coe.mp hB, hne]) hjeq

/-- **Symmetry of `modularPoly p` in `ℤ[X][Y]`**: `Φ_p(Y, X) = Φ_p(X, Y)`. -/
theorem modularPoly_symm {p : ℕ} (hp : p.Prime) :
    swapBivariate (modularPoly p) = modularPoly p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hev_poly : ∀ᶠ τ : ℍ in atImInfty,
      (swapBivariate (modularPoly p)).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) =
        (modularPoly p).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) := by
    filter_upwards [eventually_injOn_j_primitiveReps hp] with τ hinj
    set P := (swapBivariate (modularPoly p)).map
      (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ))
    set Q := (modularPoly p).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ))
    have hP := monic_and_natDegree_map_swapBivariate_modularPoly hp (j τ)
    have hQ_eq : Q = cyclicIsogenyPolynomial p j τ := modularPoly_map_eval_j hp τ
    have hQ_monic : Q.Monic := hQ_eq ▸ monic_cyclicIsogenyPolynomial j τ
    have hQ_deg : Q.natDegree = p + 1 := by
      rw [hQ_eq, natDegree_cyclicIsogenyPolynomial, card_primitiveReps_prime hp]
    have hroot : ∀ A ∈ primitiveReps (p : ℤ),
        (P - Q).IsRoot (j (toGLReal hn A • τ)) := by
      intro A _
      rw [IsRoot, eval_sub, sub_eq_zero]
      have hQ0 : Q.eval (j (toGLReal hn A • τ)) = 0 := by
        rw [hQ_eq]
        exact isRoot_cyclicIsogenyPolynomial j_smul_SL2Z (isPrimitive_of_det_prime hp A) τ
      have hP0 : P.eval (j (toGLReal hn A • τ)) = 0 := by
        rw [eval_map, eval₂_swapBivariate, ← evalModularPolyRing, ← evalModularPoly]
        have h := modularPoly_eval_j_toGLReal_smul hp (adjugateFixedDet A) (toGLReal hn A • τ)
        rwa [toGLReal_adjugate_smul_smul hp A τ] at h
      rw [hP0, hQ0]
    apply sub_eq_zero.mp
    by_contra hne
    let S : Finset ℂ := (primitiveReps (p : ℤ)).image (fun A ↦ j (toGLReal hn A • τ))
    have hScard : S.card = p + 1 := by
      rw [Finset.card_image_of_injOn hinj, card_primitiveReps_prime hp]
    have hsub : S.val ≤ (P - Q).roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨A, hA, rfl⟩ := hz
      exact (mem_roots hne).mpr (hroot A hA)
    have hcard_le : p + 1 ≤ (P - Q).natDegree :=
      hScard ▸ (Multiset.card_le_card hsub).trans (card_roots' (P - Q))
    have hdeg_lt : (P - Q).natDegree < p + 1 := by
      have hle : (P - Q).natDegree ≤ p + 1 := by
        simpa using natDegree_sub_le_of_le hP.2.le hQ_deg.le
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hlc : (P - Q).coeff (p + 1) = 0 := by
        rw [coeff_sub, show P.coeff (p + 1) = 1 from hP.2 ▸ hP.1.leadingCoeff,
          show Q.coeff (p + 1) = 1 from hQ_deg ▸ hQ_monic.leadingCoeff, sub_self]
      have hlc_ne : (P - Q).coeff (p + 1) ≠ 0 := by
        rw [← heq]
        exact leadingCoeff_ne_zero.mpr hne
      exact hlc_ne hlc
    omega
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  apply sub_eq_zero.mp
  set D : ℤ[X] := (swapBivariate (modularPoly p)).coeff k - (modularPoly p).coeff k
  have hev_D : (fun τ : ℍ ↦ aeval (j τ) D) =ᶠ[atImInfty] (0 : ℍ → ℂ) := by
    filter_upwards [hev_poly] with τ hτ
    have hcoeff := congrArg (fun R ↦ R.coeff k) hτ
    simp only [Polynomial.coeff_map, Polynomial.coe_eval₂RingHom] at hcoeff
    simp only [D, map_sub, aeval_def, Pi.zero_apply, sub_eq_zero]
    exact hcoeff
  have hL0 : TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) D) = 0 := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq one_pos hev_D,
      TauCeti.UpperHalfPlane.laurentQExpansion_zero]
  rw [Polynomial.laurentQExpansion_aeval_j, ← eval₂_map] at hL0
  by_contra hDne
  have hDmap : D.map (algebraMap ℤ ℂ) ≠ 0 := fun h ↦
    hDne (Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
      (by rw [h, Polynomial.map_zero]))
  have hLo : (UpperHalfPlane.laurentQExpansion 1 j).orderTop < 0 := by
    rw [orderTop_laurentQExpansion_j]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hord := TauCeti.LaurentSeries.orderTop_eval₂_C hLo hDmap
  rw [hL0, HahnSeries.orderTop_zero, orderTop_laurentQExpansion_j,
    show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl] at hord
  simp only [← WithTop.coe_nsmul] at hord
  exact WithTop.top_ne_coe hord

/-- **Symmetry of `evalModularPolyRing`** in every commutative ring `R`:
`Φ_p(x, y) = Φ_p(y, x)`. -/
theorem evalModularPolyRing_symm {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R] (x y : R) :
    evalModularPolyRing p x y = evalModularPolyRing p y x := by
  rw [evalModularPolyRing, evalModularPolyRing, ← modularPoly_symm hp, eval₂_swapBivariate,
    modularPoly_symm hp]

/-- **Symmetry of `evalModularPoly`** over `ℂ`: `Φ_p(x, y) = Φ_p(y, x)`. -/
theorem evalModularPoly_symm {p : ℕ} (hp : p.Prime) (x y : ℂ) :
    evalModularPoly p x y = evalModularPoly p y x :=
  evalModularPolyRing_symm hp x y

/-! ### The Kronecker Congruence modulo `p` -/

private lemma jLaurentZMod_orderTop {p : ℕ} (hp : p.Prime) :
    (jLaurentZMod p).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  refine HahnSeries.orderTop_eq_of_le ?_ ?_
  · rw [HahnSeries.mem_support, jLaurentZMod, HahnSeries.coeff_mapRingHom,
      jLaurentInt_coeff_neg_one, map_one]
    exact one_ne_zero
  · intro n hn
    by_contra hlt
    push Not at hlt
    rw [HahnSeries.mem_support, jLaurentZMod, HahnSeries.coeff_mapRingHom,
      jLaurentInt_coeff_of_lt hlt, map_zero] at hn
    exact hn rfl

private lemma eval₂RingHom_expand_jLaurentZMod_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (Polynomial.eval₂RingHom (HahnSeries.C (Γ := ℤ) (R := ZMod p))
      (LaurentSeries.expand (ZMod p) (pPNat hp) (jLaurentZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  by_contra hQne
  have hLo : (LaurentSeries.expand (ZMod p) (pPNat hp) (jLaurentZMod p)).orderTop < 0 := by
    rw [LaurentSeries.orderTop_expand, jLaurentZMod_orderTop hp]
    simp only [pPNat, PNat.mk_coe, ← WithTop.coe_nsmul, smul_neg, nsmul_eq_mul, mul_one]
    exact WithTop.coe_lt_coe.mpr (by have := hp.pos; omega)
  have hord := TauCeti.LaurentSeries.orderTop_eval₂_C hLo hQne
  rw [Polynomial.coe_eval₂RingHom] at hQ
  rw [hQ, HahnSeries.orderTop_zero, LaurentSeries.orderTop_expand, jLaurentZMod_orderTop hp] at hord
  simp only [← WithTop.coe_nsmul] at hord
  exact WithTop.top_ne_coe hord

/-- **The Kronecker Congruence in `(ZMod p)[X][Y]`**:
`Φ_p(X, Y) ≡ (Y - X ^ p) * (Y ^ p - X) (mod p)`. -/
theorem modularPoly_map_zmod {p : ℕ} (hp : p.Prime) :
    (modularPoly p).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (X - C (X ^ p)) * (X ^ p - C X) := by
  have : Fact p.Prime := ⟨hp⟩
  set L : LaurentSeries (ZMod p) :=
    LaurentSeries.expand (ZMod p) (pPNat hp) (jLaurentZMod p)
  apply Polynomial.map_injective _ (eval₂RingHom_expand_jLaurentZMod_injective hp)
  have hcomp_cyc : (cycToZMod p).comp (Int.castRingHom (CycRing p)) = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hJ_zmod : HahnSeries.mapRingHom (cycToZMod p) (jLaurentCyc p) = jLaurentZMod p := by
    rw [jLaurentCyc, jLaurentZMod, ← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp, hcomp_cyc]
  have hL_pow : L ^ p = LaurentSeries.expand (ZMod p) (pSqPNat hp) (jLaurentZMod p) := by
    have hcard : ((pPNat hp : ℕ)) = Fintype.card (ZMod p) := by simp [pPNat]
    have h1 := FiniteField.LaurentSeries.expand_card (K := ZMod p) (pPNat hp) hcard L
    rw [ZMod.card] at h1
    rw [← h1, LaurentSeries.expand_expand]
    congr 2
    apply Subtype.ext
    change p * p = p ^ 2
    exact (sq p).symm
  have hj_pow : jLaurentZMod p ^ p = L := by
    have hcard : ((pPNat hp : ℕ)) = Fintype.card (ZMod p) := by simp [pPNat]
    have h1 := FiniteField.LaurentSeries.expand_card (K := ZMod p) (pPNat hp) hcard
      (jLaurentZMod p)
    simpa [L, ZMod.card] using h1.symm
  have hq := congrArg (Polynomial.map (HahnSeries.mapRingHom (cycToZMod p)))
    (modularPoly_map_eval_jLaurentCyc hp)
  have hlhs : ((modularPoly p).map
      (Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom (CycRing p)))
        (LaurentSeries.expand (CycRing p) (pPNat hp) (jLaurentCyc p)))).map
      (HahnSeries.mapRingHom (cycToZMod p)) =
      ((modularPoly p).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))).map
        (Polynomial.eval₂RingHom HahnSeries.C L) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext
    · simp
    · simp [L, LaurentSeries.mapRingHom_expand, hJ_zmod]
  have hrhs : (qModularPoly p hp).map (HahnSeries.mapRingHom (cycToZMod p)) =
      (((X - C (X ^ p)) * (X ^ p - C X) : ((ZMod p)[X])[X])).map
        (Polynomial.eval₂RingHom HahnSeries.C L) := by
    rw [qModularPoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    simp only [Polynomial.coe_eval₂RingHom, eval₂_X_pow, eval₂_X]
    congr 1
    · congr 2
      rw [LaurentSeries.mapRingHom_expand, hJ_zmod, hL_pow]
    · have hprod : ∏ b : Fin p,
          (X - C (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (b : ℕ)) (jLaurentCyc p))).map
            (HahnSeries.mapRingHom (cycToZMod p)) =
          (X - C (jLaurentZMod p)) ^ p := by
        have hfac (b : Fin p) :
            (X - C (TauCeti.LaurentSeries.rescale (cycZetaUnit hp ^ (b : ℕ)) (jLaurentCyc p))).map
              (HahnSeries.mapRingHom (cycToZMod p)) =
              X - C (jLaurentZMod p) := by
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mapRingHom_rescale, hJ_zmod]
          have hu : Units.map (cycToZMod p).toMonoidHom (cycZetaUnit hp ^ (b : ℕ)) = 1 := by
            apply Units.ext
            simp [coe_cycZetaUnit, cycToZMod_zeta]
          rw [hu, map_one, AlgEquiv.one_apply]
        rw [Finset.prod_congr rfl fun b _ ↦ hfac b, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hprod]
      have hchar_poly : CharP (LaurentSeries (ZMod p))[X] p := by
        refine charP_of_injective_ringHom (f := Polynomial.C.comp
          (HahnSeries.C (Γ := ℤ) (R := ZMod p))) ?_ p
        intro a b h
        have h0 := congrArg (fun S : (LaurentSeries (ZMod p))[X] ↦ (S.coeff 0).coeff 0) h
        simpa using h0
      rw [sub_pow_char, ← map_pow, hj_pow]
  rw [← hlhs, hq, hrhs]

/-- **The Kronecker Congruence in any commutative ring `R` of characteristic `p`**:
`Φ_p(x, y) = (y - x ^ p) * (y ^ p - x)`. -/
theorem evalModularPolyRing_charP {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R] [CharP R p]
    (x y : R) :
    evalModularPolyRing p x y = (y - x ^ p) * (y ^ p - x) := by
  let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  have hmap : evalModularPolyRing p x y =
      ((modularPoly p).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))).eval₂
        (Polynomial.eval₂RingHom φ x) y := by
    rw [evalModularPolyRing, eval₂_map]
    congr 1
    ext
    · simp
    · simp
  rw [hmap, modularPoly_map_zmod hp]
  simp [eval₂_mul, eval₂_sub, eval₂_X, eval₂_pow, eval₂_C]

/-- Over an integral domain `R` of characteristic `p`, `Φ_p(x, y) = 0` iff
`y = x ^ p` or `y ^ p = x`. -/
theorem evalModularPolyRing_eq_zero_iff_charP {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    [IsDomain R] [CharP R p] (x y : R) :
    evalModularPolyRing p x y = 0 ↔ y = x ^ p ∨ y ^ p = x := by
  rw [evalModularPolyRing_charP hp x y, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Complex lattice (`PeriodPair`) isogeny corollaries -/

/-- **Lattice isogeny corollary (with homothety)**: if `L₁, L₂ : PeriodPair` and `c ∈ ℂˣ`
satisfy `c • L₁.lattice ≤ L₂.lattice` with index `[L₂.lattice : c • L₁.lattice] = p`, then
`Φ_p(j(L₁), j(L₂)) = 0`. -/
theorem modularPoly_eval_j_isogeny_smul {p : ℕ} (hp : p.Prime) {L₁ L₂ : PeriodPair} (c : ℂˣ)
    (hsub : (c • L₁).lattice ≤ L₂.lattice)
    (hidx : (c • L₁).lattice.toAddSubgroup.relIndex L₂.lattice.toAddSubgroup = p) :
    evalModularPoly p L₁.weierstrassCurve.j L₂.weierstrassCurve.j = 0 := by
  obtain ⟨c₁, τ₁, h₁⟩ := L₁.exists_lattice_eq_smul_periodPair
  obtain ⟨c₂, τ₂, h₂⟩ := L₂.exists_lattice_eq_smul_periodPair
  rw [PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul h₁,
    PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul h₂,
    UpperHalfPlane.weierstrassCurve_j_periodPair,
    UpperHalfPlane.weierstrassCurve_j_periodPair]
  let u : ℂˣ := c₂⁻¹ * c * c₁
  have hu_lat : (u • τ₁.periodPair).lattice = (c₂⁻¹ • (c • L₁)).lattice := by
    calc
      (u • τ₁.periodPair).lattice
        = (c₂⁻¹ • (c • (c₁ • τ₁.periodPair))).lattice := by simp [u, mul_smul]
      _ = (c₂⁻¹ • (c • L₁)).lattice :=
          PeriodPair.lattice_smul_eq_of_lattice_eq c₂⁻¹
            (PeriodPair.lattice_smul_eq_of_lattice_eq c h₁.symm)
  have h2' : τ₂.periodPair.lattice = (c₂⁻¹ • L₂).lattice := by
    rw [PeriodPair.lattice_smul_eq_of_lattice_eq c₂⁻¹ h₂, inv_smul_smul]
  have hu_sub : (u • τ₁.periodPair).lattice ≤ τ₂.periodPair.lattice := by
    rw [hu_lat, h2']
    intro z hz
    rw [PeriodPair.lattice_smul] at hz ⊢
    rcases Submodule.mem_map.mp hz with ⟨w, hw, rfl⟩
    exact Submodule.mem_map.mpr ⟨w, hsub hw, rfl⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hu_sub (u • τ₁.periodPair).ω₁_mem_lattice)
  obtain ⟨e, f, hef⟩ := PeriodPair.mem_lattice.mp (hu_sub (u • τ₁.periodPair).ω₂_mem_lattice)
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, PeriodPair.smul_ω₁,
    PeriodPair.smul_ω₂, mul_one] at hab hef
  have hu_idx : (u • τ₁.periodPair).lattice.toAddSubgroup.relIndex
      τ₂.periodPair.lattice.toAddSubgroup = p := by
    have hidx' : (c₂⁻¹ • (c • L₁)).lattice.toAddSubgroup.relIndex
        (c₂⁻¹ • L₂).lattice.toAddSubgroup = p := by
      have heq : ∀ L : PeriodPair, (c₂⁻¹ • L).lattice.toAddSubgroup =
          L.lattice.toAddSubgroup.map (AddMonoidHom.mulLeft ((c₂⁻¹ : ℂˣ) : ℂ)) := fun L ↦ by
        ext z
        simp only [Submodule.mem_toAddSubgroup, PeriodPair.lattice_smul, Submodule.mem_map,
          AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, LinearMap.mulLeft_apply]
      rw [heq, heq, AddSubgroup.relIndex_map_map_of_injective _ _
        (mul_right_injective₀ (c₂⁻¹ : ℂˣ).ne_zero), hidx]
    rwa [hu_lat, h2']
  have habs : (a * f - b * e).natAbs = p := by
    have hrel := PeriodPair.relIndex_lattice_smul_eq_natAbs (L := τ₁.periodPair)
      (L' := τ₂.periodPair) u
      (by simpa [mul_one] using hab) (by simpa [mul_one] using hef)
    rw [hu_idx] at hrel
    exact hrel.symm
  have hre₁ := congrArg Complex.re hab
  have him₁ := congrArg Complex.im hab
  have hre₂ := congrArg Complex.re hef
  have him₂ := congrArg Complex.im hef
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, coe_re, coe_im] at hre₁ him₁ hre₂ him₂
  have hkey : τ₁.im * Complex.normSq (u : ℂ) = ((a * f - b * e : ℤ) : ℝ) * τ₂.im := by
    rw [Complex.normSq_apply]
    push_cast
    linear_combination (a * τ₂.re + b) * him₂ - (u : ℂ).re * him₁ + (u : ℂ).im * hre₁ -
      (a * τ₂.im) * hre₂
  have hdet_pos : 0 < a * f - b * e := by
    have hposR : (0 : ℝ) < ((a * f - b * e : ℤ) : ℝ) * τ₂.im := by
      rw [← hkey]
      exact mul_pos τ₁.im_pos (Complex.normSq_pos.mpr u.ne_zero)
    exact_mod_cast pos_of_mul_pos_left hposR τ₂.im_pos.le
  have hdet : a * f - b * e = p := by omega
  let M : FixedDetMatrix (Fin 2) ℤ p := ⟨!![a, b; e, f], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have hτ₁ : toGLReal (Nat.cast_ne_zero.mpr hp.ne_zero) M • τ₂ = τ₁ := by
    have hdetM : (0 : ℝ) < (toGLReal (Nat.cast_ne_zero.mpr hp.ne_zero) M).det.val := by
      rw [det_toGLReal]
      exact_mod_cast hp.pos
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hdetM]
    simp only [num, denom, toGLReal_apply]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_intCast]
    rw [hab, hef, mul_div_cancel_left₀ _ u.ne_zero]
  rw [evalModularPoly_symm hp, ← hτ₁]
  exact modularPoly_eval_j_toGLReal_smul hp M τ₂

/-- **Sublattice isogeny corollary**: if `L₁.lattice ≤ L₂.lattice` with index `p`, then
`Φ_p(j(L₁), j(L₂)) = 0`. -/
theorem modularPoly_eval_j_isogeny {p : ℕ} (hp : p.Prime) {L₁ L₂ : PeriodPair}
    (hsub : L₁.lattice ≤ L₂.lattice)
    (hidx : L₁.lattice.toAddSubgroup.relIndex L₂.lattice.toAddSubgroup = p) :
    evalModularPoly p L₁.weierstrassCurve.j L₂.weierstrassCurve.j = 0 :=
  modularPoly_eval_j_isogeny_smul hp 1 (by simpa using hsub) (by simpa using hidx)

/-- **Overlattice isogeny corollary**: if `L₂.lattice ≤ L₁.lattice` with index `p`, then
`Φ_p(j(L₁), j(L₂)) = 0`. -/
theorem modularPoly_eval_j_isogeny_overlattice {p : ℕ} (hp : p.Prime) {L₁ L₂ : PeriodPair}
    (hsub : L₂.lattice ≤ L₁.lattice)
    (hidx : L₂.lattice.toAddSubgroup.relIndex L₁.lattice.toAddSubgroup = p) :
    evalModularPoly p L₁.weierstrassCurve.j L₂.weierstrassCurve.j = 0 := by
  rw [evalModularPoly_symm hp]
  exact modularPoly_eval_j_isogeny hp hsub hidx

end TauTrack.Heegner.ModularPolynomial
