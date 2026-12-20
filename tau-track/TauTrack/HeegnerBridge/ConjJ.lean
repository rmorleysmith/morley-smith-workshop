module

public import TauTrack.HeegnerBridge.Rationality
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import Mathlib.Algebra.Star.Basic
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
import Mathlib.RingTheory.Polynomial.IsIntegral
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
import Mathlib.SetTheory.ZFC.PSet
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
import TauCeti.Data.ZMod.FinEquiv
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

/-!
# Complex conjugation and the functions of the class `𝓕_N(ℚ)`

Let `J • τ = −τ̄` be the reflection of the upper half-plane in the imaginary axis (Mathlib's
`UpperHalfPlane.J`). For a function `F` of the class `IsGamma0Fn N ℚ`:

  `F(−τ̄) = conj F(τ)` for every `τ ∈ ℍ` (`IsGamma0Fn.apply_J_smul`).

The `q`-parameter of `−τ̄` is the conjugate of the `q`-parameter of `τ`, and the Laurent expansion
of `F` at `i∞` has rational coefficients, so the identity holds high in the upper half-plane
(`IsGamma0Fn.exists_apply_J_smul_of_le_im`). Both sides are holomorphic in `τ` after one more
conjugation, and the identity theorem on the connected half-plane gives it everywhere.

Special cases: `j(−τ̄) = conj j(τ)` (TauCeti `TauCeti.ModularForm.j_J_smul`, which this file
reuses as `j_J_smul'` for reference) and `j(N·(−τ̄)) = conj j(Nτ)` (`jN_J_smul`). The reflection
commutes with the Fricke involution (`fricke_J_smul`).
-/

@[expose] public section

open UpperHalfPlane Filter CongruenceSubgroup ComplexConjugate
open TauCeti TauCeti.ModularForm
open scoped MatrixGroups Manifold Topology

local notation "𝕢" => Function.Periodic.qParam

noncomputable section

namespace TauTrack.HeegnerBridge

/-! ## The reflection `τ ↦ −τ̄` -/

theorem im_J_smul (τ : ℍ) : (J • τ).im = τ.im := by
  change ((J • τ : ℍ) : ℂ).im = (τ : ℂ).im
  rw [coe_J_smul]
  simp

theorem J_smul_J_smul (τ : ℍ) : J • J • τ = τ := by
  apply UpperHalfPlane.ext
  rw [coe_J_smul, coe_J_smul]
  simp

/-- The `q`-parameter of `−τ̄` is the conjugate of the `q`-parameter of `τ`. -/
theorem qParam_J_smul (τ : ℍ) : 𝕢 1 ((J • τ : ℍ) : ℂ) = conj (𝕢 1 (τ : ℂ)) := by
  rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_J_smul, ← Complex.exp_conj]
  simp [map_ofNat]

/-- `ofComplex (−z̄) = J • ofComplex z` on the upper half-plane. -/
theorem ofComplex_neg_conj {z : ℂ} (hz : 0 < z.im) :
    ofComplex (-conj z) = J • ofComplex z := by
  have hz' : 0 < (-conj z).im := by simpa using hz
  apply UpperHalfPlane.ext
  rw [ofComplex_apply_of_im_pos hz', coe_J_smul, ofComplex_apply_of_im_pos hz]

/-- The reflection commutes with the Fricke involution. -/
theorem fricke_J_smul (N : ℕ) [NeZero N] (τ : ℍ) : fricke N (J • τ) = J • fricke N τ := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_J_smul, coe_J_smul, coe_fricke]
  simp only [map_div₀, map_neg, map_one, map_mul, map_natCast]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ : conj (τ : ℂ) ≠ 0 := (map_ne_zero _).mpr τ.ne_zero
  field_simp

/-! ## Functions of the class over `ℚ` -/

namespace IsGamma0Fn

variable {N : ℕ} [NeZero N] {F : ℍ → ℂ}

theorem conj_coeff (hF : IsGamma0Fn N ℚ F) (n : ℤ) :
    conj ((TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n) =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n := by
  obtain ⟨r, hr⟩ := (mem_coeffSeries.mp hF.coeff) n
  rw [← hr, eq_ratCast, map_ratCast]

/-- **`F(−τ̄) = conj F(τ)` high in the upper half-plane**, from the rationality of the Laurent
expansion at `i∞`. -/
theorem exists_apply_J_smul_of_le_im (hF : IsGamma0Fn N ℚ F) :
    ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → F (J • τ) = conj (F τ) := by
  have hs := TauCeti.UpperHalfPlane.hasSum_laurentQExpansion one_pos hF.periodic hF.mer
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hs
  refine ⟨A, fun τ hτ ↦ ?_⟩
  have h₁ : HasSum (fun n : ℤ ↦ (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n *
      𝕢 1 ((J • τ : ℍ) : ℂ) ^ n) (F (J • τ)) := hA (J • τ) (by rwa [im_J_smul])
  have h₂ := Complex.hasSum_conj'.2 (hA τ hτ : HasSum (fun n : ℤ ↦
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n * 𝕢 1 (τ : ℂ) ^ n) (F τ))
  rw [qParam_J_smul] at h₁
  simp only [map_mul, map_zpow₀, hF.conj_coeff] at h₂
  exact h₁.unique h₂

/-- **Complex conjugation on the class over `ℚ`**: `F(−τ̄) = conj F(τ)` for every `τ ∈ ℍ`. -/
theorem apply_J_smul (hF : IsGamma0Fn N ℚ F) (τ : ℍ) : F (J • τ) = conj (F τ) := by
  obtain ⟨A, hA⟩ := hF.exists_apply_J_smul_of_le_im
  set U : Set ℂ := {z | 0 < z.im} with hU
  let g₁ : ℂ → ℂ := F ∘ ofComplex
  let g₂ : ℂ → ℂ := fun z ↦ conj (F (ofComplex (-conj z)))
  have hd₁ : DifferentiableOn ℂ g₁ U := mdifferentiable_iff.mp hF.mdiff
  have hd₂ : DifferentiableOn ℂ g₂ U := by
    intro z hz
    have hz0 : 0 < z.im := hz
    have hz' : 0 < (-conj z).im := by simpa using hz0
    have h1 : DifferentiableAt ℂ g₁ (-conj z) :=
      (hd₁ _ hz').differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz')
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ g₁ (-w)) (conj z) := h1.comp _ differentiableAt_id.neg
    have h3 := h2.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have ha₁ : AnalyticOnNhd ℂ g₁ U := hd₁.analyticOnNhd isOpen_upperHalfPlaneSet
  have ha₂ : AnalyticOnNhd ℂ g₂ U := hd₂.analyticOnNhd isOpen_upperHalfPlaneSet
  set B : ℝ := max A 0 + 1
  have hB0 : 0 < B := by positivity
  have hz₀ : (Complex.I * B) ∈ U := by simp [hU, hB0]
  have heq : g₁ =ᶠ[𝓝 (Complex.I * B)] g₂ := by
    have hV : IsOpen {z : ℂ | max A 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : (Complex.I * B) ∈ {z : ℂ | max A 0 < z.im} := by
      simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add, B]
      linarith
    filter_upwards [hV.mem_nhds hmem] with z hz
    have hz : max A 0 < z.im := hz
    have hpos : 0 < z.im := lt_of_le_of_lt (le_max_right _ _) hz
    have hA' : A ≤ (ofComplex z).im := by
      rw [UpperHalfPlane.im, ofComplex_apply_of_im_pos hpos]
      exact (le_max_left _ _).trans hz.le
    have h := hA (ofComplex z) hA'
    change F (ofComplex z) = conj (F (ofComplex (-conj z)))
    rw [ofComplex_neg_conj hpos, h, Complex.conj_conj]
  have hU' : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hEq := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ hU' hz₀ heq
  have h := hEq (show (τ : ℂ) ∈ U from τ.im_pos)
  change F (ofComplex (τ : ℂ)) = conj (F (ofComplex (-conj (τ : ℂ)))) at h
  rw [ofComplex_neg_conj τ.im_pos, ofComplex_apply] at h
  rw [h, Complex.conj_conj]

end IsGamma0Fn

/-- `j(−τ̄) = conj j(τ)`: TauCeti's `TauCeti.ModularForm.j_J_smul`, recorded here. -/
theorem j_J_smul' (τ : ℍ) : j (J • τ) = conj (j τ) := j_J_smul τ

/-- `j(N·(−τ̄)) = conj j(Nτ)`. -/
theorem jN_J_smul (N : ℕ) [NeZero N] (τ : ℍ) : jN N (J • τ) = conj (jN N τ) :=
  ((isGamma0Fn_jN N).baseChange ℚ).apply_J_smul τ

end TauTrack.HeegnerBridge
