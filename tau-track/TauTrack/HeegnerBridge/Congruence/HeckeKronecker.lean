/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Congruence.BoundedDenom
public import TauTrack.HeegnerBridge.Congruence.CyclotomicDescent
import all Mathlib.Basic.Real.Basic
import all Mathlib.Tactic.IntervalCases
import all Mathlib.Tactic.Ring.Common
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import all TauTrack.HeegnerBridge.CMValues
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
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.DirectSum.AddChar
import Mathlib.Algebra.Field.ModEq
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Antidiag.Tendsto
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.GroupWithZero.Bounds
import Mathlib.Algebra.Order.Hom.Lattice
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticAlgebra.Rat
import Mathlib.Algebra.QuaternionBasis
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.RCLike.BoundedContinuous
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Basic.Real.Embedding
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Bicategory.Free
import Mathlib.CategoryTheory.Category.Bipointed
import Mathlib.CategoryTheory.Comma.CatCommSq
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Galois.Prorepresentability
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.ComposableArrows
import Mathlib.CategoryTheory.Localization.Resolution
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Presentable.ColimitPresentation
import Mathlib.CategoryTheory.Products.Bifunctor
import Mathlib.CategoryTheory.Sites.Hypercover.One
import Mathlib.CategoryTheory.Square
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Control.Lawful
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Coprime
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import Mathlib.GroupTheory.Perm.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteSpan
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.RootSystem.Hom
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WienerIkehara
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.QExpansionInjective
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Fin.SuccAboveOrderIso
import Mathlib.Order.Monotone.Extension
import Mathlib.Order.Monotone.Odd
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring.NamePolyVars
import Mathlib.Tactic.Ring.NamePowerVars
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.TransferInstance
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.ExtrClosure
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.Algebra.BigOperators.Module
import TauCeti.Algebra.BigOperators.RightInverse
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import TauCeti.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZMod.Span.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.Algebra.MonoidAlgebra.TensorProduct
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Field.SquareGap
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Prime.Basic
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Action.PrimeOrder
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Algebra.Ring.TwoPowMulThreePow
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Derivative
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.PoleOrder
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Asymptotics.Sum.Periodic
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Calculus.Deriv.AffineProfile
import TauCeti.Analysis.Calculus.Deriv.Bounded
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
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
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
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
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Function.Basic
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
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.UpperTail
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Module.Multilinear.Basis
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.InfiniteSum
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
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Exp.NegPiMulSqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.InvLog
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import TauCeti.Analysis.SpecialFunctions.Pochhammer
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
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Complex.ConjZPow
import TauCeti.Basic.Real.Sign
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Linear.Yoneda
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.DFinsupp.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.Int.Interval
import TauCeti.Data.Int.MulPred
import TauCeti.Data.Int.Progression
import TauCeti.Data.Int.Round
import TauCeti.Data.Int.Sign
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Multiset.Filter
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Nat.Carry
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Factorization.GcdSplit
import TauCeti.Data.Nat.Factorization.PowDvd
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Rat.PrimitiveDenominator
import TauCeti.Data.Set.Lattice
import TauCeti.Data.Set.Restrict
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Pow
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.FieldTheory.Galois.FiberProduct
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.Embeddings
import TauCeti.FieldTheory.IntermediateField.Adjoin.Mobius
import TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
import TauCeti.FieldTheory.IntermediateField.Map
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
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.FieldTheory.Separable.FractionRing.Basic
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.Geometry.Hodge.Morphism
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
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.GroupTheory.Elementary
import TauCeti.GroupTheory.FiniteAbelian.Quotient
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Orbit.Sum
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Comap
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.GroupTheory.JorgensenSequence
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.SpecificGroups.Cyclic.CoprimePart
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
import TauCeti.LinearAlgebra.FreeModule.ModN
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Prod.Index
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Basic
import TauCeti.Logic.Function.Extend
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Function.EssSup
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Jacobian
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
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Star
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.DegreeOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.Bernoulli.Basic
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ComplexLattice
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
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.UnitsLayer
import TauCeti.NumberTheory.ClassFieldTheory.Formation.CoprimeNorm
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ExistenceInduction
import TauCeti.NumberTheory.ClassFieldTheory.Formation.InvariantKernel
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Sequence
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.ClassFieldTheory.Global.CorestrictionLocalization
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Compositum
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Input
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Global.FrobeniusGeneration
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
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.Cyclotomic.AbsoluteGaloisGroup
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.PrimePower
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LSeries.CoefficientGrowth
import TauCeti.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.Positivity
import TauCeti.NumberTheory.LSeries.WienerIkehara.Chebyshev
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.SquareClass
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.FiniteExtension.GaloisInduction
import TauCeti.NumberTheory.LocalField.Herbrand.Unramified
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.Norm.PrimeDegree
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.TotallyRamified
import TauCeti.NumberTheory.LocalField.UnitFiltration.Map
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.EllipticPoints
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Examples
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SplitPrime
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Cyclotomic.CyclicSubextension
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.NumberField.Cyclotomic.NormValuation
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.Frobenius.FiberCount
import TauCeti.NumberTheory.NumberField.Frobenius.SplitBasis
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Counting.Ray.Ideal.Count
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.LatticeCount
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.MainTerm
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Support
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.PartialSums
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Reindex
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.Kummer.SUnitRadical
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.Padics.AbsoluteValue
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.QuadraticOrder.NormOne
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Filter.AtTopBot.Finset
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Preorder.Finite
import TauCeti.Order.WithBot
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel
import TauCeti.RepresentationTheory.Cyclic.Norm
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GaloisDescent.Range
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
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
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Lattice
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.ClassGroup.CoprimeRepresentative
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.DedekindDomain.Different.Monogenic
import TauCeti.RingTheory.DedekindDomain.Different.Trace
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
import TauCeti.RingTheory.DiscreteValuationRing.Norm
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Pointwise
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.Ideal.Span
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
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.FixedPoints.ResidueField
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.RamificationGroup.UnitFiltration
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra
import TauCeti.RingTheory.Localization.AsSubring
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
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.RingTheory.Norm.CharpolyRev
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Norm.Filtration
import TauCeti.RingTheory.Norm.Henselian
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Subsemiring.SpanSingleton
import TauCeti.RingTheory.Support.Basic
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.IsIntegral
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.EqMod
import TauCeti.RingTheory.Valuation.Integral.OfValuationLeOne
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Orthogonality
import TauCeti.RingTheory.Valuation.Polynomial.Weighted
import TauCeti.RingTheory.Valuation.PowSubPow
import TauCeti.RingTheory.Valuation.RootMonic
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
import TauCeti.RingTheory.Valuation.ValuativeRel.Discrete
import TauCeti.RingTheory.Valuation.ValuativeRel.Henselian
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Algebra.Norm
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.DirectedIntersection
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Burnside
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Step
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Topology.Algebra.InfiniteSum.PiProd
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Module.DualContinuity
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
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
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Closure
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Instances.Real.TSupport
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Maps.LocalSections
import TauCeti.Topology.OpenPartialHomeomorph.Box
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.Pi
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Laurent
import all TauCeti.Analysis.Contour.Residue.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauCeti.RingTheory.HahnSeries.Map
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.CMPoints
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.Congruence.AwayInt
import all TauTrack.HeegnerBridge.Congruence.CyclotomicDescent
import all TauTrack.HeegnerBridge.Heegner
import all TauTrack.HeegnerBridge.Roots
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.Kolyvagin.RingClassTower

/-!
# Level-free Kronecker quotient and universal integrality at Heegner points

For any prime level `N`, any nonzero `M : ℤ`, and any function `F ∈ IsGamma0Fn N (AwayInt M)`:

1. **Hecke polynomial invariance and Fricke commutation** (`cyclicIsogenyPolynomial_smul_Gamma0`,
   `cyclicIsogenyPolynomial_fricke`): for any prime `ℓ ≠ N`, `cyclicIsogenyPolynomial ℓ F` is
   `Γ₀(N)`-invariant and commutes with the Fricke involution:
   `cyclicIsogenyPolynomial ℓ F (fricke N τ) = cyclicIsogenyPolynomial ℓ (F ∘ fricke N) τ`.
2. **Kronecker quotient** (`kroneckerQuot`, `isGamma0Fn_kroneckerQuot`): for any prime `ℓ ≠ N` with
   `ℓ ∤ M`, the divided difference
   `kroneckerQuot ℓ F k τ = ((cyclicIsogenyPolynomial ℓ F τ).coeff k - ((X - C (F τ^ℓ)) * (X^ℓ - C (F τ))).coeff k) / ℓ`
   again belongs to `IsGamma0Fn N (AwayInt M)`.
3. **Universal integrality** (`exists_monic_poly_j_eval_eq_zero`, `valuation_heegnerValue_le_one`,
   `exists_pow_mul_isIntegral_int_heegnerValue`): for ANY `h ∈ IsGamma0Fn N (AwayInt M)`, the
   `SL₂(ℤ)`-invariant polynomial `∏ᵢ (X - orbitVal N h τ i)` has coefficients in `(AwayInt M)[j]`
   (using `shiftProd_laurent_descent` at `q = N`, with no assumption on `N` vs `M`). Consequently,
   the ring-class-field value `heegnerValue` of `h` at ANY Heegner point has valuation `≤ 1` at
   every place of residue characteristic `ℓ ∤ M` (even if the place divides the Vandermonde
   discriminant `D(j(c))`), and `M^e * heegnerValue` is integral over `ℤ` for some `e : ℕ`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField ValuativeRel IsLocalRing
open TauCeti TauCeti.ModularForm TauCeti.UpperHalfPlane FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Kolyvagin
open scoped MatrixGroups Manifold LaurentSeries ValuativeRel

noncomputable section

namespace TauTrack.HeegnerBridge.Congruence

/-! ## `Γ₀(N)`-invariance of `cyclicIsogenyPolynomial ℓ F` for `ℓ ≠ N` -/

theorem repsRightMulFactor_mem_Gamma0_of_ne {N ℓ : ℕ} (hN : N.Prime) (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) {A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)}
    (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
    repsRightMulFactor (by exact_mod_cast hℓ.ne_zero) γ⁻¹ A ∈ Gamma0 N := by
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  set g := repsRightMulFactor hℓne γ⁻¹ A
  set B := repsRightMul hℓne γ⁻¹ A
  have hB : B ∈ FixedDetMatrices.reps (ℓ : ℤ) := repsRightMul_mem_reps hℓne γ⁻¹ A
  have hArep : A ∈ FixedDetMatrices.reps (ℓ : ℤ) := (FixedDetMatrices.mem_primitiveReps.mp hA).1
  have hmat : (g : Matrix (Fin 2) (Fin 2) ℤ) * A.val =
      B.val * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℤ) * (A.val * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
        B.val := by
      have h1 : B.val = (g • traceFormulaMatrixRight γ⁻¹ A).val := rfl
      simpa [FixedDetMatrices.smul_coe, val_traceFormulaMatrixRight] using h1.symm
    calc (g : Matrix (Fin 2) (Fin 2) ℤ) * A.val
        = ((g : Matrix (Fin 2) (Fin 2) ℤ) * A.val) *
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) *
              ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
            have : (γ : Matrix (Fin 2) (Fin 2) ℤ) *
                ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.SpecialLinearGroup.coe_one]
            rw [this, Matrix.mul_one]
      _ = ((g : Matrix (Fin 2) (Fin 2) ℤ) * (A.val * (γ : Matrix (Fin 2) (Fin 2) ℤ))) *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
            simp only [Matrix.mul_assoc]
      _ = B.val * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by rw [hmul]
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hmat
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hArep.1, hB.1, mul_zero, add_zero,
    zero_mul, zero_add] at h10
  have hγinv : (N : ℤ) ∣ (γ⁻¹ : SL(2, ℤ)) 1 0 :=
    (CongruenceSubgroup.mem_Gamma0_iff_dvd).mp (Subgroup.inv_mem _ hγ)
  have hdvd : (N : ℤ) ∣ g 1 0 * A.val 0 0 := by
    rw [h10]
    exact dvd_mul_of_dvd_right hγinv _
  have hNp : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
  have hnot : ¬ ((N : ℤ) ∣ A.val 0 0) := by
    intro hNa
    have hNℓ : (N : ℤ) ∣ (ℓ : ℤ) := by
      have hdet := FixedDetMatrices.apply_zero_zero_mul_apply_one_one hArep.1
      rw [← hdet]
      exact dvd_mul_of_dvd_left hNa _
    have hNnat : N ∣ ℓ := by exact_mod_cast hNℓ
    rcases hℓ.eq_one_or_self_of_dvd N hNnat with h1 | hNeq
    · exact hN.ne_one h1
    · exact hℓN hNeq.symm
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  exact (hNp.dvd_or_dvd hdvd).resolve_right hnot

theorem cyclicIsogenyPolynomial_smul_Gamma0 {N ℓ : ℕ} [NeZero ℓ] (hN : N.Prime) (hℓ : ℓ.Prime)
    (hℓN : ℓ ≠ N) {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    cyclicIsogenyPolynomial ℓ F (γ • τ) = cyclicIsogenyPolynomial ℓ F τ := by
  classical
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hSL : ∀ (g : SL(2, ℤ)) (z : ℍ),
      Matrix.SpecialLinearGroup.mapGL ℝ g • z = g • z :=
    fun _ _ ↦ (MulAction.compHom_smul_def _ _ _).symm
  have hperm (A : FixedDetMatrix (Fin 2) ℤ ℓ)
      (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
      Polynomial.X - Polynomial.C (F (FixedDetMatrices.toGLReal hℓne A • (γ • τ))) =
        Polynomial.X - Polynomial.C
          (F (FixedDetMatrices.toGLReal hℓne (repsRightMul hℓne γ⁻¹ A) • τ)) := by
    rw [toGLReal_repsRightMul, inv_inv, mul_smul, mul_smul, hSL, hSL,
      hF _ (repsRightMulFactor_mem_Gamma0_of_ne hN hℓ hℓN hγ hA)]
  rw [cyclicIsogenyPolynomial, cyclicIsogenyPolynomial, Finset.prod_congr rfl hperm,
    ← Finset.prod_image (f := fun A ↦
      Polynomial.X - Polynomial.C (F (FixedDetMatrices.toGLReal hℓne A • τ)))
      (repsRightMul_injOn_primitiveReps hℓne γ⁻¹),
    image_repsRightMul_primitiveReps]

/-! ## Exact Fricke commutation of `cyclicIsogenyPolynomial ℓ` -/

private theorem toGLReal_infMat_smul_fricke {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hN : N.Prime)
    (hℓ : ℓ.Prime) (τ : ℍ) :
    FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • fricke N τ =
      fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
        (shiftMat ℓ ⟨0, hℓ.pos⟩) • τ) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne_zero
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  apply UpperHalfPlane.ext
  rw [toGLReal_infMat_smul, scaleGL_smul_eq, UpperHalfPlane.coe_pos_real_smul, coe_fricke,
    coe_fricke, toGLReal_shiftMat_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul]
  simp only [posN, Complex.real_smul, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_add,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp [hNne, hℓne, hτ]

private theorem toGLReal_shiftMat_zero_smul_fricke {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hN : N.Prime)
    (hℓ : ℓ.Prime) (τ : ℍ) :
    FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ ⟨0, hℓ.pos⟩) • fricke N τ =
      fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • τ) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne_zero
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  apply UpperHalfPlane.ext
  rw [toGLReal_shiftMat_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul,
    coe_fricke, coe_fricke, toGLReal_infMat_smul, scaleGL_smul_eq,
    UpperHalfPlane.coe_pos_real_smul]
  simp only [posN, Complex.real_smul, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_add,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp [hNne, hℓne, hτ]

/-- **Exact Fricke commutation**: for distinct primes `N, ℓ` and any `Γ₀(N)`-invariant `F`,
`cyclicIsogenyPolynomial ℓ F (fricke N τ) = cyclicIsogenyPolynomial ℓ (F ∘ fricke N) τ`. -/
theorem cyclicIsogenyPolynomial_fricke {N ℓ : ℕ} [NeZero N] [NeZero ℓ]
    (hN : N.Prime) (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) (τ : ℍ) :
    cyclicIsogenyPolynomial ℓ F (fricke N τ) =
      cyclicIsogenyPolynomial ℓ (F ∘ fricke N) τ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hN_zmod_ne : (N : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ N := (ZMod.natCast_eq_zero_iff N ℓ).mp h0
    rcases hN.eq_one_or_self_of_dvd ℓ hdvd with h1 | heq
    · exact hℓ.ne_one h1
    · exact hℓN heq
  -- Involution `b ↦ b'` on `{b : Fin ℓ | b ≠ 0}` satisfying `N * b * b' ≡ -1 (mod ℓ)`.
  let invFin : Fin ℓ → Fin ℓ := fun b ↦
    if (b : ℕ) = 0 then ⟨0, hℓ.pos⟩
    else ⟨((-( (N : ZMod ℓ) * (b : ZMod ℓ) ))⁻¹).val, ZMod.val_lt _⟩
  have hinv_zero : invFin ⟨0, hℓ.pos⟩ = ⟨0, hℓ.pos⟩ := by simp [invFin]
  have hb_zmod_ne : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 → (b : ZMod ℓ) ≠ 0 := fun b hb0 h0 ↦ by
    have hdvd : ℓ ∣ (b : ℕ) := (ZMod.natCast_eq_zero_iff (b : ℕ) ℓ).mp h0
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd
    exact absurd b.isLt (not_lt_of_ge hle)
  have hinv_ne_zero : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 → (invFin b : ℕ) ≠ 0 := fun b hb0 ↦ by
    simp only [invFin, hb0, ↓reduceIte]
    have hprod_ne : -((N : ZMod ℓ) * (b : ZMod ℓ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hN_zmod_ne (hb_zmod_ne b hb0))
    have hinv_ne : (-((N : ZMod ℓ) * (b : ZMod ℓ)))⁻¹ ≠ 0 := inv_ne_zero hprod_ne
    intro hval0
    exact hinv_ne ((ZMod.val_eq_zero _).mp hval0)
  have hinv_prod : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 →
      (N : ZMod ℓ) * (b : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) = -1 := fun b hb0 ↦ by
    simp only [invFin, hb0, ↓reduceIte, ZMod.natCast_zmod_val]
    have hprod_ne : (N : ZMod ℓ) * (b : ZMod ℓ) ≠ 0 := mul_ne_zero hN_zmod_ne (hb_zmod_ne b hb0)
    rw [inv_neg, mul_neg, mul_inv_cancel₀ hprod_ne]
  have hinv_invol : ∀ b : Fin ℓ, invFin (invFin b) = b := fun b ↦ by
    by_cases hb0 : (b : ℕ) = 0
    · have hb : b = ⟨0, hℓ.pos⟩ := Fin.ext hb0
      subst hb; simp [invFin]
    · have hb'0 := hinv_ne_zero b hb0
      apply Fin.ext
      have h1 := hinv_prod b hb0
      have h2 := hinv_prod (invFin b) hb'0
      have hprod_ne : (N : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) ≠ 0 :=
        mul_ne_zero hN_zmod_ne (hb_zmod_ne _ hb'0)
      have heqZ : ((invFin (invFin b) : ℕ) : ZMod ℓ) = (b : ZMod ℓ) := by
        apply mul_left_cancel₀ hprod_ne
        calc (N : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) * ((invFin (invFin b) : ℕ) : ZMod ℓ)
            = -1 := h2
          _ = (N : ZMod ℓ) * (b : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) := h1.symm
          _ = (N : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) * (b : ZMod ℓ) := by ring
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heqZ
      rwa [Nat.mod_eq_of_lt (invFin (invFin b)).isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  -- Key value identity for `b ≠ 0`: `F (shiftMat ℓ b • fricke N τ) = F (fricke N (shiftMat ℓ (invFin b) • τ))`.
  have hshift_pos : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 →
      F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) • fricke N τ) =
        F (fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
          (shiftMat ℓ (invFin b)) • τ)) := fun b hb0 ↦ by
    set b' := invFin b
    have hmod0 : (((N : ℤ) * (b : ℤ) * (b' : ℤ) + 1 : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      rw [hinv_prod b hb0, neg_add_cancel]
    obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hmod0
    have hdet : (ℓ : ℤ) * d - (-(b : ℤ)) * (-(N : ℤ) * (b' : ℤ)) = 1 := by linarith
    let γ : SL(2, ℤ) := ⟨!![(ℓ : ℤ), -(b : ℤ); -(N : ℤ) * (b' : ℤ), d], by
      simp only [Matrix.det_fin_two_of]; exact hdet⟩
    have hγ : γ ∈ Gamma0 N := by
      rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
      exact ⟨-(b' : ℤ), by change -(N : ℤ) * (b' : ℤ) = (N : ℤ) * -(b' : ℤ); ring⟩
    have hmapGL : ∀ r c : Fin 2,
        ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) r c =
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) r c : ℝ) := fun r c ↦ by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; simp
    have hshiftGL : ∀ (x : Fin ℓ) (r c : Fin 2),
        ((FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ x) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) r c = ((shiftMat ℓ x).val r c : ℝ) := fun _ _ _ ↦ rfl
    have hGL_eq :
        Matrix.SpecialLinearGroup.mapGL ℝ γ *
          FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) * frickeGL ℝ N =
        frickeGL ℝ N * FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b') := by
      apply Units.ext
      ext r c
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmapGL, hshiftGL]
      have hdetR : (ℓ : ℝ) * (d : ℝ) - (N : ℝ) * (b : ℝ) * (b' : ℝ) = 1 := by
        have : (ℓ : ℤ) * d - (N : ℤ) * (b : ℤ) * (b' : ℤ) = 1 := by linarith
        exact_mod_cast this
      fin_cases r <;> fin_cases c <;> simp [frickeGL, γ, shiftMat]
      · exact Or.inl (by ring)
      · linear_combination (N : ℝ) * hdetR
    have hSL : ∀ z : ℍ, γ • z = Matrix.SpecialLinearGroup.mapGL ℝ γ • z :=
      fun _ ↦ MulAction.compHom_smul_def _ _ _
    have hsmul : γ • (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) •
        fricke N τ) =
        fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b') • τ) := by
      rw [hSL, fricke, fricke, ← mul_smul, ← mul_smul, hGL_eq, mul_smul]
    rw [← hF γ hγ, hsmul]
  -- Split `shiftProd` into `b = 0` and `b ≠ 0`, swapping `infMat` with `shiftMat 0` and
  -- permuting `b ≠ 0` by `invFin`.
  rw [cyclicIsogenyPolynomial_eq_mul_shiftProd hℓ F (fricke N τ),
    cyclicIsogenyPolynomial_eq_mul_shiftProd hℓ (F ∘ fricke N) τ, shiftProd, shiftProd]
  have h0_mem : (⟨0, hℓ.pos⟩ : Fin ℓ) ∈ (Finset.univ : Finset (Fin ℓ)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ h0_mem]
  have hswap1 :
      F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • fricke N τ) =
      (F ∘ fricke N) (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
        (shiftMat ℓ ⟨0, hℓ.pos⟩) • τ) :=
    congrArg F (toGLReal_infMat_smul_fricke hN hℓ τ)
  have hswap2 :
      F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ ⟨0, hℓ.pos⟩) •
        fricke N τ) =
      (F ∘ fricke N) (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • τ) :=
    congrArg F (toGLReal_shiftMat_zero_smul_fricke hN hℓ τ)
  have hrest :
      ∏ b ∈ Finset.univ.erase (⟨0, hℓ.pos⟩ : Fin ℓ),
        (Polynomial.X - Polynomial.C
          (F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) • fricke N τ))) =
      ∏ b ∈ Finset.univ.erase (⟨0, hℓ.pos⟩ : Fin ℓ),
        (Polynomial.X - Polynomial.C
          ((F ∘ fricke N) (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
            (shiftMat ℓ b) • τ))) := by
    refine Finset.prod_bij' (fun b _ ↦ invFin b) (fun b _ ↦ invFin b) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      exact Finset.mem_erase.mpr ⟨fun h ↦ hinv_ne_zero b hb0 (congrArg Fin.val h), Finset.mem_univ _⟩
    · intro b hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      exact Finset.mem_erase.mpr ⟨fun h ↦ hinv_ne_zero b hb0 (congrArg Fin.val h), Finset.mem_univ _⟩
    · intro b _; exact hinv_invol b
    · intro b _; exact hinv_invol b
    · intro b hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      rw [hshift_pos b hb0]; rfl
  rw [hswap1, hswap2, hrest]
  ring

/-! ## The Kronecker quotient lies in `IsGamma0Fn N (AwayInt M)` -/

/-- The `k`-th Kronecker quotient of `F` at prime `ℓ`:
`((cyclicIsogenyPolynomial ℓ F τ).coeff k - ((X - C (F τ^ℓ)) * (X^ℓ - C (F τ))).coeff k) / ℓ`. -/
def kroneckerQuot (ℓ : ℕ) [NeZero ℓ] (F : ℍ → ℂ) (k : ℕ) (τ : ℍ) : ℂ :=
  ((cyclicIsogenyPolynomial ℓ F τ).coeff k -
    ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) *
      (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k) / (ℓ : ℂ)

/-- Explicit formula for `((X - C (a ^ ℓ)) * (X ^ ℓ - C a)).coeff k` in any commutative ring. -/
private theorem coeff_kroneckerModel {R : Type*} [CommRing R] (ℓ : ℕ) (a : R) (k : ℕ) :
    ((Polynomial.X - Polynomial.C (a ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C a)).coeff k =
      (if k = ℓ + 1 then 1 else 0) -
      (if k = ℓ then a ^ ℓ else 0) -
      (if k = 1 then a else 0) +
      (if k = 0 then a ^ (ℓ + 1) else 0) := by
  have hexp : (Polynomial.X - Polynomial.C (a ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C a) =
      Polynomial.X ^ (ℓ + 1) - Polynomial.C (a ^ ℓ) * Polynomial.X ^ ℓ -
        Polynomial.C a * Polynomial.X + Polynomial.C (a ^ (ℓ + 1)) := by
    rw [pow_succ, pow_succ, map_mul]
    ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C]
  have h1k : (if 1 = k then (1 : R) else 0) = if k = 1 then 1 else 0 := by
    simp only [eq_comm]
  rw [h1k]
  split_ifs <;> ring

/-- Helper: cusp-`∞` meromorphicity and `AwayInt M` `q`-expansion of `kroneckerQuot ℓ F k`. -/
private theorem kroneckerQuot_cusp {M : ℤ} {ℓ : ℕ} [NeZero ℓ] (hM : M ≠ 0) (hℓ : ℓ.Prime)
    (hℓM : ¬ ((ℓ : ℤ) ∣ M)) {F : ℍ → ℂ} (hF_mdiff : MDiff F)
    (hF_per : Function.Periodic (F ∘ ofComplex) 1) (hF_mer : MeromorphicAt (cuspFunction 1 F) 0)
    (hF_coeff : TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries (AwayInt M)) (k : ℕ) :
    MeromorphicAt (cuspFunction 1 (kroneckerQuot ℓ F k)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (kroneckerQuot ℓ F k) ∈ coeffSeries (AwayInt M) := by
  classical
  obtain ⟨FSeries, hFser⟩ := hF_coeff
  obtain ⟨hmer_c, cR, hcR_C, hcR_Z⟩ :=
    cyclicIsogenyPolynomial_laurent_descent_and_kronecker hℓ hF_mdiff hF_per hF_mer FSeries hFser
  -- Meromorphicity and `q`-expansion of the model polynomial's `k`-th coefficient.
  let modelFn : ℍ → ℂ := fun τ ↦
    ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k
  let dR : LaurentSeries (AwayInt M) :=
    ((Polynomial.X - Polynomial.C (FSeries ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C FSeries)).coeff k
  have hmodel_eq : modelFn =
      (fun _ ↦ if k = ℓ + 1 then (1 : ℂ) else 0) -
      (if k = ℓ then F ^ ℓ else 0) -
      (if k = 1 then F else 0) +
      (if k = 0 then F ^ (ℓ + 1) else 0) := by
    funext τ
    simp only [modelFn, Pi.add_apply, Pi.sub_apply, coeff_kroneckerModel]
    congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;> simp
  have hmer_if : ∀ {p : Prop} [Decidable p] {g : ℍ → ℂ},
      MeromorphicAt (cuspFunction 1 g) 0 → MeromorphicAt (cuspFunction 1 (if p then g else 0)) 0 := by
    intro p _ g hg
    split_ifs
    · exact hg
    · exact meromorphicAt_cuspFunction_const 0
  have hmer_model : MeromorphicAt (cuspFunction 1 modelFn) 0 := by
    rw [hmodel_eq]
    exact meromorphicAt_cuspFunction_add
      (meromorphicAt_cuspFunction_sub
        (meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_const _)
          (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)))
        (hmer_if hF_mer))
      (hmer_if (meromorphicAt_cuspFunction_pow hF_mer (ℓ + 1)))
  have hlau_if : ∀ {p : Prop} [Decidable p] {g : ℍ → ℂ},
      laurentQExpansion 1 (if p then g else 0) = if p then laurentQExpansion 1 g else 0 := by
    intro p _ g; split_ifs
    · rfl
    · exact laurentQExpansion_zero 1
  have hlau_model : HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) dR =
      laurentQExpansion 1 modelFn := by
    rw [hmodel_eq,
      laurentQExpansion_add
        (meromorphicAt_cuspFunction_sub
          (meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_const _)
            (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)))
          (hmer_if hF_mer))
        (hmer_if (meromorphicAt_cuspFunction_pow hF_mer (ℓ + 1))),
      laurentQExpansion_sub
        (meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_const _)
          (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)))
        (hmer_if hF_mer),
      laurentQExpansion_sub (meromorphicAt_cuspFunction_const _)
        (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)),
      laurentQExpansion_const, hlau_if, hlau_if, hlau_if,
      laurentQExpansion_pow hF_mer, laurentQExpansion_pow hF_mer]
    simp only [dR, coeff_kroneckerModel, map_add, map_sub]
    congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;>
      simp [hFser, map_pow]
  -- `kroneckerQuot ℓ F k` is `(c - modelFn) * ℓ⁻¹`, hence meromorphic at `0`.
  have hquot_eq : kroneckerQuot ℓ F k =
      (fun _ ↦ ((ℓ : ℂ)⁻¹)) * ((fun τ ↦ (cyclicIsogenyPolynomial ℓ F τ).coeff k) - modelFn) := by
    funext τ; simp [kroneckerQuot, modelFn, div_eq_inv_mul]
  have hmer_diff : MeromorphicAt (cuspFunction 1
      ((fun τ ↦ (cyclicIsogenyPolynomial ℓ F τ).coeff k) - modelFn)) 0 :=
    meromorphicAt_cuspFunction_sub (hmer_c k) hmer_model
  have hmer_quot : MeromorphicAt (cuspFunction 1 (kroneckerQuot ℓ F k)) 0 := by
    rw [hquot_eq]
    exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hmer_diff
  -- Every coefficient of `cR k - dR` is divisible by `ℓ` in `AwayInt M`.
  let φ : AwayInt M →+* ZMod ℓ := AwayInt.toZMod hM hℓ hℓM
  have hmod_zero : HahnSeries.mapRingHom φ (cR k - dR) = 0 := by
    rw [map_sub, hcR_Z φ k]
    have hdR_Z : HahnSeries.mapRingHom φ dR =
        ((Polynomial.X - Polynomial.C (HahnSeries.mapRingHom φ FSeries ^ ℓ)) *
          (Polynomial.X ^ ℓ - Polynomial.C (HahnSeries.mapRingHom φ FSeries))).coeff k := by
      simp only [dR, coeff_kroneckerModel, map_add, map_sub]
      congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;> simp [map_pow]
    rw [hdR_Z, sub_self]
  have hdvd_coeff : ∀ n : ℤ, ∃ y : AwayInt M, (cR k - dR).coeff n = (ℓ : AwayInt M) * y := fun n ↦ by
    apply AwayInt.ker_toZMod hM hℓ hℓM
    have := congrArg (fun s : LaurentSeries (ZMod ℓ) ↦ s.coeff n) hmod_zero
    simpa [HahnSeries.coeff_mapRingHom] using this
  let divEll : ZeroHom (AwayInt M) (AwayInt M) :=
    ⟨fun x ↦ if hx : ∃ y : AwayInt M, x = (ℓ : AwayInt M) * y then hx.choose else 0, by
      have h0 : ∃ y : AwayInt M, (0 : AwayInt M) = (ℓ : AwayInt M) * y := ⟨0, by simp⟩
      simp only [h0, ↓reduceDIte]
      have hℓne : (ℓ : AwayInt M) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      exact (mul_eq_zero.mp h0.choose_spec.symm).resolve_left hℓne⟩
  let QSeries : LaurentSeries (AwayInt M) := (cR k - dR).map divEll
  have hℓQ : HahnSeries.C (ℓ : AwayInt M) * QSeries = cR k - dR := by
    ext n
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    have hcoeff_map : QSeries.coeff n = divEll ((cR k - dR).coeff n) := rfl
    rw [hcoeff_map]
    simp only [divEll, ZeroHom.coe_mk, hdvd_coeff n, ↓reduceDIte]
    exact congrArg AwayInt.val (hdvd_coeff n).choose_spec.symm
  refine ⟨hmer_quot, ⟨QSeries, ?_⟩⟩
  have hℓC_ne : (HahnSeries.C (ℓ : ℂ) : LaurentSeries ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 0) h0
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at this
    exact (Nat.cast_ne_zero.mpr hℓ.ne_zero) this
  apply mul_left_cancel₀ hℓC_ne
  have hLHS : HahnSeries.C (ℓ : ℂ) * HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) QSeries =
      HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) (cR k - dR) := by
    rw [← hℓQ, map_mul]
    congr 1
    ext n; simp
  rw [hLHS, map_sub, hcR_C k, hlau_model, hquot_eq,
    laurentQExpansion_mul (meromorphicAt_cuspFunction_const _) hmer_diff,
    laurentQExpansion_const, laurentQExpansion_sub (hmer_c k) hmer_model, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero), map_one, one_mul]

/-- **The Kronecker quotient lies in `IsGamma0Fn N (AwayInt M)`** for every prime `ℓ ≠ N` with
`ℓ ∤ M` and every `F ∈ IsGamma0Fn N (AwayInt M)`. -/
theorem isGamma0Fn_kroneckerQuot {N ℓ : ℕ} [NeZero N] [NeZero ℓ] {M : ℤ}
    (hN : N.Prime) (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N) (hM : M ≠ 0) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {F : ℍ → ℂ} (hF : IsGamma0Fn N (AwayInt M) F) (k : ℕ) :
    IsGamma0Fn N (AwayInt M) (kroneckerQuot ℓ F k) := by
  have hF_per : Function.Periodic (F ∘ ofComplex) 1 := periodic_of_Gamma0_inv N hF.inv
  have hFw_per : Function.Periodic ((F ∘ fricke N) ∘ ofComplex) 1 :=
    periodic_of_Gamma0_inv N hF.fricke.inv
  have hcusp_inf := kroneckerQuot_cusp hM hℓ hℓM hF.mdiff hF_per hF.mer hF.coeff k
  have hcusp_fr := kroneckerQuot_cusp hM hℓ hℓM hF.fricke.mdiff hFw_per hF.mer_fricke
    hF.coeff_fricke k
  have hcomp_fr : kroneckerQuot ℓ F k ∘ fricke N = kroneckerQuot ℓ (F ∘ fricke N) k := by
    funext τ
    simp only [Function.comp_apply, kroneckerQuot, cyclicIsogenyPolynomial_fricke hN hℓ hℓN hF.inv]
  have hmdiff_model : MDiff (fun τ : ℍ ↦
      ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k :
      ℍ → ℂ) := by
    have hfun : (fun τ : ℍ ↦ ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) *
        (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k) =
        fun τ ↦ (if k = ℓ + 1 then (1 : ℂ) else 0) -
          (if k = ℓ then F τ ^ ℓ else 0) - (if k = 1 then F τ else 0) +
          (if k = 0 then F τ ^ (ℓ + 1) else 0) :=
      funext fun τ ↦ coeff_kroneckerModel ℓ (F τ) k
    rw [hfun]
    have hm0 : MDiff (fun _ : ℍ ↦ if k = ℓ + 1 then (1 : ℂ) else 0) := mdifferentiable_const
    have hm1 : MDiff (fun τ : ℍ ↦ if k = ℓ then F τ ^ ℓ else (0 : ℂ)) := by
      by_cases hk : k = ℓ
      · simp only [hk, ↓reduceIte]; exact (hF.pow ℓ).mdiff
      · simp only [hk, ↓reduceIte]; exact mdifferentiable_const
    have hm2 : MDiff (fun τ : ℍ ↦ if k = 1 then F τ else (0 : ℂ)) := by
      by_cases hk : k = 1
      · simp only [hk, ↓reduceIte]; exact hF.mdiff
      · simp only [hk, ↓reduceIte]; exact mdifferentiable_const
    have hm3 : MDiff (fun τ : ℍ ↦ if k = 0 then F τ ^ (ℓ + 1) else (0 : ℂ)) := by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact (hF.pow (ℓ + 1)).mdiff
      · simp only [hk, ↓reduceIte]; exact mdifferentiable_const
    exact ((hm0.sub hm1).sub hm2).add hm3
  refine ⟨?_, ?_, hcusp_inf.1, hcusp_inf.2, ?_, ?_⟩
  · have hfun : kroneckerQuot ℓ F k = fun τ ↦
        ((cyclicIsogenyPolynomial ℓ F τ).coeff k -
          ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) *
            (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k) * (ℓ : ℂ)⁻¹ := by
      funext τ; simp [kroneckerQuot, div_eq_mul_inv]
    rw [hfun]
    exact ((mdiff_coeff_cyclicIsogenyPolynomial hF.mdiff k).sub hmdiff_model).mul
      mdifferentiable_const
  · intro γ hγ τ
    simp only [kroneckerQuot, cyclicIsogenyPolynomial_smul_Gamma0 hN hℓ hℓN hF.inv hγ τ,
      hF.inv γ hγ τ]
  · rw [hcomp_fr]; exact hcusp_fr.1
  · rw [hcomp_fr]; exact hcusp_fr.2

/-! ## Universal integrality of `heegnerValue` for any `h ∈ IsGamma0Fn N (AwayInt M)` -/

/-- The `SL₂(ℤ)`-invariant monic polynomial over the fibre of `X₀(N) → X(1)` for `h`. -/
def orbitPoly (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) : ℂ[X] :=
  ∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (orbitVal N h τ i))

theorem orbitPoly_eq_mul_shiftProd (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    orbitPoly N h τ = (Polynomial.X - Polynomial.C (h τ)) * shiftProd N (h ∘ fricke N) τ := by
  simp only [orbitPoly, Fin.prod_univ_succ, orbitVal_zero, orbitVal_succ, shiftProd, shift,
    Function.comp_apply]

theorem orbitPoly_monic (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    (orbitPoly N h τ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem orbitPoly_natDegree (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    (orbitPoly N h τ).natDegree = N + 1 := by
  rw [orbitPoly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp

theorem orbitPoly_eval_self (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    (orbitPoly N h τ).eval (h τ) = 0 := by
  rw [orbitPoly_eq_mul_shiftProd, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul]

section OrbitPolySL2Z

local instance (N : ℕ) [NeZero N] : Fintype (SL(2, ℤ) ⧸ Gamma0 N) :=
  Subgroup.fintypeQuotientOfFiniteIndex

private theorem orbitPoly_eq_prod_cosetVal {N : ℕ} [NeZero N] (hN : N.Prime) {h : ℍ → ℂ}
    (hh : ∀ γ ∈ Gamma0 N, ∀ τ, h (γ • τ) = h τ) (τ : ℍ) :
    orbitPoly N h τ =
      ∏ q : SL(2, ℤ) ⧸ Gamma0 N, (Polynomial.X - Polynomial.C (cosetVal hh τ q)) := by
  rw [orbitPoly, ← (cosetOf_bijective hN).prod_comp
    (fun q ↦ Polynomial.X - Polynomial.C (cosetVal hh τ q))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [cosetVal_cosetOf]

theorem orbitPoly_smul {N : ℕ} [NeZero N] (hN : N.Prime) {h : ℍ → ℂ}
    (hh : ∀ γ ∈ Gamma0 N, ∀ τ, h (γ • τ) = h τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    orbitPoly N h (γ • τ) = orbitPoly N h τ := by
  rw [orbitPoly_eq_prod_cosetVal hN hh, orbitPoly_eq_prod_cosetVal hN hh]
  rw [← Equiv.prod_comp (MulAction.toPerm (γ⁻¹ : SL(2, ℤ)) : Equiv.Perm (SL(2, ℤ) ⧸ Gamma0 N))
    (fun q ↦ Polynomial.X - Polynomial.C (cosetVal hh τ q))]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [cosetVal_smul]; rfl

end OrbitPolySL2Z

/-- **Monic polynomial relation over `R[j]` for every `h ∈ IsGamma0Fn N R`**: for any integral
domain `R` of characteristic zero and any prime level `N` (including `N = 2`, with no coprimality
assumption on `N`), there exist polynomials `P : Fin (N + 1) → R[X]` such that
`h τ ^ (N + 1) + ∑ k : Fin (N + 1), aeval (j τ) (P k) * h τ ^ k = 0` for all `τ : ℍ`. -/
theorem exists_monic_poly_j_eval_eq_zero {N : ℕ} [NeZero N] {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Algebra R ℂ] (hN : N.Prime) {h : ℍ → ℂ} (hh : IsGamma0Fn N R h) :
    ∃ P : Fin (N + 1) → R[X], ∀ τ : ℍ,
      h τ ^ (N + 1) + ∑ k : Fin (N + 1), aeval (j τ) (P k) * h τ ^ (k : ℕ) = 0 := by
  obtain ⟨HSeries, hHser⟩ := hh.coeff
  obtain ⟨HwSeries, hHwser⟩ := hh.coeff_fricke
  have hHw_per : Function.Periodic ((h ∘ fricke N) ∘ ofComplex) 1 :=
    periodic_of_Gamma0_inv N hh.fricke.inv
  obtain ⟨hmer_sh, cSh, hcSh_C, -⟩ :=
    shiftProd_laurent_descent hN hh.fricke.mdiff hHw_per hh.mer_fricke HwSeries hHwser
  have hcoeff_split : ∀ k : ℕ,
      (fun τ : ℍ ↦ (orbitPoly N h τ).coeff k) =
        match k with
        | 0 => -(h * fun τ ↦ (shiftProd N (h ∘ fricke N) τ).coeff 0)
        | m + 1 => (fun τ ↦ (shiftProd N (h ∘ fricke N) τ).coeff m) -
            (h * fun τ ↦ (shiftProd N (h ∘ fricke N) τ).coeff (m + 1)) := fun k ↦ by
    funext τ
    rw [orbitPoly_eq_mul_shiftProd, sub_mul, Polynomial.coeff_sub]
    cases k with
    | zero => simp [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero]
    | succ m => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  have hpoly_k : ∀ k : Fin (N + 1), ∃ Pk : R[X], ∀ τ : ℍ,
      aeval (j τ) Pk = (orbitPoly N h τ).coeff (k : ℕ) := fun k ↦ by
    have hmdiff_k : MDiff fun τ : ℍ ↦ (orbitPoly N h τ).coeff (k : ℕ) := by
      refine mdiff_coeff_prod_X_sub_C _ _ (fun i _ ↦ ?_) (k : ℕ)
      refine Fin.cases hh.mdiff (fun b ↦ ?_) i
      exact (hh.mdiff.comp (mdifferentiable_fricke N)).comp (mdifferentiable_shift N b)
    have hinv_k : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
        (orbitPoly N h (γ • τ)).coeff (k : ℕ) = (orbitPoly N h τ).coeff (k : ℕ) :=
      fun γ τ ↦ congrArg (fun Q : ℂ[X] ↦ Q.coeff (k : ℕ)) (orbitPoly_smul hN hh.inv γ τ)
    have hmer_k : MeromorphicAt (cuspFunction 1 fun τ ↦ (orbitPoly N h τ).coeff (k : ℕ)) 0 := by
      rw [hcoeff_split (k : ℕ)]
      cases (k : ℕ) with
      | zero => exact meromorphicAt_cuspFunction_neg (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh 0))
      | succ m =>
        exact meromorphicAt_cuspFunction_sub (hmer_sh m)
          (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh (m + 1)))
    have hser_k : laurentQExpansion 1 (fun τ ↦ (orbitPoly N h τ).coeff (k : ℕ)) ∈ coeffSeries R := by
      rw [hcoeff_split (k : ℕ)]
      cases (k : ℕ) with
      | zero =>
        refine ⟨-(HSeries * cSh 0), ?_⟩
        rw [map_neg, map_mul, hHser, hcSh_C 0,
          laurentQExpansion_neg (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh 0)),
          laurentQExpansion_mul hh.mer (hmer_sh 0)]
      | succ m =>
        refine ⟨cSh m - HSeries * cSh (m + 1), ?_⟩
        rw [map_sub, map_mul, hHser, hcSh_C m, hcSh_C (m + 1),
          laurentQExpansion_sub (hmer_sh m) (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh (m + 1))),
          laurentQExpansion_mul hh.mer (hmer_sh (m + 1))]
    refine exists_aeval_j_eq (R := R) hmdiff_k hinv_k hmer_k fun n _ ↦ ?_
    exact mem_coeffSeries.mp hser_k n
  choose P hP using hpoly_k
  refine ⟨P, fun τ ↦ ?_⟩
  have hlc : (orbitPoly N h τ).coeff (N + 1) = 1 := by
    rw [← orbitPoly_natDegree N h τ]
    exact (orbitPoly_monic N h τ).coeff_natDegree
  have hev := orbitPoly_eval_self N h τ
  rw [Polynomial.eval_eq_sum_range, orbitPoly_natDegree, Finset.sum_range_succ, hlc, one_mul,
    add_comm, ← Fin.sum_univ_eq_sum_range] at hev
  rw [← hev]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by rw [hP k τ]

/-- Pulling the monic `R[j]`-relation back to the ring class field `K[f]` at any Heegner point. -/
theorem exists_monic_poly_jRCF_eval_heegnerValue {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ}
    {h : ℍ → ℂ} (hh : IsGamma0Fn N (AwayInt M) h)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ∃ P : Fin (N + 1) → (AwayInt M)[X],
      let z := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
      z ^ (N + 1) + ∑ k : Fin (N + 1),
        (P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
          (jRCF K hK ψ f c) * z ^ (k : ℕ) = 0 := by
  obtain ⟨P, hP⟩ := exists_monic_poly_j_eval_eq_zero (Fact.out : N.Prime) hh
  refine ⟨P, ?_⟩
  dsimp only
  set z := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
  have hτ := heegnerTau_spec hK ψ H f hNf c
  have hpsi_z : RatExpr.psiRCF ψ f z = h (heegnerTau hK ψ H f hNf c) :=
    psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ
  have hpsi_j : RatExpr.psiRCF ψ f (jRCF K hK ψ f c) = j (heegnerTau hK ψ H f hNf c) := by
    rw [RatExpr.psiRCF_jRCF, hτ.1]
  apply RatExpr.psiRCF_injective ψ f
  rw [map_zero, map_add, map_pow, map_sum, hpsi_z]
  have hterm : ∀ k : Fin (N + 1),
      RatExpr.psiRCF ψ f ((P k).eval₂
        ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M)) (jRCF K hK ψ f c) *
        z ^ (k : ℕ)) =
      aeval (j (heegnerTau hK ψ H f hNf c)) (P k) * h (heegnerTau hK ψ H f hNf c) ^ (k : ℕ) := by
    intro k
    rw [map_mul, map_pow, hpsi_z, Polynomial.hom_eval₂, hpsi_j, Polynomial.aeval_def]
    congr 2
    ext x
    change RatExpr.psiRCF ψ f (algebraMap ℚ (ringClassFieldOf K f) x.val) = algebraMap (AwayInt M) ℂ x
    rw [eq_ratCast, map_ratCast, AwayInt.algebraMap_complex_apply]
  simp_rw [hterm]
  exact hP (heegnerTau hK ψ H f hNf c)

/-- **Universal valuation bound**: for ANY `h ∈ IsGamma0Fn N (AwayInt M)` (`M ≠ 0`), ANY ring hom
`ι : K[f] →+* F` into a valued field `F` of residue characteristic `ℓ ∤ M`, and ANY class `c`, the
Heegner value of `h` at `c` lies in `𝒪[F]` (even if the place divides `D(j(c))`). -/
theorem valuation_heegnerValue_le_one {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ} (hM : M ≠ 0)
    {h : ℍ → ℂ} (hh : IsGamma0Fn N (AwayInt M) h)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    {F : Type*} [Field F] [CharZero F] [ValuativeRel F] {ℓ : ℕ} [CharP 𝓀[F] ℓ]
    (hℓM : ¬ ((ℓ : ℤ) ∣ M)) (ι : ringClassFieldOf K f →+* F) :
    ValuativeRel.valuation F
      (ι (heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c)) ≤ 1 := by
  obtain ⟨P, hP⟩ := exists_monic_poly_jRCF_eval_heegnerValue hh hK ψ H f hNf hunit hnd c
  set z := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
  set v := ValuativeRel.valuation F
  -- `jRCF c` is integral over `ℤ`, hence `v (ι (jRCF c)) ≤ 1`.
  have hj_le : v (ι (jRCF K hK ψ f c)) ≤ 1 := by
    obtain ⟨Q, hQ_monic, hQ_eval⟩ := isIntegral_jRCF hK ψ f c
    have hQ_F : (Q.map (Int.castRingHom (AwayInt M))).eval₂
        ((algebraMap ℚ F).comp (AwayInt.toRatHom M)) (ι (jRCF K hK ψ f c)) = 0 := by
      rw [Polynomial.eval₂_map]
      have h1 := congrArg ι hQ_eval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      convert h1 using 2
      ext n; simp
    exact AwayInt.valuation_le_one_of_isIntegral hM hℓM (hQ_monic.map _) hQ_F
  -- Every `x : AwayInt M` maps to an element of `F` with `v ≤ 1`.
  have hM_unit : IsUnit (M : 𝒪[F]) := by
    by_contra hnu
    have hmem : (M : 𝒪[F]) ∈ maximalIdeal 𝒪[F] := (mem_maximalIdeal _).mpr hnu
    have hres0 : residue 𝒪[F] (M : 𝒪[F]) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_intCast] at hres0
    exact hℓM ((CharP.intCast_eq_zero_iff 𝓀[F] ℓ M).mp hres0)
  let φO : AwayInt M →+* 𝒪[F] := AwayInt.toRingHomOfIsUnit hM hM_unit
  have haway_le : ∀ x : AwayInt M, v (algebraMap ℚ F x.val) ≤ 1 := fun x ↦ by
    obtain ⟨a, k, hx⟩ := AwayInt.exists_int_div_pow hM x
    have h1 : (M : AwayInt M) ^ k * x = (a : AwayInt M) := by
      apply AwayInt.ext
      rw [AwayInt.val_mul, AwayInt.val_pow, AwayInt.val_intCast, AwayInt.val_intCast, hx]
      exact mul_div_cancel₀ _ (pow_ne_zero k (Int.cast_ne_zero.mpr hM))
    have h2 : (M : F) ^ k * ((φO x : 𝒪[F]) : F) = (a : F) := by
      have := congrArg (fun t : AwayInt M ↦ ((φO t : 𝒪[F]) : F)) h1
      simpa only [map_mul, map_pow, map_intCast, Subring.coe_mul, Subring.coe_pow,
        Subring.coe_intCast] using this
    have hMF : (M : F) ≠ 0 := Int.cast_ne_zero.mpr hM
    have h3 : ((φO x : 𝒪[F]) : F) = algebraMap ℚ F x.val := by
      apply mul_left_cancel₀ (pow_ne_zero k hMF)
      rw [h2, hx, map_div₀, map_intCast, map_pow, map_intCast,
        mul_div_cancel₀ _ (pow_ne_zero k hMF)]
    rw [← h3]
    exact (φO x).prop
  -- Each coefficient `ι ((P k)(jRCF c))` has `v ≤ 1`.
  have hPk_le : ∀ k : Fin (N + 1),
      v (ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
        (jRCF K hK ψ f c))) ≤ 1 := fun k ↦ by
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range]
    refine Valuation.map_sum_le v fun i _ ↦ ?_
    rw [map_mul, map_pow]
    have hcoeff_eq : ι (((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
        ((P k).coeff i)) = algebraMap ℚ F ((P k).coeff i).val := by
      change ι (algebraMap ℚ (ringClassFieldOf K f) ((P k).coeff i).val) = _
      rw [eq_ratCast, map_ratCast, eq_ratCast]
    rw [RingHom.comp_apply, hcoeff_eq]
    calc v (algebraMap ℚ F ((P k).coeff i).val) * v (ι (jRCF K hK ψ f c)) ^ i
        ≤ 1 * 1 ^ i := mul_le_mul' (haway_le _) (pow_le_pow_left' hj_le i)
      _ = 1 := by simp
  -- Ultrametric triangle inequality on `ι z ^ (N + 1) + ∑ k, c_k * ι z ^ k = 0`.
  have hF_rel : ι z ^ (N + 1) + ∑ k : Fin (N + 1),
      ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
        (jRCF K hK ψ f c)) * ι z ^ (k : ℕ) = 0 := by
    have := congrArg ι hP
    simpa only [map_zero, map_add, map_pow, map_sum, map_mul] using this
  by_contra hgt
  push Not at hgt
  have hsum_lt :
      v (∑ k : Fin (N + 1),
        ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
          (jRCF K hK ψ f c)) * ι z ^ (k : ℕ)) < v (ι z ^ (N + 1)) := by
    refine Valuation.map_sum_lt v
      (by rw [map_pow]; exact (pow_pos (zero_lt_one.trans hgt) (N + 1)).ne') fun k _ ↦ ?_
    rw [map_mul, map_pow, map_pow]
    calc v (ι ((P k).eval₂ _ _)) * v (ι z) ^ (k : ℕ)
        ≤ 1 * v (ι z) ^ (k : ℕ) := mul_le_mul_of_nonneg_right (hPk_le k) zero_le
      _ = v (ι z) ^ (k : ℕ) := one_mul _
      _ < v (ι z) ^ (N + 1) := pow_lt_pow_right₀ hgt k.isLt
  have heq : v (ι z ^ (N + 1)) =
      v (∑ k : Fin (N + 1),
        ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
          (jRCF K hK ψ f c)) * ι z ^ (k : ℕ)) := by
    rw [eq_neg_of_add_eq_zero_left hF_rel, Valuation.map_neg]
  exact hsum_lt.ne heq.symm

/-- **Cleared-denominator `ℤ`-integrality**: for ANY `h ∈ IsGamma0Fn N (AwayInt M)` (`M ≠ 0`),
there exists `e : ℕ` such that `M ^ e * heegnerValue h` is integral over `ℤ`. -/
theorem exists_pow_mul_isIntegral_int_heegnerValue {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ}
    (hM : M ≠ 0) {h : ℍ → ℂ} (hh : IsGamma0Fn N (AwayInt M) h)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ∃ e : ℕ, IsIntegral ℤ ((M : ringClassFieldOf K f) ^ e *
      heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c) := by
  classical
  obtain ⟨P, hP⟩ := exists_monic_poly_jRCF_eval_heegnerValue hh hK ψ H f hNf hunit hnd c
  set L := ringClassFieldOf K f
  set z : L := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
  set jC : L := jRCF K hK ψ f c
  -- Common power `M^e` clearing denominators across all coefficients of all `P k`.
  let S : Finset (Fin (N + 1) × ℕ) :=
    Finset.univ.biUnion fun k : Fin (N + 1) ↦ (P k).support.image fun i ↦ (k, i)
  obtain ⟨e, he⟩ := AwayInt.exists_common_pow_mul_int hM S fun p ↦ (P p.1).coeff p.2
  have hck_int : ∀ k : Fin (N + 1),
      IsIntegral ℤ ((M : L) ^ e *
        (P k).eval₂ ((algebraMap ℚ L).comp (AwayInt.toRatHom M)) jC) := fun k ↦ by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine IsIntegral.sum _ fun i hi ↦ ?_
    have hmem : (k, i) ∈ S :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    obtain ⟨a, ha⟩ := he (k, i) hmem
    have haL : (M : L) ^ e * algebraMap ℚ L ((P k).coeff i).val = (a : L) := by
      have := congrArg (algebraMap ℚ L) ha
      simpa [map_mul, map_pow] using this
    have hmul : (M : L) ^ e *
        (((algebraMap ℚ L).comp (AwayInt.toRatHom M)) ((P k).coeff i) * jC ^ i) =
        (a : L) * jC ^ i := by
      change (M : L) ^ e * (algebraMap ℚ L ((P k).coeff i).val * jC ^ i) = _
      rw [← mul_assoc, haL]
    rw [hmul]
    exact IsIntegral.mul (isIntegral_intCast (n := a)) ((isIntegral_jRCF hK ψ f c).pow i)
  -- Scale the monic degree-(N+1) relation for `z` by `M^(e*(N+1))` to make `M^e * z` integral
  -- over `integralClosure ℤ L`, hence over `ℤ`.
  let O := integralClosure ℤ L
  let coeffO : Fin (N + 1) → O := fun k ↦
    ⟨(M : L) ^ (e * (N - (k : ℕ))) *
      ((M : L) ^ e * (P k).eval₂ ((algebraMap ℚ L).comp (AwayInt.toRatHom M)) jC),
      IsIntegral.mul ((isIntegral_intCast (n := M)).pow _) (hck_int k)⟩
  let Q : O[X] := Polynomial.X ^ (N + 1) + ∑ k : Fin (N + 1), Polynomial.C (coeffO k) * Polynomial.X ^ (k : ℕ)
  have hQ_monic : Q.Monic := by
    have hdeg : (∑ k : Fin (N + 1), Polynomial.C (coeffO k) * Polynomial.X ^ (k : ℕ)).degree <
        ((N + 1 : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun k _ ↦
          (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)
    exact Polynomial.monic_X_pow_add hdeg
  have hQ_eval : Polynomial.eval₂ (algebraMap O L) ((M : L) ^ e * z) Q = 0 := by
    change Polynomial.eval₂RingHom (algebraMap O L) ((M : L) ^ e * z) Q = 0
    simp only [Q, map_add, map_pow, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hterm : ∀ k : Fin (N + 1),
        (Polynomial.C (coeffO k) * Polynomial.X ^ (k : ℕ)).eval₂ (algebraMap O L) ((M : L) ^ e * z) =
        (M : L) ^ (e * (N + 1)) *
          ((P k).eval₂ ((algebraMap ℚ L).comp (AwayInt.toRatHom M)) jC * z ^ (k : ℕ)) := fun k ↦ by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow, ← pow_mul]
      have hexp : e * (N - (k : ℕ)) + e + e * (k : ℕ) = e * (N + 1) := by
        have hk : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
        have : (N - (k : ℕ)) + 1 + (k : ℕ) = N + 1 := by omega
        calc e * (N - (k : ℕ)) + e + e * (k : ℕ)
            = e * ((N - (k : ℕ)) + 1 + (k : ℕ)) := by ring
          _ = e * (N + 1) := by rw [this]
      change ((M : L) ^ (e * (N - (k : ℕ))) *
          ((M : L) ^ e * (P k).eval₂ _ jC)) * ((M : L) ^ (e * (k : ℕ)) * z ^ (k : ℕ)) = _
      calc ((M : L) ^ (e * (N - (k : ℕ))) * ((M : L) ^ e * (P k).eval₂ _ jC)) *
            ((M : L) ^ (e * (k : ℕ)) * z ^ (k : ℕ))
          = (M : L) ^ (e * (N - (k : ℕ)) + e + e * (k : ℕ)) *
              ((P k).eval₂ _ jC * z ^ (k : ℕ)) := by rw [pow_add, pow_add]; ring
        _ = (M : L) ^ (e * (N + 1)) * ((P k).eval₂ _ jC * z ^ (k : ℕ)) := by rw [hexp]
    simp_rw [hterm]
    rw [mul_pow, ← pow_mul, ← Finset.mul_sum, ← mul_add, hP, mul_zero]
  have hintO : IsIntegral O ((M : L) ^ e * z) := ⟨Q, hQ_monic, hQ_eval⟩
  exact ⟨e, isIntegral_trans (R := ℤ) (A := O) (B := L) _ hintO⟩

end TauTrack.HeegnerBridge.Congruence
