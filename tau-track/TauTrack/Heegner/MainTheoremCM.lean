module

public import TauTrack.Heegner.AlgebraicEndomorphism
public import TauTrack.Heegner.ModularPolynomialKronecker
public import TauTrack.Kolyvagin.RingClassTower
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
public import TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
public import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.Orders.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
public import TauCeti.NumberTheory.NumberField.Global.Orders.Lattice
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Units.Hom
import all Mathlib.Algebra.Homology.ShortComplex.Basic
import all Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import all Mathlib.Algebra.LieRinehartAlgebra.Defs
import all Mathlib.Algebra.Module.Submodule.RestrictScalars
import all Mathlib.Algebra.MvPolynomial.Eval
import all Mathlib.Algebra.Polynomial.Eval.Defs
import all Mathlib.Algebra.Polynomial.Laurent
import all Mathlib.AlgebraicTopology.SimplexCategory.Defs
import all Mathlib.CategoryTheory.Action.Basic
import all Mathlib.CategoryTheory.Bicategory.Free
import all Mathlib.CategoryTheory.Category.Bipointed
import all Mathlib.CategoryTheory.Category.Pointed
import all Mathlib.CategoryTheory.DifferentialObject
import all Mathlib.CategoryTheory.Endofunctor.Algebra
import all Mathlib.CategoryTheory.Galois.Prorepresentability
import all Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import all Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import all Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import all Mathlib.CategoryTheory.Localization.CalculusOfFractions
import all Mathlib.CategoryTheory.Localization.Resolution
import all Mathlib.CategoryTheory.Monad.Algebra
import all Mathlib.CategoryTheory.Monoidal.Free.Basic
import all Mathlib.CategoryTheory.MorphismProperty.Comma
import all Mathlib.CategoryTheory.Preadditive.Mat
import all Mathlib.CategoryTheory.Presentable.ColimitPresentation
import all Mathlib.CategoryTheory.Shift.SingleFunctors
import all Mathlib.CategoryTheory.Sites.Hypercover.One
import all Mathlib.CategoryTheory.Sites.Hypercover.Zero
import all Mathlib.CategoryTheory.Square
import all Mathlib.Combinatorics.SimpleGraph.Maps
import all Mathlib.FieldTheory.Fixed
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.LinearAlgebra.RootSystem.Hom
import all Mathlib.ModelTheory.Basic
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.RingTheory.ClassGroup.Basic
import all Mathlib.RingTheory.Extension.Basic
import all Mathlib.RingTheory.Extension.Generators
import all Mathlib.RingTheory.FractionalIdeal.Basic
import all Mathlib.RingTheory.MvPolynomial.Homogeneous
import all Mathlib.RingTheory.MvPowerSeries.Evaluation
import all Mathlib.RingTheory.PowerSeries.Evaluation
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.Analysis.Complex.UpperHalfPlane.FixedDetMatrices
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Analysis.Contour.Residue.Basic
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.Geometry.Hodge.Morphism
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import all TauCeti.NumberTheory.BinaryQuadraticForm.Content
import all TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
import all TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Class
import all TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import all TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import all TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import all TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
import all TauCeti.NumberTheory.NumberField.Global.Orders.Hom
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.Global.Orders.ProperIdeal
import all TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
import all TauCeti.NumberTheory.NumberField.RamifiedPrimes
import all TauCeti.NumberTheory.NumberField.ResidueDegree
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import all TauCeti.NumberTheory.QuadraticOrder.Embedding
import all TauCeti.NumberTheory.QuadraticOrder.Field
import all TauCeti.NumberTheory.Supernatural
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauCeti.RepresentationTheory.RestrictScalars
import all TauCeti.RepresentationTheory.Subrepresentation
import all TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.AlgebraicEndomorphism
import all TauTrack.Heegner.ModularPolynomialKronecker
import all TauTrack.Kolyvagin.RingClassTower
import Mathlib.Analysis.Convex.Between
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.Probability.Independence.Basic
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Echelon.Cert
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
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
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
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
import Mathlib.CategoryTheory.Comma.CatCommSq
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.ComposableArrows
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Products.Bifunctor
import Mathlib.Combinatorics.Enumerative.DoubleCounting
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

/-!
# Level-1 First Main Theorem of Complex Multiplication

For an arbitrary imaginary quadratic number field `K`, conductor `f ≥ 1`, order
`O_f = ℤ + f 𝓞 K = intAddMulOrder K f`, and fixed complex embedding
`ψ : SeparableClosure K →+* ℂ`, this file establishes the Level-1 First Main Theorem of
Complex Multiplication without DVR isogeny reduction, using only:
- the integral Hilbert class polynomial `H_{D_f} ∈ ℤ[X]` from `AlgebraicEndomorphism`,
- the modular polynomial `Φ_p ∈ ℤ[X, Y]` and Kronecker congruence from
  `ModularPolynomialKronecker`,
- global class field theory (`ringClassField`, `ringClassArtinEquiv`) and Chebotarev density
  from `TauCeti`, and
- a purely group-theoretic global sign rigidity lemma (`abelian_action_sign_rigidity`).

## Main results

1. `abelian_action_sign_rigidity`: if a commutative group `G` acts on itself with
   `g • x ∈ {g * x, g⁻¹ * x}` for all `g, x`, then either `g • x = g * x` globally or
   `g • x = g⁻¹ * x` globally.
2. `jPic`, `jPic_injective`, `isRoot_hilbertClassPolynomial_jPic_iff`,
   `evalModularPoly_jPic_picClass`, `evalModularPoly_jPic_conductor_lower`, and
   `conductor_lower_unique_of_inert`: the complex `j`-invariants of `Pic O_f` biject with the
   roots of `H_{D_f}`, satisfy `Φ_p(j(c), j([𝔭_f] c)) = 0` for degree-1 primes `𝔭 ∤ f`, and
   satisfy the unique conductor-lowering relation
   `Φ_ℓ(j_{fℓ}(c), j_f(c')) = 0 ↔ c' = picMap c` for inert primes `ℓ ∤ f`.
3. `splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf`, `jRCF`, `isIntegral_jRCF`,
   `cmSign`, `ringClassArtinEquiv_jRCF`, and `adjoin_jRCF_eq_top`: the Hilbert class polynomial
   splits in `ringClassFieldOf K f`, each root `jRCF K hK ψ f c` is an algebraic integer
   generating `ringClassFieldOf K f` over `K`, and `ringClassArtinEquiv O_f g` acts on `jRCF`
   by `c ↦ g * c` or `c ↦ g⁻¹ * c` with a single global sign `cmSign K hK ψ f`.
4. `sign_eq_of_inert_mul`: for an inert prime `ℓ ∤ f` and any level `f` where `Pic O_f` has an
   element of order `> 2`, `cmSign K hK ψ (f * ℓ) = cmSign K hK ψ f`.
-/

@[expose] public section

noncomputable section

open Polynomial NumberField IsDedekindDomain
open TauCeti TauCeti.BinaryQuadraticForm TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.AlgebraicEndomorphism TauTrack.Heegner.ModularPolynomial
open TauTrack.Kolyvagin
open scoped Classical NumberField nonZeroDivisors

namespace TauTrack.Heegner.MainTheoremCM

/-! ### Section 1: Pure Group-Theoretic Global Sign Rigidity -/

/-- **Global sign rigidity for abelian group self-actions.** If a commutative group `G` acts on
itself so that every `g, x : G` satisfies `g • x = g * x` or `g • x = g⁻¹ * x`, then the sign
is globally constant: either `∀ g x, g • x = g * x` or `∀ g x, g • x = g⁻¹ * x`. -/
theorem abelian_action_sign_rigidity {G : Type*} [CommGroup G] (act : G → G → G)
    (h_one : ∀ x : G, act 1 x = x)
    (h_mul : ∀ g₁ g₂ x : G, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (h : ∀ g x : G, act g x = g * x ∨ act g x = g⁻¹ * x) :
    (∀ g x : G, act g x = g * x) ∨ (∀ g x : G, act g x = g⁻¹ * x) := by
  have hfree : ∀ g x : G, act g x = x → g = 1 := by
    intro g x hgx
    rcases h g x with h1 | h2
    · exact mul_right_cancel (by rw [← h1, hgx, one_mul])
    · exact inv_eq_one.mp (mul_right_cancel (by rw [← h2, hgx, one_mul]))
  have hinv : ∀ g x : G, act g x = g * x → act g⁻¹ x = g⁻¹ * x := by
    intro g x hgx
    rcases h g⁻¹ x with h1 | h2
    · exact h1
    · rw [inv_inv] at h2
      have hsq : act (g * g) x = x := by
        calc act (g * g) x = act g (act g x) := h_mul g g x
          _ = act g (act g⁻¹ x) := by rw [hgx, ← h2]
          _ = act (g * g⁻¹) x := (h_mul g g⁻¹ x).symm
          _ = x := by rw [mul_inv_cancel, h_one]
      have hgg : g * g = 1 := hfree (g * g) x hsq
      have hgeq : g⁻¹ = g := eq_comm.mp (eq_inv_of_mul_eq_one_left hgg)
      rw [h2, hgeq]
  have hfixed : ∀ x : G, (∀ g : G, act g x = g * x) ∨ (∀ g : G, act g x = g⁻¹ * x) := by
    intro x
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨b, hb_ne⟩, ⟨a, ha_ne⟩⟩ := hnot
    have ha : act a x = a * x := (h a x).resolve_right ha_ne
    have hb : act b x = b⁻¹ * x := (h b x).resolve_left hb_ne
    have ha2 : a ≠ a⁻¹ := fun heq ↦ ha_ne (by rw [ha, ← heq])
    have hb2 : b ≠ b⁻¹ := fun heq ↦ hb_ne (by rw [hb, ← heq])
    have hab1 : act (a * b) x = a * b * x ∨ act (a * b) x = a⁻¹ * b⁻¹ * x := by
      rcases h (a * b) x with h1 | h2
      · exact Or.inl h1
      · right; rw [h2, mul_inv]
    have hab2 : act (a * b) x = a * b⁻¹ * x ∨ act (a * b) x = a⁻¹ * b⁻¹ * x := by
      rw [h_mul, hb]
      rcases h a (b⁻¹ * x) with h1 | h2
      · left; rw [h1, mul_assoc]
      · right; rw [h2, mul_assoc]
    have hab3 : act (a * b) x = a * b * x ∨ act (a * b) x = a * b⁻¹ * x := by
      rw [mul_comm a b, h_mul, ha]
      rcases h b (a * x) with h1 | h2
      · left; rw [h1, ← mul_assoc, mul_comm b a]
      · right; rw [h2, ← mul_assoc, mul_comm b⁻¹ a]
    have ht_inv : (a * b)⁻¹ = a * b := by
      rcases hab1 with h1 | h1
      · rcases hab2 with h2 | h2
        · have heq : a * b * x = a * b⁻¹ * x := h1.symm.trans h2
          exact absurd (mul_left_cancel (mul_right_cancel heq)) hb2
        · have heq : a * b * x = a⁻¹ * b⁻¹ * x := h1.symm.trans h2
          have hmul : a * b = a⁻¹ * b⁻¹ := mul_right_cancel heq
          rw [mul_inv, ← hmul]
      · rcases hab3 with h3 | h3
        · have heq : a⁻¹ * b⁻¹ * x = a * b * x := h1.symm.trans h3
          have hmul : a⁻¹ * b⁻¹ = a * b := mul_right_cancel heq
          rw [mul_inv, hmul]
        · have heq : a⁻¹ * b⁻¹ * x = a * b⁻¹ * x := h1.symm.trans h3
          have ha' : a⁻¹ = a := mul_right_cancel (mul_right_cancel heq)
          exact absurd ha'.symm ha2
    have ht_act : ∀ y : G, act (a * b) y = a * b * y := fun y ↦ by
      rcases h (a * b) y with h1 | h2
      · exact h1
      · rwa [ht_inv] at h2
    have hb_eq : act b x = b * x := by
      calc act b x = act ((a * b) * a⁻¹) x := by
            congr 1; rw [mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]
        _ = act (a * b) (act a⁻¹ x) := h_mul (a * b) a⁻¹ x
        _ = a * b * (act a⁻¹ x) := ht_act (act a⁻¹ x)
        _ = a * b * (a⁻¹ * x) := by rw [hinv a x ha]
        _ = b * x := by rw [mul_comm a b, mul_assoc, ← mul_assoc a, mul_inv_cancel, one_mul]
    exact hb_ne hb_eq
  rcases hfixed 1 with hpos | hneg
  · left
    intro g x
    have hx : act x (1 : G) = x := by rw [hpos x, mul_one]
    calc act g x = act g (act x (1 : G)) := by rw [hx]
      _ = act (g * x) (1 : G) := (h_mul g x 1).symm
      _ = g * x := by rw [hpos (g * x), mul_one]
  · right
    intro g x
    have hx : act x⁻¹ (1 : G) = x := by rw [hneg x⁻¹, inv_inv, mul_one]
    calc act g x = act g (act x⁻¹ (1 : G)) := by rw [hx]
      _ = act (g * x⁻¹) (1 : G) := (h_mul g x⁻¹ 1).symm
      _ = (g * x⁻¹)⁻¹ := by rw [hneg (g * x⁻¹), mul_one]
      _ = g⁻¹ * x := by rw [mul_inv, inv_inv, mul_comm]

/-! ### Section 2: Lattice `j`-invariants of `Pic (intAddMulOrder K f)` and Roots of `H_{D_f}` -/

section LatticeJInvariants

variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]

omit [NumberField K] in
/-- Every complex embedding of a totally complex number field is non-real. -/
private lemma not_isReal_of_isTotallyComplex (ι : K →+* ℂ) :
    ¬ ComplexEmbedding.IsReal ι := by
  intro hreal
  have hcomp := IsTotallyComplex.isComplex (InfinitePlace.mk ι)
  have hr : (InfinitePlace.mk ι).IsReal := InfinitePlace.isReal_mk_iff.mpr hreal
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr hcomp) hr

/-- The positive integer `|f² · discr K| = -f² · discr K` parametrizing the Hilbert class
polynomial of `intAddMulOrder K f` for an imaginary quadratic field `K`. -/
def orderDiscrNat (f : ℕ) : ℕ :=
  (-((f : ℤ) ^ 2 * NumberField.discr K)).natAbs

omit [IsTotallyComplex K] in
instance instNeZeroOrderDiscrNat (f : ℕ) [NeZero f] : NeZero (orderDiscrNat K f) :=
  ⟨by
    unfold orderDiscrNat
    rw [Int.natAbs_ne_zero, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne f)))
      (NumberField.discr_ne_zero K)⟩

variable {K}

lemma neg_orderDiscrNat_eq (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] :
    -(orderDiscrNat K f : ℤ) = (f : ℤ) ^ 2 * NumberField.discr K := by
  have hD0 : NumberField.discr K < 0 := IsTotallyComplex.discr_lt_zero hK
  have hneg : (f : ℤ) ^ 2 * NumberField.discr K < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos f))) hD0
  unfold orderDiscrNat
  omega

lemma orderDiscrNat_ne_zero (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] :
    orderDiscrNat K f ≠ 0 := by
  have hD0 : NumberField.discr K < 0 := IsTotallyComplex.discr_lt_zero hK
  have hneg : (f : ℤ) ^ 2 * NumberField.discr K < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos f))) hD0
  have heq := neg_orderDiscrNat_eq hK f
  omega

lemma neZero_orderDiscrNat (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] :
    NeZero (orderDiscrNat K f) :=
  ⟨orderDiscrNat_ne_zero hK f⟩

lemma neg_orderDiscrNat_emod_four (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] :
    (-(orderDiscrNat K f : ℤ)) % 4 = 0 ∨ (-(orderDiscrNat K f : ℤ)) % 4 = 1 := by
  rw [neg_orderDiscrNat_eq hK f]
  exact Int.sq_mul_emod_four_eq_zero_or_one
    (TauCeti.NumberField.discr_emod_four_eq_zero_or_one K) f

omit [IsTotallyComplex K] in
/-- A non-real complex embedding maps any `ℚ`-spanning pair `{v₀, v₁}` of `K` to an
`ℝ`-linearly independent pair in `ℂ`. -/
private lemma linearIndependent_real_of_span_rat_eq_top {ι : K →+* ℂ}
    (hι : ¬ ComplexEmbedding.IsReal ι) {v₀ v₁ : K}
    (hv : Submodule.span ℚ {v₀, v₁} = ⊤) :
    LinearIndependent ℝ ![ι v₀, ι v₁] := by
  have hcoord : ∀ x : K, ∃ p q : ℚ, (p : ℂ) * ι v₀ + q * ι v₁ = ι x := by
    intro x
    obtain ⟨p, q, h⟩ := Submodule.mem_span_pair.mp (hv ▸ Submodule.mem_top : x ∈ _)
    refine ⟨p, q, ?_⟩
    rw [← h, Rat.smul_def, Rat.smul_def, map_add, map_mul, map_mul, map_ratCast, map_ratCast]
  have hdet : (ι v₀).re * (ι v₁).im - (ι v₁).re * (ι v₀).im ≠ 0 := by
    intro hD
    obtain ⟨p₁, q₁, h₁⟩ := hcoord 1
    rw [map_one] at h₁
    have h₁re := congrArg Complex.re h₁
    have h₁im := congrArg Complex.im h₁
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, zero_mul, sub_zero, add_zero, Complex.one_re,
    Complex.one_im] at h₁re h₁im
    apply hι
    refine ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ ?_)
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im]
    obtain ⟨p, q, hx⟩ := hcoord x
    rw [← hx]
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul,
      add_zero]
    linear_combination -((p : ℝ) * (ι v₀).im + q * (ι v₁).im) * h₁re +
      ((p : ℝ) * (ι v₀).re + q * (ι v₁).re) * h₁im + ((q : ℝ) * p₁ - p * q₁) * hD
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul] at hg
  have hre := congrArg Complex.re hg
  have him := congrArg Complex.im hg
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at hre him
  have hg0 : g 0 = 0 := by
    have h0 : g 0 * ((ι v₀).re * (ι v₁).im - (ι v₁).re * (ι v₀).im) = 0 := by
      linear_combination (ι v₁).im * hre - (ι v₁).re * him
    exact (mul_eq_zero.mp h0).resolve_right hdet
  have hg1 : g 1 = 0 := by
    have h1 : g 1 * ((ι v₀).re * (ι v₁).im - (ι v₁).re * (ι v₀).im) = 0 := by
      linear_combination (ι v₀).re * him - (ι v₀).im * hre
    exact (mul_eq_zero.mp h1).resolve_right hdet
  fin_cases i
  · exact hg0
  · exact hg1

/-- Every nonzero fractional ideal `I` of an order `O` in an imaginary quadratic field `K` embeds
under `ι : K →+* ℂ` as the period lattice of a `PeriodPair`. -/
private lemma exists_periodPair_lattice_eq (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ)
    {O : NumberFieldOrder K}
    {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} (hI : I ≠ 0) :
    ∃ L : PeriodPair, (L.lattice : Set ℂ) = ι '' (I : Set K) := by
  obtain ⟨b, hb⟩ := O.exists_basis_restrictScalars_eq_span hI
  set b' := b.reindex (finCongr hK)
  have hrange : Set.range b = {b' 0, b' 1} := by
    rw [← b.range_reindex (finCongr hK)]
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  have hspan : Submodule.span ℚ {b' 0, b' 1} = ⊤ := by
    rw [← hrange]; exact b.span_eq
  refine ⟨⟨ι (b' 0), ι (b' 1),
    linearIndependent_real_of_span_rat_eq_top (not_isReal_of_isTotallyComplex K ι) hspan⟩, ?_⟩
  have hI' : (I : Set K) = Submodule.span ℤ {b' 0, b' 1} := by
    rw [← hrange, ← hb, Submodule.coe_restrictScalars, FractionalIdeal.coeToSet_coeToSubmodule]
  rw [hI', PeriodPair.lattice]
  simpa [Set.image_pair] using
    congrArg SetLike.coe (Submodule.map_span ι.toIntAlgHom.toLinearMap {b' 0, b' 1}).symm

/-- Existence of a `PeriodPair` with lattice `ι(I)` for any invertible fractional ideal `I`. -/
lemma exists_periodPair_of_invertible (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ)
    {O : NumberFieldOrder K} (I : O.invertibleProperFractionalIdeals) :
    ∃ L : PeriodPair, (L.lattice : Set ℂ) =
      ι '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :=
  exists_periodPair_lattice_eq hK ι (O.invertible_isProper I).ne_zero

omit [IsTotallyComplex K] in
/-- For a proper fractional ideal `I` of `O`, the left order of `ι(I)` is `ι(O)`. -/
private lemma leftOrder_lattice_eq_map_of_isProper {ι : K →+* ℂ} {O : NumberFieldOrder K}
    {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
    (hI : O.IsProperFractionalIdeal I) {L : PeriodPair} (hL : (L.lattice : Set ℂ) = ι '' I) :
    L.lattice.leftOrder = O.toSubalgebra.map ι.toIntAlgHom := by
  have hmem : ∀ z, z ∈ L.lattice ↔ ∃ y ∈ I, ι y = z := fun z ↦ by
    rw [← SetLike.mem_coe, hL]; rfl
  obtain ⟨y₀, hy₀, hιy₀⟩ := (hmem _).mp L.ω₁_mem_lattice
  replace hιy₀ : ι y₀ ≠ 0 := hιy₀ ▸ L.ω₁_ne_zero
  refine Subalgebra.toSubring_injective ?_
  ext α
  rw [Subalgebra.mem_toSubring, Submodule.mem_leftOrder_iff, Subalgebra.mem_toSubring,
    Subalgebra.mem_map]
  constructor
  · intro h
    obtain ⟨y₁, -, e⟩ := (hmem _).mp (h _ ((hmem _).mpr ⟨y₀, hy₀, rfl⟩))
    have hα : ι (y₁ / y₀) = α := by rw [map_div₀, e, mul_div_cancel_right₀ _ hιy₀]
    refine ⟨y₁ / y₀, ?_, hα⟩
    have hmul : y₁ / y₀ ∈ O.multiplierRing I :=
      (O.mem_multiplierRing_iff I _).mpr fun y hy ↦ by
      obtain ⟨y', hy', e'⟩ := (hmem _).mp (h _ ((hmem _).mpr ⟨y, hy, rfl⟩))
      rwa [ι.injective (e'.trans (by rw [map_mul, hα]) : ι y' = ι (y₁ / y₀ * y))] at hy'
    rwa [(O.isProperFractionalIdeal_def I).mp hI] at hmul
  · rintro ⟨x, hx, rfl⟩ z hz
    obtain ⟨y, hy, rfl⟩ := (hmem _).mp hz
    have hxy : x * y ∈ I := (O.mem_multiplierRing_iff I x).mp
      (O.order_le_multiplierRing I hx) y hy
    exact (hmem _).mpr ⟨x * y, hxy, map_mul ι x y⟩

omit [IsTotallyComplex K] in
/-- Rescaling a lattice `L` with `L.lattice = ι(I)` by `ι(x)` gives the lattice of `(x) * I`. -/
private lemma lattice_smul_eq_image_spanSingleton_mul {ι : K →+* ℂ} {O : NumberFieldOrder K}
    {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = ι '' I) (x : Kˣ) :
    (((Units.map ι.toMonoidHom x) • L).lattice : Set ℂ) =
      ι '' (FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I :
        FractionalIdeal _ K) := by
  have hmem : ∀ z, z ∈ L.lattice ↔ ∃ y ∈ I, ι y = z := fun z ↦ by
    rw [← SetLike.mem_coe, hL]; rfl
  ext z
  simp only [SetLike.mem_coe, PeriodPair.lattice_smul, Submodule.mem_map, LinearMap.mulLeft_apply,
    Set.mem_image, FractionalIdeal.mem_singleton_mul, hmem]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨ι y, ⟨y, hy, rfl⟩, by simp⟩

variable (K)

/-- The complex `j`-invariant of a Picard class `c : Pic (intAddMulOrder K f)` under a complex
embedding `ι : K →+* ℂ`: the `j`-invariant of the period lattice `ι(I)` for any invertible
fractional ideal `I` representing `c`. -/
def jPicOfEmbedding (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ) (f : ℕ) [NeZero f]
    (c : Pic (intAddMulOrder K f)) : ℂ :=
  (exists_periodPair_of_invertible hK ι ((intAddMulOrder K f).mkPic_surjective c).choose).choose
    |>.weierstrassCurve.j

variable {K}

/-- Evaluation of `jPicOfEmbedding` on `O.mkPic I` via any `PeriodPair` with lattice `ι(I)`. -/
lemma jPicOfEmbedding_mkPic_eq (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ)
    (f : ℕ) [NeZero f]
    (I : (intAddMulOrder K f).invertibleProperFractionalIdeals) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) =
      ι '' (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K)) :
    jPicOfEmbedding K hK ι f ((intAddMulOrder K f).mkPic I) = L.weierstrassCurve.j := by
  unfold jPicOfEmbedding
  let I₀ := ((intAddMulOrder K f).mkPic_surjective ((intAddMulOrder K f).mkPic I)).choose
  have hI₀ : (intAddMulOrder K f).mkPic I₀ = (intAddMulOrder K f).mkPic I :=
    ((intAddMulOrder K f).mkPic_surjective ((intAddMulOrder K f).mkPic I)).choose_spec
  let L₀ := (exists_periodPair_of_invertible hK ι I₀).choose
  have hL₀ : (L₀.lattice : Set ℂ) =
      ι '' (I₀ : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :=
    (exists_periodPair_of_invertible hK ι I₀).choose_spec
  have hquot : (intAddMulOrder K f).mkPic (I₀ * I⁻¹) = 1 := by
    rw [map_mul, map_inv, hI₀, mul_inv_cancel]
  obtain ⟨x, hx⟩ := ClassGroup.mk_eq_one_iff_exists.mp hquot
  have hI₀_eq : (I₀ : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) (x : K) *
        I := by
    have h1 : I₀ = toPrincipalIdeal (intAddMulOrder K f).toSubalgebra K x * I := by
      have := congrArg (· * I) hx; simpa [mul_assoc] using this.symm
    rw [h1, Units.val_mul, coe_toPrincipalIdeal]
  have hL₀_eq : L₀.lattice = ((Units.map ι.toMonoidHom x) • L).lattice := by
    apply SetLike.coe_injective
    rw [hL₀, hI₀_eq, lattice_smul_eq_image_spanSingleton_mul hL x]
  exact PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul hL₀_eq

/-- **Injectivity of `jPicOfEmbedding`**: distinct classes in `Pic (intAddMulOrder K f)` have
distinct `j`-invariants. -/
theorem jPicOfEmbedding_injective (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ)
    (f : ℕ) [NeZero f] :
    Function.Injective (jPicOfEmbedding K hK ι f) := by
  set O := intAddMulOrder K f
  intro c₁ c₂ h
  obtain ⟨I₁, rfl⟩ := O.mkPic_surjective c₁
  obtain ⟨I₂, rfl⟩ := O.mkPic_surjective c₂
  obtain ⟨L₁, hL₁⟩ := exists_periodPair_of_invertible hK ι I₁
  obtain ⟨L₂, hL₂⟩ := exists_periodPair_of_invertible hK ι I₂
  rw [jPicOfEmbedding_mkPic_eq hK ι f I₁ hL₁, jPicOfEmbedding_mkPic_eq hK ι f I₂ hL₂] at h
  have hhom : PeriodPairHomothetyClass.mk L₁ = PeriodPairHomothetyClass.mk L₂ :=
    PeriodPairHomothetyClass.j_injective (by
      simpa only [PeriodPairHomothetyClass.j_mk] using h)
  obtain ⟨u, hu⟩ := PeriodPair.homothetic_def.mp (PeriodPairHomothetyClass.mk_eq_mk_iff.mp hhom)
  obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr (O.invertible_isProper I₁).ne_zero)
  have hu_mem : (u : ℂ) * ι x₁ ∈ L₂.lattice := by
    rw [hu, PeriodPair.mul_mem_lattice_smul_iff]
    change ι x₁ ∈ (L₁.lattice : Set ℂ)
    rw [hL₁]
    exact ⟨x₁, hx₁, rfl⟩
  have hmem2 : (u : ℂ) * ι x₁ ∈ ι ''
      (I₂ : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := hL₂ ▸ hu_mem
  obtain ⟨x₂, hx₂, hx₂eq⟩ := hmem2
  have hx₂0 : x₂ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx₂eq
    exact mul_ne_zero u.ne_zero (map_ne_zero_iff ι ι.injective |>.mpr hx₁0) hx₂eq.symm
  let α : Kˣ := Units.mk0 (x₂ / x₁) (div_ne_zero hx₂0 hx₁0)
  have hια : ι (α : K) = (u : ℂ) := by
    simp only [α, Units.val_mk0, map_div₀, hx₂eq, mul_div_cancel_right₀ _
      (map_ne_zero_iff ι ι.injective |>.mpr hx₁0)]
  have hIeq : (toPrincipalIdeal O.toSubalgebra K α) * I₁ = I₂ := by
    apply Units.ext
    apply FractionalIdeal.ext
    intro y
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
    have hy2 : y ∈ (I₂ : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) ↔
        ι y ∈ L₂.lattice := by
      change y ∈ _ ↔ ι y ∈ (L₂.lattice : Set ℂ)
      rw [hL₂]
      exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ ι.injective hzy ▸ hz⟩
    rw [hy2, hu, PeriodPair.lattice_smul, Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨ι z, ?_, ?_⟩
      · change ι z ∈ (L₁.lattice : Set ℂ); rw [hL₁]; exact ⟨z, hz, rfl⟩
      · simp [LinearMap.mulLeft_apply, ← hια, map_mul]
    · rintro ⟨w, hw, hwy⟩
      have hw1 : w ∈ ι '' (I₁ : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :=
        hL₁ ▸ hw
      obtain ⟨z, hz, rfl⟩ := hw1
      refine ⟨z, hz, ι.injective ?_⟩
      simp only [LinearMap.mulLeft_apply] at hwy
      rw [map_mul, hια, hwy]
  rw [← hIeq, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]

/-- The order `intAddMulOrder K f` has the same Picard group cardinality as the canonical
quadratic order `QuadraticOrder.numberFieldOrder (-(orderDiscrNat K f))`. -/
theorem natCard_pic_intAddMulOrder_eq_natDegree_hilbertClassPolynomial
    (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] :
    haveI : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
    Nat.card (Pic (intAddMulOrder K f)) =
      (hilbertClassPolynomial (orderDiscrNat K f)).natDegree := by
  have : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
  set n := orderDiscrNat K f
  have hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1 := neg_orderDiscrNat_emod_four hK f
  rw [natDegree_hilbertClassPolynomial_eq_nat_card_pic n hn]
  have hD : (-n : ℤ) = (f : ℤ) ^ 2 * NumberField.discr K := neg_orderDiscrNat_eq hK f
  have hD0 : (-n : ℤ) < 0 := Int.neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n))
  have : Fact (¬ IsSquare (-n : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  obtain ⟨δ, hδ⟩ := Multiquadratic.exists_sq_eq_discr hK
  have hfδ : ((f : K) * δ) ^ 2 = ((-n : ℤ) : K) := by
    rw [mul_pow, hδ, hD]; push_cast; ring
  let e : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 ≃ₐ[ℚ] K :=
    QuadraticOrder.algEquivOfSqrt (-n : ℤ) ((f : K) * δ) hfδ hK
  have hord : QuadraticOrder.numberFieldOrderOfSqrt (-n : ℤ) hn ((f : K) * δ) hfδ hK =
      intAddMulOrder K f :=
    QuadraticOrder.numberFieldOrderOfSqrt_eq_intAddMulOrder hK hn hD ((f : K) * δ) hfδ
  let O₁ := QuadraticOrder.numberFieldOrder (-n : ℤ) hn
  let O₂ := intAddMulOrder K f
  have hmap1 : ∀ ⦃x : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0⦄,
      x ∈ O₁.toSubalgebra → e x ∈ O₂.toSubalgebra := fun x hx ↦ by
    change e x ∈ (intAddMulOrder K f).toSubalgebra
    rw [← hord, QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra]
    exact ⟨x, hx, rfl⟩
  have hmap2 : ∀ ⦃y : K⦄, y ∈ O₂.toSubalgebra → e.symm y ∈ O₁.toSubalgebra :=
    fun y hy ↦ by
    change y ∈ (intAddMulOrder K f).toSubalgebra at hy
    rw [← hord, QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change e.symm (e x) ∈ O₁.toSubalgebra
    rw [e.symm_apply_apply]
    exact hx
  let f₁ : NumberFieldOrder.Hom O₁ O₂ := ⟨e.toRingHom, hmap1⟩
  let f₂ : NumberFieldOrder.Hom O₂ O₁ := ⟨e.symm.toRingHom, hmap2⟩
  have h12 : f₁.comp f₂ = NumberFieldOrder.Hom.id O₂ :=
    NumberFieldOrder.Hom.ext fun y ↦ e.apply_symm_apply y
  have h21 : f₂.comp f₁ = NumberFieldOrder.Hom.id O₁ :=
    NumberFieldOrder.Hom.ext fun x ↦ e.symm_apply_apply x
  let picEquiv : Pic O₁ ≃ Pic O₂ :=
    { toFun := f₁.mapPic
      invFun := f₂.mapPic
      left_inv := fun c ↦ by
        have := congrArg (fun φ : Pic O₁ →* Pic O₁ ↦ φ c)
          ((NumberFieldOrder.Hom.mapPic_comp f₂ f₁).symm.trans
            (by rw [h21, NumberFieldOrder.Hom.mapPic_id]))
        exact this
      right_inv := fun c ↦ by
        have := congrArg (fun φ : Pic O₂ →* Pic O₂ ↦ φ c)
          ((NumberFieldOrder.Hom.mapPic_comp f₁ f₂).symm.trans
            (by rw [h12, NumberFieldOrder.Hom.mapPic_id]))
        exact this }
  exact (Nat.card_congr picEquiv).symm

/-- Every `jPicOfEmbedding K hK ι f c` is a root of `hilbertClassPolynomial`. -/
theorem isRoot_hilbertClassPolynomial_jPicOfEmbedding (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    haveI : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
    (hilbertClassPolynomial (orderDiscrNat K f)).IsRoot (jPicOfEmbedding K hK ι f c) := by
  have : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
  let O := intAddMulOrder K f
  set n := orderDiscrNat K f
  have hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1 := neg_orderDiscrNat_emod_four hK f
  obtain ⟨I, rfl⟩ := O.mkPic_surjective c
  obtain ⟨L, hL⟩ := exists_periodPair_of_invertible hK ι I
  rw [jPicOfEmbedding_mkPic_eq hK ι f I hL]
  have hleft : L.lattice.leftOrder =
      QuadraticOrder.complexOrder (-n : ℤ) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn := by
    rw [leftOrder_lattice_eq_map_of_isProper (O.invertible_isProper I) hL,
      QuadraticOrder.map_toSubalgebra_intAddMulOrder_eq_complexOrder hK
        (IsTotallyComplex.discr_lt_zero hK).le f ι]
    exact QuadraticOrder.complexOrder_eq_iff.mpr (neg_orderDiscrNat_eq hK f).symm
  have := (PeriodPairHomothetyClass.leftOrder_eq_complexOrder_iff_isRoot_hilbertClassPolynomial
    (PeriodPairHomothetyClass.mk L) n hn).mp (by
      rwa [PeriodPairHomothetyClass.leftOrder_mk])
  simpa only [PeriodPairHomothetyClass.j_mk] using this

/-- **Exact root characterization**: the roots of `hilbertClassPolynomial (orderDiscrNat K f)`
in `ℂ` are precisely the values `jPicOfEmbedding K hK ι f c` as `c` ranges over
`Pic (intAddMulOrder K f)`. -/
theorem isRoot_hilbertClassPolynomial_iff_exists_jPicOfEmbedding (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℂ) (f : ℕ) [NeZero f] {z : ℂ} :
    haveI : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
    (hilbertClassPolynomial (orderDiscrNat K f)).IsRoot z ↔
      ∃ c : Pic (intAddMulOrder K f), jPicOfEmbedding K hK ι f c = z := by
  have : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
  set n := orderDiscrNat K f
  let O := intAddMulOrder K f
  have : Fintype (Pic O) := Fintype.ofFinite (Pic O)
  refine ⟨fun hz ↦ ?_,
    fun ⟨c, hc⟩ ↦ hc ▸ isRoot_hilbertClassPolynomial_jPicOfEmbedding hK ι f c⟩
  let S : Finset ℂ := Finset.univ.image (jPicOfEmbedding K hK ι f)
  let R : Finset ℂ := (hilbertClassPolynomial n).roots.toFinset
  have hSR : S ⊆ R := by
    intro w hw
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, mem_roots (monic_hilbertClassPolynomial n).ne_zero]
    exact isRoot_hilbertClassPolynomial_jPicOfEmbedding hK ι f c
  have hScard : S.card = (hilbertClassPolynomial n).natDegree := by
    rw [Finset.card_image_of_injective _ (jPicOfEmbedding_injective hK ι f),
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact natCard_pic_intAddMulOrder_eq_natDegree_hilbertClassPolynomial hK f
  have hRcard : R.card ≤ (hilbertClassPolynomial n).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  have heq : S = R := Finset.eq_of_subset_of_card_le hSR (by omega)
  have hzR : z ∈ R := by
    rw [Multiset.mem_toFinset, mem_roots (monic_hilbertClassPolynomial n).ne_zero]
    exact hz
  rw [← heq] at hzR
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzR
  exact ⟨c, hc⟩

/-- Factorization of `hilbertClassPolynomial` over `Pic (intAddMulOrder K f)`. -/
theorem hilbertClassPolynomial_eq_prod_jPicOfEmbedding (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℂ) (f : ℕ) [NeZero f] [Fintype (Pic (intAddMulOrder K f))] :
    haveI : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
    hilbertClassPolynomial (orderDiscrNat K f) =
      ∏ c : Pic (intAddMulOrder K f), (X - C (jPicOfEmbedding K hK ι f c)) := by
  have : NeZero (orderDiscrNat K f) := neZero_orderDiscrNat hK f
  set n := orderDiscrNat K f
  have : Fintype (PosDefProperClass n) := Fintype.ofFinite _
  have hbij : ∀ q : PosDefProperClass n,
      ∃ c : Pic (intAddMulOrder K f), jPicOfEmbedding K hK ι f c = singularModulus n q :=
    fun q ↦ (isRoot_hilbertClassPolynomial_iff_exists_jPicOfEmbedding hK ι f).mp
      (isRoot_hilbertClassPolynomial_singularModulus n q)
  choose φ hφ using hbij
  have hφ_inj : Function.Injective φ := fun q₁ q₂ h ↦
    singularModulus_injective (by rw [← hφ q₁, ← hφ q₂, h])
  have hcard : Fintype.card (PosDefProperClass n) = Fintype.card (Pic (intAddMulOrder K f)) := by
    have h1 : (hilbertClassPolynomial n).natDegree = Fintype.card (PosDefProperClass n) := by
      rw [hilbertClassPolynomial_eq_prod, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp
    rw [← h1, ← natCard_pic_intAddMulOrder_eq_natDegree_hilbertClassPolynomial hK f,
      Nat.card_eq_fintype_card]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  rw [hilbertClassPolynomial_eq_prod]
  refine (Fintype.prod_bijective φ hφ_bij _ _ fun q ↦ ?_)
  rw [hφ q]

/-! #### Ideal-lattice index computations and `Φ_p` / `Φ_ℓ` relations -/

omit [IsTotallyComplex K] in
/-- For an ideal `J` of `𝓞 K` coprime to the conductor of an order `O`, the quotient
`O / (J ∩ O)` is isomorphic to `𝓞 K / J`. -/
private lemma natCard_quotient_comap_eq_absNorm {O : NumberFieldOrder K}
    (J : integralIdealsPrimeTo O.conductorModulus) :
    Nat.card (O.toRingOfIntegers ⧸
        (J : Ideal (𝓞 K)).comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)) =
      Ideal.absNorm (J : Ideal (𝓞 K)) := by
  let φ : O.toRingOfIntegers →+* 𝓞 K ⧸ (J : Ideal (𝓞 K)) :=
    (Ideal.Quotient.mk (J : Ideal (𝓞 K))).comp
      (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)
  have hker : RingHom.ker φ =
      (J : Ideal (𝓞 K)).comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) := by
    ext x
    simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hcop := (O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J.property).2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
    have hxb : x * b ∈ O.toRingOfIntegers :=
      O.conductor_le_toRingOfIntegers (O.conductor.mul_mem_left x hb)
    refine ⟨⟨x * b, hxb⟩, ?_⟩
    change Ideal.Quotient.mk (J : Ideal (𝓞 K)) (x * b) = Ideal.Quotient.mk (J : Ideal (𝓞 K)) x
    rw [Ideal.Quotient.eq]
    have hsub : x * b - x = -(x * a) := by linear_combination x * hab
    rw [hsub]
    exact (J : Ideal (𝓞 K)).neg_mem ((J : Ideal (𝓞 K)).mul_mem_left x ha)
  let e := (RingHom.quotientKerEquivOfSurjective hsurj).symm.trans (Ideal.quotEquivOfEq hker)
  rw [Nat.card_congr e.symm.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

omit [NumberField K] [IsTotallyComplex K] in
/-- Helper: transporting `AddSubgroup.relIndex` along an injective ring hom `ι : K →+* ℂ`
for two period lattices `L₁, L₂` arising from `ℤ`-submodules `S₁ ≤ S₂` of `K`. -/
private lemma relIndex_periodPair_eq_of_image {ι : K →+* ℂ} {L₁ L₂ : PeriodPair}
    {S₁ S₂ : AddSubgroup K} (hL₁ : (L₁.lattice : Set ℂ) = ι '' (S₁ : Set K))
    (hL₂ : (L₂.lattice : Set ℂ) = ι '' (S₂ : Set K)) :
    L₁.lattice.toAddSubgroup.relIndex L₂.lattice.toAddSubgroup = S₁.relIndex S₂ := by
  have hmap : ∀ (L : PeriodPair) (S : AddSubgroup K),
      (L.lattice : Set ℂ) = ι '' (S : Set K) →
      L.lattice.toAddSubgroup = S.map ι.toAddMonoidHom := fun L S h ↦ by
    ext z
    change z ∈ (L.lattice : Set ℂ) ↔ _
    rw [h]
    rfl
  rw [hmap L₁ S₁ hL₁, hmap L₂ S₂ hL₂,
    AddSubgroup.relIndex_map_map_of_injective _ _ ι.injective]

/-- **Prime-ideal `Φ_p` relation**: if `J` is an ideal of `𝓞 K` prime to `O_f.conductor` whose
absolute norm `p = absNorm J` is prime, then for every `c : Pic O_f`,
`Φ_p(jPic c, jPic (O_f.picClass J * c)) = 0`. -/
theorem evalModularPoly_jPicOfEmbedding_picClass (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ)
    (f : ℕ) [NeZero f] (J : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus)
    (hp : (Ideal.absNorm (J : Ideal (𝓞 K))).Prime) (c : Pic (intAddMulOrder K f)) :
    evalModularPoly (Ideal.absNorm (J : Ideal (𝓞 K)))
      (jPicOfEmbedding K hK ι f c)
      (jPicOfEmbedding K hK ι f ((intAddMulOrder K f).picClass J * c)) = 0 := by
  let O := intAddMulOrder K f
  let p := Ideal.absNorm (J : Ideal (𝓞 K))
  let I_J : O.integralIdealsAwayConductor := O.integralIdealsAwayConductorEquiv.symm J
  let 𝔭_O : O.invertibleProperFractionalIdeals := O.integralIdealsAwayConductorToInvertible I_J
  have hpic : O.mkPic 𝔭_O = O.picClass J := rfl
  -- Choose an integral invertible representative `B` of `c` coprime to `I_J` in `O.toSubalgebra`.
  let I_sub : Ideal O.toSubalgebra := (I_J : Ideal O.toRingOfIntegers).map O.toRingOfIntegersEquiv
  have hI_card : Nat.card (O.toSubalgebra ⧸ I_sub) = p := by
    let e := Ideal.quotientEquiv (I_J : Ideal O.toRingOfIntegers) I_sub O.toRingOfIntegersEquiv rfl
    rw [← Nat.card_congr e.toEquiv]
    exact natCard_quotient_comap_eq_absNorm J
  have : Finite (O.toSubalgebra ⧸ I_sub) := Nat.finite_of_card_ne_zero (hI_card ▸ hp.ne_zero)
  obtain ⟨B, hB_unit, hBc, hB_cop⟩ :=
    ClassGroup.exists_mk_eq_and_sup_eq_top (K := K)
      (Ideal.finite_setOfPred_isMaximal_and_le I_sub) c
  have hBI_eq_inf : B * I_sub = B ⊓ I_sub :=
    Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hB_cop)
  -- Index `[B : B * I_sub] = |O / I_sub| = p`.
  have hrel_O : (B * I_sub).toAddSubgroup.relIndex B.toAddSubgroup = p := by
    rw [hBI_eq_inf, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    let qMap : B.toAddSubgroup →+ O.toSubalgebra ⧸ I_sub :=
      (Ideal.Quotient.mk I_sub).toAddMonoidHom.comp B.toAddSubgroup.subtype
    have hq_surj : Function.Surjective qMap := by
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, hb, a, ha, hba⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hB_cop)
      refine ⟨⟨y * b, B.mul_mem_left y hb⟩, ?_⟩
      change Ideal.Quotient.mk I_sub (y * b) = Ideal.Quotient.mk I_sub y
      rw [Ideal.Quotient.eq]
      have hsub : y * b - y = -(y * a) := by linear_combination y * hba
      rw [hsub]
      exact I_sub.neg_mem (I_sub.mul_mem_left y ha)
    have hq_ker : qMap.ker = (B ⊓ I_sub).toAddSubgroup.addSubgroupOf B.toAddSubgroup := by
      ext ⟨x, hx⟩
      change Ideal.Quotient.mk I_sub x = 0 ↔ x ∈ B ∧ x ∈ I_sub
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
    have heq := QuotientAddGroup.quotientKerEquivOfSurjective qMap hq_surj
    rw [← hq_ker, Nat.card_congr heq.toEquiv, hI_card]
  -- Transport `B` and `𝔭_O * B` to `K` and then to `ℂ` via `ι`.
  let Bu : O.invertibleProperFractionalIdeals := hB_unit.unit
  have hBu_coe : (Bu : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
      (B : FractionalIdeal _ K) := hB_unit.unit_spec
  have h𝔭Bu_coe : ((𝔭_O * Bu : O.invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
      ((B * I_sub : Ideal O.toSubalgebra) : FractionalIdeal _ K) := by
    rw [Units.val_mul, hBu_coe, O.coe_integralIdealsAwayConductorToInvertible_apply I_J,
      mul_comm, FractionalIdeal.coeIdeal_mul]
  obtain ⟨L₁, hL₁⟩ := exists_periodPair_of_invertible hK ι (𝔭_O * Bu)
  obtain ⟨L₂, hL₂⟩ := exists_periodPair_of_invertible hK ι Bu
  have hsub_K : ∀ x : K, x ∈ ((𝔭_O * Bu : O.invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) →
      x ∈ (Bu : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
    intro x hx
    rw [h𝔭Bu_coe] at hx
    rw [hBu_coe]
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, Ideal.mul_le_left ha, rfl⟩
  have hsub_L : L₁.lattice ≤ L₂.lattice := by
    intro z hz
    change z ∈ (L₁.lattice : Set ℂ) at hz
    change z ∈ (L₂.lattice : Set ℂ)
    rw [hL₁] at hz
    rw [hL₂]
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hsub_K x hx, rfl⟩
  have hidx_K :
      ((B * I_sub : Ideal O.toSubalgebra).toAddSubgroup.map
        O.toSubalgebra.val.toAddMonoidHom).relIndex
        (B.toAddSubgroup.map O.toSubalgebra.val.toAddMonoidHom) = p := by
    rw [AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective]
    exact hrel_O
  have hL₁_map : (L₁.lattice : Set ℂ) =
      ι '' (((B * I_sub : Ideal O.toSubalgebra).toAddSubgroup.map
        O.toSubalgebra.val.toAddMonoidHom) : Set K) := by
    rw [hL₁, h𝔭Bu_coe]
    congr 1
  have hL₂_map : (L₂.lattice : Set ℂ) =
      ι '' ((B.toAddSubgroup.map O.toSubalgebra.val.toAddMonoidHom) : Set K) := by
    rw [hL₂, hBu_coe]
    congr 1
  have hidx_L : L₁.lattice.toAddSubgroup.relIndex L₂.lattice.toAddSubgroup = p := by
    rw [relIndex_periodPair_eq_of_image hL₁_map hL₂_map]
    exact hidx_K
  have hΦ := modularPoly_eval_j_isogeny hp hsub_L hidx_L
  rw [evalModularPoly_symm hp] at hΦ
  have hmkB : O.mkPic Bu = c := hBc
  have hj₂ : jPicOfEmbedding K hK ι f c = L₂.weierstrassCurve.j := by
    rw [← hmkB]; exact jPicOfEmbedding_mkPic_eq hK ι f Bu hL₂
  have hj₁ : jPicOfEmbedding K hK ι f (O.picClass J * c) = L₁.weierstrassCurve.j := by
    rw [← hpic, ← hmkB, ← map_mul]
    exact jPicOfEmbedding_mkPic_eq hK ι f (𝔭_O * Bu) hL₁
  rw [hj₂, hj₁]
  exact hΦ

/-- The canonical order inclusion morphism `O_{f * ℓ} → O_f` for `f, ℓ ≠ 0`. -/
def conductorOrderHom (hK : Module.finrank ℚ K = 2) (f ℓ : ℕ) [NeZero f] [NeZero ℓ] :
    NumberFieldOrder.Hom (intAddMulOrder K (f * ℓ)) (intAddMulOrder K f) :=
  NumberFieldOrder.Hom.ofLE
    ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (dvd_mul_right f ℓ))

omit [IsTotallyComplex K] in
/-- Extension of an ideal coprime to `O₁.conductor` along `O₁ ≤ O₂` recovers its contraction
to `O₂`: `(J ∩ O₁) · O₂ = J ∩ O₂`. -/
lemma mapFractionalIdeal_ofLE_contraction {O₁ O₂ : NumberFieldOrder K}
    (h : O₁.toSubalgebra ≤ O₂.toSubalgebra)
    (J : integralIdealsPrimeTo O₁.conductorModulus) :
    (NumberFieldOrder.Hom.ofLE h).mapFractionalIdeal
        (O₁.integralIdealsAwayConductorToInvertible
            (O₁.integralIdealsAwayConductorEquiv.symm J) :
          FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) =
      (O₂.integralIdealsAwayConductorToInvertible
        (O₂.integralIdealsAwayConductorEquiv.symm
          (integralIdealsPrimeToInclusion (conductorModulus_dvd_conductorModulus h) J)) :
        FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) := by
  set I₁ := O₁.integralIdealsAwayConductorEquiv.symm J
  set J₂ := integralIdealsPrimeToInclusion (conductorModulus_dvd_conductorModulus h) J
  set I₂ := O₂.integralIdealsAwayConductorEquiv.symm J₂
  apply FractionalIdeal.ext
  intro x
  rw [NumberFieldOrder.Hom.mem_mapFractionalIdeal_iff,
    O₂.coe_integralIdealsAwayConductorToInvertible_apply I₂,
    mem_coeIdeal_map_toRingOfIntegersEquiv]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      change z ∈ (O₁.integralIdealsAwayConductorToInvertible I₁ :
        FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) at hz
      rw [O₁.coe_integralIdealsAwayConductorToInvertible_apply I₁,
        mem_coeIdeal_map_toRingOfIntegersEquiv] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hwJ : (w : 𝓞 K) ∈ (J : Ideal (𝓞 K)) := hw
      have hwO₂ : (w : 𝓞 K) ∈ O₂.toRingOfIntegers :=
        toRingOfIntegers_le_toRingOfIntegers_iff.mpr h w.property
      exact ⟨⟨(w : 𝓞 K), hwO₂⟩, hwJ, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := hy'
      exact ⟨a + b, add_mem ha hb, by simp⟩
    | smul r y _ hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      let r' : O₂.toRingOfIntegers := O₂.toRingOfIntegersEquiv.symm r
      refine ⟨r' * a, Ideal.mul_mem_left _ r' ha, ?_⟩
      simp [r', Algebra.smul_def]
  · rintro ⟨w, hw, rfl⟩
    have hwJ : (w : 𝓞 K) ∈ (J : Ideal (𝓞 K)) := hw
    -- Write `1 = u + v` with `u ∈ I₁` and `v ∈ O₁.conductor`.
    have hcop := I₁.property.2
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
    have hsplit : ((w : 𝓞 K) : K) =
        (O₂.toRingOfIntegersEquiv w : K) * ((u : 𝓞 K) : K) +
        (((w : 𝓞 K) * (v : 𝓞 K) : 𝓞 K) : K) := by
      have h1 : (w : 𝓞 K) = (w : 𝓞 K) * (u : 𝓞 K) + (w : 𝓞 K) * (v : 𝓞 K) := by
        have h' := congrArg (fun t : O₁.toRingOfIntegers ↦ (t : 𝓞 K)) huv
        simp only [Subalgebra.coe_add, Subalgebra.coe_one] at h'
        calc (w : 𝓞 K) = (w : 𝓞 K) * 1 := (mul_one _).symm
          _ = (w : 𝓞 K) * ((u : 𝓞 K) + (v : 𝓞 K)) := by rw [h']
          _ = (w : 𝓞 K) * (u : 𝓞 K) + (w : 𝓞 K) * (v : 𝓞 K) := mul_add _ _ _
      conv_lhs => rw [h1]
      simp
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · have hu_mem : ((u : 𝓞 K) : K) ∈
          (NumberFieldOrder.Hom.ofLE h) ''
            ((O₁.integralIdealsAwayConductorToInvertible I₁ :
              FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) : Set K) := by
        refine ⟨((u : 𝓞 K) : K), ?_, rfl⟩
        change ((u : 𝓞 K) : K) ∈ (O₁.integralIdealsAwayConductorToInvertible I₁ :
          FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K)
        rw [O₁.coe_integralIdealsAwayConductorToInvertible_apply I₁,
          mem_coeIdeal_map_toRingOfIntegersEquiv]
        exact ⟨u, hu, rfl⟩
      exact Submodule.smul_mem _ (O₂.toRingOfIntegersEquiv w) (Submodule.subset_span hu_mem)
    · have hwv_cond : (w : 𝓞 K) * (v : 𝓞 K) ∈ O₁.conductor :=
        O₁.conductor.mul_mem_left (w : 𝓞 K) hv
      have hwv_O₁ : (w : 𝓞 K) * (v : 𝓞 K) ∈ O₁.toRingOfIntegers :=
        O₁.conductor_le_toRingOfIntegers hwv_cond
      have hwv_J : (w : 𝓞 K) * (v : 𝓞 K) ∈ (J : Ideal (𝓞 K)) :=
        (J : Ideal (𝓞 K)).mul_mem_right (v : 𝓞 K) hwJ
      refine Submodule.subset_span ⟨(((w : 𝓞 K) * (v : 𝓞 K) : 𝓞 K) : K), ?_, rfl⟩
      change (((w : 𝓞 K) * (v : 𝓞 K) : 𝓞 K) : K) ∈
        (O₁.integralIdealsAwayConductorToInvertible I₁ :
          FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K)
      rw [O₁.coe_integralIdealsAwayConductorToInvertible_apply I₁,
        mem_coeIdeal_map_toRingOfIntegersEquiv]
      exact ⟨⟨(w : 𝓞 K) * (v : 𝓞 K), hwv_O₁⟩, hwv_J, rfl⟩

omit [IsTotallyComplex K] in
/-- `Hom.ofLE.mapPic` sends `O₁.picClass J` to `O₂.picClass J`. -/
lemma mapPic_ofLE_picClass {O₁ O₂ : NumberFieldOrder K}
    (h : O₁.toSubalgebra ≤ O₂.toSubalgebra)
    (J : integralIdealsPrimeTo O₁.conductorModulus) :
    (NumberFieldOrder.Hom.ofLE h).mapPic (O₁.picClass J) =
      O₂.picClass
        (integralIdealsPrimeToInclusion (conductorModulus_dvd_conductorModulus h) J) := by
  rw [NumberFieldOrder.picClass_apply, NumberFieldOrder.Hom.mapPic_mkPic,
    NumberFieldOrder.picClass_apply]
  congr 1
  apply Units.ext
  rw [NumberFieldOrder.Hom.coe_mapInvertible]
  exact mapFractionalIdeal_ofLE_contraction h J

omit [IsTotallyComplex K] in
/-- **Index of conductor-lowering ideal extension**: for any invertible fractional ideal `I` of
`O_{fℓ}`, its extension `I · O_f` contains `I` with additive index `ℓ`. -/
private lemma index_mapFractionalIdeal_conductorOrderHom (hK : Module.finrank ℚ K = 2)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ]
    (I : (intAddMulOrder K (f * ℓ)).invertibleProperFractionalIdeals) :
    let O₁ := intAddMulOrder K (f * ℓ)
    let O₂ := intAddMulOrder K f
    let N := (conductorOrderHom hK f ℓ).mapInvertible I
    ((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
        Submodule O₁.toSubalgebra K).restrictScalars ℤ ≤
      ((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ ∧
    (((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
        Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
      (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = ℓ := by
  let O₁ := intAddMulOrder K (f * ℓ)
  let O₂ := intAddMulOrder K f
  let φ := conductorOrderHom hK f ℓ
  let N := φ.mapInvertible I
  have hle : ((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
      Submodule O₁.toSubalgebra K).restrictScalars ℤ ≤
      ((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ := by
    intro x hx
    exact φ.map_mem_mapFractionalIdeal hx
  refine ⟨hle, ?_⟩
  -- Reduce to an integral representative `I₀ = J ∩ O₁` coprime to `f * ℓ` via `x ∈ Kˣ`.
  obtain ⟨J, hJ⟩ := O₁.picClass_surjective (O₁.mkPic I)
  let I₀ : O₁.invertibleProperFractionalIdeals :=
    O₁.integralIdealsAwayConductorToInvertible (O₁.integralIdealsAwayConductorEquiv.symm J)
  have hmk_eq : O₁.mkPic (I * I₀⁻¹) = 1 := by
    rw [map_mul, map_inv, show O₁.mkPic I₀ = O₁.picClass J from rfl, hJ, mul_inv_cancel]
  obtain ⟨u, hu⟩ := ClassGroup.mk_eq_one_iff_exists.mp hmk_eq
  have hI_eq : I = toPrincipalIdeal O₁.toSubalgebra K u * I₀ := by
    have := congrArg (· * I₀) hu
    simpa [mul_assoc] using this.symm
  have hN_eq : N = toPrincipalIdeal O₂.toSubalgebra K u * φ.mapInvertible I₀ := by
    dsimp only [N]
    rw [hI_eq, map_mul, NumberFieldOrder.Hom.mapInvertible_toPrincipalIdeal]
    rfl
  -- Multiplication by `u : Kˣ` is an additive automorphism of `K`, so it preserves `relIndex`.
  have hscale :
      (((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
          Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
        (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
          Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup =
      (((I₀ : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
          Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
        (((φ.mapInvertible I₀ : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
          Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup := by
    have hmap_u : ∀ {O : NumberFieldOrder K} (A : O.invertibleProperFractionalIdeals),
        ((((toPrincipalIdeal O.toSubalgebra K u * A : O.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :
            Submodule O.toSubalgebra K).restrictScalars ℤ).toAddSubgroup =
        (((A : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :
          Submodule O.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.map
          (AddMonoidHom.mulLeft (u : K)) := fun A ↦ by
      ext z
      simp only [Submodule.mem_toAddSubgroup, Submodule.restrictScalars_mem,
        FractionalIdeal.mem_coeToSubmodule, Units.val_mul, coe_toPrincipalIdeal,
        FractionalIdeal.mem_singleton_mul, AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft]
      exact exists_congr fun y ↦ and_congr_right fun _ ↦ eq_comm
    rw [hI_eq, hN_eq, hmap_u I₀, hmap_u (φ.mapInvertible I₀),
      AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ u.ne_zero)]
  change (((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
      Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
    (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = ℓ
  rw [hscale]
  -- Compare `I₀ = J ∩ O₁` and `φ.mapInvertible I₀ = J ∩ O₂` inside `O₂ ≤ 𝓞 K`.
  have hmap_I₀ := mapFractionalIdeal_ofLE_contraction
    ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (dvd_mul_right f ℓ)) J
  set J₂ := integralIdealsPrimeToInclusion
    (conductorModulus_dvd_conductorModulus
      ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (dvd_mul_right f ℓ))) J
  let I₁_id : Ideal O₁.toRingOfIntegers := (O₁.integralIdealsAwayConductorEquiv.symm J).val
  let I₂_id : Ideal O₂.toRingOfIntegers := (O₂.integralIdealsAwayConductorEquiv.symm J₂).val
  -- Pull everything into `AddSubgroup (𝓞 K)` along the injective coercion `𝓞 K → K`.
  let emb : 𝓞 K →+ K := (algebraMap (𝓞 K) K).toAddMonoidHom
  have hemb : Function.Injective emb := RingOfIntegers.coe_injective
  let A₁ : AddSubgroup (𝓞 K) :=
    I₁_id.toAddSubgroup.map O₁.toRingOfIntegers.val.toAddMonoidHom
  let A₂ : AddSubgroup (𝓞 K) :=
    I₂_id.toAddSubgroup.map O₂.toRingOfIntegers.val.toAddMonoidHom
  let B₁ : AddSubgroup (𝓞 K) := (Subalgebra.toSubmodule O₁.toRingOfIntegers).toAddSubgroup
  let B₂ : AddSubgroup (𝓞 K) := (Subalgebra.toSubmodule O₂.toRingOfIntegers).toAddSubgroup
  have hI₀_emb : (((I₀ : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
      Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = A₁.map emb := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, Submodule.restrictScalars_mem,
      FractionalIdeal.mem_coeToSubmodule, I₀, coe_integralIdealsAwayConductorToInvertible_apply,
      mem_coeIdeal_map_toRingOfIntegersEquiv, AddSubgroup.mem_map, A₁, emb]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w : 𝓞 K), ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  have hN₀_emb :
      (((φ.mapInvertible I₀ : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = A₂.map emb := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, Submodule.restrictScalars_mem,
      FractionalIdeal.mem_coeToSubmodule, NumberFieldOrder.Hom.coe_mapInvertible]
    rw [show φ.mapFractionalIdeal I₀ = _ from hmap_I₀,
      coe_integralIdealsAwayConductorToInvertible_apply, mem_coeIdeal_map_toRingOfIntegersEquiv]
    simp only [AddSubgroup.mem_map, A₂, emb]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w : 𝓞 K), ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  rw [hI₀_emb, hN₀_emb, AddSubgroup.relIndex_map_map_of_injective _ _ hemb]
  -- Compute `[A₂ : A₁]` via `A₁ ≤ A₂ ≤ B₂` and `A₁ ≤ B₁ ≤ B₂` in `𝓞 K`.
  have hA₁B₁ : A₁ ≤ B₁ := by
    rintro _ ⟨w, -, rfl⟩; exact w.property
  have hA₂B₂ : A₂ ≤ B₂ := by
    rintro _ ⟨w, -, rfl⟩; exact w.property
  have hB₁B₂ : B₁ ≤ B₂ := toRingOfIntegers_le_toRingOfIntegers_iff.mpr
    ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (dvd_mul_right f ℓ))
  have hA₁A₂ : A₁ ≤ A₂ := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨(w : 𝓞 K), hB₁B₂ w.property⟩, hw, rfl⟩
  have hidx_B : B₁.relIndex B₂ = ℓ := by
    have h1 : B₁.index = f * ℓ := by
      rw [← index_eq_addSubgroup_index, index_intAddMulOrder, hK, pow_one]
    have h2 : B₂.index = f := by
      rw [← index_eq_addSubgroup_index, index_intAddMulOrder, hK, pow_one]
    have hmul := AddSubgroup.relIndex_mul_index hB₁B₂
    rw [h1, h2] at hmul
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos f) (by rw [hmul, mul_comm])
  have hidx_A₁ : A₁.relIndex B₁ = Ideal.absNorm (J : Ideal (𝓞 K)) := by
    have hmapB₁ : B₁ = (⊤ : AddSubgroup O₁.toRingOfIntegers).map
        O₁.toRingOfIntegers.val.toAddMonoidHom := by
      ext x
      simp [B₁]
    rw [show A₁ = I₁_id.toAddSubgroup.map O₁.toRingOfIntegers.val.toAddMonoidHom from rfl,
      hmapB₁, AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective,
      AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card]
    exact natCard_quotient_comap_eq_absNorm J
  have hidx_A₂ : A₂.relIndex B₂ = Ideal.absNorm (J : Ideal (𝓞 K)) := by
    have hmapB₂ : B₂ = (⊤ : AddSubgroup O₂.toRingOfIntegers).map
        O₂.toRingOfIntegers.val.toAddMonoidHom := by
      ext x
      simp [B₂]
    rw [show A₂ = I₂_id.toAddSubgroup.map O₂.toRingOfIntegers.val.toAddMonoidHom from rfl,
      hmapB₂, AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective,
      AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card]
    exact natCard_quotient_comap_eq_absNorm J₂
  have hmul1 : A₁.relIndex A₂ * A₂.relIndex B₂ = A₁.relIndex B₂ :=
    AddSubgroup.relIndex_mul_relIndex A₁ A₂ B₂ hA₁A₂ hA₂B₂
  have hmul2 : A₁.relIndex B₁ * B₁.relIndex B₂ = A₁.relIndex B₂ :=
    AddSubgroup.relIndex_mul_relIndex A₁ B₁ B₂ hA₁B₁ hB₁B₂
  have hnorm_pos : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (O₁.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J.property).1)
  rw [hidx_A₂] at hmul1
  rw [hidx_A₁, hidx_B] at hmul2
  exact Nat.eq_of_mul_eq_mul_right hnorm_pos (hmul1.trans (hmul2.symm.trans (mul_comm _ _)))

/-- **Conductor-lowering `Φ_ℓ` relation**: for any prime `ℓ`, conductor `f`, and class
`c : Pic O_{fℓ}`, `Φ_ℓ(j_{fℓ}(c), j_f(picMap c)) = 0`. -/
theorem evalModularPoly_jPicOfEmbedding_conductor_lower (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℂ) (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (c : Pic (intAddMulOrder K (f * ℓ))) :
    evalModularPoly ℓ
      (jPicOfEmbedding K hK ι (f * ℓ) c)
      (jPicOfEmbedding K hK ι f ((conductorOrderHom hK f ℓ).mapPic c)) = 0 := by
  let O₁ := intAddMulOrder K (f * ℓ)
  let O₂ := intAddMulOrder K f
  obtain ⟨I, rfl⟩ := O₁.mkPic_surjective c
  let N := (conductorOrderHom hK f ℓ).mapInvertible I
  obtain ⟨L₁, hL₁⟩ := exists_periodPair_of_invertible hK ι I
  obtain ⟨L₂, hL₂⟩ := exists_periodPair_of_invertible hK ι N
  obtain ⟨hsub_K, hidx_K⟩ := index_mapFractionalIdeal_conductorOrderHom hK f ℓ I
  have hsub_L : L₁.lattice ≤ L₂.lattice := by
    intro z hz
    change z ∈ (L₁.lattice : Set ℂ) at hz
    change z ∈ (L₂.lattice : Set ℂ)
    rw [hL₁] at hz; rw [hL₂]
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hsub_K hx, rfl⟩
  let S₁ : AddSubgroup K :=
    ((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
      Submodule O₁.toSubalgebra K).restrictScalars ℤ |>.toAddSubgroup
  let S₂ : AddSubgroup K :=
    ((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ |>.toAddSubgroup
  have hidx_L : L₁.lattice.toAddSubgroup.relIndex L₂.lattice.toAddSubgroup = ℓ := by
    rw [relIndex_periodPair_eq_of_image (S₁ := S₁) (S₂ := S₂) hL₁ hL₂]
    exact hidx_K
  rw [jPicOfEmbedding_mkPic_eq hK ι (f * ℓ) I hL₁, NumberFieldOrder.Hom.mapPic_mkPic,
    jPicOfEmbedding_mkPic_eq hK ι f N hL₂]
  exact modularPoly_eval_j_isogeny (Fact.out : ℓ.Prime) hsub_L hidx_L

omit [IsTotallyComplex K] in
/-- For an inert prime `ℓ ∤ f`, the quotient ring `O_f / ℓ O_f` is a field of size `ℓ²`. -/
private lemma isField_and_card_quotient_ell (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime) :
    let O := intAddMulOrder K f
    let I := Ideal.span {(ℓ : O.toSubalgebra)}
    I.IsMaximal ∧ Nat.card (O.toSubalgebra ⧸ I) = ℓ ^ 2 := by
  have hℓ : ℓ.Prime := Fact.out
  set O := intAddMulOrder K f
  let J : Ideal (𝓞 K) := Ideal.span {(ℓ : 𝓞 K)}
  have hJ_ne_bot : J ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  have hJ_max : J.IsMaximal := hinert.isMaximal hJ_ne_bot
  have hcop_int : IsCoprime (ℓ : ℤ) (f : ℤ) :=
    (Nat.prime_iff_prime_int.mp hℓ).coprime_iff_not_dvd.mpr (by exact_mod_cast hndvd)
  obtain ⟨u, v, huv⟩ := hcop_int
  have hJ_mem : J ∈ integralIdealsPrimeTo O.conductorModulus := by
    rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff, conductor_intAddMulOrder hK f]
    refine ⟨hJ_ne_bot, (Ideal.eq_top_iff_one _).mpr ?_⟩
    have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (ℓ : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) := by
      exact_mod_cast huv.symm
    rw [h1]
    exact Submodule.add_mem_sup
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  -- Show `J ∩ O.toRingOfIntegers = Ideal.span {ℓ}` in `O.toRingOfIntegers`.
  have hcomap : J.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) =
      Ideal.span {(ℓ : O.toRingOfIntegers)} := by
    ext ⟨x, hx⟩
    simp only [Ideal.mem_comap, AlgHom.coe_toRingHom, Subalgebra.coe_val,
      Ideal.mem_span_singleton, J]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨a, y, hxy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hx
      have hzO : z ∈ O.toRingOfIntegers := by
        rw [mem_toRingOfIntegers_intAddMulOrder]
        refine ⟨u * a, (u : 𝓞 K) * y + (v : 𝓞 K) * z, ?_⟩
        have huvO : (u : 𝓞 K) * (ℓ : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) = 1 := by
          exact_mod_cast huv
        calc z = 1 * z := (one_mul z).symm
          _ = ((u : 𝓞 K) * (ℓ : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K)) * z := by rw [huvO]
          _ = (u : 𝓞 K) * ((ℓ : 𝓞 K) * z) + (v : 𝓞 K) * (f : 𝓞 K) * z := by ring
          _ = (u : 𝓞 K) * ((a : 𝓞 K) + (f : 𝓞 K) * y) +
                (v : 𝓞 K) * (f : 𝓞 K) * z := by
            rw [← hz, hxy]
          _ = ((u * a : ℤ) : 𝓞 K) + (f : 𝓞 K) * ((u : 𝓞 K) * y + (v : 𝓞 K) * z) := by
            push_cast; ring
      exact ⟨⟨z, hzO⟩, Subtype.ext hz⟩
    · rintro ⟨⟨z, _⟩, hz⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  -- Build the ring isomorphism `O.toSubalgebra ⧸ (ℓ) ≃+* 𝓞 K ⧸ J`.
  let φ : O.toRingOfIntegers →+* 𝓞 K ⧸ J :=
    (Ideal.Quotient.mk J).comp (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)
  have hker : RingHom.ker φ = Ideal.span {(ℓ : O.toRingOfIntegers)} := by
    rw [← hcomap]; ext x; simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hcop := (O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp hJ_mem).2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
    refine ⟨⟨x * b, O.conductor_le_toRingOfIntegers (O.conductor.mul_mem_left x hb)⟩, ?_⟩
    change Ideal.Quotient.mk J (x * b) = Ideal.Quotient.mk J x
    rw [Ideal.Quotient.eq]
    have hsub : x * b - x = -(x * a) := by linear_combination x * hab
    rw [hsub]
    exact J.neg_mem (J.mul_mem_left x ha)
  let e₁ : O.toRingOfIntegers ⧸ Ideal.span {(ℓ : O.toRingOfIntegers)} ≃+* 𝓞 K ⧸ J :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hmap_ell : (Ideal.span {(ℓ : O.toRingOfIntegers)}).map O.toRingOfIntegersEquiv =
      Ideal.span {(ℓ : O.toSubalgebra)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e₂ : O.toSubalgebra ⧸ Ideal.span {(ℓ : O.toSubalgebra)} ≃+* 𝓞 K ⧸ J :=
    (Ideal.quotientEquiv _ _ O.toRingOfIntegersEquiv hmap_ell.symm).symm.trans e₁
  have hFJ : IsField (𝓞 K ⧸ J) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mp hJ_max
  have hF : IsField (O.toSubalgebra ⧸ Ideal.span {(ℓ : O.toSubalgebra)}) :=
    { exists_pair_ne :=
        let ⟨x, y, hxy⟩ := hFJ.exists_pair_ne
        ⟨e₂.symm x, e₂.symm y, fun h ↦ hxy (e₂.symm.injective h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ by
        have hea : e₂ a ≠ 0 := fun h0 ↦ ha (e₂.injective (h0.trans (map_zero e₂).symm))
        obtain ⟨b, hb⟩ := hFJ.mul_inv_cancel hea
        refine ⟨e₂.symm b, e₂.injective ?_⟩
        rw [map_mul, e₂.apply_symm_apply, hb, map_one] }
  constructor
  · exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hF
  · rw [Nat.card_congr e₂.toEquiv, RingOfIntegers.natCard_quotient_span_natCast ℓ, hK]

set_option maxHeartbeats 1000000 in
/-- If `M ≤ N` are invertible fractional `O_f`-ideals with `[N : M] = ℓ²` for an inert prime
`ℓ ∤ f`, then `M = ℓ · N`. -/
private lemma eq_mul_ell_of_le_and_relIndex_sq (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    {M N : (intAddMulOrder K f).invertibleProperFractionalIdeals}
    (hM_le_N : (M : Submodule (intAddMulOrder K f).toSubalgebra K) ≤
      (N : Submodule (intAddMulOrder K f).toSubalgebra K))
    (hM_idx_N : (((M : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
        Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
      (((N : FractionalIdeal (nonZeroDivisors (intAddMulOrder K f).toSubalgebra) K) :
          Submodule (intAddMulOrder K f).toSubalgebra K).restrictScalars
            ℤ).toAddSubgroup = ℓ ^ 2) :
    M = toPrincipalIdeal (intAddMulOrder K f).toSubalgebra K
      (Units.mk0 (ℓ : K) (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)) * N := by
  have hℓ : ℓ.Prime := Fact.out
  let O₂ := intAddMulOrder K f
  let ℓU : Kˣ := Units.mk0 (ℓ : K) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  let ℓN : O₂.invertibleProperFractionalIdeals := toPrincipalIdeal O₂.toSubalgebra K ℓU * N
  have hℓN_le_N :
      (ℓN : Submodule O₂.toSubalgebra K) ≤ (N : Submodule O₂.toSubalgebra K) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (FractionalIdeal.mem_singleton_mul).mp hy
    change (ℓ : K) * z ∈ (N : Submodule O₂.toSubalgebra K)
    simpa [Algebra.smul_def] using
      (N : Submodule O₂.toSubalgebra K).smul_mem (ℓ : O₂.toSubalgebra) hz
  have hℓN_idx_N : (((ℓN : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
      (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = ℓ ^ 2 := by
    obtain ⟨L_N, hL_N⟩ := exists_periodPair_of_invertible hK ι N
    let ℓC : ℂˣ := Units.mk0 (ℓ : ℂ) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    have hℓN_lat : ((ℓC • L_N).lattice : Set ℂ) =
        ι '' (ℓN : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) := by
      have h := lattice_smul_eq_image_spanSingleton_mul hL_N ℓU
      have hℓeq : Units.map ι.toMonoidHom ℓU = ℓC := Units.ext (by simp [ℓU, ℓC])
      rw [hℓeq] at h
      exact h
    rw [← relIndex_periodPair_eq_of_image hℓN_lat hL_N]
    have h1 : (ℓ : ℤ) * L_N.ω₁ + (0 : ℤ) * L_N.ω₂ = (ℓC : ℂ) * L_N.ω₁ := by
      simp [ℓC]
    have h2 : (0 : ℤ) * L_N.ω₁ + (ℓ : ℤ) * L_N.ω₂ = (ℓC : ℂ) * L_N.ω₂ := by
      simp [ℓC]
    rw [PeriodPair.relIndex_lattice_smul_eq_natAbs ℓC h1 h2]
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast, sq]
  let sM : Submodule O₂.toSubalgebra (N : Submodule O₂.toSubalgebra K) :=
    (M : Submodule O₂.toSubalgebra K).comap (N : Submodule O₂.toSubalgebra K).subtype
  let sℓN : Submodule O₂.toSubalgebra (N : Submodule O₂.toSubalgebra K) :=
    (ℓN : Submodule O₂.toSubalgebra K).comap (N : Submodule O₂.toSubalgebra K).subtype
  have hsM_card : Nat.card ((N : Submodule O₂.toSubalgebra K) ⧸ sM) = ℓ ^ 2 := by
    change Nat.card ((N : Submodule O₂.toSubalgebra K) ⧸ sM.toAddSubgroup) = ℓ ^ 2
    rw [← AddSubgroup.index_eq_card]
    have hsub : sM.toAddSubgroup =
        (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
            Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.addSubgroupOf
          (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
            Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup := by
      ext ⟨x, hx⟩; rfl
    rw [hsub]
    exact hM_idx_N
  have hsℓN_le_sM : sℓN ≤ sM := by
    by_contra hnotle
    set sM' := sM ⊔ sℓN
    have hsM_lt : sM < sM' := lt_of_le_of_ne le_sup_left (fun h ↦ hnotle (h ▸ le_sup_right))
    have hsM_le_sM' : sM.toAddSubgroup ≤ sM'.toAddSubgroup :=
      fun x hx ↦ (le_sup_left : sM ≤ sM') hx
    have hdvd : sM'.toAddSubgroup.index ∣ sM.toAddSubgroup.index :=
      AddSubgroup.index_dvd_of_le hsM_le_sM'
    have hsM_idx : sM.toAddSubgroup.index = ℓ ^ 2 := by
      rw [AddSubgroup.index_eq_card]; exact hsM_card
    have hlt_idx : sM'.toAddSubgroup.index < ℓ ^ 2 := by
      have hmul := AddSubgroup.relIndex_mul_index hsM_le_sM'
      rw [hsM_idx] at hmul
      have hrel_gt : 1 < sM.toAddSubgroup.relIndex sM'.toAddSubgroup := by
        by_contra hle1
        have hrel0 : sM.toAddSubgroup.relIndex sM'.toAddSubgroup ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul; exact (pow_pos hℓ.pos 2).ne' hmul.symm
        have hrel1 : sM.toAddSubgroup.relIndex sM'.toAddSubgroup = 1 := by omega
        have heq_sub : sM.toAddSubgroup = sM'.toAddSubgroup :=
          le_antisymm hsM_le_sM' (AddSubgroup.relIndex_eq_one.mp hrel1)
        exact hsM_lt.ne (Submodule.toAddSubgroup_injective heq_sub)
      have hpos' : 0 < sM'.toAddSubgroup.index := by
        by_contra h0; push Not at h0
        have : sM'.toAddSubgroup.index = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hmul; exact (pow_pos hℓ.pos 2).ne' hmul.symm
      nlinarith
    rw [hsM_idx] at hdvd
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
    have hcases : sM'.toAddSubgroup.index = 1 ∨ sM'.toAddSubgroup.index = ℓ := by
      interval_cases k
      · left; simpa using hk
      · right; simpa using hk
      · exfalso; rw [hk] at hlt_idx; exact lt_irrefl _ hlt_idx
    rcases hcases with h1 | hℓ_idx
    · have htop : sM' = ⊤ := Submodule.toAddSubgroup_injective (AddSubgroup.index_eq_one.mp h1)
      have hsurj_ell : ∀ q : (N : Submodule O₂.toSubalgebra K) ⧸ sM,
          ∃ q', ℓ • q' = q := by
        intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective sM q
        have hx : x ∈ sM' := htop ▸ Submodule.mem_top
        obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.mp hx
        obtain ⟨z, hz, hzy⟩ := (FractionalIdeal.mem_singleton_mul).mp hy
        refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
        rw [← Submodule.mkQ_apply sM, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have hsub : ℓ • (⟨z, hz⟩ : (N : Submodule O₂.toSubalgebra K)) - x = -m := by
          apply Subtype.ext
          have hyz : (y : K) = (ℓ : K) * z := hzy
          have hmyK : (m : K) + (y : K) = (x : K) := congrArg Subtype.val hmy
          simp only [Submodule.coe_sub, AddSubgroupClass.coe_nsmul, Submodule.coe_neg, nsmul_eq_mul]
          linear_combination hmyK - hyz
        rw [hsub]
        exact sM.neg_mem hm
      have : Finite ((N : Submodule O₂.toSubalgebra K) ⧸ sM) :=
        Nat.finite_of_card_ne_zero (hsM_card ▸ (pow_pos hℓ.pos 2).ne')
      have htriv : ∀ q : (N : Submodule O₂.toSubalgebra K) ⧸ sM, q = 0 := by
        intro q
        obtain ⟨q₁, rfl⟩ := hsurj_ell q
        obtain ⟨q₂, rfl⟩ := hsurj_ell q₁
        rw [← mul_nsmul, ← sq, ← hsM_card]
        exact card_nsmul_eq_zero' (x := q₂)
      have hcard1 : Nat.card ((N : Submodule O₂.toSubalgebra K) ⧸ sM) = 1 := by
        have : Subsingleton ((N : Submodule O₂.toSubalgebra K) ⧸ sM) :=
          ⟨fun a b ↦ (htriv a).trans (htriv b).symm⟩
        exact Nat.card_unique
      rw [hsM_card] at hcard1
      nlinarith [hℓ.two_le]
    · obtain ⟨hmax, hFcard⟩ := isField_and_card_quotient_ell hK f hndvd hinert
      let I_ell : Ideal O₂.toSubalgebra := Ideal.span {(ℓ : O₂.toSubalgebra)}
      have hIsField : IsField (O₂.toSubalgebra ⧸ I_ell) :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient I_ell).mp hmax
      have hFcard' : Nat.card (O₂.toSubalgebra ⧸ I_ell) = ℓ ^ 2 := hFcard
      have hQ'_card : Nat.card ((N : Submodule O₂.toSubalgebra K) ⧸ sM') = ℓ := by
        change Nat.card ((N : Submodule O₂.toSubalgebra K) ⧸ sM'.toAddSubgroup) = ℓ
        rw [← AddSubgroup.index_eq_card]; exact hℓ_idx
      have : Finite ((N : Submodule O₂.toSubalgebra K) ⧸ sM') :=
        Nat.finite_of_card_ne_zero (hQ'_card ▸ hℓ.ne_zero)
      have hnt : Nontrivial ((N : Submodule O₂.toSubalgebra K) ⧸ sM') :=
        Finite.one_lt_card_iff_nontrivial.mp (hQ'_card ▸ hℓ.one_lt)
      obtain ⟨v, hv0⟩ := exists_ne (0 : (N : Submodule O₂.toSubalgebra K) ⧸ sM')
      have hann : ∀ a ∈ I_ell,
          ∀ q : (N : Submodule O₂.toSubalgebra K) ⧸ sM', a • q = 0 := by
        intro a ha q
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective sM' q
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        refine (le_sup_right : sℓN ≤ sM') ?_
        change ((ℓ : O₂.toSubalgebra) * r) • (x : K) ∈
          (ℓN : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K)
        dsimp only [ℓN]
        rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
        refine ⟨r • (x : K), (N : Submodule O₂.toSubalgebra K).smul_mem r x.property, ?_⟩
        simp [ℓU, Subalgebra.smul_def, mul_assoc]
      let fMap : (O₂.toSubalgebra ⧸ I_ell) → (N : Submodule O₂.toSubalgebra K) ⧸ sM' :=
        Quotient.lift (fun a : O₂.toSubalgebra ↦ a • v) fun a b hab ↦ by
          have hsub : a - b ∈ I_ell := (Submodule.quotientRel_def I_ell).mp hab
          have h0 : (a - b) • v = 0 := hann (a - b) hsub v
          rw [sub_smul, sub_eq_zero] at h0
          exact h0
      have hf_inj : Function.Injective fMap := by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        by_contra hne
        have hsub_ne : Ideal.Quotient.mk I_ell (a - b) ≠ 0 := by
          intro h0; exact hne (sub_eq_zero.mp (by rwa [map_sub] at h0))
        obtain ⟨inv_ab, hinv_ab⟩ := hIsField.mul_inv_cancel hsub_ne
        obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective inv_ab
        have h1 : c * (a - b) - 1 ∈ I_ell := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hc, mul_comm,
            hinv_ab, sub_self]
        have hdiff0 : (a - b) • v = 0 := by
          rw [sub_smul, sub_eq_zero]; exact hxy
        have hv1 : (c * (a - b) - 1) • v = 0 := hann _ h1 v
        rw [sub_smul, mul_smul, hdiff0, smul_zero, zero_sub, one_smul, neg_eq_zero] at hv1
        exact hv0 hv1
      have hle_card : Nat.card (O₂.toSubalgebra ⧸ I_ell) ≤
          Nat.card ((N : Submodule O₂.toSubalgebra K) ⧸ sM') :=
        Nat.card_le_card_of_injective fMap hf_inj
      rw [hFcard', hQ'_card] at hle_card
      nlinarith [hℓ.two_le]
  have hℓN_le_M :
      (ℓN : Submodule O₂.toSubalgebra K) ≤ (M : Submodule O₂.toSubalgebra K) :=
    fun y hy ↦ hsℓN_le_sM
      (show (⟨y, hℓN_le_N hy⟩ : (N : Submodule O₂.toSubalgebra K)) ∈ sℓN from hy)
  have hrel1 : (((ℓN : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
      (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = 1 := by
    have h1 : (((ℓN : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup ≤
        (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
          Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup :=
      fun y hy ↦ hℓN_le_M hy
    have h2 : (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup ≤
        (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
          Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup :=
      fun y hy ↦ hM_le_N hy
    have hmul := AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2
    rw [hM_idx_N, hℓN_idx_N] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos 2) (by simpa using hmul)
  apply Units.ext
  apply FractionalIdeal.ext
  intro y
  have h1 : (((ℓN : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup ≤
      (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup :=
    fun y hy ↦ hℓN_le_M hy
  have hadd : (((ℓN : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup =
      (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup :=
    le_antisymm h1 (AddSubgroup.relIndex_eq_one.mp hrel1)
  exact (SetLike.ext_iff.mp hadd y).symm

/-- **Conductor-lowering uniqueness lemma**: if `ℓ` is a prime inert in `K` with `ℓ ∤ f`, and
`c : Pic O_{fℓ}`, `c' : Pic O_f` satisfy `Φ_ℓ(j_{fℓ}(c), j_f(c')) = 0`, then
`c' = picMap c`. -/
theorem conductor_lower_unique_of_inert (hK : Module.finrank ℚ K = 2) (ι : K →+* ℂ)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    {c : Pic (intAddMulOrder K (f * ℓ))} {c' : Pic (intAddMulOrder K f)}
    (hΦ : evalModularPoly ℓ (jPicOfEmbedding K hK ι (f * ℓ) c)
      (jPicOfEmbedding K hK ι f c') = 0) :
    c' = (conductorOrderHom hK f ℓ).mapPic c := by
  have hℓ : ℓ.Prime := Fact.out
  let O₁ := intAddMulOrder K (f * ℓ)
  let O₂ := intAddMulOrder K f
  obtain ⟨I, rfl⟩ := O₁.mkPic_surjective c
  obtain ⟨I', rfl⟩ := O₂.mkPic_surjective c'
  obtain ⟨L, hL⟩ := exists_periodPair_of_invertible hK ι I
  obtain ⟨L', hL'⟩ := exists_periodPair_of_invertible hK ι I'
  rw [jPicOfEmbedding_mkPic_eq hK ι (f * ℓ) I hL,
    jPicOfEmbedding_mkPic_eq hK ι f I' hL'] at hΦ
  -- Step 1: Extract a homothety `u : ℂˣ` with `(u • L').lattice ≤ L.lattice` of index `ℓ`.
  obtain ⟨c₁, τ₁, h₁⟩ := L.exists_lattice_eq_smul_periodPair
  obtain ⟨c₂, τ₂, h₂⟩ := L'.exists_lattice_eq_smul_periodPair
  rw [PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul h₁,
    PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul h₂,
    UpperHalfPlane.weierstrassCurve_j_periodPair,
    UpperHalfPlane.weierstrassCurve_j_periodPair] at hΦ
  obtain ⟨A, hA, hjA⟩ := (modularPoly_eval_eq_zero_iff hℓ τ₁ τ₂).mp hΦ
  set τ₃ : UpperHalfPlane :=
    FixedDetMatrices.toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ₁
  have hhom23 : PeriodPairHomothetyClass.mk τ₂.periodPair =
      PeriodPairHomothetyClass.mk τ₃.periodPair :=
    PeriodPairHomothetyClass.j_injective (by
      simpa only [PeriodPairHomothetyClass.j_mk_periodPair] using hjA)
  obtain ⟨w, hw⟩ :=
    PeriodPair.homothetic_def.mp (PeriodPairHomothetyClass.mk_eq_mk_iff.mp hhom23)
  have hArep := (FixedDetMatrices.mem_primitiveReps.mp hA).1
  have hposℓ : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hd_pos : 0 < A.val 1 1 := FixedDetMatrices.pos_val_one_one_of_mem_reps hposℓ hArep
  have had : A.val 0 0 * A.val 1 1 = ℓ :=
    FixedDetMatrices.apply_zero_zero_mul_apply_one_one hArep.1
  let dU : ℂˣ := Units.mk0 (A.val 1 1 : ℂ) (Int.cast_ne_zero.mpr hd_pos.ne')
  have hτ₃_val :
      (dU : ℂ) * (τ₃ : ℂ) = (A.val 0 0 : ℂ) * (τ₁ : ℂ) + (A.val 0 1 : ℂ) := by
    have hsmul : τ₃ = ((A.val 0 1 / A.val 1 1 : ℝ)) +ᵥ
        (FixedDetMatrices.repsScale hposℓ hArep • τ₁) :=
      FixedDetMatrices.toGLReal_smul_eq_vadd_smul hposℓ hArep τ₁
    have hcoe : (τ₃ : ℂ) = ((A.val 0 1 : ℂ) / (A.val 1 1 : ℂ)) +
        ((A.val 0 0 : ℂ) / (A.val 1 1 : ℂ)) * (τ₁ : ℂ) := by
      rw [hsmul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul,
        FixedDetMatrices.coe_repsScale]
      simp [Complex.real_smul]
    have hd0 : (A.val 1 1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
    change (A.val 1 1 : ℂ) * (τ₃ : ℂ) = _
    rw [hcoe]
    field_simp
    ring
  have hdU_sub : (dU • τ₃.periodPair).lattice ≤ τ₁.periodPair.lattice := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, mul_one, hτ₃_val]
    refine PeriodPair.mem_lattice.mpr ⟨m * A.val 0 0, m * A.val 0 1 + n * A.val 1 1, ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      dU, Units.val_mk0]
    push_cast; ring
  have hdU_idx : (dU • τ₃.periodPair).lattice.toAddSubgroup.relIndex
      τ₁.periodPair.lattice.toAddSubgroup = ℓ := by
    have h1 :
        (A.val 0 0 : ℤ) * τ₁.periodPair.ω₁ + (A.val 0 1 : ℤ) * τ₁.periodPair.ω₂ =
        (dU : ℂ) * τ₃.periodPair.ω₁ := by
      simpa only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] using
        hτ₃_val.symm
    have h2 : (0 : ℤ) * τ₁.periodPair.ω₁ + (A.val 1 1 : ℤ) * τ₁.periodPair.ω₂ =
        (dU : ℂ) * τ₃.periodPair.ω₂ := by
      simp [dU]
    rw [PeriodPair.relIndex_lattice_smul_eq_natAbs dU h1 h2]
    simp [had]
  let u : ℂˣ := c₁ * dU * w * c₂⁻¹
  have hu_lat : (u • L').lattice = (c₁ • (dU • τ₃.periodPair)).lattice := by
    have h2' : (c₂⁻¹ • L').lattice = τ₂.periodPair.lattice := by
      rw [PeriodPair.lattice_smul_eq_of_lattice_eq c₂⁻¹ h₂, inv_smul_smul]
    calc (u • L').lattice = (c₁ • (dU • (w • (c₂⁻¹ • L')))).lattice := by
          simp [u, mul_smul]
      _ = (c₁ • (dU • (w • τ₂.periodPair))).lattice :=
          PeriodPair.lattice_smul_eq_of_lattice_eq c₁
            (PeriodPair.lattice_smul_eq_of_lattice_eq dU
              (PeriodPair.lattice_smul_eq_of_lattice_eq w h2'))
      _ = (c₁ • (dU • τ₃.periodPair)).lattice :=
          PeriodPair.lattice_smul_eq_of_lattice_eq c₁
            (PeriodPair.lattice_smul_eq_of_lattice_eq dU hw.symm)
  have hu_sub : (u • L').lattice ≤ L.lattice := by
    rw [hu_lat, h₁]
    intro z hz
    rw [PeriodPair.lattice_smul] at hz ⊢
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨v, hdU_sub hv, rfl⟩
  have hu_idx : (u • L').lattice.toAddSubgroup.relIndex L.lattice.toAddSubgroup = ℓ := by
    rw [hu_lat, h₁]
    have hmap : ∀ P : PeriodPair, (c₁ • P).lattice.toAddSubgroup =
        P.lattice.toAddSubgroup.map (AddMonoidHom.mulLeft (c₁ : ℂ)) := fun P ↦ by
      ext z
      simp only [Submodule.mem_toAddSubgroup, PeriodPair.lattice_smul, Submodule.mem_map,
        AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, LinearMap.mulLeft_apply]
    rw [hmap, hmap,
      AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ c₁.ne_zero)]
    exact hdU_idx
  -- Step 2: Pull `u` back to `α : Kˣ` and replace `I'` by `M := (α) * I' ≤ I`.
  obtain ⟨x', hx', hx'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr (O₂.invertible_isProper I').ne_zero)
  have hux' : (u : ℂ) * ι x' ∈ L.lattice := by
    apply hu_sub
    rw [PeriodPair.mul_mem_lattice_smul_iff]
    change ι x' ∈ (L'.lattice : Set ℂ); rw [hL']; exact ⟨x', hx', rfl⟩
  have hux'_im : (u : ℂ) * ι x' ∈ ι ''
      (I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) := hL ▸ hux'
  obtain ⟨x, hx, hxeq⟩ := hux'_im
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hxeq
    exact mul_ne_zero u.ne_zero (map_ne_zero_iff ι ι.injective |>.mpr hx'0) hxeq.symm
  let α : Kˣ := Units.mk0 (x / x') (div_ne_zero hx0 hx'0)
  have hια : ι (α : K) = (u : ℂ) := by
    simp only [α, Units.val_mk0, map_div₀, hxeq, mul_div_cancel_right₀ _
      (map_ne_zero_iff ι ι.injective |>.mpr hx'0)]
  set M : O₂.invertibleProperFractionalIdeals := toPrincipalIdeal O₂.toSubalgebra K α * I'
  have hM_lat : ((u • L').lattice : Set ℂ) =
      ι '' (M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) := by
    have h := lattice_smul_eq_image_spanSingleton_mul hL' α
    have hu_eq : Units.map ι.toMonoidHom α = u := Units.ext hια
    rw [hu_eq] at h
    exact h
  have hM_le_I : ((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ ≤
      ((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
        Submodule O₁.toSubalgebra K).restrictScalars ℤ := by
    intro y hy
    have hyC : ι y ∈ L.lattice := hu_sub (by
      change ι y ∈ ((u • L').lattice : Set ℂ)
      rw [hM_lat]
      exact ⟨y, hy, rfl⟩)
    change ι y ∈ (L.lattice : Set ℂ) at hyC
    rw [hL] at hyC
    obtain ⟨z, hz, hzy⟩ := hyC
    exact ι.injective hzy ▸ hz
  have hM_idx_I : (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
      (((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
        Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = ℓ := by
    rw [← relIndex_periodPair_eq_of_image hM_lat hL]
    exact hu_idx
  -- Step 3: Compare `M ≤ I ≤ N := I · O₂` and `ℓ • N` as `O₂`-submodules of `N`.
  set N : O₂.invertibleProperFractionalIdeals := (conductorOrderHom hK f ℓ).mapInvertible I
  obtain ⟨hI_le_N, hI_idx_N⟩ := index_mapFractionalIdeal_conductorOrderHom hK f ℓ I
  have hM_le_N : (M : Submodule O₂.toSubalgebra K) ≤ (N : Submodule O₂.toSubalgebra K) :=
    fun y hy ↦ hI_le_N (hM_le_I hy)
  have hM_idx_N : (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
      Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
      (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup = ℓ ^ 2 := by
    have h1 : (((M : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
        Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup ≤
        (((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
          Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup :=
      fun y hy ↦ hM_le_I hy
    have h2 : (((I : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :
        Submodule O₁.toSubalgebra K).restrictScalars ℤ).toAddSubgroup ≤
        (((N : FractionalIdeal (nonZeroDivisors O₂.toSubalgebra) K) :
          Submodule O₂.toSubalgebra K).restrictScalars ℤ).toAddSubgroup :=
      fun y hy ↦ hI_le_N hy
    rw [sq, ← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2, hM_idx_I, hI_idx_N]
  have hMeq := eq_mul_ell_of_le_and_relIndex_sq hK ι f hndvd hinert hM_le_N hM_idx_N
  rw [NumberFieldOrder.Hom.mapPic_mkPic]
  calc O₂.mkPic I' = O₂.mkPic M := by simp [M]
    _ = O₂.mkPic N := by rw [hMeq, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]

end LatticeJInvariants

/-! ### Section 3: Level-1 First Main Theorem of Complex Multiplication -/

section Level1MainTheorem

variable (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]

/-- The complex `j`-invariant of a Picard class `c : Pic (intAddMulOrder K f)` induced by a
complex embedding `ψ : SeparableClosure K →+* ℂ`. -/
def jPic (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) : ℂ :=
  jPicOfEmbedding K hK (ψ.comp (algebraMap K (SeparableClosure K))) f c

variable {K}

/-- `jPic K hK ψ f` is injective on `Pic (intAddMulOrder K f)`. -/
theorem jPic_injective (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] : Function.Injective (jPic K hK ψ f) :=
  jPicOfEmbedding_injective hK (ψ.comp (algebraMap K (SeparableClosure K))) f

/-- Every `jPic K hK ψ f c` is a root of `hilbertClassPolynomial (orderDiscrNat K f)`. -/
theorem isRoot_hilbertClassPolynomial_jPic (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (c : Pic (intAddMulOrder K f)) :
    (hilbertClassPolynomial (orderDiscrNat K f)).IsRoot (jPic K hK ψ f c) :=
  isRoot_hilbertClassPolynomial_jPicOfEmbedding hK
    (ψ.comp (algebraMap K (SeparableClosure K))) f c

/-- The roots of `hilbertClassPolynomial (orderDiscrNat K f)` in `ℂ` are precisely the values
`jPic K hK ψ f c` for `c : Pic (intAddMulOrder K f)`. -/
theorem isRoot_hilbertClassPolynomial_jPic_iff (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] (z : ℂ) :
    (hilbertClassPolynomial (orderDiscrNat K f)).IsRoot z ↔
      ∃ c : Pic (intAddMulOrder K f), jPic K hK ψ f c = z :=
  isRoot_hilbertClassPolynomial_iff_exists_jPicOfEmbedding hK
    (ψ.comp (algebraMap K (SeparableClosure K))) f

/-- **Modular polynomial relation for degree-1 primes (via `ψ`)**: for any ideal `J` of `𝓞 K`
prime to `O.conductor` whose absolute norm `p` is prime,
`Φ_p(jPic c, jPic (O.picClass J * c)) = 0`. -/
theorem evalModularPoly_jPic_picClass (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (J : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus)
    (hp : (Ideal.absNorm (J : Ideal (𝓞 K))).Prime)
    (c : Pic (intAddMulOrder K f)) :
    evalModularPoly (Ideal.absNorm (J : Ideal (𝓞 K)))
      (jPic K hK ψ f c)
      (jPic K hK ψ f ((intAddMulOrder K f).picClass J * c)) = 0 :=
  evalModularPoly_jPicOfEmbedding_picClass hK
    (ψ.comp (algebraMap K (SeparableClosure K))) f J hp c

/-- **Conductor-lowering modular polynomial relation (via `ψ`)**: for a prime `ℓ`,
`Φ_ℓ(jPic (f * ℓ) c, jPic f (picMap c)) = 0`. -/
theorem evalModularPoly_jPic_conductor_lower (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime]
    (c : Pic (intAddMulOrder K (f * ℓ))) :
    evalModularPoly ℓ
      (jPic K hK ψ (f * ℓ) c)
      (jPic K hK ψ f ((conductorOrderHom hK f ℓ).mapPic c)) = 0 :=
  evalModularPoly_jPicOfEmbedding_conductor_lower hK
    (ψ.comp (algebraMap K (SeparableClosure K))) f c

/-- **Uniqueness of conductor-lowering for inert primes (via `ψ`)**: if `ℓ` is prime,
`ℓ ∤ f`, and `ℓ` is inert in `K`, then `Φ_ℓ(jPic (f * ℓ) c, jPic f c') = 0` forces
`c' = picMap c`. -/
theorem conductor_lower_unique_of_inert_jPic (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ℓ ∣ f) (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    {c : Pic (intAddMulOrder K (f * ℓ))} {c' : Pic (intAddMulOrder K f)}
    (hΦ : evalModularPoly ℓ (jPic K hK ψ (f * ℓ) c) (jPic K hK ψ f c') = 0) :
    c' = (conductorOrderHom hK f ℓ).mapPic c :=
  conductor_lower_unique_of_inert hK
    (ψ.comp (algebraMap K (SeparableClosure K))) f hndvd hinert hΦ

/-! #### Roots of `H_{D_f}` in `SeparableClosure K` and the splitting field -/

omit [IsTotallyComplex K] in
private lemma separable_map_hilbertClassPolynomialInt (f : ℕ) [NeZero f] :
    ((hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom K)).Separable := by
  have hrat := separable_map_rat_hilbertClassPolynomialInt (orderDiscrNat K f)
  have hcomp :
      ((hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom ℚ)).map
        (algebraMap ℚ K) =
      (hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hcomp]
  exact hrat.map

omit [IsTotallyComplex K] in
private lemma splits_map_hilbertClassPolynomialInt_sep (f : ℕ) [NeZero f] :
    (((hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom K)).map
      (algebraMap K (SeparableClosure K))).Splits :=
  IsSepClosed.splits_codomain _ (separable_map_hilbertClassPolynomialInt f)

lemma exists_jSep (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    ∃ a : SeparableClosure K,
      Polynomial.aeval a (hilbertClassPolynomialInt (orderDiscrNat K f)) = 0 ∧
        ψ a = jPic K hK ψ f c := by
  let n := orderDiscrNat K f
  let Hsep : (SeparableClosure K)[X] :=
    (hilbertClassPolynomialInt n).map (Int.castRingHom (SeparableClosure K))
  have hHsep_eq : Hsep = ((hilbertClassPolynomialInt n).map (Int.castRingHom K)).map
      (algebraMap K (SeparableClosure K)) := by
    change (hilbertClassPolynomialInt n).map (Int.castRingHom (SeparableClosure K)) = _
    rw [Polynomial.map_map]
    congr 1
  have hsplits : Hsep.Splits := hHsep_eq ▸ splits_map_hilbertClassPolynomialInt_sep f
  have hmonic : Hsep.Monic := (monic_hilbertClassPolynomialInt n).map _
  have hprod : Hsep = (Hsep.roots.map fun a ↦ X - C a).prod := by
    have h := hsplits.eq_prod_roots
    rw [hmonic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hmapC : Hsep.map ψ = hilbertClassPolynomial n := by
    change ((hilbertClassPolynomialInt n).map (Int.castRingHom (SeparableClosure K))).map ψ = _
    rw [Polynomial.map_map]
    have hring : ψ.comp (Int.castRingHom (SeparableClosure K)) = Int.castRingHom ℂ :=
      Subsingleton.elim _ _
    rw [hring, map_hilbertClassPolynomialInt]
  have hprodC : hilbertClassPolynomial n = (Hsep.roots.map fun a ↦ X - C (ψ a)).prod := by
    rw [← hmapC]
    conv_lhs => rw [hprod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by
      rw [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])
  have hroot : (hilbertClassPolynomial n).eval (jPic K hK ψ f c) = 0 :=
    isRoot_hilbertClassPolynomial_jPic hK ψ f c
  rw [hprodC, Polynomial.eval_multiset_prod, Multiset.map_map] at hroot
  obtain ⟨a, ha_mem, ha_zero⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hroot)
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at ha_zero
  refine ⟨a, ?_, ha_zero.symm⟩
  have ha_root : Hsep.IsRoot a := (Polynomial.mem_roots hmonic.ne_zero).mp ha_mem
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hring : algebraMap ℤ (SeparableClosure K) = Int.castRingHom (SeparableClosure K) :=
    Subsingleton.elim _ _
  rw [hring]
  exact ha_root

variable (K) in
/-- The algebraic root `j(c) ∈ SeparableClosure K` of `hilbertClassPolynomialInt` mapping to
`jPic K hK ψ f c` under `ψ`. -/
def jSep (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) : SeparableClosure K :=
  (exists_jSep hK ψ f c).choose

lemma aeval_hilbertClassPolynomialInt_jSep (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    Polynomial.aeval (jSep K hK ψ f c) (hilbertClassPolynomialInt (orderDiscrNat K f)) = 0 :=
  (exists_jSep hK ψ f c).choose_spec.1

lemma psi_jSep (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    ψ (jSep K hK ψ f c) = jPic K hK ψ f c :=
  (exists_jSep hK ψ f c).choose_spec.2

lemma jSep_injective (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] : Function.Injective (jSep K hK ψ f) := fun c₁ c₂ h ↦
  jPic_injective hK ψ f (by rw [← psi_jSep hK ψ f c₁, ← psi_jSep hK ψ f c₂, h])

lemma isIntegral_jSep (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    IsIntegral ℤ (jSep K hK ψ f c) :=
  ⟨hilbertClassPolynomialInt (orderDiscrNat K f),
    monic_hilbertClassPolynomialInt (orderDiscrNat K f),
    by simpa [Polynomial.aeval_def] using aeval_hilbertClassPolynomialInt_jSep hK ψ f c⟩

private lemma aeval_hilbertClassPolynomialInt_eq_zero_iff_exists_jSep
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (a : SeparableClosure K) :
    Polynomial.aeval a (hilbertClassPolynomialInt (orderDiscrNat K f)) = 0 ↔
      ∃ c : Pic (intAddMulOrder K f), jSep K hK ψ f c = a := by
  constructor
  · intro ha
    have hψa : (hilbertClassPolynomial (orderDiscrNat K f)).IsRoot (ψ a) := by
      rw [Polynomial.IsRoot, ← map_hilbertClassPolynomialInt, ← Polynomial.eval₂_eq_eval_map]
      have h1 := congrArg ψ ha
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h1
      have hring : ψ.comp (algebraMap ℤ (SeparableClosure K)) = Int.castRingHom ℂ :=
        Subsingleton.elim _ _
      rwa [hring] at h1
    obtain ⟨c, hc⟩ := (isRoot_hilbertClassPolynomial_jPic_iff hK ψ f (ψ a)).mp hψa
    exact ⟨c, ψ.injective (by rw [psi_jSep, hc])⟩
  · rintro ⟨c, rfl⟩
    exact aeval_hilbertClassPolynomialInt_jSep hK ψ f c

private lemma range_jSep_eq_rootSet (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    Set.range (jSep K hK ψ f) =
      ((hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom K)).rootSet
        (SeparableClosure K) := by
  ext a
  rw [Set.mem_range, Polynomial.mem_rootSet_of_ne
    ((monic_hilbertClassPolynomialInt (orderDiscrNat K f)).map _).ne_zero,
    ← aeval_hilbertClassPolynomialInt_eq_zero_iff_exists_jSep hK ψ f a]
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hring : (algebraMap K (SeparableClosure K)).comp (Int.castRingHom K) =
      algebraMap ℤ (SeparableClosure K) := Subsingleton.elim _ _
  rw [hring]

variable (K) in
/-- The splitting field over `K` inside `SeparableClosure K` of the integral Hilbert class
polynomial `hilbertClassPolynomialInt (orderDiscrNat K f)`. -/
def hilbertSplittingField (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] : IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K (Set.range (jSep K hK ψ f))

private lemma isSplittingField_hilbertSplittingField (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    Polynomial.IsSplittingField K (hilbertSplittingField K hK ψ f)
      ((hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom K)) := by
  rw [hilbertSplittingField, range_jSep_eq_rootSet hK ψ f]
  exact IntermediateField.adjoin_rootSet_isSplittingField
    (splits_map_hilbertClassPolynomialInt_sep f)

private lemma finiteDimensional_hilbertSplittingField (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    FiniteDimensional K (hilbertSplittingField K hK ψ f) :=
  letI := isSplittingField_hilbertSplittingField hK ψ f
  Polynomial.IsSplittingField.finiteDimensional (hilbertSplittingField K hK ψ f)
    ((hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom K))

private lemma normal_hilbertSplittingField (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    Normal K (hilbertSplittingField K hK ψ f) :=
  letI := isSplittingField_hilbertSplittingField hK ψ f
  Normal.of_isSplittingField
    ((hilbertClassPolynomialInt (orderDiscrNat K f)).map (Int.castRingHom K))

/-! #### Bauer's theorem for finite Galois subfields of `SeparableClosure K` -/

omit [NumberField K] [IsTotallyComplex K] in
private lemma algEquiv_zpow_apply_eq {L : Type*} [Field L] [Algebra K L]
    {σ : L ≃ₐ[K] L} {x : L} (hx : σ x = x) (k : ℤ) : (σ ^ k) x = x := by
  induction k with
  | zero => simp
  | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hx, ih]
  | pred n ih =>
    have hinv : σ⁻¹ x = x := σ.injective (by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hx])
    rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]

omit [IsTotallyComplex K] in
lemma numberField_of_finiteDimensional (K : Type) [Field K] [NumberField K]
    {E : Type*} [Field E] [CharZero E] [Algebra K E] [FiniteDimensional K E] : NumberField E := by
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  exact ⟨⟩

omit [IsTotallyComplex K] in
private lemma frobeniusPrimeSet_subset_of_le
    {E₁ E₂ : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K E₁] [Normal K E₁] [FiniteDimensional K E₂] [Normal K E₂]
    (hle : E₁ ≤ E₂) (C : ConjClasses (E₂ ≃ₐ[K] E₂)) :
    have : NumberField E₁ := numberField_of_finiteDimensional K
    have : NumberField E₂ := numberField_of_finiteDimensional K
    have : IsGalois K E₁ := ⟨⟩
    have : IsGalois K E₂ := ⟨⟩
    NumberField.Chebotarev.frobeniusPrimeSet K E₂ C ⊆
      NumberField.Chebotarev.frobeniusPrimeSet K E₁
        (ConjClasses.map (IntermediateField.inclusion hle).restrictNormalHom C) := by
  have : NumberField E₁ := numberField_of_finiteDimensional K
  have : NumberField E₂ := numberField_of_finiteDimensional K
  have : IsGalois K E₁ := ⟨⟩
  have : IsGalois K E₂ := ⟨⟩
  let _ : Algebra E₁ E₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hres : (IntermediateField.inclusion hle).restrictNormalHom =
      AlgEquiv.restrictNormalHom E₁ :=
    MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ by
      have h := AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle) σ x
      exact (IntermediateField.inclusion hle).injective
        (h.trans (AlgEquiv.restrictNormal_commutes σ E₁ x).symm)
  rw [hres]
  exact NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom C

omit [IsTotallyComplex K] in
/-- **Bauer's theorem (for Galois intermediate fields)**: if two finite Galois intermediate fields
`E₁, E₂ ≤ SeparableClosure K` satisfy that every degree-1 prime outside a finite set `B` that
splits completely in `E₁` also splits completely in `E₂`, then `E₂ ≤ E₁`. -/
theorem intermediateField_le_of_frobeniusPrimeSet_one_subset
    (E₁ E₂ : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E₁] [Normal K E₁] [FiniteDimensional K E₂] [Normal K E₂]
    (B : Set (HeightOneSpectrum (𝓞 K))) (hB : B.Finite)
    (hsub :
      have : NumberField E₁ := numberField_of_finiteDimensional K
      have : NumberField E₂ := numberField_of_finiteDimensional K
      have : IsGalois K E₁ := ⟨⟩
      have : IsGalois K E₂ := ⟨⟩
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
        𝔭 ∉ B → 𝔭.asIdeal.inertiaDeg ℤ = 1 →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K E₁ 1 →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K E₂ 1) :
    E₂ ≤ E₁ := by
  have : NumberField E₁ := numberField_of_finiteDimensional K
  have : NumberField E₂ := numberField_of_finiteDimensional K
  have : IsGalois K E₁ := ⟨⟩
  have : IsGalois K E₂ := ⟨⟩
  let E : IntermediateField K (SeparableClosure K) := E₁ ⊔ E₂
  have : FiniteDimensional K E := inferInstance
  have : Normal K E := inferInstance
  have : NumberField E := numberField_of_finiteDimensional K
  have : IsGalois K E := ⟨⟩
  have hE_sub_E₁ : NumberField.Chebotarev.frobeniusPrimeSet K E 1 ⊆
      NumberField.Chebotarev.frobeniusPrimeSet K E₁ 1 := by
    have h := frobeniusPrimeSet_subset_of_le (E₁ := E₁) (E₂ := E) le_sup_left 1
    simpa [ConjClasses.one_eq_mk_one] using h
  -- Away from `B ∪ ramifiedPrimes K E`, degree-1 primes in `Spl(E₁)` lie in `Spl(E)`.
  have hmem_E : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∉ B → 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K E →
      𝔭.asIdeal.inertiaDeg ℤ = 1 →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K E₁ 1 →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K E 1 := by
    intro 𝔭 h𝔭B h𝔭ram hdeg h𝔭1
    have h𝔭2 : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K E₂ 1 :=
      hsub 𝔭 h𝔭B hdeg h𝔭1
    obtain ⟨C, hC, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet h𝔭ram
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    have hfix1 :
        (IntermediateField.inclusion (le_sup_left : E₁ ≤ E)).restrictNormalHom σ = 1 := by
      have h1 := frobeniusPrimeSet_subset_of_le (E₁ := E₁) (E₂ := E) le_sup_left
        (ConjClasses.mk σ) hC
      have heq : ConjClasses.mk
          ((IntermediateField.inclusion (le_sup_left : E₁ ≤ E)).restrictNormalHom σ) = 1 := by
        by_contra hne
        exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) h1 h𝔭1
      rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at heq
      exact isConj_one_right.mp heq.symm
    have hfix2 :
        (IntermediateField.inclusion (le_sup_right : E₂ ≤ E)).restrictNormalHom σ = 1 := by
      have h2 := frobeniusPrimeSet_subset_of_le (E₁ := E₂) (E₂ := E) le_sup_right
        (ConjClasses.mk σ) hC
      have heq : ConjClasses.mk
          ((IntermediateField.inclusion (le_sup_right : E₂ ≤ E)).restrictNormalHom σ) = 1 := by
        by_contra hne
        exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) h2 h𝔭2
      rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at heq
      exact isConj_one_right.mp heq.symm
    have hσ1 : σ = 1 := by
      let F : IntermediateField K E := IntermediateField.fixedField (Subgroup.zpowers σ)
      have hE_le : E ≤ F.map E.val := by
        refine sup_le ?_ ?_
        · intro x hx
          refine ⟨IntermediateField.inclusion le_sup_left ⟨x, hx⟩, ?_, rfl⟩
          intro ⟨g, hg⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          have hstep : σ (IntermediateField.inclusion le_sup_left ⟨x, hx⟩) =
              IntermediateField.inclusion le_sup_left ⟨x, hx⟩ := by
            rw [← AlgHom.restrictNormalHom_commutes, hfix1]; rfl
          exact algEquiv_zpow_apply_eq hstep k
        · intro x hx
          refine ⟨IntermediateField.inclusion le_sup_right ⟨x, hx⟩, ?_, rfl⟩
          intro ⟨g, hg⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          have hstep : σ (IntermediateField.inclusion le_sup_right ⟨x, hx⟩) =
              IntermediateField.inclusion le_sup_right ⟨x, hx⟩ := by
            rw [← AlgHom.restrictNormalHom_commutes, hfix2]; rfl
          exact algEquiv_zpow_apply_eq hstep k
      refine AlgEquiv.ext fun z ↦ ?_
      obtain ⟨w, hw, hwz⟩ := hE_le z.property
      have hweq : w = z := Subtype.ext hwz
      rw [← hweq]
      exact hw ⟨σ, Subgroup.mem_zpowers σ⟩
    rwa [hσ1, ← ConjClasses.one_eq_mk_one] at hC
  -- Compare Dirichlet densities on primes of residue degree 1.
  let S := NumberField.Chebotarev.frobeniusPrimeSet K E 1 ∩ (TauCeti.higherDegreePrimes K)ᶜ
  let T := NumberField.Chebotarev.frobeniusPrimeSet K E₁ 1 ∩ (TauCeti.higherDegreePrimes K)ᶜ
  have hsymm : (symmDiff S T).Finite := by
    refine (hB.union (NumberField.Chebotarev.ramifiedPrimes K E).finite_toSet).subset ?_
    intro 𝔭 h𝔭
    rw [Set.mem_symmDiff] at h𝔭
    rcases h𝔭 with ⟨⟨hE, hdeg⟩, hnotT⟩ | ⟨⟨hE1, hdeg⟩, hnotS⟩
    · exact absurd ⟨hE_sub_E₁ hE, hdeg⟩ hnotT
    · by_contra hnot
      rw [Set.mem_union, Finset.mem_coe, not_or] at hnot
      have hpos := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
      have hle := TauCeti.mem_higherDegreePrimes.not.mp hdeg
      have hdeg1 : 𝔭.asIdeal.inertiaDeg ℤ = 1 := by omega
      exact hnotS ⟨hmem_E 𝔭 hnot.1 hnot.2 hdeg1 hE1, hdeg⟩
  have hdensS : S.HasDirichletDensity (1 / Module.finrank K E) :=
    TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff.mpr
      (NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_one K E)
  have hdensT : T.HasDirichletDensity (1 / Module.finrank K E₁) :=
    TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff.mpr
      (NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_one K E₁)
  have hdens_eq : (1 : ℝ) / Module.finrank K E = 1 / Module.finrank K E₁ :=
    hdensS.unique (hdensT.of_finite_symmDiff hsymm)
  have hfin_eq : Module.finrank K E = Module.finrank K E₁ := by
    have hr : (Module.finrank K E : ℝ) = Module.finrank K E₁ := by
      have := congrArg (·⁻¹) hdens_eq
      simpa using this
    exact Nat.cast_injective hr
  have hsubmod : E₁.toSubmodule = E.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq (fun _ hx ↦ (le_sup_left : E₁ ≤ E) hx) hfin_eq.symm
  have hEeq : E₁ = E := by
    ext x
    exact SetLike.ext_iff.mp hsubmod x
  exact le_sup_right.trans hEeq.symm.le

/-! #### Frobenius–Kronecker congruence on roots of `H_{D_f}` -/

/-- The integral root `j(c) ∈ 𝓞 L` for any intermediate field `L` containing
`hilbertSplittingField K hK ψ f`. -/
private def jIntIn (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K))
    (hML : hilbertSplittingField K hK ψ f ≤ L) (c : Pic (intAddMulOrder K f)) : 𝓞 L :=
  ⟨⟨jSep K hK ψ f c,
      hML (IntermediateField.subset_adjoin K (Set.range (jSep K hK ψ f)) ⟨c, rfl⟩)⟩,
    ⟨hilbertClassPolynomialInt (orderDiscrNat K f),
      monic_hilbertClassPolynomialInt (orderDiscrNat K f), by
        apply L.val.injective
        rw [map_zero]
        have h := aeval_hilbertClassPolynomialInt_jSep hK ψ f c
        rw [Polynomial.aeval_def] at h
        change L.val.toRingHom
            (Polynomial.eval₂ (algebraMap ℤ L)
              ⟨jSep K hK ψ f c,
                hML (IntermediateField.subset_adjoin K (Set.range (jSep K hK ψ f)) ⟨c, rfl⟩)⟩
              (hilbertClassPolynomialInt (orderDiscrNat K f))) = 0
        rw [Polynomial.hom_eval₂]
        have hring : L.val.toRingHom.comp (algebraMap ℤ L) =
            algebraMap ℤ (SeparableClosure K) := Subsingleton.elim _ _
        rw [hring]
        exact h⟩⟩

private lemma coe_jIntIn_val (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K))
    (hML : hilbertSplittingField K hK ψ f ≤ L) (c : Pic (intAddMulOrder K f)) :
    L.val ((jIntIn hK ψ f L hML c : 𝓞 L) : L) = jSep K hK ψ f c := rfl

private lemma jIntIn_injective (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K))
    (hML : hilbertSplittingField K hK ψ f ≤ L) :
    Function.Injective (jIntIn hK ψ f L hML) := fun _ _ h ↦
  jSep_injective hK ψ f (congrArg (fun x : 𝓞 L ↦ L.val (x : L)) h)

omit [IsTotallyComplex K] in
/-- All elements of the finite group `Pic (intAddMulOrder K f)` as a `Finset`. -/
private def picFinset (K : Type) [Field K] [NumberField K] (f : ℕ) [NeZero f] :
    Finset (Pic (intAddMulOrder K f)) :=
  (Set.toFinite (Set.univ : Set (Pic (intAddMulOrder K f)))).toFinset

omit [IsTotallyComplex K] in
private lemma mem_picFinset (K : Type) [Field K] [NumberField K] (f : ℕ) [NeZero f]
    (c : Pic (intAddMulOrder K f)) : c ∈ picFinset K f := by
  unfold picFinset
  exact (Set.toFinite (Set.univ : Set (Pic (intAddMulOrder K f)))).mem_toFinset.mpr trivial

omit [IsTotallyComplex K] in
private def picDiffFinset (K : Type) [Field K] [NumberField K] (f : ℕ) [NeZero f] :
    Finset (Pic (intAddMulOrder K f) × Pic (intAddMulOrder K f)) :=
  (picFinset K f ×ˢ picFinset K f).filter (fun p ↦ p.1 ≠ p.2)

omit [IsTotallyComplex K] in
private lemma mem_picDiffFinset (K : Type) [Field K] [NumberField K] (f : ℕ) [NeZero f]
    {c₁ c₂ : Pic (intAddMulOrder K f)} (hne : c₁ ≠ c₂) :
    (c₁, c₂) ∈ picDiffFinset K f := by
  unfold picDiffFinset
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨mem_picFinset K f c₁, mem_picFinset K f c₂⟩, hne⟩

omit [Field K] [NumberField K] [IsTotallyComplex K] in
private lemma prod_mem_ideal_of_mem {R ι : Type*} [CommRing R] (Q : Ideal R)
    (s : Finset ι) (g : ι → R) {a : ι} (ha : a ∈ s) (hga : g a ∈ Q) :
    ∏ x ∈ s, g x ∈ Q := by
  rw [← Finset.mul_prod_erase s g ha]
  exact Q.mul_mem_right _ hga

/-- The nonzero discriminant-like product of pairwise differences of `jIntIn c` in `𝓞 L`. -/
private def jDiffProd (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K))
    (hML : hilbertSplittingField K hK ψ f ≤ L) : 𝓞 L :=
  ∏ p ∈ picDiffFinset K f, (jIntIn hK ψ f L hML p.1 - jIntIn hK ψ f L hML p.2)

private lemma jDiffProd_ne_zero (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K))
    (hML : hilbertSplittingField K hK ψ f ≤ L) :
    jDiffProd hK ψ f L hML ≠ 0 := by
  unfold jDiffProd
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  unfold picDiffFinset at hp
  rw [Finset.mem_filter] at hp
  exact sub_ne_zero.mpr fun h ↦ hp.2 (jIntIn_injective hK ψ f L hML h)

/-- The finite set of primes of `𝓞 K` lying below primes of `𝓞 L` dividing `jDiffProd`. -/
private def badDiffPrimes (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    (hML : hilbertSplittingField K hK ψ f ≤ L) : Set (HeightOneSpectrum (𝓞 K)) :=
  haveI : NumberField L := numberField_of_finiteDimensional K
  (fun v : HeightOneSpectrum (𝓞 L) ↦ v.under (𝓞 K)) ''
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal ∣ Ideal.span {jDiffProd hK ψ f L hML}}

private lemma finite_badDiffPrimes (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    (hML : hilbertSplittingField K hK ψ f ≤ L) :
    (badDiffPrimes hK ψ f L hML).Finite := by
  have : NumberField L := numberField_of_finiteDimensional K
  refine Set.Finite.image _ (Ideal.finite_factors ?_)
  exact Ideal.span_singleton_eq_bot.not.mpr (jDiffProd_ne_zero hK ψ f L hML)

private lemma jIntIn_mod_Q_injective (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    (hML : hilbertSplittingField K hK ψ f ≤ L)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hgood : 𝔭 ∉ badDiffPrimes hK ψ f L hML)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    {c₁ c₂ : Pic (intAddMulOrder K f)}
    (hmod : Ideal.Quotient.mk Q (jIntIn hK ψ f L hML c₁) =
      Ideal.Quotient.mk Q (jIntIn hK ψ f L hML c₂)) :
    c₁ = c₂ := by
  have : NumberField L := numberField_of_finiteDimensional K
  by_contra hne
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  let v : HeightOneSpectrum (𝓞 L) := ⟨Q, inferInstance, hQne⟩
  have hv_under : v.under (𝓞 K) = 𝔭 :=
    HeightOneSpectrum.under_eq_iff_liesOver.mpr inferInstance
  have hsub : jIntIn hK ψ f L hML c₁ - jIntIn hK ψ f L hML c₂ ∈ Q :=
    Ideal.Quotient.eq.mp hmod
  have hΔQ : jDiffProd hK ψ f L hML ∈ Q :=
    prod_mem_ideal_of_mem Q (picDiffFinset K f)
      (fun p ↦ jIntIn hK ψ f L hML p.1 - jIntIn hK ψ f L hML p.2)
      (mem_picDiffFinset K f hne) hsub
  have hv_dvd : v.asIdeal ∣ Ideal.span {jDiffProd hK ψ f L hML} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hΔQ)
  exact hgood ⟨v, hv_dvd, hv_under⟩

private lemma aut_jIntIn_exists (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (L : IntermediateField K (SeparableClosure K))
    (hML : hilbertSplittingField K hK ψ f ≤ L) (σ : L ≃ₐ[K] L)
    (c : Pic (intAddMulOrder K f)) :
    ∃ c' : Pic (intAddMulOrder K f), σ • jIntIn hK ψ f L hML c = jIntIn hK ψ f L hML c' := by
  have hroot : Polynomial.aeval (L.val (σ (jIntIn hK ψ f L hML c : L)))
      (hilbertClassPolynomialInt (orderDiscrNat K f)) = 0 := by
    have h0 : Polynomial.aeval ((jIntIn hK ψ f L hML c : 𝓞 L) : L)
        (hilbertClassPolynomialInt (orderDiscrNat K f)) = 0 := by
      apply L.val.injective
      rw [map_zero, Polynomial.aeval_def]
      change L.val.toRingHom
          (Polynomial.eval₂ (algebraMap ℤ L) ((jIntIn hK ψ f L hML c : 𝓞 L) : L)
            (hilbertClassPolynomialInt (orderDiscrNat K f))) = 0
      rw [Polynomial.hom_eval₂]
      have hring : L.val.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ (SeparableClosure K) :=
        Subsingleton.elim _ _
      rw [hring]
      have hval : L.val.toRingHom ((jIntIn hK ψ f L hML c : 𝓞 L) : L) = jSep K hK ψ f c :=
        coe_jIntIn_val hK ψ f L hML c
      rw [hval, ← Polynomial.aeval_def]
      exact aeval_hilbertClassPolynomialInt_jSep hK ψ f c
    let g : L →+* SeparableClosure K := (L.val.comp σ.toAlgHom).toRingHom
    have h1 := congrArg g h0
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    have hring : g.comp (algebraMap ℤ L) = algebraMap ℤ (SeparableClosure K) :=
      Subsingleton.elim _ _
    rw [Polynomial.aeval_def]
    simpa [g, hring] using h1
  obtain ⟨c', hc'⟩ :=
    (aeval_hilbertClassPolynomialInt_eq_zero_iff_exists_jSep hK ψ f _).mp hroot
  refine ⟨c', ?_⟩
  apply NumberField.RingOfIntegers.ext
  apply L.val.injective
  change L.val (algebraMap (𝓞 L) L (σ • jIntIn hK ψ f L hML c)) =
    L.val (jIntIn hK ψ f L hML c' : L)
  rw [NumberField.algebraMap_smul_eq_apply]
  exact hc'.symm

omit [IsTotallyComplex K] in
private lemma integralIdealsPrimeTo_of_not_dvd_conductor (O : NumberFieldOrder K)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hndvd : ¬ 𝔭.asIdeal ∣ O.conductor) :
    𝔭.asIdeal ∈ integralIdealsPrimeTo O.conductorModulus := by
  rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff]
  refine ⟨𝔭.ne_bot, ?_⟩
  by_contra hne
  have hle : O.conductor ≤ 𝔭.asIdeal := by
    have heq := 𝔭.isMaximal.eq_of_le hne le_sup_left
    exact le_sup_right.trans heq.symm.le
  exact hndvd (Ideal.dvd_iff_le.mpr hle)

/-- **Frobenius–Kronecker dichotomy on roots of `H_{D_f}`**: for any finite Galois intermediate
field `L ≥ hilbertSplittingField K hK ψ f`, any degree-1 prime `𝔭 ∉ badDiffPrimes L` prime
to `O_f.conductor`, any prime `Q` of `𝓞 L` above `𝔭`, and any arithmetic Frobenius `σ`
at `Q`, every root `j(c)` satisfies `σ(j(c)) = j(g · c)` or `σ(j(g · c)) = j(c)` for
`g = [𝔭 ∩ O_f]`. -/
private theorem isArithFrobAt_jIntIn_or (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [Normal K L]
    (hML : hilbertSplittingField K hK ψ f ≤ L)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hdeg : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    (hndvd : ¬ 𝔭.asIdeal ∣ (intAddMulOrder K f).conductor)
    (hgood : 𝔭 ∉ badDiffPrimes hK ψ f L hML)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) (c : Pic (intAddMulOrder K f)) :
    let J : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
      ⟨𝔭.asIdeal, integralIdealsPrimeTo_of_not_dvd_conductor _ hndvd⟩
    let g := (intAddMulOrder K f).picClass J
    σ • jIntIn hK ψ f L hML c = jIntIn hK ψ f L hML (g * c) ∨
      σ • jIntIn hK ψ f L hML (g * c) = jIntIn hK ψ f L hML c := by
  have : NumberField L := numberField_of_finiteDimensional K
  let O := intAddMulOrder K f
  let J : integralIdealsPrimeTo O.conductorModulus :=
    ⟨𝔭.asIdeal, integralIdealsPrimeTo_of_not_dvd_conductor O hndvd⟩
  let g := O.picClass J
  set p := Ideal.absNorm 𝔭.asIdeal
  have hp_eq : p = TauCeti.rationalPrimeBelow 𝔭 := by
    simpa [p, hdeg] using TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭
  have hp : p.Prime := hp_eq ▸ TauCeti.prime_rationalPrimeBelow 𝔭
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = p := by
    rw [(Q.over_def 𝔭.asIdeal).symm, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have hp_mem_Q : (p : 𝓞 L) ∈ Q := by
    have hpZ : (p : ℤ) ∈ 𝔭.asIdeal.under ℤ := by
      rw [TauCeti.under_eq_span_rationalPrimeBelow 𝔭, ← hp_eq]
      exact Ideal.subset_span rfl
    have hpK : (p : 𝓞 K) ∈ 𝔭.asIdeal := by
      simpa [Ideal.mem_comap] using hpZ
    have hmap : algebraMap (𝓞 K) (𝓞 L) (p : 𝓞 K) ∈ Q := by
      rw [← Ideal.mem_comap, ← Ideal.under, ← Q.over_def 𝔭.asIdeal]
      exact hpK
    simpa using hmap
  have : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    change (Ideal.Quotient.mk Q) (p : 𝓞 L) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem_Q)
  -- Pull `Φ_p(jPic c, jPic (g * c)) = 0` back from `ℂ` to `𝓞 L`.
  have hΦC : evalModularPoly p (jPic K hK ψ f c) (jPic K hK ψ f (g * c)) = 0 :=
    evalModularPoly_jPic_picClass hK ψ f J hp c
  let φ : 𝓞 L →+* ℂ := ψ.comp (L.val.toRingHom.comp (algebraMap (𝓞 L) L))
  have hφ_inj : Function.Injective φ :=
    ψ.injective.comp (L.val.injective.comp (NumberField.RingOfIntegers.coe_injective))
  have hφ_j : ∀ x : Pic O, φ (jIntIn hK ψ f L hML x) = jPic K hK ψ f x := fun x ↦
    psi_jSep hK ψ f x
  have hΦO : evalModularPolyRing p (jIntIn hK ψ f L hML c)
      (jIntIn hK ψ f L hML (g * c)) = 0 := by
    apply hφ_inj
    rw [map_evalModularPolyRing, map_zero, hφ_j c, hφ_j (g * c)]
    exact hΦC
  -- Reduce modulo `Q` and apply the Kronecker congruence.
  have hΦQ : evalModularPolyRing p (Ideal.Quotient.mk Q (jIntIn hK ψ f L hML c))
      (Ideal.Quotient.mk Q (jIntIn hK ψ f L hML (g * c))) = 0 := by
    rw [← map_evalModularPolyRing, hΦO, map_zero]
  have hkron := (evalModularPolyRing_eq_zero_iff_charP hp
    (Ideal.Quotient.mk Q (jIntIn hK ψ f L hML c))
    (Ideal.Quotient.mk Q (jIntIn hK ψ f L hML (g * c)))).mp hΦQ
  obtain ⟨c₁, hc₁⟩ := aut_jIntIn_exists hK ψ f L hML σ c
  obtain ⟨c₂, hc₂⟩ := aut_jIntIn_exists hK ψ f L hML σ (g * c)
  have hfrob1 : (Ideal.Quotient.mk Q (jIntIn hK ψ f L hML c)) ^ p =
      Ideal.Quotient.mk Q (jIntIn hK ψ f L hML c₁) := by
    rw [← hcard, ← hc₁]
    exact (hσ.mk_apply (jIntIn hK ψ f L hML c)).symm
  have hfrob2 : (Ideal.Quotient.mk Q (jIntIn hK ψ f L hML (g * c))) ^ p =
      Ideal.Quotient.mk Q (jIntIn hK ψ f L hML c₂) := by
    rw [← hcard, ← hc₂]
    exact (hσ.mk_apply (jIntIn hK ψ f L hML (g * c))).symm
  rcases hkron with h1 | h2
  · left
    rw [hfrob1] at h1
    have heq : g * c = c₁ := jIntIn_mod_Q_injective hK ψ f L hML hgood Q h1
    rw [hc₁, heq]
  · right
    rw [hfrob2] at h2
    have heq : c₂ = c := jIntIn_mod_Q_injective hK ψ f L hML hgood Q h2
    rw [hc₂, heq]

/-- **Level-1 Main Theorem (field identification)**: the splitting field of the integral Hilbert
class polynomial `hilbertClassPolynomialInt (orderDiscrNat K f)` over `K` inside
`SeparableClosure K` equals the ring class field `ringClassFieldOf K f`. -/
theorem splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    hilbertSplittingField K hK ψ f = ringClassFieldOf K f := by
  let O := intAddMulOrder K f
  let M := hilbertSplittingField K hK ψ f
  have : FiniteDimensional K M := finiteDimensional_hilbertSplittingField hK ψ f
  have : Normal K M := normal_hilbertSplittingField hK ψ f
  have : NumberField M := numberField_of_finiteDimensional K
  have : IsGalois K M := ⟨⟩
  have hcond_fin : {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ O.conductor}.Finite :=
    Ideal.finite_factors O.conductor_ne_bot
  apply le_antisymm
  · -- Direction 1: `M ≤ ringClassFieldOf K f`.
    let B : Set (HeightOneSpectrum (𝓞 K)) :=
      badDiffPrimes hK ψ f M le_rfl ∪
        {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ O.conductor} ∪
        (NumberField.Chebotarev.ramifiedPrimes K M : Set (HeightOneSpectrum (𝓞 K)))
    have hB : B.Finite :=
      ((finite_badDiffPrimes hK ψ f M le_rfl).union hcond_fin).union
        (NumberField.Chebotarev.ramifiedPrimes K M).finite_toSet
    refine intermediateField_le_of_frobeniusPrimeSet_one_subset (ringClassFieldOf K f) M B hB
      fun 𝔭 h𝔭B hdeg h𝔭rcf ↦ ?_
    have hgood : 𝔭 ∉ badDiffPrimes hK ψ f M le_rfl := fun h ↦ h𝔭B (Or.inl (Or.inl h))
    have hndvd : ¬ 𝔭.asIdeal ∣ O.conductor := fun h ↦ h𝔭B (Or.inl (Or.inr h))
    have hram : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K M := fun h ↦ h𝔭B (Or.inr h)
    let J : integralIdealsPrimeTo O.conductorModulus :=
      ⟨𝔭.asIdeal, integralIdealsPrimeTo_of_not_dvd_conductor O hndvd⟩
    -- Since `𝔭` splits completely in `ringClassFieldOf K f`, `O.picClass J = 1`.
    have hpic1 : O.picClass J = 1 := by
      obtain ⟨Q', hQ'⟩ :=
        (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 (ringClassFieldOf K f))))
      have : Q'.IsPrime := hQ'.1
      have : Q'.LiesOver 𝔭.asIdeal := hQ'.2
      have hfrob : IsArithFrobAt (𝓞 K) (ringClassArtinEquiv O (O.picClass J)) Q' :=
        isArithFrobAt_ringClassArtinEquiv_picClass O J Q'
      have hur : ∀ (Q : Ideal (𝓞 (ringClassFieldOf K f))) [Q.IsPrime]
          [Q.LiesOver 𝔭.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q :=
        fun Q _ _ ↦ isUnramifiedAt_ringClassField O hndvd Q
      have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q' hfrob
      have heq : ConjClasses.mk (ringClassArtinEquiv O (O.picClass J)) = 1 := by
        by_contra hne
        exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem
          h𝔭rcf
      rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at heq
      exact (ringClassArtinEquiv O).injective
        ((isConj_one_right.mp heq.symm).trans (map_one _).symm)
    -- Any arithmetic Frobenius `σ` of `M/K` above `𝔭` fixes every `jSep c`, hence `σ = 1`.
    have hurM : ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q :=
      (NumberField.Chebotarev.mem_ramifiedPrimes_iff 𝔭).not.mp hram |> not_not.mp
    obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 M)))
    have : Q.IsPrime := hQ.1
    have : Q.LiesOver 𝔭.asIdeal := hQ.2
    have : Algebra.IsUnramifiedAt (𝓞 K) Q := hurM Q
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
    obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQne
    have hfix : ∀ c : Pic O, σ (jIntIn hK ψ f M le_rfl c : M) =
        (jIntIn hK ψ f M le_rfl c : M) := by
      intro c
      have hor := isArithFrobAt_jIntIn_or hK ψ f M le_rfl hdeg hndvd hgood Q hσ c
      change σ • jIntIn hK ψ f M le_rfl c = jIntIn hK ψ f M le_rfl (O.picClass J * c) ∨
        σ • jIntIn hK ψ f M le_rfl (O.picClass J * c) = jIntIn hK ψ f M le_rfl c at hor
      rw [hpic1, one_mul, or_self] at hor
      have h1 := congrArg (algebraMap (𝓞 M) M) hor
      rwa [NumberField.algebraMap_smul_eq_apply] at h1
    have hσ1 : σ = 1 := by
      let F : IntermediateField K M := IntermediateField.fixedField (Subgroup.zpowers σ)
      have hM_le : M ≤ F.map M.val := by
        change IntermediateField.adjoin K (Set.range (jSep K hK ψ f)) ≤ F.map M.val
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨c, rfl⟩
        refine ⟨(jIntIn hK ψ f M le_rfl c : M), ?_, rfl⟩
        intro ⟨g, hg⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        exact algEquiv_zpow_apply_eq (hfix c) k
      refine AlgEquiv.ext fun z ↦ ?_
      obtain ⟨w, hw, hwz⟩ := hM_le z.property
      have hweq : w = z := Subtype.ext hwz
      rw [← hweq]
      exact hw ⟨σ, Subgroup.mem_zpowers σ⟩
    rw [hσ1] at hσ
    rw [ConjClasses.one_eq_mk_one]
    exact NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hurM Q hσ
  · -- Direction 2: `ringClassFieldOf K f ≤ M`.
    let B : Set (HeightOneSpectrum (𝓞 K)) :=
      badDiffPrimes hK ψ f M le_rfl ∪
        {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ O.conductor}
    have hB : B.Finite := (finite_badDiffPrimes hK ψ f M le_rfl).union hcond_fin
    refine intermediateField_le_of_frobeniusPrimeSet_one_subset M (ringClassFieldOf K f) B hB
      fun 𝔭 h𝔭B hdeg h𝔭M ↦ ?_
    have hgood : 𝔭 ∉ badDiffPrimes hK ψ f M le_rfl := fun h ↦ h𝔭B (Or.inl h)
    have hndvd : ¬ 𝔭.asIdeal ∣ O.conductor := fun h ↦ h𝔭B (Or.inr h)
    let J : integralIdealsPrimeTo O.conductorModulus :=
      ⟨𝔭.asIdeal, integralIdealsPrimeTo_of_not_dvd_conductor O hndvd⟩
    rw [ConjClasses.one_eq_mk_one] at h𝔭M
    obtain ⟨Q, hQ⟩ :=
      NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭M
    have : Q.val.IsPrime := Q.property.1
    have : Q.val.LiesOver 𝔭.asIdeal := Q.property.2
    have hor := isArithFrobAt_jIntIn_or hK ψ f M le_rfl hdeg hndvd hgood Q.val hQ 1
    change (1 : M ≃ₐ[K] M) • jIntIn hK ψ f M le_rfl 1 =
        jIntIn hK ψ f M le_rfl (O.picClass J * 1) ∨
      (1 : M ≃ₐ[K] M) • jIntIn hK ψ f M le_rfl (O.picClass J * 1) =
        jIntIn hK ψ f M le_rfl 1 at hor
    simp only [one_smul, mul_one] at hor
    have hpic1 : O.picClass J = 1 := by
      rcases hor with h1 | h2
      · exact (jIntIn_injective hK ψ f M le_rfl h1).symm
      · exact jIntIn_injective hK ψ f M le_rfl h2
    obtain ⟨Q', hQ'⟩ :=
      (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 (ringClassFieldOf K f))))
    have : Q'.IsPrime := hQ'.1
    have : Q'.LiesOver 𝔭.asIdeal := hQ'.2
    have hfrob :
        IsArithFrobAt (𝓞 K) (1 : ringClassFieldOf K f ≃ₐ[K] ringClassFieldOf K f) Q' := by
      have h := isArithFrobAt_ringClassArtinEquiv_picClass O J Q'
      rwa [hpic1, map_one] at h
    have hur : ∀ (Q : Ideal (𝓞 (ringClassFieldOf K f))) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦ isUnramifiedAt_ringClassField O hndvd Q
    rw [ConjClasses.one_eq_mk_one]
    exact NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q' hfrob

/-! #### Algebraic `j`-invariants in `ringClassFieldOf K f` and Global-Sign Reciprocity -/

variable (K) in
/-- The algebraic `j`-invariant `j(c) ∈ ringClassFieldOf K f` attached to a Picard class
`c : Pic (intAddMulOrder K f)`, satisfying `ψ (jRCF K hK ψ f c) = jPic K hK ψ f c`. -/
def jRCF (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  ⟨jSep K hK ψ f c,
    (splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf hK ψ f).symm ▸
      IntermediateField.subset_adjoin K (Set.range (jSep K hK ψ f)) ⟨c, rfl⟩⟩

/-- `jRCF K hK ψ f c` coerces to `jSep K hK ψ f c` in `SeparableClosure K`. -/
@[simp]
theorem val_jRCF (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    (ringClassFieldOf K f).val (jRCF K hK ψ f c) = jSep K hK ψ f c := rfl

/-- Under `ψ`, `jRCF K hK ψ f c` maps to the complex lattice `j`-invariant `jPic K hK ψ f c`. -/
@[simp]
theorem psi_jRCF (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    ψ ((ringClassFieldOf K f).val (jRCF K hK ψ f c)) = jPic K hK ψ f c :=
  psi_jSep hK ψ f c

/-- `jRCF K hK ψ f` is injective on `Pic (intAddMulOrder K f)`. -/
theorem jRCF_injective (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] : Function.Injective (jRCF K hK ψ f) := fun _ _ h ↦
  jSep_injective hK ψ f (congrArg (ringClassFieldOf K f).val h)

/-- Every `jRCF K hK ψ f c` is a root of the integral Hilbert class polynomial
`hilbertClassPolynomialInt (orderDiscrNat K f)`. -/
theorem aeval_hilbertClassPolynomialInt_jRCF (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (c : Pic (intAddMulOrder K f)) :
    Polynomial.aeval (jRCF K hK ψ f c)
      (hilbertClassPolynomialInt (orderDiscrNat K f)) = 0 := by
  apply (ringClassFieldOf K f).val.injective
  rw [map_zero, Polynomial.aeval_def]
  change (ringClassFieldOf K f).val.toRingHom
      (Polynomial.eval₂ (algebraMap ℤ (ringClassFieldOf K f)) (jRCF K hK ψ f c)
        (hilbertClassPolynomialInt (orderDiscrNat K f))) = 0
  rw [Polynomial.hom_eval₂]
  have hring : (ringClassFieldOf K f).val.toRingHom.comp
      (algebraMap ℤ (ringClassFieldOf K f)) = algebraMap ℤ (SeparableClosure K) :=
    Subsingleton.elim _ _
  rw [hring,
    show (ringClassFieldOf K f).val.toRingHom (jRCF K hK ψ f c) = jSep K hK ψ f c from rfl,
    ← Polynomial.aeval_def]
  exact aeval_hilbertClassPolynomialInt_jSep hK ψ f c

/-- Every `jRCF K hK ψ f c` is an algebraic integer in `ringClassFieldOf K f`. -/
theorem isIntegral_jRCF (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    IsIntegral ℤ (jRCF K hK ψ f c) :=
  ⟨hilbertClassPolynomialInt (orderDiscrNat K f),
    monic_hilbertClassPolynomialInt (orderDiscrNat K f),
    by simpa [Polynomial.aeval_def] using aeval_hilbertClassPolynomialInt_jRCF hK ψ f c⟩

private lemma exists_ringClassArtinEquiv_jRCF (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (g c : Pic (intAddMulOrder K f)) :
    ∃ c' : Pic (intAddMulOrder K f),
      ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c) =
        jRCF K hK ψ f c' := by
  have hML : hilbertSplittingField K hK ψ f ≤ ringClassFieldOf K f :=
    (splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf hK ψ f).le
  obtain ⟨c', hc'⟩ := aut_jIntIn_exists hK ψ f (ringClassFieldOf K f) hML
    (ringClassArtinEquiv (intAddMulOrder K f) g) c
  refine ⟨c', ?_⟩
  have h1 := congrArg (algebraMap (𝓞 (ringClassFieldOf K f)) (ringClassFieldOf K f)) hc'
  rw [NumberField.algebraMap_smul_eq_apply] at h1
  exact h1

/-- The action of `Pic (intAddMulOrder K f)` on itself induced by `ringClassArtinEquiv` on the
roots `jRCF K hK ψ f c`. -/
private def artinPicAction (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (g c : Pic (intAddMulOrder K f)) : Pic (intAddMulOrder K f) :=
  (exists_ringClassArtinEquiv_jRCF hK ψ f g c).choose

private lemma ringClassArtinEquiv_jRCF_eq_action (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c) =
      jRCF K hK ψ f (artinPicAction hK ψ f g c) :=
  (exists_ringClassArtinEquiv_jRCF hK ψ f g c).choose_spec

private lemma artinPicAction_one (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    artinPicAction hK ψ f 1 c = c := by
  apply jRCF_injective hK ψ f
  rw [← ringClassArtinEquiv_jRCF_eq_action, map_one, AlgEquiv.one_apply]

private lemma artinPicAction_mul (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (g₁ g₂ c : Pic (intAddMulOrder K f)) :
    artinPicAction hK ψ f (g₁ * g₂) c =
      artinPicAction hK ψ f g₁ (artinPicAction hK ψ f g₂ c) := by
  apply jRCF_injective hK ψ f
  rw [← ringClassArtinEquiv_jRCF_eq_action, ← ringClassArtinEquiv_jRCF_eq_action,
    ← ringClassArtinEquiv_jRCF_eq_action, map_mul, AlgEquiv.mul_apply]

private lemma artinPicAction_dichotomy (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (g c : Pic (intAddMulOrder K f)) :
    artinPicAction hK ψ f g c = g * c ∨ artinPicAction hK ψ f g c = g⁻¹ * c := by
  let O := intAddMulOrder K f
  let L := ringClassFieldOf K f
  have hML : hilbertSplittingField K hK ψ f ≤ L :=
    (splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf hK ψ f).le
  let σ : L ≃ₐ[K] L := ringClassArtinEquiv O g
  -- Use Chebotarev on degree-1 primes to realize `σ` outside the finite bad set.
  let B : Set (HeightOneSpectrum (𝓞 K)) :=
    badDiffPrimes hK ψ f L hML ∪
      {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ O.conductor}
  have hB : B.Finite := (finite_badDiffPrimes hK ψ f L hML).union
    (Ideal.finite_factors O.conductor_ne_bot)
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one
    K L (ConjClasses.mk σ)
  obtain ⟨𝔭, ⟨h𝔭frob, hdeg⟩, h𝔭B⟩ := (hinf.sdiff hB).nonempty
  have hgood : 𝔭 ∉ badDiffPrimes hK ψ f L hML := fun h ↦ h𝔭B (Or.inl h)
  have hndvd : ¬ 𝔭.asIdeal ∣ O.conductor := fun h ↦ h𝔭B (Or.inr h)
  let J : integralIdealsPrimeTo O.conductorModulus :=
    ⟨𝔭.asIdeal, integralIdealsPrimeTo_of_not_dvd_conductor O hndvd⟩
  -- Identify `O.picClass J = g` using commutativity of `Pic O`.
  obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 L)))
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver 𝔭.asIdeal := hQ.2
  have hur : ∀ (Q' : Ideal (𝓞 L)) [Q'.IsPrime] [Q'.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q' := fun Q' _ _ ↦ isUnramifiedAt_ringClassField O hndvd Q'
  have hfrobJ : IsArithFrobAt (𝓞 K) (ringClassArtinEquiv O (O.picClass J)) Q :=
    isArithFrobAt_ringClassArtinEquiv_picClass O J Q
  have hmemJ := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q hfrobJ
  have hconj : ConjClasses.mk (ringClassArtinEquiv O (O.picClass J)) = ConjClasses.mk σ := by
    by_contra hne
    exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)
      hmemJ h𝔭frob
  have hpic_eq : O.picClass J = g := by
    obtain ⟨u, hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hconj
    obtain ⟨t, ht⟩ := (ringClassArtinEquiv O).surjective (u : L ≃ₐ[K] L)
    have hmul : ringClassArtinEquiv O (t * O.picClass J) = ringClassArtinEquiv O (g * t) := by
      rw [map_mul, map_mul, ht]
      exact hu.eq
    have h1 := (ringClassArtinEquiv O).injective hmul
    exact mul_right_cancel (by rwa [mul_comm t] at h1)
  -- Apply the Frobenius–Kronecker dichotomy at `c` and at `g⁻¹ * c`.
  have hstep : ∀ x : Pic O,
      artinPicAction hK ψ f g x = g * x ∨ artinPicAction hK ψ f g (g * x) = x := by
    intro x
    have hfrob_g : IsArithFrobAt (𝓞 K) σ Q := by simpa [σ, ← hpic_eq] using hfrobJ
    have hor := isArithFrobAt_jIntIn_or hK ψ f L hML hdeg hndvd hgood Q hfrob_g x
    change σ • jIntIn hK ψ f L hML x = jIntIn hK ψ f L hML (O.picClass J * x) ∨
      σ • jIntIn hK ψ f L hML (O.picClass J * x) = jIntIn hK ψ f L hML x at hor
    rw [hpic_eq] at hor
    rcases hor with h1 | h2
    · left
      apply jRCF_injective hK ψ f
      rw [← ringClassArtinEquiv_jRCF_eq_action]
      have h1' := congrArg (algebraMap (𝓞 L) L) h1
      rwa [NumberField.algebraMap_smul_eq_apply] at h1'
    · right
      apply jRCF_injective hK ψ f
      rw [← ringClassArtinEquiv_jRCF_eq_action]
      have h2' := congrArg (algebraMap (𝓞 L) L) h2
      rwa [NumberField.algebraMap_smul_eq_apply] at h2'
  by_contra hneither
  push Not at hneither
  rcases hstep c with h1 | hA
  · exact hneither.1 h1
  · rcases hstep (g⁻¹ * c) with hB | h2
    · rw [mul_inv_cancel_left] at hB
      have hinj : Function.Injective (artinPicAction hK ψ f g) := fun x y hxy ↦ by
        have := congrArg (artinPicAction hK ψ f g⁻¹) hxy
        rwa [← artinPicAction_mul, ← artinPicAction_mul, inv_mul_cancel,
          artinPicAction_one, artinPicAction_one] at this
      have hgc : g * c = g⁻¹ * c := hinj (hA.trans hB.symm)
      have hgg : g * g = 1 := by
        have h' : g = g⁻¹ := mul_right_cancel hgc
        calc g * g = g⁻¹ * g := by rw [← h']
          _ = 1 := inv_mul_cancel g
      have hcontra : artinPicAction hK ψ f g c = g * c := by
        calc artinPicAction hK ψ f g c
            = artinPicAction hK ψ f g (artinPicAction hK ψ f g (g * c)) := by rw [hA]
          _ = artinPicAction hK ψ f (g * g) (g * c) :=
              (artinPicAction_mul hK ψ f g g (g * c)).symm
          _ = g * c := by rw [hgg, artinPicAction_one]
      exact hneither.1 hcontra
    · rw [mul_inv_cancel_left] at h2
      exact hneither.2 h2

private lemma artinPicAction_global_sign (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    (∀ g c : Pic (intAddMulOrder K f), artinPicAction hK ψ f g c = g * c) ∨
      (∀ g c : Pic (intAddMulOrder K f), artinPicAction hK ψ f g c = g⁻¹ * c) :=
  abelian_action_sign_rigidity (artinPicAction hK ψ f)
    (artinPicAction_one hK ψ f)
    (artinPicAction_mul hK ψ f)
    (artinPicAction_dichotomy hK ψ f)

variable (K) in
/-- The global CM reciprocity sign `cmSign K hK ψ f : Bool` for level `f`: `true` if
`ringClassArtinEquiv O_f g (jRCF c) = jRCF (g * c)` for all `g, c`, and `false` if
`ringClassArtinEquiv O_f g (jRCF c) = jRCF (g⁻¹ * c)` for all `g, c`. -/
def cmSign (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] : Bool :=
  if ∀ g c : Pic (intAddMulOrder K f),
      ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c) =
        jRCF K hK ψ f (g * c) then true else false

/-- **Level-1 First Main Theorem of Complex Multiplication (global-sign Artin reciprocity)**:
for every `g, c : Pic (intAddMulOrder K f)`, `ringClassArtinEquiv O_f g` sends `jRCF c` to
`jRCF (g * c)` (when `cmSign = true`) or `jRCF (g⁻¹ * c)` (when `cmSign = false`). -/
theorem ringClassArtinEquiv_jRCF (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]
    (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c) =
      jRCF K hK ψ f (if cmSign K hK ψ f then g * c else g⁻¹ * c) := by
  by_cases hpos : ∀ g' c' : Pic (intAddMulOrder K f),
      ringClassArtinEquiv (intAddMulOrder K f) g' (jRCF K hK ψ f c') =
        jRCF K hK ψ f (g' * c')
  · have htrue : cmSign K hK ψ f = true := ite_eq_left hpos
    rw [htrue]
    change _ = jRCF K hK ψ f (g * c)
    exact hpos g c
  · have hfalse : cmSign K hK ψ f = false := ite_eq_right hpos
    rw [hfalse]
    change _ = jRCF K hK ψ f (g⁻¹ * c)
    rcases artinPicAction_global_sign hK ψ f with h1 | h2
    · exfalso
      exact hpos fun g' c' ↦ by rw [ringClassArtinEquiv_jRCF_eq_action, h1]
    · rw [ringClassArtinEquiv_jRCF_eq_action, h2]

/-- Existential form of the Level-1 First Main Theorem of Complex Multiplication. -/
theorem exists_sign_ringClassArtinEquiv_jRCF (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    ∃ ε : Bool, ∀ g c : Pic (intAddMulOrder K f),
      ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c) =
        jRCF K hK ψ f (if ε then g * c else g⁻¹ * c) :=
  ⟨cmSign K hK ψ f, ringClassArtinEquiv_jRCF hK ψ f⟩

/-- Any single `jRCF K hK ψ f c₀` generates `ringClassFieldOf K f` over `K`. -/
theorem adjoin_jRCF_eq_top (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] (c₀ : Pic (intAddMulOrder K f)) :
    IntermediateField.adjoin K ({jRCF K hK ψ f c₀} : Set (ringClassFieldOf K f)) = ⊤ := by
  let O := intAddMulOrder K f
  let F : IntermediateField K (ringClassFieldOf K f) :=
    IntermediateField.adjoin K ({jRCF K hK ψ f c₀} : Set (ringClassFieldOf K f))
  have hfix : F.fixingSubgroup = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    obtain ⟨g, rfl⟩ := (ringClassArtinEquiv O).surjective σ
    have hmem : jRCF K hK ψ f c₀ ∈ F :=
      IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
    have hact : ringClassArtinEquiv O g (jRCF K hK ψ f c₀) = jRCF K hK ψ f c₀ :=
      hσ ⟨jRCF K hK ψ f c₀, hmem⟩
    rw [ringClassArtinEquiv_jRCF] at hact
    have hcg := jRCF_injective hK ψ f hact
    have hg1 : g = 1 := by
      cases hε : cmSign K hK ψ f
      · rw [hε] at hcg
        change g⁻¹ * c₀ = c₀ at hcg
        exact inv_eq_one.mp (mul_right_cancel (hcg.trans (one_mul c₀).symm))
      · rw [hε] at hcg
        change g * c₀ = c₀ at hcg
        exact mul_right_cancel (hcg.trans (one_mul c₀).symm)
    rw [hg1, map_one]
  change F = ⊤
  rw [← IntermediateField.fixedField_fixingSubgroup F, hfix, IntermediateField.fixedField_bot]

/-- Any single `jSep K hK ψ f c₀` generates `ringClassFieldOf K f` in `SeparableClosure K`. -/
theorem adjoin_jSep_eq_ringClassFieldOf (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] (c₀ : Pic (intAddMulOrder K f)) :
    IntermediateField.adjoin K ({jSep K hK ψ f c₀} : Set (SeparableClosure K)) =
      ringClassFieldOf K f := by
  have htop := adjoin_jRCF_eq_top hK ψ f c₀
  have hmap := congrArg (IntermediateField.map (ringClassFieldOf K f).val) htop
  rw [IntermediateField.adjoin_map, Set.image_singleton, val_jRCF,
    IntermediateField.map_top] at hmap
  simpa [IntermediateField.fieldRange_val] using hmap

end Level1MainTheorem

/-! ### Section 4: Tower Compatibility and Global Sign Stability Across Levels -/

section SignCompatibility

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

omit [IsTotallyComplex K] in
/-- **Tower compatibility of ring-class reciprocity**: for any inclusion of orders `O₁ ≤ O₂`,
restricting `ringClassArtinEquiv O₁ g` to `ringClassField O₂` agrees with
`ringClassArtinEquiv O₂ ((Hom.ofLE h).mapPic g)`. -/
theorem restrictNormalHom_ringClassArtinEquiv_ofLE {O₁ O₂ : NumberFieldOrder K}
    (h : O₁.toSubalgebra ≤ O₂.toSubalgebra) (g : Pic O₁) :
    (IntermediateField.inclusion (ringClassField_le_ringClassField h)).restrictNormalHom
        (ringClassArtinEquiv O₁ g) =
      ringClassArtinEquiv O₂ ((NumberFieldOrder.Hom.ofLE h).mapPic g) := by
  obtain ⟨J, rfl⟩ := O₁.picClass_surjective g
  rw [ringClassArtinEquiv_picClass, mapPic_ofLE_picClass h J, ringClassArtinEquiv_picClass,
    algHom_restrictNormalHom_rayClassArtinMap (conductorModulus_dvd_conductorModulus h)
      (isAdmissibleModulus_ringClassField O₂) (isAdmissibleModulus_ringClassField O₁),
    classMap_idealClass]

omit [IsTotallyComplex K] in
/-- **Tower compatibility of ring-class reciprocity for `O_{fℓ} ≤ O_f`**. -/
theorem restrictNormalHom_ringClassArtinEquiv (hK : Module.finrank ℚ K = 2)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ] (g : Pic (intAddMulOrder K (f * ℓ))) :
    (IntermediateField.inclusion (ringClassFieldOf_le hK (dvd_mul_right f ℓ))).restrictNormalHom
        (ringClassArtinEquiv (intAddMulOrder K (f * ℓ)) g) =
      ringClassArtinEquiv (intAddMulOrder K f) ((conductorOrderHom hK f ℓ).mapPic g) := by
  have hle : (intAddMulOrder K (f * ℓ)).toSubalgebra ≤ (intAddMulOrder K f).toSubalgebra :=
    (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (dvd_mul_right f ℓ)
  unfold conductorOrderHom
  exact restrictNormalHom_ringClassArtinEquiv_ofLE hle g

omit [IsTotallyComplex K] in
/-- The conductor-lowering Picard map `Pic O_{fℓ} →* Pic O_f` is surjective. -/
theorem mapPic_conductorOrderHom_surjective (hK : Module.finrank ℚ K = 2)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ] :
    Function.Surjective (conductorOrderHom hK f ℓ).mapPic := by
  intro g₀
  let incl := IntermediateField.inclusion (ringClassFieldOf_le hK (dvd_mul_right f ℓ))
  obtain ⟨σ, hσ⟩ := AlgHom.restrictNormalHom_surjective incl
    (ringClassArtinEquiv (intAddMulOrder K f) g₀)
  let g := (ringClassArtinEquiv (intAddMulOrder K (f * ℓ))).symm σ
  refine ⟨g, (ringClassArtinEquiv (intAddMulOrder K f)).injective ?_⟩
  rw [← restrictNormalHom_ringClassArtinEquiv hK f ℓ g]
  simpa [g, incl] using hσ

/-- **Global sign stability across inert conductor steps**: if `ℓ` is a prime inert in `K` with
`ℓ ∤ f`, and `Pic (intAddMulOrder K f)` contains an element of order greater than `2`, then the
global CM reciprocity sign at level `f * ℓ` equals the sign at level `f`. -/
theorem sign_eq_of_inert_mul (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ℓ ∣ f) (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hord : ∃ g₀ : Pic (intAddMulOrder K f), g₀ ^ 2 ≠ 1) :
    cmSign K hK ψ (f * ℓ) = cmSign K hK ψ f := by
  let O₁ := intAddMulOrder K (f * ℓ)
  let O₂ := intAddMulOrder K f
  let incl : ringClassFieldOf K f →ₐ[K] ringClassFieldOf K (f * ℓ) :=
    IntermediateField.inclusion (ringClassFieldOf_le hK (dvd_mul_right f ℓ))
  obtain ⟨g₀, hg₀⟩ := hord
  obtain ⟨g, hg⟩ := mapPic_conductorOrderHom_surjective hK f ℓ g₀
  let emb : ringClassFieldOf K (f * ℓ) →+* ℂ :=
    ψ.comp (ringClassFieldOf K (f * ℓ)).val.toRingHom
  have hemb_inj : Function.Injective emb :=
    ψ.injective.comp (ringClassFieldOf K (f * ℓ)).val.injective
  have hemb_j1 : ∀ c : Pic O₁,
      emb (jRCF K hK ψ (f * ℓ) c) = jPic K hK ψ (f * ℓ) c := fun c ↦
    psi_jRCF hK ψ (f * ℓ) c
  have hemb_j2 : ∀ c : Pic O₂, emb (incl (jRCF K hK ψ f c)) = jPic K hK ψ f c := fun c ↦
    psi_jRCF hK ψ f c
  -- Establish `Φ_ℓ(jRCF (f * ℓ) 1, incl (jRCF f 1)) = 0` in `ringClassFieldOf K (f * ℓ)`.
  have hΦ : evalModularPolyRing ℓ (jRCF K hK ψ (f * ℓ) 1) (incl (jRCF K hK ψ f 1)) = 0 := by
    apply hemb_inj
    rw [map_evalModularPolyRing, map_zero, hemb_j1 1, hemb_j2 1]
    have h := evalModularPoly_jPic_conductor_lower hK ψ f (ℓ := ℓ) 1
    simpa [map_one] using h
  -- Apply `σ := ringClassArtinEquiv O₁ g` and push back to `ℂ`.
  let σ := ringClassArtinEquiv O₁ g
  have hΦσ : evalModularPolyRing ℓ (σ (jRCF K hK ψ (f * ℓ) 1))
      (σ (incl (jRCF K hK ψ f 1))) = 0 := by
    have h := congrArg σ.toRingHom hΦ
    rw [map_evalModularPolyRing, map_zero] at h
    exact h
  have hσ1 : σ (jRCF K hK ψ (f * ℓ) 1) =
      jRCF K hK ψ (f * ℓ) (if cmSign K hK ψ (f * ℓ) then g else g⁻¹) := by
    have h := ringClassArtinEquiv_jRCF hK ψ (f * ℓ) g 1
    rw [mul_one, mul_one] at h
    exact h
  have hσ2 : σ (incl (jRCF K hK ψ f 1)) =
      incl (jRCF K hK ψ f (if cmSign K hK ψ f then g₀ else g₀⁻¹)) := by
    rw [← AlgHom.restrictNormalHom_commutes incl σ (jRCF K hK ψ f 1),
      restrictNormalHom_ringClassArtinEquiv hK f ℓ g, hg]
    have h := ringClassArtinEquiv_jRCF hK ψ f g₀ 1
    rw [mul_one, mul_one] at h
    exact congrArg incl h
  rw [hσ1, hσ2] at hΦσ
  have hΦC : evalModularPoly ℓ
      (jPic K hK ψ (f * ℓ) (if cmSign K hK ψ (f * ℓ) then g else g⁻¹))
      (jPic K hK ψ f (if cmSign K hK ψ f then g₀ else g₀⁻¹)) = 0 := by
    have h := congrArg emb hΦσ
    rw [map_evalModularPolyRing, map_zero, hemb_j1, hemb_j2] at h
    exact h
  have huniq := conductor_lower_unique_of_inert_jPic hK ψ f hndvd hinert hΦC
  cases h1 : cmSign K hK ψ (f * ℓ) <;> cases h2 : cmSign K hK ψ f
  · rfl
  · rw [h1, h2] at huniq
    simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hg] at huniq
    exfalso
    exact hg₀ (by rw [sq]; calc g₀ * g₀ = g₀⁻¹ * g₀ := by rw [← huniq]
      _ = 1 := inv_mul_cancel g₀)
  · rw [h1, h2] at huniq
    simp only [Bool.false_eq_true, ↓reduceIte, hg] at huniq
    exfalso
    exact hg₀ (by rw [sq]; calc g₀ * g₀ = g₀⁻¹ * g₀ := by rw [huniq]
      _ = 1 := inv_mul_cancel g₀)
  · rfl

/-- **Unconditional upper-sign reciprocity at level `f`**: for any inert prime `ℓ ∤ f`, the
reciprocity law at level `f` holds using the upper-level sign `cmSign K hK ψ (f * ℓ)`, even when
`Pic (intAddMulOrder K f)` has exponent dividing `2`. -/
theorem ringClassArtinEquiv_jRCF_with_upper_sign (hK : Module.finrank ℚ K = 2)
    (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ℓ ∣ f) (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c) =
      jRCF K hK ψ f (if cmSign K hK ψ (f * ℓ) then g * c else g⁻¹ * c) := by
  by_cases hord : ∃ g₀ : Pic (intAddMulOrder K f), g₀ ^ 2 ≠ 1
  · rw [sign_eq_of_inert_mul hK ψ f hndvd hinert hord]
    exact ringClassArtinEquiv_jRCF hK ψ f g c
  · push Not at hord
    have hginv : g⁻¹ = g := by
      have hsq : g * g = 1 := by simpa [sq] using hord g
      exact inv_eq_of_mul_eq_one_right hsq
    rw [ringClassArtinEquiv_jRCF]
    simp [hginv]

end SignCompatibility

end TauTrack.Heegner.MainTheoremCM
