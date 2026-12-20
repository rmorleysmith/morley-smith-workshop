module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Endomorphism
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
public import TauCeti.FieldTheory.IsAlgClosed.Automorphism
public import TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication
public import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli
public import Mathlib.LinearAlgebra.FreeModule.PID
import all Mathlib.Algebra.Group.Subgroup.Defs
import all Mathlib.Algebra.Group.Subgroup.Map
import all Mathlib.Algebra.Module.Submodule.Defs
import all Mathlib.Algebra.Module.Submodule.Lattice
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import all Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import all Mathlib.Basic.Finite.Defs
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.FieldTheory.Separable
import all Mathlib.NumberTheory.FunctionField
import all Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import all TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
import all Mathlib.CategoryTheory.Localization.CalculusOfFractions
import all Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.IsSepClosed
import all Mathlib.Tactic.TermCongr
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FunctionField
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
import all TauCeti.Analysis.SpecialFunctions.Elliptic.ScalarMap
import all TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import all TauCeti.NumberTheory.BinaryQuadraticForm.Content
import all TauCeti.NumberTheory.NumberField.Global.Orders.Hom
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauCeti.RingTheory.IntegralOrder.LeftOrder
import all TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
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
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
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
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.ComposableArrows
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Products.Bifunctor
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Rat.Squarefree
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
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.SModEq.Pow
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
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.QExpansionInjective
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Fin.SuccAboveOrderIso
import Mathlib.Order.Monotone.Extension
import Mathlib.Order.Monotone.Odd
import Mathlib.Order.Setoid.Partition.Card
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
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
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.ModEq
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
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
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
import TauCeti.Algebra.Order.Field.Basic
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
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
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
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
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Polynomial.CoeffBound
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Real.PowerClasses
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
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Rat.PrimitiveDenominator
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.GCD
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
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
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
import TauCeti.GroupTheory.ExponentPrime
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
import TauCeti.LinearAlgebra.Matrix.DetDescent
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Basic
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
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ComplexLattice
import TauCeti.NumberTheory.BinaryQuadraticForm.PositiveRepresentative
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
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
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.PrimePower
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.JacobiSum.Basic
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
import TauCeti.NumberTheory.LocalField.TamelyRamified.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.TotallyRamified
import TauCeti.NumberTheory.LocalField.UnitFiltration.Map
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.EllipticPoints
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Examples
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SplitPrime
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Cyclotomic.CyclicSubextension
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.NumberField.Cyclotomic.NormValuation
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.Frobenius.SplitBasis
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Support
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.Kummer.SUnitRadical
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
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
import TauCeti.Order.WithBot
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
import TauCeti.RingTheory.Ideal.CoprimeCoset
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
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Subsemiring.SpanSingleton
import TauCeti.RingTheory.Support.Basic
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.IsBaseChange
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
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Module.Determinant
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
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.ContinuousMap.LocallyConstant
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
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic

/-!
# Algebraic endomorphisms of complex elliptic curves and integrality of `H_D`

For every period lattice `Λ = L.lattice` (`L : PeriodPair`) and its associated Weierstrass curve
`E_L = L.weierstrassCurve`, this file establishes the ring isomorphism between the algebraic
endomorphism ring `End_alg(E_L) = Hom E_L E_L` and the multiplier order `L.lattice.leftOrder`,
and deduces that the Hilbert class polynomial `hilbertClassPolynomial n` has rational integer
coefficients.

## Architecture

1. **Arbitrary-index overlattice Vélu formula**: For any overlattice `L.lattice ≤ M.lattice`,
   splitting the lattice series of `℘_M` and `℘'_M` over cosets of `L.lattice` inside
   `M.lattice` yields `℘_M(z) = ∑_{P ∈ Φ} (℘_L(z + u_P) - ℘_L(u_P))` and
   `℘'_M(z) / 2 = ∑_{P ∈ Φ} (℘'_L(z + u_P) / 2 - ℘'_L(u_P) / 2)` for
   `Φ = M.lattice / L.lattice` embedded in `E_L(ℂ)`. Evaluating Vélu's coordinates `veluX` and
   `veluY` at places `v_P` for `P ∉ Φ` shows that `(veluX, veluY)` satisfies the Weierstrass
   equation of `E_M` at infinitely many places, hence `veluCurve E_L Φ = E_M` and
   `veluIsogeny E_L Φ` realizes `scalarPointHom 1`.
2. **Algebraic–analytic endomorphism isomorphism**: Multiplying `L` by `α⁻¹` for a nonzero
   multiplier `α ∈ L.lattice.leftOrder` gives an overlattice `M = α⁻¹ • L`; composing the
   overlattice Vélu isogeny `E_L → E_M` with the scaling isomorphism `E_M ≃ E_L` realizes
   `L.endRingHom α` algebraically, yielding an injective ring homomorphism `algEndHom L`.
   Conversely, every nonzero algebraic endomorphism `φ` over `ℂ` is separable and factors via
   Vélu's theorem (`existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable`)
   through the quotient by its finite kernel `φ.ker`, whose preimage in `ℂ` is an overlattice
   `M` of `L`. The remaining variable change `C • E_M = E_L` is a scaling `u` with `u M = L`,
   proving `algEndHom L` is surjective.
3. **Integrality of the Hilbert class polynomial**: Any automorphism `σ : ℂ ≃+* ℂ` induces a
   ring isomorphism `End_alg(E) ≃+* End_alg(E^σ)`, hence `E.periodLattice.leftOrder ≃+*
   (E^σ).periodLattice.leftOrder`. Since any imaginary quadratic order `complexOrder D` embedded in
   `ℂ` is uniquely determined up to abstract ring isomorphism, `σ` permutes the roots of
   `hilbertClassPolynomial n`, fixing every coefficient. By `Aut(ℂ / ℚ)`-invariance
   (`TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed`), the coefficients lie in `ℚ`, and
   combining with `isIntegral_coeff_hilbertClassPolynomial` yields `hilbertClassPolynomialInt n`
   in `ℤ[X]`.
-/

@[expose] public section

noncomputable section

open Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.BinaryQuadraticForm
open scoped Classical PeriodPair

namespace TauTrack.Heegner.AlgebraicEndomorphism

attribute [local instance] Fintype.ofFinite

/-! ### Section 1: Arbitrary-index overlattice formulas for `℘`, `℘'`, and Vélu isogenies -/

/-- A sum over `ι × β` with finite `ι` splits as the finite sum over `ι` of the sums over
`β`. -/
private theorem hasSum_prod_of_fintype {ι β : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι × β → ℂ} {a : ι → ℂ} (hf : ∀ i, HasSum (fun b ↦ f (i, b)) (a i)) :
    HasSum f (∑ i, a i) := by
  have hterm (i : ι) : HasSum (fun p : ι × β ↦ if p.1 = i then f p else 0) (a i) := by
    have hinj : Function.Injective (fun b : β ↦ (i, b)) := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (hinj.hasSum_iff (f := fun p : ι × β ↦ if p.1 = i then f p else 0) ?_).mp ?_
    · intro p hp
      simp only [Set.mem_range, not_exists] at hp
      exact ite_eq_right_iff.mpr fun h ↦ (hp p.2 (Prod.ext h.symm rfl)).elim
    · simpa [Function.comp_def] using hf i
  refine (hasSum_sum fun i _ ↦ hterm i).congr_fun fun p ↦ ?_
  simp

/-- The finite kernel subgroup of `scalarPointHom 1 : E_L(ℂ) →+ E_M(ℂ)` for an overlattice
`L.lattice ≤ M.lattice`, i.e. the image of `M.lattice` inside `E_L(ℂ)`. -/
def overlatticePointSubgroup (L M : PeriodPair) (hLM : L.lattice ≤ M.lattice) :
    AddSubgroup L.weierstrassCurve.toAffine.Point :=
  (PeriodPair.scalarPointHom (L := L) (L' := M) 1 (fun z hz ↦ by simpa using hLM hz)).ker

/-- A point `P_L(z)` lies in `overlatticePointSubgroup L M hLM` iff `z ∈ M.lattice`. -/
theorem weierstrassPoint_mem_overlatticePointSubgroup_iff {L M : PeriodPair}
    (hLM : L.lattice ≤ M.lattice) (z : ℂ) :
    L.weierstrassPoint z ∈ overlatticePointSubgroup L M hLM ↔ z ∈ M.lattice := by
  simp [overlatticePointSubgroup]

/-- `overlatticePointSubgroup L M hLM` is finite, of cardinality `[M.lattice : L.lattice]`. -/
instance finite_overlatticePointSubgroup (L M : PeriodPair) (hLM : L.lattice ≤ M.lattice) :
    Finite (overlatticePointSubgroup L M hLM) := by
  have h1 : ∀ z ∈ L.lattice, ((1 : ℂˣ) : ℂ) * z ∈ M.lattice :=
    fun z hz ↦ by simpa using hLM hz
  have hcard : Nat.card (overlatticePointSubgroup L M hLM) ≠ 0 := by
    change Nat.card (PeriodPair.scalarPointHom (L := L) (L' := M) ((1 : ℂˣ) : ℂ) h1).ker ≠ 0
    rw [PeriodPair.natCard_ker_scalarPointHom (1 : ℂˣ)]
    exact PeriodPair.relIndex_lattice_smul_ne_zero (1 : ℂˣ) h1
  exact Nat.finite_of_card_ne_zero hcard

/-- Every point in `overlatticePointSubgroup L M hLM` is `L.weierstrassPoint u` for some
`u ∈ M.lattice`. -/
private theorem exists_mem_lattice_weierstrassPoint_eq {L M : PeriodPair}
    (hLM : L.lattice ≤ M.lattice) (P : overlatticePointSubgroup L M hLM) :
    ∃ u : M.lattice, L.weierstrassPoint u = P.val := by
  obtain ⟨z, hz⟩ := L.weierstrassPoint_surjective P.val
  have hzM : z ∈ M.lattice :=
    (weierstrassPoint_mem_overlatticePointSubgroup_iff hLM z).mp (hz.symm ▸ P.property)
  exact ⟨⟨z, hzM⟩, hz⟩

/-- Coset decomposition `Φ × L.lattice ≃ M.lattice` via `(P, l) ↦ l - u P`. -/
private def overlatticeCosetEquiv {L M : PeriodPair} (hLM : L.lattice ≤ M.lattice)
    (u : overlatticePointSubgroup L M hLM → M.lattice)
    (hu : ∀ P, L.weierstrassPoint (u P) = P.val) :
    overlatticePointSubgroup L M hLM × L.lattice ≃ M.lattice :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.2 : ℂ) - (u p.1 : ℂ), sub_mem (hLM p.2.property) (u p.1).property⟩)
    ⟨by
      rintro ⟨P₁, l₁⟩ ⟨P₂, l₂⟩ h
      have hval : (l₁ : ℂ) - (u P₁ : ℂ) = (l₂ : ℂ) - (u P₂ : ℂ) :=
        congrArg Subtype.val h
      have hdiff : (u P₁ : ℂ) - (u P₂ : ℂ) ∈ L.lattice := by
        have hsub : (u P₁ : ℂ) - (u P₂ : ℂ) = (l₁ : ℂ) - (l₂ : ℂ) := by
          linear_combination -hval
        rw [hsub]
        exact sub_mem l₁.property l₂.property
      have hP : P₁ = P₂ := Subtype.ext <| by
        rw [← hu P₁, ← hu P₂, L.weierstrassPoint_eq_weierstrassPoint_iff]
        exact hdiff
      subst hP
      have hl : l₁ = l₂ := Subtype.ext (by linear_combination hval)
      rw [hl],
    by
      intro m
      let P : overlatticePointSubgroup L M hLM :=
        ⟨L.weierstrassPoint (-m : ℂ),
          (weierstrassPoint_mem_overlatticePointSubgroup_iff hLM _).mpr (neg_mem m.property)⟩
      have hdiff : (m : ℂ) + (u P : ℂ) ∈ L.lattice := by
        have h1 : L.weierstrassPoint (u P) = L.weierstrassPoint (-m : ℂ) := hu P
        rw [L.weierstrassPoint_eq_weierstrassPoint_iff] at h1
        simpa [sub_neg_eq_add, add_comm] using h1
      refine ⟨(P, ⟨(m : ℂ) + (u P : ℂ), hdiff⟩), Subtype.ext ?_⟩
      simp⟩

private lemma coe_overlatticeCosetEquiv {L M : PeriodPair} (hLM : L.lattice ≤ M.lattice)
    (u : overlatticePointSubgroup L M hLM → M.lattice)
    (hu : ∀ P, L.weierstrassPoint (u P) = P.val)
    (p : overlatticePointSubgroup L M hLM × L.lattice) :
    (overlatticeCosetEquiv hLM u hu p : ℂ) = (p.2 : ℂ) - (u p.1 : ℂ) := rfl

/-- **Arbitrary-index overlattice formula for `℘`**: for `L.lattice ≤ M.lattice` and any section
`u : Φ → M.lattice` with `L.weierstrassPoint (u P) = P`,
`℘_M(z) = ∑ P : Φ, (℘_L(z + u P) - ℘_L(u P))`. -/
theorem weierstrassP_overlattice {L M : PeriodPair} (hLM : L.lattice ≤ M.lattice)
    [Fintype (overlatticePointSubgroup L M hLM)]
    (u : overlatticePointSubgroup L M hLM → M.lattice)
    (hu : ∀ P, L.weierstrassPoint (u P) = P.val) (z : ℂ) :
    ℘[M] z = ∑ P : overlatticePointSubgroup L M hLM, (℘[L] (z + u P) - ℘[L] (u P)) := by
  refine (M.hasSum_weierstrassP z).unique ?_
  rw [← (overlatticeCosetEquiv hLM u hu).hasSum_iff]
  refine hasSum_prod_of_fintype fun P ↦ ?_
  refine ((L.hasSum_weierstrassP (z + u P)).sub (L.hasSum_weierstrassP (u P))).congr_fun
    fun l ↦ ?_
  simp only [Function.comp_apply, coe_overlatticeCosetEquiv]
  ring

/-- **Arbitrary-index overlattice formula for `℘'`**: for `L.lattice ≤ M.lattice` and any
section `u : Φ → M.lattice` with `L.weierstrassPoint (u P) = P`,
`℘'_M(z) = ∑ P : Φ, ℘'_L(z + u P)`. -/
theorem derivWeierstrassP_overlattice {L M : PeriodPair} (hLM : L.lattice ≤ M.lattice)
    [Fintype (overlatticePointSubgroup L M hLM)]
    (u : overlatticePointSubgroup L M hLM → M.lattice)
    (hu : ∀ P, L.weierstrassPoint (u P) = P.val) (z : ℂ) :
    ℘'[M] z = ∑ P : overlatticePointSubgroup L M hLM, ℘'[L] (z + u P) := by
  refine (M.hasSum_derivWeierstrassP z).unique ?_
  rw [← (overlatticeCosetEquiv hLM u hu).hasSum_iff]
  refine hasSum_prod_of_fintype fun P ↦ ?_
  refine (L.hasSum_derivWeierstrassP (z + u P)).congr_fun fun l ↦ ?_
  simp only [Function.comp_apply, coe_overlatticeCosetEquiv]
  ring

/-- For any `z : ℂ`, `Point.xCoord (L.weierstrassPoint z) = ℘[L] z`. -/
private lemma xCoord_weierstrassPoint (L : PeriodPair) (z : ℂ) :
    Point.xCoord (L.weierstrassPoint z) = ℘[L] z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, Point.xCoord_zero, L.weierstrassP_coe ⟨z, hz⟩]
  · rw [L.weierstrassPoint_of_notMem hz, Point.xCoord_some]

/-- For any `z : ℂ`, `Point.yCoord (L.weierstrassPoint z) = ℘'[L] z / 2`. -/
private lemma yCoord_weierstrassPoint (L : PeriodPair) (z : ℂ) :
    Point.yCoord (L.weierstrassPoint z) = ℘'[L] z / 2 := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, Point.yCoord_zero,
      L.derivWeierstrassP_coe ⟨z, hz⟩, zero_div]
  · rw [L.weierstrassPoint_of_notMem hz, Point.yCoord_some]

/-- The sum of `y`-coordinates over a finite subgroup of `E_L(ℂ)` vanishes by oddness. -/
private lemma sum_yCoord_overlatticePointSubgroup {L M : PeriodPair}
    (hLM : L.lattice ≤ M.lattice) :
    ∑ P : overlatticePointSubgroup L M hLM, Point.yCoord P.val = 0 := by
  have hneg (P : overlatticePointSubgroup L M hLM) :
      Point.yCoord (-P).val = -Point.yCoord P.val := by
    by_cases hP : P.val = 0
    · simp [hP]
    · rw [AddSubgroup.coe_neg, Point.yCoord_neg hP, Affine.negY]
      simp
  have hsum : ∑ P : overlatticePointSubgroup L M hLM, Point.yCoord P.val =
      -(∑ P : overlatticePointSubgroup L M hLM, Point.yCoord P.val) := by
    calc ∑ P : overlatticePointSubgroup L M hLM, Point.yCoord P.val
        = ∑ P : overlatticePointSubgroup L M hLM, Point.yCoord (-P).val :=
          Fintype.sum_equiv (Equiv.neg (overlatticePointSubgroup L M hLM))
            (fun P ↦ Point.yCoord P.val) (fun P ↦ Point.yCoord (-P).val) fun P ↦ by simp
      _ = ∑ P : overlatticePointSubgroup L M hLM, -Point.yCoord P.val :=
          Finset.sum_congr rfl fun P _ ↦ hneg P
      _ = -(∑ P : overlatticePointSubgroup L M hLM, Point.yCoord P.val) := by
          simp
  exact CharZero.eq_neg_self_iff.mp hsum

/-- The overlattice subgroup viewed inside `(L.weierstrassCurve.toAffine⁄ℂ).toAffine.Point`
for Vélu's construction. -/
def overlatticeSubgroup (L M : PeriodPair) (hLM : L.lattice ≤ M.lattice) :
    AddSubgroup (L.weierstrassCurve.toAffine⁄ℂ).toAffine.Point :=
  (overlatticePointSubgroup L M hLM).map
    (Point.equivBaseChangeSelf L.weierstrassCurve.toAffine).toAddMonoidHom

/-- `overlatticeSubgroup L M hLM` is finite. -/
instance finite_overlatticeSubgroup (L M : PeriodPair) (hLM : L.lattice ≤ M.lattice) :
    Finite (overlatticeSubgroup L M hLM) :=
  Finite.of_equiv _ ((overlatticePointSubgroup L M hLM).equivMapOfInjective _
    (Point.equivBaseChangeSelf L.weierstrassCurve.toAffine).injective).toEquiv

/-- Evaluating `veluX` at the place of `P = L.weierstrassPoint z` (`z ∉ M.lattice`) gives
`℘[M] z`. -/
private theorem valuation_veluX_sub_weierstrassP_lt_one {L M : PeriodPair}
    (hLM : L.lattice ≤ M.lattice) {z : ℂ} (hz : z ∉ M.lattice) :
    (pointEquivDegreeOnePlace L.weierstrassCurve.toAffine (L.weierstrassPoint z)).val.valuation
      (veluX L.weierstrassCurve.toAffine (overlatticeSubgroup L M hLM) -
        algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField (℘[M] z)) < 1 := by
  let W := L.weierstrassCurve.toAffine
  set Φ₀ := overlatticePointSubgroup L M hLM
  set Φ := overlatticeSubgroup L M hLM
  choose u hu using exists_mem_lattice_weierstrassPoint_eq hLM
  let e : Φ₀ ≃ Φ :=
    (Φ₀.equivMapOfInjective _ (Point.equivBaseChangeSelf W).injective).toEquiv
  have h℘M : ℘[M] z = ∑ Q : Φ,
      (Point.xCoord (L.weierstrassPoint z + (Point.equivBaseChangeSelf W).symm Q.val) -
        Point.xCoord Q.val) := by
    rw [weierstrassP_overlattice hLM u hu z, ← e.sum_comp]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have heval : (e P).val = Point.equivBaseChangeSelf W P.val := rfl
    rw [heval, AddEquiv.symm_apply_apply, Point.xCoord_equivBaseChangeSelf, ← hu P,
      ← L.weierstrassPoint_add, xCoord_weierstrassPoint, xCoord_weierstrassPoint]
  rw [veluX, h℘M, map_sum, ← Finset.sum_sub_distrib]
  refine (pointEquivDegreeOnePlace W (L.weierstrassPoint z)).val.valuation.map_sum_lt
    one_ne_zero fun Q _ ↦ ?_
  set Q₀ := (Point.equivBaseChangeSelf W).symm Q.val
  have hQ₀ : Q₀ ∈ Φ₀ := by
    obtain ⟨R, hR, hRQ⟩ := Q.property
    have : Q₀ = R := (Point.equivBaseChangeSelf W).symm_apply_eq.mpr hRQ.symm
    exact this ▸ hR
  have hQval : Q.val = Point.equivBaseChangeSelf W Q₀ := (AddEquiv.apply_symm_apply _ _).symm
  have hsum_ne : L.weierstrassPoint z + Q₀ ≠ 0 := by
    intro h0
    have hneg : L.weierstrassPoint z = -Q₀ := eq_neg_of_add_eq_zero_left h0
    exact hz ((weierstrassPoint_mem_overlatticePointSubgroup_iff hLM z).mp
      (hneg ▸ neg_mem hQ₀))
  obtain ⟨xQ, yQ, hnsQ, hPQ⟩ := Point.exists_eq_some_of_ne_zero hsum_ne
  have hdiff : (translation W Q.val (genericX W) -
        algebraMap ℂ W.FunctionField (Point.xCoord Q.val)) -
      algebraMap ℂ W.FunctionField (Point.xCoord (L.weierstrassPoint z + Q₀) -
        Point.xCoord Q.val) =
      translation W (Point.equivBaseChangeSelf W Q₀)
        (genericX W - algebraMap ℂ W.FunctionField xQ) := by
    rw [hQval, hPQ, Point.xCoord_some, map_sub, map_sub, AlgEquiv.commutes]
    ring
  rw [hdiff]
  have hsmul : translation W (Point.equivBaseChangeSelf W Q₀) •
      (pointEquivDegreeOnePlace W (L.weierstrassPoint z + Q₀)).val =
      (pointEquivDegreeOnePlace W (L.weierstrassPoint z)).val := by
    rw [translation_smul_pointEquivDegreeOnePlace, add_sub_cancel_right]
  rw [← hsmul, Place.valuation_smul_apply, hPQ, coe_pointEquivDegreeOnePlace_some]
  exact valuation_pointPlace_genericX_sub_lt_one W hnsQ.1

/-- Evaluating `veluY` at the place of `P = L.weierstrassPoint z` (`z ∉ M.lattice`) gives
`℘'[M] z / 2`. -/
private theorem valuation_veluY_sub_derivWeierstrassP_div_two_lt_one {L M : PeriodPair}
    (hLM : L.lattice ≤ M.lattice) {z : ℂ} (hz : z ∉ M.lattice) :
    (pointEquivDegreeOnePlace L.weierstrassCurve.toAffine (L.weierstrassPoint z)).val.valuation
      (veluY L.weierstrassCurve.toAffine (overlatticeSubgroup L M hLM) -
        algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField (℘'[M] z / 2)) < 1 := by
  let W := L.weierstrassCurve.toAffine
  set Φ₀ := overlatticePointSubgroup L M hLM
  set Φ := overlatticeSubgroup L M hLM
  choose u hu using exists_mem_lattice_weierstrassPoint_eq hLM
  let e : Φ₀ ≃ Φ :=
    (Φ₀.equivMapOfInjective _ (Point.equivBaseChangeSelf W).injective).toEquiv
  have h℘'M : ℘'[M] z / 2 = ∑ Q : Φ,
      (Point.yCoord (L.weierstrassPoint z + (Point.equivBaseChangeSelf W).symm Q.val) -
        Point.yCoord Q.val) := by
    rw [derivWeierstrassP_overlattice hLM u hu z, Finset.sum_div, ← e.sum_comp]
    have h0 : ∑ P : Φ₀, Point.yCoord P.val = 0 := sum_yCoord_overlatticePointSubgroup hLM
    calc ∑ P : Φ₀, ℘'[L] (z + u P) / 2
        = (∑ P : Φ₀, ℘'[L] (z + u P) / 2) - ∑ P : Φ₀, Point.yCoord P.val := by
          rw [h0, sub_zero]
      _ = ∑ P : Φ₀, (℘'[L] (z + u P) / 2 - Point.yCoord P.val) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ P : Φ₀, (Point.yCoord (L.weierstrassPoint z +
            (Point.equivBaseChangeSelf W).symm (e P).val) - Point.yCoord (e P).val) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          have heval : (e P).val = Point.equivBaseChangeSelf W P.val := rfl
          rw [heval, AddEquiv.symm_apply_apply, Point.yCoord_equivBaseChangeSelf, ← hu P,
            ← L.weierstrassPoint_add, yCoord_weierstrassPoint, yCoord_weierstrassPoint]
  rw [veluY, h℘'M, map_sum, ← Finset.sum_sub_distrib]
  refine (pointEquivDegreeOnePlace W (L.weierstrassPoint z)).val.valuation.map_sum_lt
    one_ne_zero fun Q _ ↦ ?_
  set Q₀ := (Point.equivBaseChangeSelf W).symm Q.val
  have hQ₀ : Q₀ ∈ Φ₀ := by
    obtain ⟨R, hR, hRQ⟩ := Q.property
    have : Q₀ = R := (Point.equivBaseChangeSelf W).symm_apply_eq.mpr hRQ.symm
    exact this ▸ hR
  have hQval : Q.val = Point.equivBaseChangeSelf W Q₀ := (AddEquiv.apply_symm_apply _ _).symm
  have hsum_ne : L.weierstrassPoint z + Q₀ ≠ 0 := by
    intro h0
    have hneg : L.weierstrassPoint z = -Q₀ := eq_neg_of_add_eq_zero_left h0
    exact hz ((weierstrassPoint_mem_overlatticePointSubgroup_iff hLM z).mp
      (hneg ▸ neg_mem hQ₀))
  obtain ⟨xQ, yQ, hnsQ, hPQ⟩ := Point.exists_eq_some_of_ne_zero hsum_ne
  have hdiff : (translation W Q.val (genericY W) -
        algebraMap ℂ W.FunctionField (Point.yCoord Q.val)) -
      algebraMap ℂ W.FunctionField (Point.yCoord (L.weierstrassPoint z + Q₀) -
        Point.yCoord Q.val) =
      translation W (Point.equivBaseChangeSelf W Q₀)
        (genericY W - algebraMap ℂ W.FunctionField yQ) := by
    rw [hQval, hPQ, Point.yCoord_some, map_sub, map_sub, AlgEquiv.commutes]
    ring
  rw [hdiff]
  have hsmul : translation W (Point.equivBaseChangeSelf W Q₀) •
      (pointEquivDegreeOnePlace W (L.weierstrassPoint z + Q₀)).val =
      (pointEquivDegreeOnePlace W (L.weierstrassPoint z)).val := by
    rw [translation_smul_pointEquivDegreeOnePlace, add_sub_cancel_right]
  rw [← hsmul, Place.valuation_smul_apply, hPQ, coe_pointEquivDegreeOnePlace_some]
  exact valuation_pointPlace_genericY_sub_lt_one W hnsQ.1

/-- The complement of a finite subgroup of `E_L(ℂ)` is infinite. -/
private lemma infinite_compl_overlatticePointSubgroup {L M : PeriodPair}
    (hLM : L.lattice ≤ M.lattice) :
    ((overlatticePointSubgroup L M hLM : Set L.weierstrassCurve.toAffine.Point)ᶜ).Infinite :=
  Set.Finite.infinite_compl
    (Set.finite_coe_iff.mp (finite_overlatticePointSubgroup L M hLM))

/-- **Arbitrary-index overlattice Vélu curve**: the Vélu quotient of `E_L` by
`M.lattice / L.lattice` is on the nose `E_M`. -/
theorem veluCurve_overlatticeSubgroup (L M : PeriodPair) (hLM : L.lattice ≤ M.lattice) :
    veluCurve L.weierstrassCurve.toAffine (overlatticeSubgroup L M hLM) = M.weierstrassCurve := by
  symm
  refine eq_veluCurve_of_equation L.weierstrassCurve.toAffine (overlatticeSubgroup L M hLM) ?_
  let W := L.weierstrassCurve.toAffine
  set Xv := veluX W (overlatticeSubgroup L M hLM)
  set Yv := veluY W (overlatticeSubgroup L M hLM)
  set f : W.FunctionField :=
    Yv ^ 2 - (Xv ^ 3 + algebraMap ℂ W.FunctionField M.weierstrassCurve.a₄ * Xv +
      algebraMap ℂ W.FunctionField M.weierstrassCurve.a₆)
  suffices hf : f = 0 by
    rw [equation_baseChange_iff]
    simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, map_zero, zero_mul, add_zero]
    exact sub_eq_zero.mp hf
  by_contra hf0
  have hvan : ∀ P : W.Point, P ∉ overlatticePointSubgroup L M hLM →
      (pointEquivDegreeOnePlace W P).val.valuation f < 1 := by
    intro P hP
    obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
    have hz : z ∉ M.lattice :=
      mt (weierstrassPoint_mem_overlatticePointSubgroup_iff hLM z).mpr hP
    set v := (pointEquivDegreeOnePlace W (L.weierstrassPoint z)).val.valuation
    set x₀ := algebraMap ℂ W.FunctionField (℘[M] z)
    set y₀ := algebraMap ℂ W.FunctionField (℘'[M] z / 2)
    have hxlt : v (Xv - x₀) < 1 := valuation_veluX_sub_weierstrassP_lt_one hLM hz
    have hylt : v (Yv - y₀) < 1 := valuation_veluY_sub_derivWeierstrassP_div_two_lt_one hLM hz
    have hcle (c : ℂ) : v (algebraMap ℂ W.FunctionField c) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one _ c
    have hxle : v Xv ≤ 1 := by
      have : Xv = (Xv - x₀) + x₀ := by ring
      rw [this]
      exact v.map_add_le hxlt.le (hcle _)
    have hyle : v Yv ≤ 1 := by
      have : Yv = (Yv - y₀) + y₀ := by ring
      rw [this]
      exact v.map_add_le hylt.le (hcle _)
    have heqM : y₀ ^ 2 -
        (x₀ ^ 3 + algebraMap ℂ W.FunctionField M.weierstrassCurve.a₄ * x₀ +
          algebraMap ℂ W.FunctionField M.weierstrassCurve.a₆) = 0 := by
      have h := (Affine.equation_iff _ _).mp (M.equation_weierstrassP hz)
      simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
        PeriodPair.weierstrassCurve_a₃, zero_mul, add_zero] at h
      have h' := congrArg (algebraMap ℂ W.FunctionField) (sub_eq_zero.mpr h)
      simpa [x₀, y₀] using h'
    have hdecomp : f = (Yv - y₀) * (Yv + y₀) - (Xv - x₀) * (Xv ^ 2 + Xv * x₀ + x₀ ^ 2) -
        algebraMap ℂ W.FunctionField M.weierstrassCurve.a₄ * (Xv - x₀) := by
      linear_combination heqM
    rw [hdecomp]
    refine v.map_sub_lt (v.map_sub_lt ?_ ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (v.map_add_le hyle (hcle _))).trans_lt hylt
    · rw [map_mul]
      refine (mul_le_of_le_one_right' (v.map_add_le (v.map_add_le ?_ ?_) ?_)).trans_lt hxlt
      · rw [map_pow]; exact pow_le_one₀ zero_le hxle
      · rw [map_mul]; exact (mul_le_of_le_one_right' (hcle _)).trans hxle
      · rw [map_pow]; exact pow_le_one₀ zero_le (hcle _)
    · rw [map_mul]
      exact (mul_le_of_le_one_left' (hcle _)).trans_lt hxlt
  have hinj : Function.Injective fun P : W.Point ↦ (pointEquivDegreeOnePlace W P).val :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W).injective
  refine ((Set.infinite_image_iff hinj.injOn).mpr
    (infinite_compl_overlatticePointSubgroup hLM)).mono ?_
    (Place.finite_setOf_ord_pos W.isFunctionField f)
  rintro _ ⟨P, hP, rfl⟩
  exact (Place.valuation_lt_one_iff_ord_pos _ hf0).mp (hvan P hP)

/-- **The algebraic overlattice isogeny `E_L → E_M`** for `L.lattice ≤ M.lattice`: the Vélu
quotient `veluIsogeny E_L (M / L)` transported along `veluCurve E_L (M / L) = E_M`. -/
def overlatticeIsogeny (L M : PeriodPair) (hLM : L.lattice ≤ M.lattice) :
    Isogeny L.weierstrassCurve.toAffine M.weierstrassCurve.toAffine :=
  (Isogeny.variableChangeIsogeny 1 (by
      rw [one_smul]
      exact congrArg WeierstrassCurve.toAffine (veluCurve_overlatticeSubgroup L M hLM))).comp
    (veluIsogeny L.weierstrassCurve.toAffine (overlatticeSubgroup L M hLM))

/-- The trivial change of variables `1` casting `W₁ = W₂` preserves `genericX`. -/
private lemma fieldPullback_variableChangeIsogeny_one_comp_genericX {F : Type*} [Field F]
    {W₁ W₂ W₃ : Affine F} (h : (1 : VariableChange F) • W₂ = W₃)
    (φ : Isogeny W₁ W₂) :
    ((Isogeny.variableChangeIsogeny 1 h).comp φ).fieldPullback (genericX W₃) =
      φ.fieldPullback (genericX W₂) := by
  have h' : W₂ = W₃ := by simpa using h
  subst h'
  rw [Isogeny.variableChangeIsogeny_one, Isogeny.id_comp]

private lemma fieldPullback_variableChangeIsogeny_one_comp_genericY {F : Type*} [Field F]
    {W₁ W₂ W₃ : Affine F} (h : (1 : VariableChange F) • W₂ = W₃)
    (φ : Isogeny W₁ W₂) :
    ((Isogeny.variableChangeIsogeny 1 h).comp φ).fieldPullback (genericY W₃) =
      φ.fieldPullback (genericY W₂) := by
  have h' : W₂ = W₃ := by simpa using h
  subst h'
  rw [Isogeny.variableChangeIsogeny_one, Isogeny.id_comp]

/-- **Point map of the overlattice isogeny**: `overlatticeIsogeny L M hLM` acts on complex points
as `PeriodPair.scalarPointHom 1`, sending `P_L(z)` to `P_M(z)`. -/
theorem pointMap_overlatticeIsogeny (L M : PeriodPair) (hLM : L.lattice ≤ M.lattice)
    (P : L.weierstrassCurve.toAffine.Point) :
    (Hom.ofIsogeny (overlatticeIsogeny L M hLM)).pointMap P =
      PeriodPair.scalarPointHom (L := L) (L' := M) 1 (fun z hz ↦ by simpa using hLM hz) P := by
  set f := (Hom.ofIsogeny (overlatticeIsogeny L M hLM)).pointMapHom
  set g := PeriodPair.scalarPointHom (L := L) (L' := M) 1 (fun z hz ↦ by simpa using hLM hz)
  change f P = g P
  have hoff : ∀ Q : L.weierstrassCurve.toAffine.Point,
      Q ∉ overlatticePointSubgroup L M hLM → f Q = g Q := by
    intro Q hQ
    obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective Q
    have hz : z ∉ M.lattice :=
      mt (weierstrassPoint_mem_overlatticePointSubgroup_iff hLM z).mpr hQ
    simp only [f, g, Hom.pointMapHom_apply, PeriodPair.scalarPointHom_weierstrassPoint, one_mul,
      M.weierstrassPoint_of_notMem hz]
    rw [Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny,
      Isogeny.tautologicalPoint_eq_map_genericPoint, genericPoint_eq_some, Point.map_some,
      Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff]
    rw [overlatticeIsogeny, fieldPullback_variableChangeIsogeny_one_comp_genericX,
      fieldPullback_variableChangeIsogeny_one_comp_genericY,
      fieldPullback_veluIsogeny_genericX, fieldPullback_veluIsogeny_genericY]
    exact ⟨valuation_veluX_sub_weierstrassP_lt_one hLM hz,
      valuation_veluY_sub_derivWeierstrassP_div_two_lt_one hLM hz⟩
  by_cases hP : P ∉ overlatticePointSubgroup L M hLM
  · exact hoff P hP
  · push Not at hP
    obtain ⟨Q, hQ⟩ := (infinite_compl_overlatticePointSubgroup hLM).nonempty
    have hPQ : P + Q ∉ overlatticePointSubgroup L M hLM := fun hmem ↦
      hQ (by simpa using sub_mem hmem hP)
    have h1 : f (P + Q) = g (P + Q) := hoff (P + Q) hPQ
    have h2 : f Q = g Q := hoff Q hQ
    rw [map_add, map_add, h2] at h1
    exact add_right_cancel h1

/-- **`overlatticeIsogeny L M hLM` sends `L.weierstrassPoint z` to `M.weierstrassPoint z`.** -/
@[simp]
theorem pointMap_overlatticeIsogeny_weierstrassPoint (L M : PeriodPair)
    (hLM : L.lattice ≤ M.lattice) (z : ℂ) :
    (Hom.ofIsogeny (overlatticeIsogeny L M hLM)).pointMap (L.weierstrassPoint z) =
      M.weierstrassPoint z := by
  rw [pointMap_overlatticeIsogeny, PeriodPair.scalarPointHom_weierstrassPoint, one_mul]

/-! ### Section 2: Scaling variable changes and the endomorphism ring isomorphism -/

/-- A pure scaling variable change `⟨c, 0, 0, 0⟩` carrying `E_M` to `E_L`
(`L.lattice = c • M`) acts on points by `P_M(z) ↦ P_L(c z)`. -/
private lemma pointMap_variableChangeIsogeny_scaling {L M : PeriodPair} {c : ℂˣ}
    (h : L.lattice = (c • M).lattice)
    (hcurve : (⟨c, 0, 0, 0⟩ : VariableChange ℂ) • M.weierstrassCurve.toAffine =
      L.weierstrassCurve.toAffine) (z : ℂ) :
    (Hom.ofIsogeny
      (Isogeny.variableChangeIsogeny (⟨c, 0, 0, 0⟩ : VariableChange ℂ) hcurve)).pointMap
        (M.weierstrassPoint z) = L.weierstrassPoint (c * z) := by
  by_cases hz : z ∈ M.lattice
  · have hcz : (c : ℂ) * z ∈ L.lattice := by
      rw [h, PeriodPair.mul_mem_lattice_smul_iff]; exact hz
    rw [M.weierstrassPoint_of_mem hz, L.weierstrassPoint_of_mem hcz, Hom.pointMap_zero]
  · have hcz : (c : ℂ) * z ∉ L.lattice := by
      rw [h, PeriodPair.mul_mem_lattice_smul_iff]; exact hz
    set C : VariableChange ℂ := ⟨c, 0, 0, 0⟩
    have hx : (Isogeny.variableChangeIsogeny C hcurve).fieldPullback
        (genericX L.weierstrassCurve.toAffine) =
        algebraMap ℂ M.weierstrassCurve.toAffine.FunctionField ((c⁻¹ : ℂˣ) ^ 2 : ℂ) *
          genericX M.weierstrassCurve.toAffine := by
      generalize hW : L.weierstrassCurve.toAffine = W at hcurve ⊢
      subst hcurve
      simp only [genericX_def, Isogeny.fieldPullback_algebraMap,
        Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
        CoordinateRing.mk, AdjoinRoot.mk_C, CoordinateRing.variableChangeEquiv_symm_of_X]
      simp [C, VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
    have hy : (Isogeny.variableChangeIsogeny C hcurve).fieldPullback
        (genericY L.weierstrassCurve.toAffine) =
        algebraMap ℂ M.weierstrassCurve.toAffine.FunctionField ((c⁻¹ : ℂˣ) ^ 3 : ℂ) *
          genericY M.weierstrassCurve.toAffine := by
      generalize hW : L.weierstrassCurve.toAffine = W at hcurve ⊢
      subst hcurve
      simp only [genericY_def, Isogeny.fieldPullback_algebraMap,
        Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
        CoordinateRing.mk, AdjoinRoot.mk_X, CoordinateRing.variableChangeEquiv_symm_root]
      simp [C, VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
    have h℘ : ℘[L] (c * z) = ((c⁻¹ : ℂˣ) ^ 2 : ℂ) * ℘[M] z := by
      rw [PeriodPair.weierstrassP_eq_of_lattice_eq h, PeriodPair.weierstrassP_smul, div_eq_mul_inv,
        mul_comm, Units.val_inv_eq_inv_val, inv_pow]
    have h℘' : ℘'[L] (c * z) / 2 = ((c⁻¹ : ℂˣ) ^ 3 : ℂ) * (℘'[M] z / 2) := by
      rw [PeriodPair.derivWeierstrassP_eq_of_lattice_eq h, PeriodPair.derivWeierstrassP_smul,
        div_eq_mul_inv, Units.val_inv_eq_inv_val, inv_pow]
      ring
    rw [M.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hcz, Hom.pointMap_eq_iff,
      Hom.tautologicalPoint_ofIsogeny, Isogeny.tautologicalPoint_eq_map_genericPoint,
      genericPoint_eq_some, Point.map_some, Point.equivBaseChangeSelf_some,
      some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some,
      hx, hy, h℘, h℘', map_mul, map_mul, ← mul_sub, ← mul_sub]
    constructor
    · rw [map_mul]
      exact (mul_le_of_le_one_left'
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans_lt
        (valuation_pointPlace_genericX_sub_lt_one _ (M.nonsingular_weierstrassP hz).1)
    · rw [map_mul]
      exact (mul_le_of_le_one_left'
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans_lt
        (valuation_pointPlace_genericY_sub_lt_one _ (M.nonsingular_weierstrassP hz).1)

/-- Every multiplier `α ∈ L.lattice.leftOrder` is realized by an algebraic endomorphism
of `E_L`. -/
theorem exists_hom_pointMap_eq_endRingHom (L : PeriodPair) (α : L.lattice.leftOrder) :
    ∃ f : Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine,
      ∀ P, f.pointMap P = L.endRingHom α P := by
  by_cases hα : (α : ℂ) = 0
  · refine ⟨0, fun P ↦ ?_⟩
    have hα0 : α = 0 := Subtype.ext hα
    simp [hα0]
  · set c : ℂˣ := Units.mk0 (α : ℂ) hα
    set M : PeriodPair := c⁻¹ • L
    have hLM : L.lattice ≤ M.lattice := by
      intro z hz
      have hmul : (c : ℂ) * z ∈ L.lattice := Submodule.mem_leftOrder_iff.mp α.property z hz
      have hcz : z = ((c⁻¹ : ℂˣ) : ℂ) * ((c : ℂ) * z) := by
        simp [c, inv_mul_cancel_left₀ hα]
      rw [hcz]
      exact (PeriodPair.mul_mem_lattice_smul_iff L c⁻¹).mpr hmul
    have hL_eq : L.lattice = (c • M).lattice := by simp [M]
    have hcurve : (⟨c, 0, 0, 0⟩ : VariableChange ℂ) • M.weierstrassCurve.toAffine =
        L.weierstrassCurve.toAffine :=
      congrArg WeierstrassCurve.toAffine
        (PeriodPair.weierstrassCurve_eq_smul_of_lattice_eq hL_eq).symm
    let φ : Isogeny L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine :=
      (Isogeny.variableChangeIsogeny (⟨c, 0, 0, 0⟩ : VariableChange ℂ) hcurve).comp
        (overlatticeIsogeny L M hLM)
    refine ⟨Hom.ofIsogeny φ, fun P ↦ ?_⟩
    obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, pointMap_overlatticeIsogeny,
      PeriodPair.scalarPointHom_weierstrassPoint, one_mul,
      pointMap_variableChangeIsogeny_scaling hL_eq hcurve z,
      PeriodPair.endRingHom_weierstrassPoint]
    rfl

/-- **The algebraic endomorphism homomorphism `L.lattice.leftOrder →+* End_alg(E_L)`**: sends a
complex multiplier `α` to the unique algebraic endomorphism with point map `L.endRingHom α`. -/
@[no_expose] def algEndHom (L : PeriodPair) :
    L.lattice.leftOrder →+* Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine where
  toFun α := (exists_hom_pointMap_eq_endRingHom L α).choose
  map_one' := Hom.ext_pointMap fun P ↦ by
    rw [(exists_hom_pointMap_eq_endRingHom L 1).choose_spec, map_one, Hom.one_def, Hom.id_pointMap]
    rfl
  map_mul' α β := Hom.ext_pointMap fun P ↦ by
    rw [(exists_hom_pointMap_eq_endRingHom L (α * β)).choose_spec, map_mul, Hom.mul_def,
      Hom.comp_pointMap, (exists_hom_pointMap_eq_endRingHom L α).choose_spec,
      (exists_hom_pointMap_eq_endRingHom L β).choose_spec]
    rfl
  map_zero' := Hom.ext_pointMap fun P ↦ by
    rw [(exists_hom_pointMap_eq_endRingHom L 0).choose_spec, map_zero, Hom.zero_pointMap]
    rfl
  map_add' α β := Hom.ext_pointMap fun P ↦ by
    rw [(exists_hom_pointMap_eq_endRingHom L (α + β)).choose_spec, map_add, Hom.add_pointMap,
      (exists_hom_pointMap_eq_endRingHom L α).choose_spec,
      (exists_hom_pointMap_eq_endRingHom L β).choose_spec]
    rfl

/-- **`algEndHom L α` acts on complex points by `L.endRingHom α` (`P(z) ↦ P(α z)`).** -/
@[simp]
theorem pointMap_algEndHom (L : PeriodPair) (α : L.lattice.leftOrder)
    (P : L.weierstrassCurve.toAffine.Point) :
    (algEndHom L α).pointMap P = L.endRingHom α P :=
  (exists_hom_pointMap_eq_endRingHom L α).choose_spec P

/-- **`algEndHom L` is injective.** -/
theorem algEndHom_injective (L : PeriodPair) : Function.Injective (algEndHom L) := by
  intro α β h
  apply L.endRingHom_injective
  ext P
  rw [← pointMap_algEndHom, ← pointMap_algEndHom, h]

/-- Every `ℤ`-submodule `S ≤ ℂ` with `L.lattice ≤ S` and `n • S ≤ L.lattice` (`n ≠ 0`) is
the lattice of a `PeriodPair`. -/
private theorem exists_periodPair_of_le_of_nsmul_le (L : PeriodPair) (S : Submodule ℤ ℂ)
    (hLS : L.lattice ≤ S) {n : ℕ} (hn : n ≠ 0)
    (hSn : ∀ z ∈ S, (n : ℂ) * z ∈ L.lattice) :
    ∃ M : PeriodPair, M.lattice = S := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let mulN : S →ₗ[ℤ] L.lattice :=
    { toFun := fun x ↦ ⟨(n : ℂ) * x.1, hSn x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun r x ↦ Subtype.ext (by simp [zsmul_eq_mul]; ring) }
  have hmulN_inj : Function.Injective mulN := fun x y h ↦
    Subtype.ext (mul_left_cancel₀ hnC (congrArg Subtype.val h))
  have hL_free : Module.Free ℤ L.lattice := Module.Free.of_basis L.latticeBasis
  have hL_fin : Module.Finite ℤ L.lattice := Module.Finite.of_basis L.latticeBasis
  have hL_rank : Module.finrank ℤ L.lattice = 2 := by
    rw [Module.finrank_eq_card_basis L.latticeBasis, Fintype.card_fin]
  -- Via `mulN`, `S ≃ₗ[ℤ] range mulN ≤ L.lattice`; over the PID `ℤ`, `S` is finite free.
  let eRange : S ≃ₗ[ℤ] LinearMap.range mulN := LinearEquiv.ofInjective mulN hmulN_inj
  have hRange_fin : Module.Finite ℤ (LinearMap.range mulN) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hS_fin : Module.Finite ℤ S := Module.Finite.equiv eRange.symm
  have hS_free : Module.Free ℤ S := Module.free_of_finite_type_torsion_free'
  have hrank_le : Module.finrank ℤ S ≤ 2 := by
    rw [← hL_rank]
    exact LinearMap.finrank_le_finrank_of_injective hmulN_inj
  have hrank_ge : 2 ≤ Module.finrank ℤ S := by
    rw [← hL_rank]
    exact LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hLS)
  have hS_rank : Module.finrank ℤ S = 2 := le_antisymm hrank_le hrank_ge
  let b : Module.Basis (Fin 2) ℤ S :=
    (Module.Free.chooseBasis ℤ S).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hS_rank]))
  let v : Fin 2 → ℂ := fun i ↦ (b i : ℂ)
  have hspanZ : Submodule.span ℤ (Set.range v) = S := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b i).property
    · intro x hx
      have hrepr : ∑ i : Fin 2, (b.repr ⟨x, hx⟩ i : ℤ) • v i = x := by
        calc ∑ i : Fin 2, (b.repr ⟨x, hx⟩ i : ℤ) • v i
            = ((∑ i : Fin 2, (b.repr ⟨x, hx⟩ i : ℤ) • b i : S) : ℂ) := by
              rw [Submodule.coe_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ rfl
          _ = ((⟨x, hx⟩ : S) : ℂ) := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [← hrepr]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspanR : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← IsZLattice.span_top (K := ℝ) (L := L.lattice)]
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    have hxS : x ∈ Submodule.span ℤ (Set.range v) := hspanZ.symm ▸ hLS hx
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun r y _ hy ↦ ?_) hxS
    simpa [zsmul_eq_mul, Complex.real_smul] using Submodule.smul_mem _ (r : ℝ) hy
  have hind : LinearIndependent ℝ ![v 0, v 1] := by
    have hcard : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by
      rw [Fintype.card_fin, Complex.finrank_real_complex]
    have hli : LinearIndependent ℝ v :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspanR hcard
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨v 0, v 1, hind⟩, ?_⟩
  rw [PeriodPair.lattice, ← hspanZ]
  congr 1
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- Transport `veluCurve` along an equality of finite subgroups. -/
private lemma veluCurve_eq_of_subgroup_eq {F : Type*} [Field F] [DecidableEq F] (W : Affine F)
    [W.IsElliptic] {Φ₁ Φ₂ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ₁] [Finite Φ₂]
    (hΦ : Φ₁ = Φ₂) : veluCurve W Φ₁ = veluCurve W Φ₂ := by
  subst hΦ; rfl

/-- Transport `(variableChangeIsogeny C) ∘ (veluIsogeny W Φ)` along equalities of the subgroup
and change of variables. -/
private lemma variableChangeIsogeny_comp_veluIsogeny_eq {F : Type*} [Field F] [DecidableEq F]
    (W : Affine F) [W.IsElliptic] {Φ₁ Φ₂ : AddSubgroup (W⁄F).toAffine.Point}
    [Finite Φ₁] [Finite Φ₂] (hΦ : Φ₁ = Φ₂) {C₁ C₂ : VariableChange F}
    (hC : C₁ = C₂) (h₁ : C₁ • (veluCurve W Φ₁).toAffine = W)
    (h₂ : C₂ • (veluCurve W Φ₂).toAffine = W) :
    (Isogeny.variableChangeIsogeny C₁ h₁).comp (veluIsogeny W Φ₁) =
      (Isogeny.variableChangeIsogeny C₂ h₂).comp (veluIsogeny W Φ₂) := by
  subst hΦ hC; rfl

/-- **`algEndHom L` is surjective**: every algebraic endomorphism of `E_L` over `ℂ` comes from a
complex multiplier in `L.lattice.leftOrder`. -/
theorem algEndHom_surjective (L : PeriodPair) : Function.Surjective (algEndHom L) := by
  intro f
  rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · exact ⟨0, map_zero _⟩
  let W := L.weierstrassCurve.toAffine
  -- Over `ℂ` (char 0, algebraically closed), every isogeny is separable and factors as a change
  -- of variables after the Vélu quotient by its finite kernel `φ.ker`.
  have : Algebra.IsSeparable φ.fieldPullback.fieldRange W.FunctionField := inferInstance
  obtain ⟨C, ⟨hC, hfact⟩, -⟩ :=
    existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable φ
  -- Pull `φ.ker` back to an overlattice `S` of `L.lattice` inside `ℂ`.
  let K : AddSubgroup W.Point := φ.ker.comap (Point.equivBaseChangeSelf W).toAddMonoidHom
  have hK_fin : Finite K :=
    Finite.of_injective (fun P : K ↦ (⟨Point.equivBaseChangeSelf W P.1, P.2⟩ : φ.ker))
      fun _ _ h ↦ Subtype.ext ((Point.equivBaseChangeSelf W).injective (congrArg Subtype.val h))
  let S : Submodule ℤ ℂ := (K.comap L.weierstrassPointHom).toIntSubmodule
  have hLS : L.lattice ≤ S := fun z hz ↦ by
    change L.weierstrassPoint z ∈ K
    rw [L.weierstrassPoint_of_mem hz]
    exact K.zero_mem
  have hn0 : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have hSn : ∀ z ∈ S, ((Nat.card K : ℕ) : ℂ) * z ∈ L.lattice := fun z hz ↦ by
    have hzK : L.weierstrassPoint z ∈ K := hz
    have hmul := congrArg Subtype.val (card_nsmul_eq_zero' (G := K) (x := ⟨_, hzK⟩))
    rw [AddSubgroup.coe_nsmul, L.nsmul_weierstrassPoint, AddSubgroup.coe_zero,
      L.weierstrassPoint_eq_zero_iff] at hmul
    exact hmul
  obtain ⟨M, hM⟩ := exists_periodPair_of_le_of_nsmul_le L S hLS hn0 hSn
  have hLM : L.lattice ≤ M.lattice := hM.symm ▸ hLS
  -- Match `overlatticeSubgroup L M hLM` with `φ.ker`.
  have hΦ : overlatticeSubgroup L M hLM = φ.ker := by
    ext Q
    obtain ⟨P, rfl⟩ := (Point.equivBaseChangeSelf W).surjective Q
    obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
    rw [overlatticeSubgroup, AddSubgroup.mem_map_equiv]
    change (Point.equivBaseChangeSelf W).symm (Point.equivBaseChangeSelf W
      (L.weierstrassPoint z)) ∈ overlatticePointSubgroup L M hLM ↔ _
    rw [AddEquiv.symm_apply_apply, weierstrassPoint_mem_overlatticePointSubgroup_iff, hM]
    rfl
  -- Identify `veluCurve W φ.ker` with `M.weierstrassCurve`.
  have hvelu : veluCurve W φ.ker = M.weierstrassCurve :=
    (veluCurve_eq_of_subgroup_eq W hΦ).symm.trans (veluCurve_overlatticeSubgroup L M hLM)
  have hCM : C • M.weierstrassCurve = L.weierstrassCurve := by
    change C • (W.veluCurve φ.ker).toAffine = W at hC
    have h1 : (C • M.weierstrassCurve).toAffine = W := by
      simpa [hvelu] using hC
    exact h1
  -- `C` maps the short normal form `E_M` to `E_L`, so `C = ⟨C.u, 0, 0, 0⟩` and `L = C.u • M`.
  have hCmk : C = ⟨C.u, 0, 0, 0⟩ := PeriodPair.variableChange_eq_mk_of_smul_eq hCM
  have hL_smul : L.lattice = (C.u • M).lattice :=
    PeriodPair.lattice_eq_smul_of_variableChange_smul_eq hCM
  have hCu_mem : (C.u : ℂ) ∈ L.lattice.leftOrder := by
    rw [Submodule.mem_leftOrder_iff]
    intro w hw
    rw [hL_smul, PeriodPair.mul_mem_lattice_smul_iff]
    exact hLM hw
  let α : L.lattice.leftOrder := ⟨(C.u : ℂ), hCu_mem⟩
  refine ⟨α, Hom.ext_pointMap fun P ↦ ?_⟩
  rw [pointMap_algEndHom]
  -- Compare `φ` with `variableChangeIsogeny ⟨C.u, 0, 0, 0⟩ _ ∘ overlatticeIsogeny L M hLM`.
  have hcurveM : (⟨C.u, 0, 0, 0⟩ : VariableChange ℂ) • M.weierstrassCurve.toAffine =
      L.weierstrassCurve.toAffine := by
    rw [← hCmk]
    exact congrArg WeierstrassCurve.toAffine hCM
  have hφ_eq : φ =
      (Isogeny.variableChangeIsogeny (⟨C.u, 0, 0, 0⟩ : VariableChange ℂ) hcurveM).comp
        (overlatticeIsogeny L M hLM) := by
    rw [← hfact, overlatticeIsogeny, ← Isogeny.comp_assoc, Isogeny.variableChangeIsogeny_comp]
    exact variableChangeIsogeny_comp_veluIsogeny_eq W hΦ.symm (by rw [mul_one, hCmk]) hC _
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [hφ_eq, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, pointMap_overlatticeIsogeny,
    PeriodPair.scalarPointHom_weierstrassPoint, one_mul,
    pointMap_variableChangeIsogeny_scaling hL_smul hcurveM z,
    PeriodPair.endRingHom_weierstrassPoint]

/-- **The algebraic–analytic endomorphism ring isomorphism**
`L.lattice.leftOrder ≃+* End_alg(E_L)` for every complex period lattice `L`. -/
def algEndEquiv (L : PeriodPair) :
    L.lattice.leftOrder ≃+* Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine :=
  RingEquiv.ofBijective (algEndHom L) ⟨algEndHom_injective L, algEndHom_surjective L⟩

@[simp]
theorem algEndEquiv_apply (L : PeriodPair) (α : L.lattice.leftOrder) :
    algEndEquiv L α = algEndHom L α := rfl

/-- Conjugation by a change of variables `C • W₁ = W₂` induces a ring isomorphism
`Hom W₁ W₁ ≃+* Hom W₂ W₂`. -/
def homVariableChangeRingEquiv {F : Type*} [Field F] {W₁ W₂ : Affine F} [W₁.IsElliptic]
    [W₂.IsElliptic] (C : VariableChange F) (h : C • W₁ = W₂) :
    Hom W₁ W₁ ≃+* Hom W₂ W₂ :=
  let φ : Hom W₁ W₂ := Hom.ofIsogeny (Isogeny.variableChangeIsogeny C h)
  let ψ : Hom W₂ W₁ :=
    Hom.ofIsogeny (Isogeny.variableChangeIsogeny C⁻¹ (by rw [← h, inv_smul_smul]))
  have hψφ : ψ.comp φ = Hom.id W₁ := by
    simp [φ, ψ, Hom.id_def]
  have hφψ : φ.comp ψ = Hom.id W₂ := by
    simp [φ, ψ, Isogeny.variableChangeIsogeny_comp, mul_inv_cancel, Hom.id_def]
  { toFun := fun f ↦ (φ.comp f).comp ψ
    invFun := fun g ↦ (ψ.comp g).comp φ
    left_inv := fun f ↦ by
      simp only [Hom.comp_assoc, hψφ, Hom.comp_id]
      rw [← Hom.comp_assoc, hψφ, Hom.id_comp]
    right_inv := fun g ↦ by
      simp only [Hom.comp_assoc, hφψ, Hom.comp_id]
      rw [← Hom.comp_assoc, hφψ, Hom.id_comp]
    map_mul' := fun f g ↦ by
      simp only [Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc ψ φ, hψφ, Hom.id_comp]
    map_add' := fun f g ↦ by simp [Hom.comp_add, Hom.add_comp] }

/-- **Endomorphism ring isomorphism for an arbitrary complex elliptic curve**:
`Hom E E ≃+* E.periodLattice.leftOrder`. -/
def endRingEquivLeftOrder (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    Hom E.toAffine E.toAffine ≃+* E.periodLattice.leftOrder :=
  let L : PeriodPair := E.exists_periodPair_variableChange_smul_eq.choose
  let hspec := E.exists_periodPair_variableChange_smul_eq.choose_spec
  let C : VariableChange ℂ := hspec.choose
  let hC : C • L.weierstrassCurve = E := hspec.choose_spec.2
  have hlat : L.lattice = E.periodLattice := by
    rw [WeierstrassCurve.periodLattice]
  (homVariableChangeRingEquiv C (congrArg WeierstrassCurve.toAffine hC)).symm.trans
    ((algEndEquiv L).symm.trans
      (Subalgebra.equivOfEq _ _ (congrArg Submodule.leftOrder hlat)).toRingEquiv)

/-! ### Section 3: Galois invariance and integrality of the Hilbert class polynomial -/

/-- Transport of `Hom W W` along an equality of curves `W₁ = W₂`. -/
private def homCastRingEquiv {F : Type*} [Field F] {W₁ W₂ : Affine F} [W₁.IsElliptic]
    [W₂.IsElliptic] (h : W₁ = W₂) : Hom W₁ W₁ ≃+* Hom W₂ W₂ :=
  by subst h; exact RingEquiv.refl _

private lemma homCastRingEquiv_map {F K : Type*} [Field F] [Field K] {W₁ W₂ : Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) (f : F →+* K) (φ : Hom W₁ W₁) :
    (homCastRingEquiv h φ).map f =
      homCastRingEquiv (congrArg (fun V : Affine F ↦ V.map f) h) (φ.map f) := by
  subst h; rfl

private lemma homCastRingEquiv_map_eq_self {F : Type*} [Field F] {W : Affine F} [W.IsElliptic]
    {f : F →+* F} (hf : f = RingHom.id F) (hW : W.map f = W) (φ : Hom W W) :
    homCastRingEquiv hW (φ.map f) = φ := by
  subst hf
  exact Hom.map_id φ

/-- **Transport of endomorphism rings along a field isomorphism**: every `σ : F ≃+* K` induces a
ring isomorphism `Hom W W ≃+* Hom (W.map σ) (W.map σ)`. -/
@[no_expose] def homMapRingEquiv {F K : Type*} [Field F] [Field K] (W : Affine F) [W.IsElliptic]
    (σ : F ≃+* K) :
    Hom W W ≃+* Hom (W.map (σ : F →+* K)) (W.map (σ : F →+* K)) :=
  RingEquiv.ofBijective (Hom.mapRingHom (σ : F →+* K))
    ⟨Hom.map_injective (σ : F →+* K), fun g ↦ by
      have hW : (W.map (σ : F →+* K)).map (σ.symm : K →+* F) = W := by
        ext <;> simp
      refine ⟨homCastRingEquiv hW (g.map (σ.symm : K →+* F)), ?_⟩
      rw [Hom.mapRingHom_apply, homCastRingEquiv_map, Hom.map_map]
      exact homCastRingEquiv_map_eq_self (f := (σ : F →+* K).comp (σ.symm : K →+* F))
        (by ext x; simp) _ g⟩

/-- **Uniqueness of imaginary quadratic orders inside `ℂ` up to abstract ring isomorphism**: if a
`ℤ`-subalgebra `R` of `ℂ` is ring-isomorphic to `complexOrder D` (`D < 0`, `D ≡ 0, 1 mod 4`),
then `R = complexOrder D` on the nose. -/
theorem subalgebra_eq_complexOrder_of_ringEquiv {D : ℤ} (hD0 : D < 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (R : Subalgebra ℤ ℂ)
    (e : QuadraticOrder.complexOrder D hD0.le hD ≃+* R) :
    R = QuadraticOrder.complexOrder D hD0.le hD := by
  set θ : ℂ := QuadraticOrder.complexGenerator D
  let θ' : QuadraticOrder.complexOrder D hD0.le hD :=
    ⟨θ, QuadraticOrder.complexGenerator_mem_complexOrder D hD0.le hD⟩
  set α : ℂ := (e θ' : ℂ)
  have hθ_sq : θ * θ = (((D - D ^ 2) / 4 : ℤ) : ℂ) + D * θ :=
    QuadraticOrder.complexGenerator_mul_complexGenerator hD0.le hD
  have hθ'_sq : θ' * θ' =
      (((D - D ^ 2) / 4 : ℤ) : QuadraticOrder.complexOrder D hD0.le hD) +
        (D : QuadraticOrder.complexOrder D hD0.le hD) * θ' :=
    Subtype.ext (by simpa [θ'] using hθ_sq)
  have hα_sq : α * α = (((D - D ^ 2) / 4 : ℤ) : ℂ) + D * α := by
    have := congrArg (fun x : R ↦ (x : ℂ)) (congrArg e hθ'_sq)
    simpa [α, map_mul, map_add, map_intCast] using this
  have hfac : (α - θ) * (α - ((D : ℂ) - θ)) = 0 := by
    linear_combination hα_sq - hθ_sq
  have hmemR : ∀ z : ℂ, z ∈ R ↔ ∃ m k : ℤ, z = m + k * α := fun z ↦ by
    constructor
    · intro hz
      obtain ⟨w, hw⟩ := e.surjective ⟨z, hz⟩
      obtain ⟨m, k, hmk⟩ := (QuadraticOrder.mem_complexOrder_iff D hD0.le hD).mp w.property
      have hw' : w = (m : QuadraticOrder.complexOrder D hD0.le hD) +
          (k : QuadraticOrder.complexOrder D hD0.le hD) * θ' :=
        Subtype.ext (by simpa [θ'] using hmk)
      have hz' := congrArg (fun x : R ↦ (x : ℂ)) hw
      rw [hw', map_add, map_mul, map_intCast, map_intCast] at hz'
      exact ⟨m, k, by simpa [α] using hz'.symm⟩
    · rintro ⟨m, k, rfl⟩
      exact add_mem (Subalgebra.intCast_mem R m)
        (mul_mem (Subalgebra.intCast_mem R k) (e θ').property)
  ext z
  rw [hmemR, QuadraticOrder.mem_complexOrder_iff]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hαθ : α = θ := sub_eq_zero.mp h1
    rw [hαθ]
  · have hαθ : α = (D : ℂ) - θ := sub_eq_zero.mp h2
    rw [hαθ]
    refine ⟨fun ⟨m, k, hz⟩ ↦ ⟨m + k * D, -k, by rw [hz]; push_cast; ring⟩,
      fun ⟨m, k, hz⟩ ↦ ⟨m + k * D, -k, by rw [hz]; push_cast; ring⟩⟩

/-- Every ring automorphism `σ : ℂ ≃+* ℂ` preserves the set of roots of
`hilbertClassPolynomial n`. -/
theorem isRoot_hilbertClassPolynomial_ringEquiv (n : ℕ) [NeZero n] (σ : ℂ ≃+* ℂ) {z : ℂ}
    (hz : (hilbertClassPolynomial n).IsRoot z) :
    (hilbertClassPolynomial n).IsRoot (σ z) := by
  obtain ⟨q, hq⟩ := (isRoot_hilbertClassPolynomial_iff n).mp hz
  obtain ⟨f, rfl⟩ := Quotient.exists_rep q
  have hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1 :=
    ((mem_posDef_inf_primitiveForms n).mp f.property).1 ▸ f.val.discrim_emod_four_eq_zero_or_one
  have hn0 : (-n : ℤ) < 0 := Int.neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n))
  let τ := root ⟨f, inf_le_left (b := primitiveForms (-n)) f.property⟩
  let E : WeierstrassCurve ℂ := τ.periodPair.weierstrassCurve
  have hEj : E.j = z := by
    simpa [E, τ] using (UpperHalfPlane.weierstrassCurve_j_periodPair τ).trans hq
  have hE_ord : E.periodLattice.leftOrder = QuadraticOrder.complexOrder (-n) hn0.le hn :=
    (WeierstrassCurve.leftOrder_periodLattice_eq_complexOrder_iff_isRoot_hilbertClassPolynomial
      E n hn).mpr (hEj.symm ▸ hz)
  let E' : WeierstrassCurve ℂ := E.map (σ : ℂ →+* ℂ)
  have hE'j : E'.j = σ z := by
    rw [← hEj]
    exact WeierstrassCurve.map_j E (σ : ℂ →+* ℂ)
  have heq : QuadraticOrder.complexOrder (-n) hn0.le hn ≃+* E'.periodLattice.leftOrder :=
    ((Subalgebra.equivOfEq _ _ hE_ord.symm).toRingEquiv).trans
      ((endRingEquivLeftOrder E).symm.trans
        ((homMapRingEquiv E.toAffine σ).trans (endRingEquivLeftOrder E')))
  have hE'_ord : E'.periodLattice.leftOrder = QuadraticOrder.complexOrder (-n) hn0.le hn :=
    subalgebra_eq_complexOrder_of_ringEquiv hn0 hn E'.periodLattice.leftOrder heq
  rw [← hE'j]
  exact (WeierstrassCurve.leftOrder_periodLattice_eq_complexOrder_iff_isRoot_hilbertClassPolynomial
    E' n hn).mp hE'_ord

/-- **Every ring automorphism of `ℂ` fixes the Hilbert class polynomial.** -/
theorem map_hilbertClassPolynomial_ringEquiv (n : ℕ) [NeZero n] (σ : ℂ ≃+* ℂ) :
    (hilbertClassPolynomial n).map (σ : ℂ →+* ℂ) = hilbertClassPolynomial n := by
  have hperm : ∀ q : PosDefProperClass n, ∃ q' : PosDefProperClass n,
      singularModulus n q' = σ (singularModulus n q) := fun q ↦
    (isRoot_hilbertClassPolynomial_iff n).mp
      (isRoot_hilbertClassPolynomial_ringEquiv n σ
        (isRoot_hilbertClassPolynomial_singularModulus n q))
  choose π hπ using hperm
  have hπ_inj : Function.Injective π := fun q₁ q₂ h ↦
    singularModulus_injective (σ.injective (by rw [← hπ q₁, ← hπ q₂, h]))
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  rw [hilbertClassPolynomial_eq_prod, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.coe_toRingHom]
  have hcongr : ∏ q : PosDefProperClass n, (X - C (σ (singularModulus n q))) =
      ∏ q : PosDefProperClass n, (X - C (singularModulus n (π q))) :=
    Finset.prod_congr rfl fun q _ ↦ by rw [hπ q]
  rw [hcongr]
  exact Fintype.prod_bijective π hπ_bij _ _ fun _ ↦ rfl

/-- **Every coefficient of `hilbertClassPolynomial n` is a rational integer.** -/
theorem coeff_hilbertClassPolynomial_mem_range_intCast (n : ℕ) [NeZero n] (k : ℕ) :
    (hilbertClassPolynomial n).coeff k ∈ Set.range ((↑) : ℤ → ℂ) := by
  have hrat : (hilbertClassPolynomial n).coeff k ∈ Set.range (algebraMap ℚ ℂ) := by
    refine (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed
      (K := ℚ) (Ω := ℂ) _).mpr fun τ ↦ ?_
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff k)
      (map_hilbertClassPolynomial_ringEquiv n τ.toRingEquiv)
    simpa [Polynomial.coeff_map] using h
  obtain ⟨q, hq⟩ := hrat
  have hint : IsIntegral ℤ q := by
    have h := isIntegral_coeff_hilbertClassPolynomial (n := n) k
    rw [← hq] at h
    exact (isIntegral_ratCast_iff (K := ℂ)).mp h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨m, ?_⟩
  rw [← hq, ← hm]
  simp

/-- **The integral Hilbert class polynomial `H_{-n} ∈ ℤ[X]`**: the unique monic integer
polynomial mapping to `hilbertClassPolynomial n` in `ℂ[X]`. -/
def hilbertClassPolynomialInt (n : ℕ) [NeZero n] : ℤ[X] :=
  ∑ k ∈ Finset.range ((hilbertClassPolynomial n).natDegree + 1),
    Polynomial.monomial k (coeff_hilbertClassPolynomial_mem_range_intCast n k).choose

/-- **`hilbertClassPolynomialInt n` maps to `hilbertClassPolynomial n` under `ℤ → ℂ`.** -/
@[simp]
theorem map_hilbertClassPolynomialInt (n : ℕ) [NeZero n] :
    (hilbertClassPolynomialInt n).map (Int.castRingHom ℂ) = hilbertClassPolynomial n := by
  ext k
  rw [Polynomial.coeff_map, hilbertClassPolynomialInt,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hk
  · exact (coeff_hilbertClassPolynomial_mem_range_intCast n k).choose_spec
  · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **`hilbertClassPolynomialInt n` is monic.** -/
theorem monic_hilbertClassPolynomialInt (n : ℕ) [NeZero n] :
    (hilbertClassPolynomialInt n).Monic := by
  rw [Polynomial.Monic, ← Int.cast_inj (α := ℂ)]
  change (Int.castRingHom ℂ) (hilbertClassPolynomialInt n).leadingCoeff = 1
  rw [← Polynomial.leadingCoeff_map_of_injective Int.cast_injective,
    map_hilbertClassPolynomialInt, (monic_hilbertClassPolynomial n).leadingCoeff]

/-- **`hilbertClassPolynomialInt n` has the same degree as `hilbertClassPolynomial n`.** -/
@[simp]
theorem natDegree_hilbertClassPolynomialInt (n : ℕ) [NeZero n] :
    (hilbertClassPolynomialInt n).natDegree = (hilbertClassPolynomial n).natDegree := by
  rw [← map_hilbertClassPolynomialInt n,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective]

/-- **`hilbertClassPolynomialInt n` is separable over `ℚ`.** -/
theorem separable_map_rat_hilbertClassPolynomialInt (n : ℕ) [NeZero n] :
    ((hilbertClassPolynomialInt n).map (Int.castRingHom ℚ)).Separable := by
  have hcomp : ((hilbertClassPolynomialInt n).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      hilbertClassPolynomial n := by
    rw [Polynomial.map_map, ← map_hilbertClassPolynomialInt n]
    congr 1
  have hsep : (((hilbertClassPolynomialInt n).map (Int.castRingHom ℚ)).map
      (algebraMap ℚ ℂ)).Separable := hcomp ▸ separable_hilbertClassPolynomial n
  exact (Polynomial.separable_map (algebraMap ℚ ℂ)).mp hsep

/-- **`hilbertClassPolynomialInt n` is squarefree in `ℤ[X]`.** -/
theorem squarefree_hilbertClassPolynomialInt (n : ℕ) [NeZero n] :
    Squarefree (hilbertClassPolynomialInt n) := by
  have hsep := (separable_map_rat_hilbertClassPolynomialInt n).squarefree
  intro p hp
  have hmap : p.map (Int.castRingHom ℚ) * p.map (Int.castRingHom ℚ) ∣
      (hilbertClassPolynomialInt n).map (Int.castRingHom ℚ) := by
    obtain ⟨q, hq⟩ := hp
    exact ⟨q.map (Int.castRingHom ℚ), by rw [hq, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hunitQ : IsUnit (p.map (Int.castRingHom ℚ)) := hsep _ hmap
  have hdeg0 : p.natDegree = 0 := by
    have h := Polynomial.natDegree_eq_zero_of_isUnit hunitQ
    rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  rw [hpC] at hp ⊢
  obtain ⟨q, hq⟩ := hp
  have hlead := congrArg Polynomial.leadingCoeff hq
  rw [(monic_hilbertClassPolynomialInt n).leadingCoeff, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlead
  exact Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨p.coeff 0 * q.leadingCoeff,
    by rw [← mul_assoc]; exact hlead.symm⟩)

end TauTrack.Heegner.AlgebraicEndomorphism
