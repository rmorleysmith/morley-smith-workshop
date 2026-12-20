module

public import TauTrack.Kolyvagin.Conjugation
public import TauTrack.Kolyvagin.RhoBar
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import TauCeti.NumberTheory.LocalField.InertiaDegree
import all Mathlib.Algebra.Ring.Action.Submonoid
import all Mathlib.Probability.Kernel.Basic
import all Mathlib.Tactic.Simproc.IsIndecomposable
import all Mathlib.Topology.Algebra.MulAction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.Algebra.Order.Archimedean.Class
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Tactic.AddGroup
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Basic
import Mathlib.Tactic.DuplicateDecls
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ITauto
import Mathlib.Tactic.Inclusion.Core.ToSet
import Mathlib.Tactic.Linarith.Oracle.FourierMotzkin
import Mathlib.Tactic.Linter.FindDeprecations
import Mathlib.Tactic.Matrix.Cert
import Mathlib.Tactic.ModCases
import Mathlib.Tactic.Simproc.IsIndecomposable
import Mathlib.Tactic.Widget.CommDiag
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import all Mathlib.Data.Seq.Defs
import all Mathlib.Data.Vector.Basic
import all Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.Unramified.Maximal
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauCeti.RepresentationTheory.Subrepresentation
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.LagrangianEigen
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Cases
import Mathlib.Tactic.CategoryTheory.Bicategory.Normalize
import Mathlib.Tactic.Clean
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
import Mathlib.Tactic.Echelon.Bareiss
import Mathlib.Tactic.Echelon.Rat
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.PNatToNat
import Mathlib.Tactic.Primality.Cert
import Mathlib.Tactic.Replace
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
import ImportGraph.Lean.List
import ImportGraph.Lean.PHashSet
import ImportGraph.Lean.Syntax
import ImportGraph.Util.Modules
import ImportGraph.WorkspaceModel.Summary.Cache
import Mathlib.Algebra.Algebra.Subalgebra.Rank
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Antidiag.Tendsto
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.GroupWithZero.Bounds
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Basic.Real.Embedding
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.ComposableArrows
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Products.Bifunctor
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Order.Fin.SuccAboveOrderIso
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Algebra.CharP.Unipotent
import TauCeti.Algebra.CubicDiscriminant
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.Algebra.Group.Submonoid.Membership
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Monoid.Unbundled.Pow
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Commutator
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Ring.TwoPowMulThreePow
import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Derivative
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.AddPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.PoleOrder
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Four
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Three
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsplitReduction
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
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.KernelWeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.QuadraticRelation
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
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.CategoryTheory.Action.Monoidal
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Linear.Yoneda
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Int.Progression
import TauCeti.Data.Int.Round
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Nat.Carry
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.ModEq
import TauCeti.Data.Nat.MulSucc
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Set.Prod
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.Two
import TauCeti.Data.ZMod.Units
import TauCeti.FieldTheory.AlgHom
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
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.FieldTheory.Kummer.Norm
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.PurelyInseparable.Embedding
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.FieldTheory.PurelyInseparable.PowerBasis
import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.RatFunc.FixedField
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.FieldTheory.Separable.FractionRing.Basic
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Comp
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.GroupTheory.Index.PrimaryComponent
import TauCeti.GroupTheory.Index.Quotient
import TauCeti.GroupTheory.Index.Three
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.Solvable
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Order
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Submodule
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.Nilpotent
import TauCeti.LinearAlgebra.Trace.Nondegenerate
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.DiscreteValuationRing
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.UnitFiltration.Map
import TauCeti.NumberTheory.LocalField.UnitFiltration.Unramified
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.NumberTheory.LocalField.Unramified.Reduction
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Padics.FreeModuleReduction
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.Order.Fin.Tuple
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Cyclic.Norm
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Comm
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import TauCeti.RepresentationTheory.Homological.ContCohomology.NatCardComparison
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Solvable
import TauCeti.RepresentationTheory.Homological.Resolution
import TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Projection
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Regular
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.DiscreteValuationRing.Norm
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Invertible
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.IntegralClosure.LinearSeparation
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.PurelyInseparable
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.IntegralClosure.TensorProduct
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.Monogenic
import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
import TauCeti.RingTheory.LocalRing.RamificationGroup.UnitFiltration
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.Multiplicity
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Expand
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.RingTheory.Norm.CharpolyRev
import TauCeti.RingTheory.Norm.Complex
import TauCeti.RingTheory.Norm.Equiv
import TauCeti.RingTheory.Norm.Filtration
import TauCeti.RingTheory.Norm.Henselian
import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.Polynomial.Wronskian
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.InverseFunction
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.Congruence
import TauCeti.RingTheory.SimpleModule.Subalgebra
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
import TauCeti.RingTheory.Unramified.AlgEquiv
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
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Group.DirectedIntersection
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Coinvariants.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.UniformRing
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.ValuativeRel.HasSum
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Separation.InvFunOn
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.NumberTheory.LocalField.Unramified.Cohomology

/-!
# The local involution at a Kolyvagin prime

Let `F/k` be a quadratic extension of nonarchimedean local fields, embedded in `kˢ` by `σ₀`, `E/k`
an elliptic curve and `p` a prime with `p ≠ ℓ`, the residue characteristic. Let `Φ ∈ G_k` be such
that `Φ²` fixes `σ₀(F)` and is a Frobenius element of `F`, that inertia of `F` acts trivially on
`E[p]`, and that `Φ` acts on `E[p]` as an involution which is neither `1` nor `−1`.

**Theorem** (`lagrangianInvolution_galoisConj`). The action of `Φ` on `V = H¹(F, E[p])`
(`galoisConj`) makes the unramified classes `U` a `LagrangianInvolution` for the local Tate
pairing.

At a Kolyvagin prime `ℓ` for an imaginary quadratic field `K`, with `k = ℚ_ℓ`, `F = K_λ` and `Φ` an
arithmetic Frobenius of `ℚ_ℓ`, these are the hypotheses that the sheet `CS-KOLYVAGIN-K1` §2 lists:
`λ = ℓO_K` is inert, `E` has good reduction at `ℓ`, and `Frob_ℓ` acts on `E[p]` with eigenvalues
`1` and `−1`.

## The argument

* *Inertia.* `σ ∈ G_F` lies in the inertia group of `F` as soon as its image in `G_k` lies in that
  of `k` (`mem_separableClosureInertiaSubgroup_of_absoluteGaloisGroupMap_mem`): the maximal
  unramified extension of `F` is generated over `F` by roots of `X^{q_F^f} − X`, and
  `q_F = q_k^{f(F/k)}`. As inertia of `k` is normal, conjugation by `Φ` preserves inertia of `F`,
  and `galoisConj` preserves `U` (`galoisConj_mem_unramified`).
* *Frobenius.* Let `g_F ∈ G_F` correspond to `Φ²`. It acts trivially on `E[p]`, so evaluation of
  cocycles at `g_F` is defined on cohomology (`evalH1`). Conjugation by `Φ` fixes `g_F`, so
  `ev(Φ c) = Φ ev(c)` (`evalH1_galoisConj`). Every `P ∈ E[p]` is the value at `g_F` of an
  unramified class, inflated from a cocycle of `G_F/I_F ≅ Ẑ`
  (`exists_mem_unramified_evalH1_eq`). So `Φ = δ` on `U` would force `Φ = δ` on `E[p]`.
* With the isometry `localTateWeilPairing_galoisConj`, `lagrangianInvolution_unramified` applies.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology IntermediateField ValuativeRel

section Evaluation

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Evaluation at an element acting trivially**: `H¹(G, M) → M`, `[c] ↦ c(g)`. It is well
defined since every coboundary `h ↦ h m − m` vanishes at `g`. -/
noncomputable def evalH1 (g : G) (hg : ∀ m : M, g • m = m) : H1 G M →+ M :=
  QuotientAddGroup.lift _ ((Pi.evalAddMonoidHom (fun _ : G => M) g).comp (Z1 G M).subtype)
    (by
      intro f hf
      rw [AddSubgroup.mem_addSubgroupOf] at hf
      obtain ⟨m, hm⟩ := hf
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        Pi.evalAddMonoidHom_apply, ← hm, d0_apply, hg, sub_self])

@[simp]
theorem evalH1_mk (g : G) (hg : ∀ m : M, g • m = m) (c : Z1 G M) :
    evalH1 g hg (c : H1 G M) = (c : G → M) g :=
  rfl

end Evaluation

section Inertia

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F]

/-- **Inertia of `F` is the preimage of inertia of `k`.** If `τ : kˢ → Fˢ` is onto and the image
of `σ ∈ G_F` in `G_k` lies in the inertia group of `k`, then `σ` lies in that of `F`. -/
theorem mem_separableClosureInertiaSubgroup_of_absoluteGaloisGroupMap_mem
    (τ : SeparableClosure k →ₐ[k] SeparableClosure F) (hτ : Function.Surjective τ)
    {σ : AbsoluteGaloisGroup F}
    (hσ : absoluteGaloisGroupMap τ σ ∈ separableClosureInertiaSubgroup k) :
    σ ∈ separableClosureInertiaSubgroup F := by
  rw [separableClosureInertiaSubgroup_eq_fixingSubgroup, IntermediateField.mem_fixingSubgroup_iff,
    maximalUnramifiedExtension_eq_adjoin]
  simp only [← AlgEquiv.smul_def, forall_mem_adjoin_smul_eq_self_iff, Set.mem_ofPred_eq]
  rintro y ⟨f, hf, hy⟩
  obtain ⟨x, rfl⟩ := hτ y
  have hx : x ^ Nat.card 𝓀[k] ^ (inertiaDegree k F * f) = x := by
    apply τ.injective
    rw [map_pow, pow_mul, ← natCard_residueField k F]
    exact hy
  have hmem : x ∈ maximalUnramifiedExtension k (SeparableClosure k) :=
    (maximalUnramifiedExtension_eq_adjoin k _).ge
      (subset_adjoin _ _ ⟨_, mul_ne_zero inertiaDegree_pos.ne' hf, hx⟩)
  rw [AlgEquiv.smul_def, ← absoluteGaloisGroupMap_commutes τ σ x,
    mem_separableClosureInertiaSubgroup_iff.1 hσ x hmem]

variable (σ₀ : F →ₐ[k] SeparableClosure k) [Normal k F]

/-- **Conjugation by `g ∈ G_k` preserves the inertia group of `F`.** -/
theorem conjAut_mem_separableClosureInertiaSubgroup (g : AbsoluteGaloisGroup k)
    {σ : AbsoluteGaloisGroup F} (hσ : σ ∈ separableClosureInertiaSubgroup F) :
    conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) g σ ∈
      separableClosureInertiaSubgroup F := by
  refine mem_separableClosureInertiaSubgroup_of_absoluteGaloisGroupMap_mem
    (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F) (sepEquiv k F σ₀).surjective ?_
  rw [absoluteGaloisGroupMap_sepEquiv, coe_conjAut]
  have hk : (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ σ : AbsoluteGaloisGroup k) ∈
      separableClosureInertiaSubgroup k := by
    rw [← absoluteGaloisGroupMap_sepEquiv]
    exact AlgHom.map_absoluteGaloisGroupMap_separableClosureInertiaSubgroup_le
      (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F) ⟨σ, hσ, rfl⟩
  simpa using (separableClosureInertiaSubgroup_normal k).conj_mem _ hk g⁻¹

end Inertia

section Frobenius

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F] (σ₀ : F →ₐ[k] SeparableClosure k) [Normal k F]
  (W : WeierstrassCurve k) (p : ℕ)

/-- **`G_k` preserves the unramified classes** in `H¹(F, E[p])`. -/
theorem galoisConj_mem_unramified (g : AbsoluteGaloisGroup k)
    {x : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)} (hx : x ∈ unramified (W⁄F) p) :
    galoisConj k F σ₀ W p g x ∈ unramified (W⁄F) p := by
  rw [mem_unramified, mem_unramifiedTorsionCohomology_iff] at hx ⊢
  exact ContinuousMonoidHom.explicitRes1_explicitMap1_eq_zero_of_map_le _ _ _ _
    (by rintro _ ⟨σ, hσ, rfl⟩; exact conjAut_mem_separableClosureInertiaSubgroup σ₀ g hσ) hx

/-- The element of `G_F` corresponding to `Φ²`, for `Φ²` fixing `σ₀(F)`. -/
noncomputable abbrev frobSq (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) : AbsoluteGaloisGroup F :=
  (absoluteGaloisGroupEquivFixingSubgroup k F σ₀).symm ⟨Φ * Φ, hΦN⟩

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] [Normal k F] in
theorem coe_frobSq (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) :
    (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ (frobSq σ₀ Φ hΦN) : AbsoluteGaloisGroup k) =
      Φ * Φ := by
  simp [frobSq]

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] [Normal k F] in
/-- `Φ²` acts trivially on `E(Fˢ)[p]` when `Φ` is an involution of `E(kˢ)[p]`. -/
theorem frobSq_smul (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup)
    (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P) (P : (W⁄F).TorsionCoeff p) :
    frobSq σ₀ Φ hΦN • P = P := by
  obtain ⟨Q, rfl⟩ := (torsionEquiv k F σ₀ W p).surjective P
  rw [← torsionEquiv_smul, Subgroup.smul_def, coe_frobSq, mul_smul, hΦ2]

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] in
/-- Conjugation by `Φ` fixes the element corresponding to `Φ²`. -/
theorem conjAut_frobSq (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) :
    conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) Φ
      (frobSq σ₀ Φ hΦN) = frobSq σ₀ Φ hΦN := by
  apply (absoluteGaloisGroupEquivFixingSubgroup k F σ₀).injective
  apply Subtype.ext
  rw [coe_conjAut, coe_frobSq]
  group

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] in
/-- **Evaluation at `Φ²` intertwines `galoisConj Φ` with the action of `Φ` on `E[p]`.** -/
theorem evalH1_galoisConj (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (x : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)) :
    evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2) (galoisConj k F σ₀ W p Φ x) =
      torsionEquiv k F σ₀ W p (Φ • (torsionEquiv k F σ₀ W p).symm
        (evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2) x)) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [galoisConj, conj1]
    rw [explicitMap1_mk, evalH1_mk, evalH1_mk, cocyclesMap1_apply, conjAut_frobSq]
    rfl

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeExtension k F]
  [Normal k F] in
/-- **Every point of `E[p]` is the value at `Φ²` of an unramified class**, when `Φ²` is a
Frobenius element of `F` and inertia acts trivially on `E[p]`. -/
theorem exists_mem_unramified_evalH1_eq (hp : 0 < p) (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (hFrob : (frobSq σ₀ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : (W⁄F).TorsionCoeff p, i • P = P)
    (P : (W⁄F).TorsionCoeff p) :
    ∃ u ∈ unramified (W⁄F) p,
      evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2) u = P := by
  have hP : P ∈ FixedPoints.addSubgroup (separableClosureInertiaSubgroup F)
      ((W⁄F).TorsionCoeff p) := fun i => hI i i.2 P
  have hfin : IsOfFinAddOrder (⟨P, hP⟩ : FixedPoints.addSubgroup _ _) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p, hp, Subtype.ext (AddSubgroup.torsionBy.nsmul P)⟩
  obtain ⟨f, hf⟩ := exists_apply_unramifiedQuotientFrobenius_eq_of_isOfFinAddOrder
    (K := F) (M := (W⁄F).TorsionCoeff p) (m := ⟨P, hP⟩) hfin
  refine ⟨explicitInfl1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)
    (separableClosureInertiaSubgroup F)
      (f : H1 (AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F)
        (FixedPoints.addSubgroup (separableClosureInertiaSubgroup F) ((W⁄F).TorsionCoeff p))),
    explicitInfl1_mem_unramifiedH1 (K := F) (M := (W⁄F).TorsionCoeff p) _, ?_⟩
  rw [explicitInfl1_mk, evalH1_mk, cocyclesMap1_apply]
  have hq : Subgroup.quotientMkContinuousMonoidHom (separableClosureInertiaSubgroup F)
      (frobSq σ₀ Φ hΦN) = unramifiedQuotientFrobenius F := hFrob
  rw [hq]
  exact congrArg Subtype.val hf

variable [Fact p.Prime]

/-- `galoisConj` as an `𝔽_p`-linear map. -/
noncomputable def galoisConjLin (g : AbsoluteGaloisGroup k) :
    H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p) →ₗ[ZMod p]
      H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p) :=
  (galoisConj k F σ₀ W p g).toZModLinearMap p

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] in
@[simp]
theorem galoisConjLin_apply (g : AbsoluteGaloisGroup k)
    (x : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)) :
    galoisConjLin σ₀ W p g x = galoisConj k F σ₀ W p g x :=
  rfl

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension k F] in
/-- **`Φ` is neither `1` nor `−1` on the unramified classes** when it is neither on `E[p]`. -/
theorem exists_galoisConj_ne_smul (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (hFrob : (frobSq σ₀ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : (W⁄F).TorsionCoeff p, i • P = P)
    (δ : ZMod p) (hΦne : ∃ P : W.TorsionCoeff p, Φ • P ≠ δ • P) :
    ∃ u ∈ unramified (W⁄F) p, galoisConjLin σ₀ W p Φ u ≠ δ • u := by
  obtain ⟨P, hP⟩ := hΦne
  set c := torsionEquiv k F σ₀ W p
  set ev := evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2)
  obtain ⟨u, hu, hev⟩ := exists_mem_unramified_evalH1_eq σ₀ W p (Fact.out : p.Prime).pos Φ hΦN
    hΦ2 hFrob hI (c P)
  refine ⟨u, hu, fun h => hP (c.injective ?_)⟩
  have h1 := evalH1_galoisConj σ₀ W p Φ hΦN hΦ2 u
  have h2 : ev (δ • u) = δ • ev u := (ev.toZModLinearMap p).map_smul δ u
  have h3 : c (δ • P) = δ • c P := (c.toAddMonoidHom.toZModLinearMap p).map_smul δ P
  rw [galoisConjLin_apply] at h
  change ev _ = c (Φ • c.symm (ev u)) at h1
  rw [h, h2, hev, AddEquiv.symm_apply_apply] at h1
  rw [h3, ← h1]

/-- **The local structure at a Kolyvagin prime.** Let `Φ ∈ G_k` have square a Frobenius element of
`F` fixing `σ₀(F)`, let inertia of `F` act trivially on `E[p]`, and let `Φ` act on `E[p]` as an
involution that is neither `1` nor `−1`. Then `Φ` makes the unramified classes of `H¹(F, E[p])` a
`LagrangianInvolution` for the local Tate pairing. -/
theorem lagrangianInvolution_galoisConj (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension F ℓ]
    [W.IsElliptic] (hℓp : ¬ ℓ ∣ p) (hp : IsUnit (p : k)) (hpF : IsUnit (p : F))
    (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup)
    (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (hFrob : (frobSq σ₀ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : (W⁄F).TorsionCoeff p, i • P = P)
    (hΦne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, Φ • P ≠ δ • P) :
    LagrangianInvolution (localPairing (W⁄F) p hpF) (galoisConjLin σ₀ W p Φ)
      (unramified (W⁄F) p) :=
  lagrangianInvolution_unramified (W⁄F) ℓ hℓp hpF _
    (fun c => galoisConj_galoisConj k F σ₀ W p hΦN c)
    (fun a b => localTateWeilPairing_galoisConj k F σ₀ W p hp hpF Φ a b)
    (fun _ hu => galoisConj_mem_unramified σ₀ W p Φ hu)
    (fun δ hδ => exists_galoisConj_ne_smul σ₀ W p Φ hΦN hΦ2 hFrob hI δ (hΦne δ hδ))

end Frobenius

end TauTrack.Kolyvagin
