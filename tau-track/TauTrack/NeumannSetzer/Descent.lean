/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TauTrack.IsogenyBSD.TwoIsogenyDescent
public import TauTrack.CongruentDescent.ShaDescent
public import TauTrack.S56.ShaTransfer
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant
import all Aesop.RuleTac.GoalDiff
import all Init.Data.Function
import all Init.Grind.Ring.CommSolver
import all Init.Prelude
import all Lean.Meta.Sym.Arith.Poly
import all Mathlib.Algebra.AddConstMap.Basic
import all Mathlib.Algebra.Algebra.Hom
import all Mathlib.Algebra.Algebra.NonUnitalHom
import all Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import all Mathlib.Algebra.FiniteSupport.Basic
import all Mathlib.Algebra.Group.Action.Defs
import all Mathlib.Algebra.Group.Action.Equidecomp
import all Mathlib.Algebra.Group.Hom.CompTypeclasses
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Algebra.GroupWithZero.Hom
import all Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import all Mathlib.Algebra.Homology.HomologicalComplex
import all Mathlib.Algebra.Homology.Homotopy
import all Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import all Mathlib.Algebra.Homology.ShortComplex.Basic
import all Mathlib.Algebra.Homology.ShortComplex.Homology
import all Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import all Mathlib.Algebra.Homology.ShortComplex.Preadditive
import all Mathlib.Algebra.Homology.ShortComplex.RightHomology
import all Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import all Mathlib.Algebra.Lie.Basic
import all Mathlib.Algebra.LieRinehartAlgebra.Defs
import all Mathlib.Algebra.Module.LinearMap.Defs
import all Mathlib.Algebra.Module.LinearMap.FiniteRange
import all Mathlib.Algebra.Module.Submodule.Invariant
import all Mathlib.Algebra.Order.Hom.Monoid
import all Mathlib.Algebra.Order.Hom.MonoidWithZero
import all Mathlib.Algebra.Order.Hom.Ring
import all Mathlib.Algebra.Order.Module.PositiveLinearMap
import all Mathlib.Algebra.Polynomial.Degree.Defs
import all Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import all Mathlib.Algebra.Polynomial.Eval.Defs
import all Mathlib.Algebra.Polynomial.Laurent
import all Mathlib.Algebra.Polynomial.Module.Basic
import all Mathlib.Algebra.Polynomial.Monic
import all Mathlib.Algebra.Quandle
import all Mathlib.Algebra.Ring.CentroidHom
import all Mathlib.Algebra.Ring.CompTypeclasses
import all Mathlib.Algebra.Ring.Hom.Defs
import all Mathlib.Algebra.Ring.Periodic
import all Mathlib.Algebra.Star.MonoidHom
import all Mathlib.Algebra.Star.StarAlgHom
import all Mathlib.Algebra.Star.StarRingHom
import all Mathlib.Algebra.Vertex.HVertexOperator
import all Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import all Mathlib.AlgebraicGeometry.Birational.Composition
import all Mathlib.AlgebraicGeometry.Geometrically.Connected
import all Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import all Mathlib.AlgebraicGeometry.Morphisms.Basic
import all Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import all Mathlib.AlgebraicGeometry.Morphisms.Flat
import all Mathlib.AlgebraicGeometry.Morphisms.Immersion
import all Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import all Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import all Mathlib.AlgebraicGeometry.OpenImmersion
import all Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import all Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import all Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import all Mathlib.AlgebraicTopology.SimplexCategory.Defs
import all Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism
import all Mathlib.Analysis.Analytic.Composition
import all Mathlib.Analysis.Calculus.Conformal.NormedSpace
import all Mathlib.Analysis.Calculus.ContDiff.Comp
import all Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import all Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
import all Mathlib.Analysis.Calculus.Deriv.Comp
import all Mathlib.Analysis.Calculus.DiffContOnCl
import all Mathlib.Analysis.Calculus.FDeriv.Comp
import all Mathlib.Analysis.Convex.Function
import all Mathlib.Analysis.Distribution.TemperateGrowth
import all Mathlib.Analysis.InnerProductSpace.Orthonormal
import all Mathlib.Analysis.InnerProductSpace.Subspace
import all Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import all Mathlib.Analysis.LocallyConvex.WithSeminorms
import all Mathlib.Analysis.Normed.Affine.Isometry
import all Mathlib.Analysis.Normed.Field.WithAbs
import all Mathlib.Analysis.Normed.Group.Hom
import all Mathlib.Analysis.Normed.Group.Seminorm
import all Mathlib.Analysis.Normed.Module.ContinuousInverse
import all Mathlib.Analysis.Normed.Module.Seminorm.Basic
import all Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import all Mathlib.Analysis.Normed.Operator.Conformal
import all Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import all Mathlib.Analysis.Normed.Operator.LinearIsometry
import all Mathlib.Basic.Rel
import all Mathlib.CategoryTheory.Action.Basic
import all Mathlib.CategoryTheory.Adjunction.Basic
import all Mathlib.CategoryTheory.Adjunction.Reflective
import all Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import all Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import all Mathlib.CategoryTheory.Bicategory.Free
import all Mathlib.CategoryTheory.Bicategory.Functor.Lax
import all Mathlib.CategoryTheory.Bicategory.Functor.Oplax
import all Mathlib.CategoryTheory.Bicategory.Functor.Prelax
import all Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import all Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import all Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import all Mathlib.CategoryTheory.Bicategory.Span.Basic
import all Mathlib.CategoryTheory.Category.Basic
import all Mathlib.CategoryTheory.Category.Bipointed
import all Mathlib.CategoryTheory.Category.Pairwise
import all Mathlib.CategoryTheory.Category.Pointed
import all Mathlib.CategoryTheory.DifferentialObject
import all Mathlib.CategoryTheory.Endofunctor.Algebra
import all Mathlib.CategoryTheory.Enriched.Basic
import all Mathlib.CategoryTheory.EpiMono
import all Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import all Mathlib.CategoryTheory.FiberedCategory.Cartesian
import all Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import all Mathlib.CategoryTheory.FiberedCategory.Fibered
import all Mathlib.CategoryTheory.FiberedCategory.HomLift
import all Mathlib.CategoryTheory.Functor.Basic
import all Mathlib.CategoryTheory.Functor.Flat
import all Mathlib.CategoryTheory.Functor.FullyFaithful
import all Mathlib.CategoryTheory.Functor.FunctorHom
import all Mathlib.CategoryTheory.Galois.Prorepresentability
import all Mathlib.CategoryTheory.Grothendieck
import all Mathlib.CategoryTheory.Join.Basic
import all Mathlib.CategoryTheory.Limits.Fubini
import all Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import all Mathlib.CategoryTheory.Limits.Shapes.Images
import all Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import all Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform
import all Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import all Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import all Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import all Mathlib.CategoryTheory.Linear.Basic
import all Mathlib.CategoryTheory.Localization.CalculusOfFractions
import all Mathlib.CategoryTheory.Localization.Composition
import all Mathlib.CategoryTheory.Localization.Construction
import all Mathlib.CategoryTheory.Localization.LocalizerMorphism
import all Mathlib.CategoryTheory.Localization.Resolution
import all Mathlib.CategoryTheory.Localization.SmallHom
import all Mathlib.CategoryTheory.Localization.SmallShiftedHom
import all Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
import all Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
import all Mathlib.CategoryTheory.Monad.Algebra
import all Mathlib.CategoryTheory.Monoidal.Bimod
import all Mathlib.CategoryTheory.Monoidal.Closed.Basic
import all Mathlib.CategoryTheory.Monoidal.Comon_
import all Mathlib.CategoryTheory.Monoidal.Free.Basic
import all Mathlib.CategoryTheory.Monoidal.Functor
import all Mathlib.CategoryTheory.Monoidal.Mod
import all Mathlib.CategoryTheory.Monoidal.Mon
import all Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import all Mathlib.CategoryTheory.Monoidal.Ring
import all Mathlib.CategoryTheory.MorphismProperty.Comma
import all Mathlib.CategoryTheory.MorphismProperty.Factorization
import all Mathlib.CategoryTheory.MorphismProperty.Local
import all Mathlib.CategoryTheory.MorphismProperty.LocalClosure
import all Mathlib.CategoryTheory.Preadditive.FreydCategory.Homotopy
import all Mathlib.CategoryTheory.Preadditive.Mat
import all Mathlib.CategoryTheory.Presentable.ColimitPresentation
import all Mathlib.CategoryTheory.Profunctor.Comp
import all Mathlib.CategoryTheory.Quotient
import all Mathlib.CategoryTheory.Shift.CommShift
import all Mathlib.CategoryTheory.Shift.ShiftedHom
import all Mathlib.CategoryTheory.Shift.SingleFunctors
import all Mathlib.CategoryTheory.Sigma.Basic
import all Mathlib.CategoryTheory.Sites.CoverPreserving
import all Mathlib.CategoryTheory.Sites.Hypercover.One
import all Mathlib.CategoryTheory.Sites.Hypercover.Zero
import all Mathlib.CategoryTheory.SmallRepresentatives
import all Mathlib.CategoryTheory.Square
import all Mathlib.CategoryTheory.Triangulated.Adjunction
import all Mathlib.CategoryTheory.Triangulated.Basic
import all Mathlib.CategoryTheory.Types.Basic
import all Mathlib.CategoryTheory.WithTerminal.Basic
import all Mathlib.Combinatorics.Additive.FreimanHom
import all Mathlib.Combinatorics.Quiver.Covering
import all Mathlib.Combinatorics.Quiver.Path
import all Mathlib.Combinatorics.Quiver.Prefunctor
import all Mathlib.Combinatorics.Quiver.ReflQuiver
import all Mathlib.Combinatorics.SimpleGraph.Copy
import all Mathlib.Combinatorics.SimpleGraph.Finite
import all Mathlib.Combinatorics.SimpleGraph.Maps
import all Mathlib.Combinatorics.SimpleGraph.Subgraph
import all Mathlib.Computability.Partrec
import all Mathlib.Computability.PartrecBasis
import all Mathlib.Computability.PartrecCode
import all Mathlib.Computability.Primrec.Basic
import all Mathlib.Computability.Primrec.List
import all Mathlib.Computability.RecursiveIn
import all Mathlib.Computability.RegularExpressions
import all Mathlib.Computability.TuringMachine.Config
import all Mathlib.Computability.TuringMachine.ToPartrec
import all Mathlib.Control.Traversable.Basic
import all Mathlib.Data.Finsupp.Weight
import all Mathlib.Data.Matrix.Composition
import all Mathlib.Data.Nat.DvdSequence
import all Mathlib.Data.PFun
import all Mathlib.Data.PFunctor.Multivariate.Basic
import all Mathlib.Data.PFunctor.Univariate.Basic
import all Mathlib.Data.QPF.Univariate.Basic
import all Mathlib.Data.Set.Function
import all Mathlib.Data.TypeVec
import all Mathlib.Dynamics.Ergodic.MeasurePreserving
import all Mathlib.Dynamics.FixedPoints.Basic
import all Mathlib.Dynamics.FixedPoints.Support
import all Mathlib.Dynamics.Flow
import all Mathlib.Dynamics.PeriodicPts.Defs
import all Mathlib.Geometry.Convex.ConvexSpace.AffineMap
import all Mathlib.Geometry.Convex.ConvexSpace.Defs
import all Mathlib.Geometry.Diffeology.Basic
import all Mathlib.Geometry.Manifold.ChartedSpace
import all Mathlib.Geometry.Manifold.ContMDiff.Basic
import all Mathlib.Geometry.Manifold.ContMDiffMap
import all Mathlib.Geometry.Manifold.ImmersionDiff
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalInvariantProperties
import all Mathlib.Geometry.Manifold.MFDeriv.Basic
import all Mathlib.Geometry.Manifold.StructureGroupoid
import all Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import all Mathlib.Geometry.RingedSpace.OpenImmersion
import all Mathlib.Geometry.RingedSpace.PresheafedSpace
import all Mathlib.Geometry.RingedSpace.Stalks
import all Mathlib.GroupTheory.FreeGroup.Basic
import all Mathlib.GroupTheory.GroupAction.Hom
import all Mathlib.LinearAlgebra.AffineSpace.AffineMap
import all Mathlib.LinearAlgebra.BilinearForm.Hom
import all Mathlib.LinearAlgebra.BilinearForm.Isometry
import all Mathlib.LinearAlgebra.LinearIndependent.Defs
import all Mathlib.LinearAlgebra.LinearPMap
import all Mathlib.LinearAlgebra.Matrix.Block
import all Mathlib.LinearAlgebra.QuadraticForm.Basic
import all Mathlib.LinearAlgebra.QuadraticForm.Isometry
import all Mathlib.LinearAlgebra.RootSystem.Hom
import all Mathlib.LinearAlgebra.SesquilinearForm.Basic
import all Mathlib.Logic.Function.Basic
import all Mathlib.Logic.Function.CompTypeclasses
import all Mathlib.Logic.Function.Conjugate
import all Mathlib.Logic.Function.Defs
import all Mathlib.MeasureTheory.Function.AEEqFun
import all Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all Mathlib.MeasureTheory.Function.SimpleFunc
import all Mathlib.MeasureTheory.Function.UnifTight
import all Mathlib.MeasureTheory.Function.UniformIntegrable
import all Mathlib.MeasureTheory.MeasurableSpace.Defs
import all Mathlib.MeasureTheory.MeasurableSpace.Embedding
import all Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import all Mathlib.ModelTheory.Basic
import all Mathlib.ModelTheory.Definability
import all Mathlib.ModelTheory.ElementaryMaps
import all Mathlib.ModelTheory.LanguageMap
import all Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import all Mathlib.NumberTheory.EllipticDivisibilitySequence
import all Mathlib.NumberTheory.MulChar.Basic
import all Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import all Mathlib.Order.Booleanisation
import all Mathlib.Order.Filter.EventuallyConst
import all Mathlib.Order.Filter.IsBounded
import all Mathlib.Order.Filter.Tendsto
import all Mathlib.Order.Filter.TendstoCofinite
import all Mathlib.Order.Heyting.Hom
import all Mathlib.Order.Hom.Basic
import all Mathlib.Order.Hom.Bounded
import all Mathlib.Order.Hom.BoundedLattice
import all Mathlib.Order.Hom.CompleteLattice
import all Mathlib.Order.Hom.Lattice
import all Mathlib.Order.IsNormal
import all Mathlib.Order.Monotone.Defs
import all Mathlib.Order.OmegaCompletePartialOrder
import all Mathlib.Order.OrdContinuous
import all Mathlib.Order.RelIso.Basic
import all Mathlib.Order.ScottContinuity
import all Mathlib.Order.SupIndep
import all Mathlib.Probability.HasLaw
import all Mathlib.Probability.IdentDistrib
import all Mathlib.Probability.Independence.Basic
import all Mathlib.Probability.Independence.Conditional
import all Mathlib.Probability.Independence.Kernel.IndepFun
import all Mathlib.Probability.Kernel.Composition.Comp
import all Mathlib.Probability.Kernel.Composition.IntegralCompProd
import all Mathlib.Probability.Kernel.Composition.MeasureComp
import all Mathlib.Probability.Kernel.Invariance
import all Mathlib.Probability.Process.Adapted
import all Mathlib.Probability.Process.LimitProcess
import all Mathlib.RepresentationTheory.Continuous.Basic
import all Mathlib.RepresentationTheory.Intertwining
import all Mathlib.RingTheory.AlgebraicIndependent.Defs
import all Mathlib.RingTheory.Bialgebra.Hom
import all Mathlib.RingTheory.Coalgebra.Hom
import all Mathlib.RingTheory.DividedPowers.DPMorphism
import all Mathlib.RingTheory.EssentialFiniteness
import all Mathlib.RingTheory.Etale.Basic
import all Mathlib.RingTheory.Etale.Locus
import all Mathlib.RingTheory.Extension.Basic
import all Mathlib.RingTheory.Extension.Generators
import all Mathlib.RingTheory.Extension.Presentation.Basic
import all Mathlib.RingTheory.Extension.Presentation.Submersive
import all Mathlib.RingTheory.FinitePresentation
import all Mathlib.RingTheory.FiniteType
import all Mathlib.RingTheory.Finiteness.Basic
import all Mathlib.RingTheory.GradedAlgebra.AlgHom
import all Mathlib.RingTheory.GradedAlgebra.RingHom
import all Mathlib.RingTheory.IsTensorProduct
import all Mathlib.RingTheory.MvPolynomial.MonomialOrder
import all Mathlib.RingTheory.MvPowerSeries.Substitution
import all Mathlib.RingTheory.Polynomial.SeparableDegree
import all Mathlib.RingTheory.PolynomialLaw.Basic
import all Mathlib.RingTheory.PowerSeries.Substitution
import all Mathlib.RingTheory.RingHom.EssFiniteType
import all Mathlib.RingTheory.RingHom.Flat
import all Mathlib.RingTheory.RingHom.OpenImmersion
import all Mathlib.RingTheory.RingHom.PurelyInseparable
import all Mathlib.RingTheory.RingHom.QuasiFinite
import all Mathlib.RingTheory.RingHom.Smooth
import all Mathlib.RingTheory.RingHom.StandardSmooth
import all Mathlib.RingTheory.RingHom.Unramified
import all Mathlib.RingTheory.Smooth.Basic
import all Mathlib.RingTheory.SurjectiveOnStalks
import all Mathlib.RingTheory.Unramified.Basic
import all Mathlib.RingTheory.Unramified.Locus
import all Mathlib.RingTheory.Valuation.Extension
import all Mathlib.RingTheory.WittVector.IsPoly
import all Mathlib.SetTheory.Ordinal.FundamentalSequence
import all Mathlib.Tactic.CategoryTheory.Coherence
import all Mathlib.Tactic.CategoryTheory.Coherence.Datatypes
import all Mathlib.Tactic.ComputeAsymptotics.Multiseries.Corecursion
import all Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import all Mathlib.Tactic.FunProp.FunctionData
import all Mathlib.Tactic.FunProp.Theorems
import all Mathlib.Topology.Algebra.Algebra
import all Mathlib.Topology.Algebra.ContinuousAffineMap
import all Mathlib.Topology.Algebra.ContinuousMonoidHom
import all Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import all Mathlib.Topology.Algebra.Ring.Basic
import all Mathlib.Topology.Bornology.Hom
import all Mathlib.Topology.Category.TopPair
import all Mathlib.Topology.Continuous
import all Mathlib.Topology.ContinuousMap.Basic
import all Mathlib.Topology.ContinuousMap.Bounded.Basic
import all Mathlib.Topology.ContinuousMap.CocompactMap
import all Mathlib.Topology.ContinuousMap.CompactlySupported
import all Mathlib.Topology.ContinuousMap.ContinuousMapZero
import all Mathlib.Topology.ContinuousMap.ZeroAtInfty
import all Mathlib.Topology.ContinuousOn
import all Mathlib.Topology.Convenient.ContinuousMapGeneratedBy
import all Mathlib.Topology.DiscreteQuotient
import all Mathlib.Topology.EMetricSpace.Lipschitz
import all Mathlib.Topology.Hom.Open
import all Mathlib.Topology.Homeomorph.Defs
import all Mathlib.Topology.Homotopy.Basic
import all Mathlib.Topology.Homotopy.TopCat.Basic
import all Mathlib.Topology.Inseparable
import all Mathlib.Topology.IsLocalHomeomorph
import all Mathlib.Topology.LocallyConstant.Basic
import all Mathlib.Topology.Maps.Basic
import all Mathlib.Topology.Maps.OpenQuotient
import all Mathlib.Topology.Maps.Proper.Basic
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Topology.MetricSpace.Dilation
import all Mathlib.Topology.MetricSpace.Holder
import all Mathlib.Topology.MetricSpace.HolderNorm
import all Mathlib.Topology.MetricSpace.Isometry
import all Mathlib.Topology.Order.Hom.Basic
import all Mathlib.Topology.Order.Hom.Esakia
import all Mathlib.Topology.Semicontinuity.Defs
import all Mathlib.Topology.Sheaves.Presheaf
import all Mathlib.Topology.Sheaves.Stalks
import all Mathlib.Topology.Spectral.Hom
import all Mathlib.Topology.UniformSpace.Basic
import all Mathlib.Topology.UniformSpace.Defs
import all Mathlib.Topology.UniformSpace.Equicontinuity
import all Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import all Mathlib.Topology.UniformSpace.UniformConvergence
import all Mathlib.Topology.UniformSpace.UniformEmbedding
import all Plausible.Functions
import all TauCeti.Algebra.Module.ProjectiveCover.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Ratio
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FunctionField
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import all TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import all TauCeti.Analysis.Complex.RiemannSurface.Degree
import all TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
import all TauCeti.Analysis.PositiveDefinite.Pullback
import all TauCeti.CategoryTheory.Exact.Functor
import all TauCeti.Data.Multiset.Rel
import all TauCeti.FieldTheory.Frobenius.PIndependent
import all TauCeti.FieldTheory.FunctionField.Divisor.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.HodgeForm
import all TauCeti.Geometry.Hodge.Morphism
import all TauCeti.Geometry.Manifold.LocallyFlat.Basic
import all TauCeti.Geometry.Manifold.RegularValue
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import all TauCeti.LinearAlgebra.Complex.LinearPart
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.Graded.LinearMap
import all TauCeti.LinearAlgebra.QuadraticForm.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.PosDef
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
import all TauCeti.NumberTheory.HeckeRing.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Hom
import all TauCeti.Order.Filter.ZeroAndBoundedAtFilter
import all TauCeti.RingTheory.FormalGroup.Hom.Basic
import all TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import all TauCeti.RingTheory.LambdaRing.Basic
import all TauCeti.Topology.Algebra.Group.FiniteQuotients
import all TauCeti.Topology.Circle.Degree
import all TauCeti.Topology.EMetricSpace.Lipschitz
import all TauCeti.Topology.MetricSpace.Antilipschitz
import all TauTrack.BSDBridge.Statements
import all TauTrack.IsogenyBSD.TwoIsogenyDescent
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S51.ProductPicard
import all TauTrack.S54.Gauss32

/-!
# The Neumann–Setzer elliptic curve family `N = u² + 64`: uniform arithmetic, 2-descent, torsion, Tamagawa

For any integer `k` with `u = 4k + 1` and prime `N = u² + 64` (including `73, 89, 113, 233` at
`k = −1, 1, −2, 3`), this module proves uniformly in the symbolic parameter `k`:

1. **Minimal models and 2-isogeny**:
   * `nsCurve1 k := [1, k, 0, 4, 4k + 1]` (`nsE1 k`), with `Δ = −N²`, `c₄ = u² − 192`;
   * `nsCurve2 k := [1, k, 0, −1, 0]` (`nsE2 k`), with `Δ = N`, `c₄ = u² + 48`;
   * `IsCoprime c₄ Δ` and `IsGlobalMinimal ℤ` for both curves;
   * `isogeny_ns k hN_eq : Isogeny (nsE1 k).toAffine (nsE2 k).toAffine` of degree `2`, pullback
     differential `2 • ω₁`, and `realKummerRatio = 1`.
2. **Uniform 2-descent**:
   * `card_selmerGroup_dual_isogeny_ns_le`: `#Sel_{φ̂}(nsE2 k) ≤ 2` (`S₁ = {1, N}` on `E_{−2u, N}`);
   * `sha_torsionBy_two_nsE1`, `sha_torsionBy_two_nsE2`: **`Ш(nsE1 k)[2] = ⊥`** and
     **`Ш(nsE2 k)[2] = ⊥`** unconditionally for every Neumann–Setzer prime `N = u² + 64`.
3. **Uniform torsion, `a₂`, and Tamagawa numbers**:
   * `card_point_nsCurve1_zmod2_dvd_four`, `card_point_nsCurve2_zmod2_dvd_four`,
     `frobeniusTrace_nsCurve1_two_ne_three`;
   * `card_torsion_nsE1`, `card_torsion_nsE2`: **`#E(ℚ)_tors = 2`** for both curves;
   * `exists_nsCurve1_split_I2_node`, `tamagawaProduct_nsE1` (`= 2`), `tamagawaProduct_nsE2` (`= 1`).
4. **Unimodular integral identifications** matching `73a1/73a2`, `89b1/89b2`, `113a1/113a2`,
   `233a1/233a2`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain
open TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauTrack.IsogenyBSD TauTrack.CongruentDescent

namespace TauTrack.NeumannSetzer

/-! ### 1. Curves, discriminants, minimality, and basic arithmetic of `N = (4k + 1)² + 64` -/

/-- The Neumann–Setzer parameter `u = 4k + 1`. -/
abbrev nsU (k : ℤ) : ℤ := 4 * k + 1

/-- The optimal Neumann–Setzer integral model `W₁(k) = [1, k, 0, 4, 4k + 1]` (`Δ = −N²`). -/
abbrev nsCurve1 (k : ℤ) : WeierstrassCurve ℤ := ⟨1, k, 0, 4, 4 * k + 1⟩

/-- The 2-isogenous Neumann–Setzer integral model `W₂(k) = [1, k, 0, −1, 0]` (`Δ = N`). -/
abbrev nsCurve2 (k : ℤ) : WeierstrassCurve ℤ := ⟨1, k, 0, -1, 0⟩

/-- Rational model of `W₁(k)`. -/
noncomputable abbrev nsE1 (k : ℤ) : WeierstrassCurve ℚ := (nsCurve1 k).baseChange ℚ

/-- Rational model of `W₂(k)`. -/
noncomputable abbrev nsE2 (k : ℤ) : WeierstrassCurve ℚ := (nsCurve2 k).baseChange ℚ

theorem Δ_nsCurve1_poly (k : ℤ) : (nsCurve1 k).Δ = -((4 * k + 1) ^ 2 + 64) ^ 2 := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

theorem Δ_nsCurve2_poly (k : ℤ) : (nsCurve2 k).Δ = (4 * k + 1) ^ 2 + 64 := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

theorem c₄_nsCurve1_poly (k : ℤ) : (nsCurve1 k).c₄ = (4 * k + 1) ^ 2 - 192 := by
  simp only [c₄, b₂, b₄]
  ring

theorem c₄_nsCurve2_poly (k : ℤ) : (nsCurve2 k).c₄ = (4 * k + 1) ^ 2 + 48 := by
  simp only [c₄, b₂, b₄]
  ring

theorem Δ_nsCurve1 {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (nsCurve1 k).Δ = -((N : ℤ) ^ 2) := by
  rw [Δ_nsCurve1_poly, hN_eq]

theorem Δ_nsCurve2 {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (nsCurve2 k).Δ = (N : ℤ) := by
  rw [Δ_nsCurve2_poly, hN_eq]

theorem ns_mod_eight {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    N % 8 = 1 := by
  have h1 : (N : ℤ) % 8 = 1 := by
    have : (4 * k + 1) ^ 2 + 64 = 8 * (2 * k ^ 2 + k + 8) + 1 := by ring
    rw [hN_eq, this]
    omega
  omega

theorem ns_ne_two {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    N ≠ 2 := by
  have := ns_mod_eight hN_eq
  omega

theorem ns_pos {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    0 < N := by
  have : 64 ≤ (N : ℤ) := by nlinarith
  omega

theorem isElliptic_nsE1 (k : ℤ) : (nsE1 k).IsElliptic :=
  LargeImage.isElliptic_Q (nsCurve1 k) (by
    rw [Δ_nsCurve1_poly]
    have hpos : (0 : ℤ) < (4 * k + 1) ^ 2 + 64 := by positivity
    nlinarith)

theorem isElliptic_nsE2 (k : ℤ) : (nsE2 k).IsElliptic :=
  LargeImage.isElliptic_Q (nsCurve2 k) (by rw [Δ_nsCurve2_poly]; nlinarith)

attribute [local instance] isElliptic_nsE1 isElliptic_nsE2

theorem isCoprime_two_ns {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    IsCoprime (2 : ℤ) (N : ℤ) := by
  have hodd : (N : ℤ) % 2 = 1 := by have := ns_mod_eight hN_eq; omega
  exact ⟨-((N : ℤ) / 2), 1, by omega⟩

theorem isCoprime_c₄_Δ_nsCurve1 {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    IsCoprime (nsCurve1 k).c₄ (nsCurve1 k).Δ := by
  rw [c₄_nsCurve1_poly, Δ_nsCurve1 hN_eq]
  have hc4 : (4 * k + 1) ^ 2 - 192 = (N : ℤ) - 2 ^ 8 := by linarith
  rw [hc4]
  have h2N : IsCoprime ((2 : ℤ) ^ 8) (N : ℤ) := (isCoprime_two_ns hN_eq).pow_left
  have hsub : IsCoprime ((N : ℤ) - (2 : ℤ) ^ 8) (N : ℤ) := by
    obtain ⟨a, b, hab⟩ := h2N
    exact ⟨-a, a + b, by linear_combination hab⟩
  exact hsub.pow_right.neg_right

theorem isCoprime_c₄_Δ_nsCurve2 {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    IsCoprime (nsCurve2 k).c₄ (nsCurve2 k).Δ := by
  rw [c₄_nsCurve2_poly, Δ_nsCurve2 hN_eq]
  have hc4 : (4 * k + 1) ^ 2 + 48 = (N : ℤ) - 2 ^ 4 := by linarith
  rw [hc4]
  have h2N : IsCoprime ((2 : ℤ) ^ 4) (N : ℤ) := (isCoprime_two_ns hN_eq).pow_left
  obtain ⟨a, b, hab⟩ := h2N
  exact ⟨-a, a + b, by linear_combination hab⟩

theorem isGlobalMinimal_nsE1 {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (nsE1 k).IsGlobalMinimal ℤ :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) (nsCurve1 k)
    (isCoprime_c₄_Δ_nsCurve1 hN_eq).symm

theorem isGlobalMinimal_nsE2 {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (nsE2 k).IsGlobalMinimal ℤ :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) (nsCurve2 k)
    (isCoprime_c₄_Δ_nsCurve2 hN_eq).symm

/-! ### 2. The uniform 2-isogeny `nsE1 k → nsE2 k` -/

/-- Variable change `nsE1 k → E_{-2u, N}` moving `T₀ = (−u/4, u/8)` to `(0, 0)`. -/
noncomputable def vc_nsE1_to_short (k : ℤ) : VariableChange ℚ :=
  toTwoTorsionVarChange (nsE1 k) (Units.mk0 (1 / 2) (by norm_num))
    (-(nsU k : ℚ) / 4) ((nsU k : ℚ) / 8)

/-- Variable change `twoIsogenyTarget (−2u) N → nsE2 k`. -/
def vc_short_to_nsE2 : VariableChange ℚ :=
  ⟨Units.mk0 4 (by norm_num), 0, 2, 0⟩

theorem vc_nsE1_to_short_smul {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    vc_nsE1_to_short k • nsE1 k = twoTorsionCurveQ (-2 * nsU k) (N : ℤ) := by
  have hNQ : ((N : ℤ) : ℚ) = (4 * (k : ℚ) + 1) ^ 2 + 64 := by exact_mod_cast hN_eq
  refine toTwoTorsionVarChange_smul_eq (nsE1 k) _ ?_ ?_ ?_ ?_
  · rw [Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_one,
      map_add, map_mul, map_ofNat, eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one]
    ring
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_one]
    ring
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.b₂,
      map_one, eq_intCast, Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one,
      Units.val_mk0]
    ring
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, map_zero, map_one, map_ofNat, eq_intCast, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one, Units.val_mk0]
    rw [hNQ]
    ring

theorem vc_short_to_nsE2_smul {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    vc_short_to_nsE2 • twoIsogenyTarget (-2 * nsU k) (N : ℤ) = nsE2 k := by
  have hNQ : ((N : ℤ) : ℚ) = (4 * (k : ℚ) + 1) ^ 2 + 64 := by exact_mod_cast hN_eq
  ext <;> simp only [vc_short_to_nsE2, twoIsogenyTarget, twoTorsionCurveQ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_zero, map_one, map_neg, eq_intCast, Int.cast_ofNat,
    Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one]
  · ring
  · ring
  · ring
  · rw [hNQ]; ring
  · ring

theorem ns_short_disc {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (-2 * nsU k) ^ 2 - 4 * (N : ℤ) = -256 := by
  rw [hN_eq]; ring

theorem ns_short_b_ne_zero {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (N : ℤ) ≠ 0 := by
  have := ns_pos hN_eq; omega

theorem ns_dual_short_disc {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (nsU k) ^ 2 - 4 * (-16 : ℤ) = (N : ℤ) := by
  rw [hN_eq]; ring

theorem twoIsogenyTarget_ns_dual {k : ℤ} {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    twoIsogenyTarget (nsU k) (-16) = twoTorsionCurveQ (-2 * nsU k) (N : ℤ) := by
  simp only [twoIsogenyTarget, ns_dual_short_disc hN_eq]

noncomputable def nsConjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    Isogeny E₁.toAffine E₂.toAffine :=
  letI := isElliptic_twoTorsionCurveQ hb hd
  letI := isElliptic_twoIsogenyTarget hb hd
  (variableChangeIsogeny C₂ (congrArg WeierstrassCurve.toAffine h₂)).comp
    ((twoIsogeny a b hb hd).comp
      (variableChangeIsogeny C₁ (congrArg WeierstrassCurve.toAffine h₁)))

private theorem degree_nsConjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    (nsConjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂).degree = 2 := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  rw [nsConjugatedTwoIsogeny, Isogeny.degree_comp, Isogeny.degree_comp,
    Isogeny.degree_variableChangeIsogeny, Isogeny.degree_variableChangeIsogeny,
    degree_twoIsogeny, one_mul, mul_one]

private theorem pullbackDifferential_nsConjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    (nsConjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂).pullbackDifferential
        (invariantDifferential E₂.toAffine) =
      ((C₁.u : ℚ) * (C₂.u : ℚ)) • invariantDifferential E₁.toAffine := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  rw [nsConjugatedTwoIsogeny, Isogeny.pullbackDifferential_comp, Isogeny.pullbackDifferential_comp,
    LinearMap.comp_apply, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential,
    map_smul, pullbackDifferential_twoIsogeny a b hb hd, one_smul, map_smul,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential, smul_smul, mul_comm]

private theorem card_selmerGroup_dual_nsConjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    Nat.card ((nsConjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂).dual.selmerGroup τ) =
      Nat.card ((twoIsogeny a b hb hd).dual.selmerGroup τ) := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  have h₁A : C₁ • E₁.toAffine = (twoTorsionCurveQ a b).toAffine :=
    congrArg WeierstrassCurve.toAffine h₁
  have h₂A : C₂ • (twoIsogenyTarget a b).toAffine = E₂.toAffine :=
    congrArg WeierstrassCurve.toAffine h₂
  have h₂' : C₂⁻¹ • E₂.toAffine = (twoIsogenyTarget a b).toAffine := by
    rw [← h₂A, inv_smul_smul]
  have hcomm : (twoIsogeny a b hb hd).comp (variableChangeIsogeny C₁ h₁A) =
      (variableChangeIsogeny C₂⁻¹ h₂').comp (nsConjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂) := by
    rw [nsConjugatedTwoIsogeny, ← Isogeny.comp_assoc,
      variableChangeIsogeny_inv_comp C₂ h₂A h₂', Isogeny.id_comp]
  exact card_selmerGroup_dual_congr_of_variableChange (nsConjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂)
    (twoIsogeny a b hb hd) C₁ C₂⁻¹ h₁A h₂' hcomm τ

theorem index_range_dual_mul_card_torsion_of_deg_two_ns
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hdeg : φ.degree = 2)
    (hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0) :
    (Hom.ofIsogeny φ.dual).pointMapHom.range.index *
        Nat.card (AddCommGroup.torsion E₂.toAffine.Point) =
      2 * Nat.card (AddCommGroup.torsion E₁.toAffine.Point) := by
  have hrank₂ : Module.finrank ℤ E₂.toAffine.Point = 0 :=
    (finrank_point_eq_of_isogeny φ).symm.trans hrank₁
  have hc₁ : Nat.card E₁.toAffine.Point = Nat.card (AddCommGroup.torsion E₁.toAffine.Point) :=
    card_point_eq_card_torsion_of_finrank_eq_zero E₁ hrank₁
  have hc₂ : Nat.card E₂.toAffine.Point = Nat.card (AddCommGroup.torsion E₂.toAffine.Point) :=
    card_point_eq_card_torsion_of_finrank_eq_zero E₂ hrank₂
  rw [← hc₁, ← hc₂]
  set f := (Hom.ofIsogeny φ.dual).pointMapHom
  have hker : Nat.card f.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two (isUnit_iff_ne_zero.mpr (by norm_num))
      φ.dual (by rw [Isogeny.degree_dual, hdeg])
  have h1 : Nat.card f.range * Nat.card f.ker = Nat.card E₂.toAffine.Point := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    rw [← hq, ← f.ker.card_mul_index, mul_comm, AddSubgroup.index_eq_card]
  have h2 : Nat.card f.range * f.range.index = Nat.card E₁.toAffine.Point :=
    f.range.card_mul_index
  rw [hker] at h1
  calc f.range.index * Nat.card E₂.toAffine.Point
      = f.range.index * (Nat.card f.range * 2) := by rw [h1]
    _ = 2 * (Nat.card f.range * f.range.index) := by ring
    _ = 2 * Nat.card E₁.toAffine.Point := by rw [h2]

/-- **The uniform 2-isogeny `φ_k : nsE1 k → nsE2 k`** for every Neumann–Setzer parameter `k`. -/
noncomputable def isogeny_ns (k : ℤ) {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    Isogeny (nsE1 k).toAffine (nsE2 k).toAffine :=
  nsConjugatedTwoIsogeny (a := -2 * nsU k) (b := (N : ℤ))
    (ns_short_b_ne_zero hN_eq) (by rw [ns_short_disc hN_eq]; norm_num)
    (vc_nsE1_to_short k) vc_short_to_nsE2
    (vc_nsE1_to_short_smul hN_eq) (vc_short_to_nsE2_smul hN_eq)

theorem degree_isogeny_ns (k : ℤ) {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (isogeny_ns k hN_eq).degree = 2 :=
  degree_nsConjugatedTwoIsogeny _ _ _ _ _ _

theorem pullbackDifferential_isogeny_ns (k : ℤ) {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (isogeny_ns k hN_eq).pullbackDifferential (invariantDifferential (nsE2 k).toAffine) =
      (2 : ℚ) • invariantDifferential (nsE1 k).toAffine := by
  have h := pullbackDifferential_nsConjugatedTwoIsogeny (a := -2 * nsU k) (b := (N : ℤ))
    (ns_short_b_ne_zero hN_eq) (by rw [ns_short_disc hN_eq]; norm_num)
    (vc_nsE1_to_short k) vc_short_to_nsE2
    (vc_nsE1_to_short_smul hN_eq) (vc_short_to_nsE2_smul hN_eq)
  have hval : ((vc_nsE1_to_short k).u : ℚ) * (vc_short_to_nsE2.u : ℚ) = 2 := by
    simp [vc_nsE1_to_short, toTwoTorsionVarChange, vc_short_to_nsE2]
    norm_num
  rwa [hval] at h

theorem realKummerRatio_isogeny_ns (k : ℤ) {N : ℕ} (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (isogeny_ns k hN_eq).realKummerRatio = 1 := by
  refine (realKummerRatio_deg_two_of_Δ_source_neg (isogeny_ns k hN_eq)
    (degree_isogeny_ns k hN_eq) ?_).1
  have hΔ : (nsE1 k).Δ = -(((N : ℚ) ^ 2)) := by
    change ((nsCurve1 k).map (algebraMap ℤ ℚ)).Δ = _
    rw [map_Δ, Δ_nsCurve1 hN_eq]
    push_cast; ring
  rw [hΔ]
  have hNp : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (ns_pos hN_eq)
  nlinarith

/-! ### 3. Uniform 2-descent: `#Sel_{φ̂} ≤ 2`, `Ш(nsE1 k)[2] = ⊥`, `Ш(nsE2 k)[2] = ⊥` -/

private theorem mem_sqf_prime {N : ℕ} (hN : N.Prime) {d : ℤ} (hdvd : d ∣ (N : ℤ)) :
    d = 1 ∨ d = -1 ∨ d = (N : ℤ) ∨ d = -(N : ℤ) := by
  have hnat : d.natAbs ∣ N := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases (Nat.dvd_prime hN).mp hnat with heq | heq
  · rcases Int.natAbs_eq d with h | h <;> omega
  · rcases Int.natAbs_eq d with h | h <;> omega

private theorem mem_sqf_neg16_ns {d : ℤ} (hsq : Squarefree d) (hdvd : d ∣ -16) :
    d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by
  have hnat : d.natAbs ∣ 2 ^ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hnat with ⟨r, hr, heq⟩
  interval_cases r
  · rcases Int.natAbs_eq d with h | h <;> omega
  · rcases Int.natAbs_eq d with h | h <;> omega
  · exfalso
    have h4 : (2 : ℤ) * 2 ∣ d := by
      have : (4 : ℤ) ∣ d := by rw [← Int.natAbs_dvd_natAbs]; simp [heq]
      simpa using this
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 h4)
  · exfalso
    have h4 : (2 : ℤ) * 2 ∣ d := by
      have : (4 : ℤ) ∣ d := by rw [← Int.natAbs_dvd_natAbs, heq]; norm_num
      simpa using this
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 h4)
  · exfalso
    have h4 : (2 : ℤ) * 2 ∣ d := by
      have : (4 : ℤ) ∣ d := by rw [← Int.natAbs_dvd_natAbs, heq]; norm_num
      simpa using this
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 h4)

private theorem quartic_S1_ns {k : ℤ} {N : ℕ} (hN : N.Prime)
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ (N : ℤ) →
      (∀ v : Place ℚ,
        ∃ M e K : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          K ^ 2 = (d : v.Completion) * M ^ 4 + ((-2 * nsU k : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((N : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ ({1, (N : ℤ)} : Finset ℤ) := by
  intro d _ _ hdvd hloc
  have hdisc : (-2 * nsU k) ^ 2 - 4 * (N : ℤ) < 0 := by rw [ns_short_disc hN_eq]; norm_num
  have hNp : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN.pos
  rcases mem_sqf_prime hN hdvd with rfl | rfl | rfl | rfl
  · simp
  · exfalso
    exact not_exists_quartic_real_of_neg_of_disc_neg (a := -2 * nsU k) (b := (N : ℤ)) (d := -1)
      (by norm_num) hdisc
      (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace)))
  · simp
  · exfalso
    exact not_exists_quartic_real_of_neg_of_disc_neg (a := -2 * nsU k) (b := (N : ℤ)) (d := -(N : ℤ))
      (by linarith) hdisc
      (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace)))

private theorem quartic_S2_ns (k : ℤ) :
    ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ -16 →
      (∀ v : Place ℚ,
        ∃ M e K : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          K ^ 2 = (d : v.Completion) * M ^ 4 + ((nsU k : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((-16 : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ ({1, -1} : Finset ℤ) := by
  intro d hsq _ hdvd hloc
  have ha_mod4 : (nsU k) % 4 = 1 := by unfold nsU; omega
  rcases mem_sqf_neg16_ns hsq hdvd with rfl | rfl | rfl | rfl
  · simp
  · simp
  · exfalso
    exact not_exists_quartic_padic2_of_v2_one_and_a_mod_four
      (a := nsU k) (b := -16) (b₀ := -1) (d := 2) (d₀ := 1)
      (by norm_num) (by decide) ha_mod4 (by norm_num) (by decide)
      (hloc (Sum.inl IsogenyBSD.placeTwo))
  · exfalso
    exact not_exists_quartic_padic2_of_v2_one_and_a_mod_four
      (a := nsU k) (b := -16) (b₀ := -1) (d := -2) (d₀ := -1)
      (by norm_num) (by decide) ha_mod4 (by norm_num) (by decide)
      (hloc (Sum.inl IsogenyBSD.placeTwo))

/-- **Uniform dual Selmer bound `#Sel_{φ̂}(nsE2 k) ≤ 2`** for every Neumann–Setzer prime `N`. -/
theorem card_selmerGroup_dual_isogeny_ns_le {k : ℤ} {N : ℕ} (hN : N.Prime)
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card ((isogeny_ns k hN_eq).dual.selmerGroup τ) ≤ 2 := by
  rw [isogeny_ns, card_selmerGroup_dual_nsConjugatedTwoIsogeny]
  have h := card_selmerGroup_twoIsogeny_le (-2 * nsU k) (N : ℤ)
    (ns_short_b_ne_zero hN_eq) (by rw [ns_short_disc hN_eq]; norm_num) τ
    ({1, (N : ℤ)} : Finset ℤ) (quartic_S1_ns hN hN_eq)
  have hne : (1 : ℤ) ≠ (N : ℤ) := by have := hN.two_le; omega
  simpa [Finset.card_pair hne] using h

private theorem not_isSquare_neg16_ns : ¬ IsSquare ((-16 : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have h := mul_self_nonneg r
  norm_num at hr
  linarith

theorem not_isSquare_prime_rat {N : ℕ} (hN : N.Prime) : ¬ IsSquare ((N : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have h1 : (r.num : ℤ) ^ 2 = (N : ℤ) * (r.den : ℤ) ^ 2 := by
    have hq : (r.num : ℚ) ^ 2 = (N : ℚ) * (r.den : ℚ) ^ 2 := by
      have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hrr : r * r = (N : ℚ) := by simpa using hr.symm
      rw [← Rat.num_div_den r] at hrr
      field_simp at hrr
      linear_combination hrr
    exact_mod_cast hq
  have hp : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
  have hdvd : (N : ℤ) ∣ r.num := hp.dvd_of_dvd_pow ⟨(r.den : ℤ) ^ 2, h1⟩
  obtain ⟨m, hm⟩ := hdvd
  have h2 : (N : ℤ) * m ^ 2 = (r.den : ℤ) ^ 2 := by
    have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne_zero
    have : (N : ℤ) * ((N : ℤ) * m ^ 2) = (N : ℤ) * (r.den : ℤ) ^ 2 := by rw [← h1, hm]; ring
    exact mul_left_cancel₀ hN0 this
  have hden_dvd : (N : ℤ) ∣ (r.den : ℤ) := hp.dvd_of_dvd_pow ⟨m ^ 2, h2.symm⟩
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h1' : N ∣ r.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr ⟨m, hm⟩; simpa using this
  have h2' : N ∣ r.den := by
    have := Int.natAbs_dvd_natAbs.mpr hden_dvd; simpa using this
  have hle : N ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h1' h2'
  exact hN.not_dvd_one hle

private theorem kummerMap_dual_T0_ne_zero
    {a b : ℤ} {W : WeierstrassCurve ℚ} [W.IsElliptic] [(twoTorsionCurveQ a b).IsElliptic]
    (hb : b ≠ 0) (hnsq : ¬ IsSquare (b : ℚ))
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0) :
    ψ.dual.kummerMap (T0 a b hb) ≠ 0 := by
  have hdeg' : ψ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdeg]
  intro h0
  have hT : (twoTorsionCurveQ a b).toAffine.Nonsingular 0 0 := nonsingular_T0 a b hb
  have hψY : (twoTorsionCurveQ a b).toAffine.polynomialY.evalEval 0 0 = 0 := by
    simp [Affine.evalEval_polynomialY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hmap := degTwoKummerEquiv_dual_kummerMap
    (isUnit_iff_ne_zero.mpr (by norm_num : ((2 : ℕ) : ℚ) ≠ 0)) ψ hdeg hdeg' hT hψY hker
    (T0 a b hb)
  rw [h0, map_zero] at hmap
  have hq : QuotientGroup.mk ((twoTorsionCurveQ a b).twoDescentUnit hT hψY (T0 a b hb)) =
      (1 : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :=
    (Additive.ofMul.injective hmap).symm
  rw [QuotientGroup.eq_one_iff] at hq
  obtain ⟨u, hu⟩ := hq
  have hbval : (((twoTorsionCurveQ a b).twoDescentUnit hT hψY (T0 a b hb) : ℚˣ) : ℚ) =
      (b : ℚ) := by
    rw [T0, WeierstrassCurve.coe_twoDescentUnit_some_of_eq _ _ _ hT rfl]
    simp [Affine.evalEval_polynomialX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hsq : (u : ℚ) ^ 2 = (b : ℚ) := by
    have := congrArg Units.val hu
    simpa [powMonoidHom_apply, hbval] using this
  exact hnsq ⟨(u : ℚ), by rw [← sq, hsq]⟩

private theorem two_le_index_range_dual_of_not_isSquare_ns
    {a b : ℤ} {W : WeierstrassCurve ℚ} [W.IsElliptic] [(twoTorsionCurveQ a b).IsElliptic]
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (hnsq : ¬ IsSquare (b : ℚ))
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (S : Finset ℤ)
    (hS : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ,
        ∃ M e K : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          K ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S) :
    2 ≤ (Hom.ofIsogeny ψ.dual).pointMapHom.range.index := by
  classical
  have hdeg' : ψ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdeg]
  have _ : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (ψ.dual.isSeparable_dual_and_self_iff.mpr (by rw [hdeg']; norm_num)).2
  obtain ⟨hpos, -⟩ := natCard_range_kummerMap_dual_le hb hd hdeg hker S hS
  have _ : Finite ψ.dual.kummerMap.range := Nat.finite_of_card_ne_zero hpos.ne'
  rw [(Isogeny.natCard_range_kummerMap ψ.dual).symm]
  have hk_ne := kummerMap_dual_T0_ne_zero hb hnsq hdeg hker
  let f : Fin 2 → ψ.dual.kummerMap.range := ![0, ⟨ψ.dual.kummerMap (T0 a b hb), ⟨_, rfl⟩⟩]
  have hf : Function.Injective f := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hval.symm hk_ne
    · exact absurd hval hk_ne
    · rfl
  simpa using Nat.card_le_card_of_injective f hf

/-- Joint `Ш[2] = ⊥` theorem for the dual 2-isogeny pair `(E_{u, -16}, twoIsogenyTarget u (-16))`
working directly on `twoIsogenyTarget (nsU k) (-16)` without dependent elimination. -/
private theorem sha_torsionBy_two_short_pair {k : ℤ} {N : ℕ} (hN : N.Prime)
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    letI := isElliptic_twoTorsionCurveQ (a := nsU k) (b := -16) (by norm_num)
      (by rw [ns_dual_short_disc hN_eq]; exact ns_short_b_ne_zero hN_eq)
    letI := isElliptic_twoIsogenyTarget (a := nsU k) (b := -16) (by norm_num)
      (by rw [ns_dual_short_disc hN_eq]; exact ns_short_b_ne_zero hN_eq)
    AddSubgroup.torsionBy (twoIsogenyTarget (nsU k) (-16)).sha 2 = ⊥ ∧
      AddSubgroup.torsionBy (twoTorsionCurveQ (nsU k) (-16)).sha 2 = ⊥ := by
  have hd2 : (nsU k) ^ 2 - 4 * (-16 : ℤ) ≠ 0 := by
    rw [ns_dual_short_disc hN_eq]; exact ns_short_b_ne_zero hN_eq
  have _ := isElliptic_twoTorsionCurveQ (a := nsU k) (b := -16) (by norm_num) hd2
  have _ := isElliptic_twoIsogenyTarget (a := nsU k) (b := -16) (by norm_num) hd2
  set ψ := twoIsogeny (nsU k) (-16) (by norm_num) hd2
  have hdeg : ψ.degree = 2 := degree_twoIsogeny (nsU k) (-16) (by norm_num) hd2
  have hdeg' : ψ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdeg]
  have hker_ψ : (Hom.ofIsogeny ψ).pointMap (T0 (nsU k) (-16) (by norm_num)) = 0 :=
    pointMap_twoIsogeny_T0 (nsU k) (-16) (by norm_num) hd2
  have hker_ψ' : (Hom.ofIsogeny ψ.dual).pointMap (T0 (-2 * nsU k) ((nsU k) ^ 2 - 4 * (-16)) hd2) = 0 :=
    pointMap_dual_twoIsogeny_T0 (nsU k) (-16) (by norm_num) hd2 not_isSquare_neg16_ns
  have hd1_eq : (-2 * nsU k) ^ 2 - 4 * ((nsU k) ^ 2 - 4 * (-16)) = -256 := by ring
  have hd1 : (-2 * nsU k) ^ 2 - 4 * ((nsU k) ^ 2 - 4 * (-16)) ≠ 0 := by rw [hd1_eq]; norm_num
  have hnsq_d : ¬ IsSquare ((((nsU k) ^ 2 - 4 * (-16) : ℤ)) : ℚ) := by
    rw [ns_dual_short_disc hN_eq]; exact not_isSquare_prime_rat hN
  have hS1 : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ ((nsU k) ^ 2 - 4 * (-16)) →
      (∀ v : Place ℚ,
        ∃ M e K : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          K ^ 2 = (d : v.Completion) * M ^ 4 + ((-2 * nsU k : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            ((((nsU k) ^ 2 - 4 * (-16) : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ ({1, (N : ℤ)} : Finset ℤ) := by
    simpa only [ns_dual_short_disc hN_eq] using quartic_S1_ns hN hN_eq
  let τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have hidx₁ : 2 ≤ (Hom.ofIsogeny ψ.dual).pointMapHom.range.index :=
    two_le_index_range_dual_of_not_isSquare_ns (a := nsU k) (b := -16) (by norm_num) hd2
      not_isSquare_neg16_ns hdeg hker_ψ ({1, -1} : Finset ℤ) (quartic_S2_ns k)
  have hidx₂ : 2 ≤ (Hom.ofIsogeny ψ.dual.dual).pointMapHom.range.index :=
    two_le_index_range_dual_of_not_isSquare_ns (a := -2 * nsU k) (b := (nsU k) ^ 2 - 4 * (-16))
      hd2 hd1 hnsq_d hdeg' hker_ψ' ({1, (N : ℤ)} : Finset ℤ) hS1
  have hbot₁ : ψ.dual.shafarevichTateGroupKer τ = ⊥ :=
    shafarevichTateGroupKer_dual_eq_bot (a := nsU k) (b := -16) (by norm_num) hd2
      hdeg hker_ψ τ ({1, -1} : Finset ℤ) (quartic_S2_ns k) (by simpa using hidx₁)
  have hneN : (1 : ℤ) ≠ (N : ℤ) := by have := hN.two_le; omega
  have hbot₂ : ψ.dual.dual.shafarevichTateGroupKer τ = ⊥ :=
    shafarevichTateGroupKer_dual_eq_bot (a := -2 * nsU k) (b := (nsU k) ^ 2 - 4 * (-16))
      hd2 hd1 hdeg' hker_ψ' τ ({1, (N : ℤ)} : Finset ℤ) hS1
      (by simpa [Finset.card_pair hneN] using hidx₂)
  constructor
  · rw [AddSubgroup.eq_bot_iff_forall]
    intro c hc
    let c' : (twoIsogenyTarget (nsU k) (-16)).shafarevichTateGroup τ :=
      ⟨c.1, ((twoIsogenyTarget (nsU k) (-16)).sha_eq_shafarevichTateGroup τ) ▸ c.2⟩
    have key := eq_zero_of_two_nsmul_of_shafarevichTateGroupKer ψ.dual hdeg' τ hbot₁ hbot₂ c'
      (Subtype.ext (congrArg Subtype.val hc))
    exact Subtype.ext (congrArg Subtype.val key)
  · rw [AddSubgroup.eq_bot_iff_forall]
    intro c hc
    let c' : (twoTorsionCurveQ (nsU k) (-16)).shafarevichTateGroup τ :=
      ⟨c.1, ((twoTorsionCurveQ (nsU k) (-16)).sha_eq_shafarevichTateGroup τ) ▸ c.2⟩
    have hbot_ψ : ψ.shafarevichTateGroupKer τ = ⊥ := by
      have heq := Isogeny.dual_dual ψ
      simpa [heq] using hbot₂
    have key := eq_zero_of_two_nsmul_of_shafarevichTateGroupKer ψ hdeg τ hbot_ψ hbot₁ c'
      (Subtype.ext (congrArg Subtype.val hc))
    exact Subtype.ext (congrArg Subtype.val key)

/-- **`Ш(nsE1 k)[2] = ⊥`**, unconditionally for every Neumann–Setzer prime `N = u² + 64`. -/
theorem sha_torsionBy_two_nsE1 {k : ℤ} {N : ℕ} (hN : N.Prime)
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    AddSubgroup.torsionBy (nsE1 k).sha 2 = ⊥ := by
  have hd2 : (nsU k) ^ 2 - 4 * (-16 : ℤ) ≠ 0 := by
    rw [ns_dual_short_disc hN_eq]; exact ns_short_b_ne_zero hN_eq
  have _ := isElliptic_twoIsogenyTarget (a := nsU k) (b := -16) (by norm_num) hd2
  exact TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange (vc_nsE1_to_short k)
    ((vc_nsE1_to_short_smul hN_eq).trans (twoIsogenyTarget_ns_dual hN_eq).symm) 2
    (sha_torsionBy_two_short_pair hN hN_eq).1

/-- Variable change `E_{u, −16} → nsE2 k` (`⟨2, 0, 1, 0⟩`). -/
def vc_short2_to_nsE2 : VariableChange ℚ :=
  ⟨Units.mk0 2 (by norm_num), 0, 1, 0⟩

theorem vc_short2_to_nsE2_smul (k : ℤ) :
    vc_short2_to_nsE2 • twoTorsionCurveQ (nsU k) (-16) = nsE2 k := by
  ext <;> simp only [vc_short2_to_nsE2, twoTorsionCurveQ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_zero, map_one, map_neg, eq_intCast, Int.cast_ofNat,
    Int.cast_add, Int.cast_mul, Int.cast_one] <;> ring

/-- **`Ш(nsE2 k)[2] = ⊥`**, unconditionally for every Neumann–Setzer prime `N = u² + 64`. -/
theorem sha_torsionBy_two_nsE2 {k : ℤ} {N : ℕ} (hN : N.Prime)
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    AddSubgroup.torsionBy (nsE2 k).sha 2 = ⊥ :=
  letI := isElliptic_twoTorsionCurveQ (a := nsU k) (b := -16) (by norm_num)
    (by rw [ns_dual_short_disc hN_eq]; exact ns_short_b_ne_zero hN_eq)
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange vc_short2_to_nsE2⁻¹
    (by rw [← vc_short2_to_nsE2_smul k, inv_smul_smul]) 2
    (sha_torsionBy_two_short_pair hN hN_eq).2

/-! ### 4. Uniform `𝔽₂`-point counts, `a₂`, and torsion `#E(ℚ)_tors = 2` -/

private theorem zmod2_cast_eq_zero_or_one (k : ℤ) :
    (k : ZMod 2) = 0 ∨ (k : ZMod 2) = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h (k : ZMod 2)

private theorem map_nsCurve1_zmod2 (k : ℤ) :
    (nsCurve1 k).map (Int.castRingHom (ZMod 2)) = ⟨1, (k : ZMod 2), 0, 0, 1⟩ := by
  ext <;> simp only [WeierstrassCurve.map, map_one, map_zero, map_add, map_mul,
    map_ofNat, eq_intCast]
  · decide
  · change (4 : ZMod 2) * (k : ZMod 2) + 1 = 1
    have h4 : (4 : ZMod 2) = 0 := by decide
    simp [h4]

private theorem map_nsCurve2_zmod2 (k : ℤ) :
    (nsCurve2 k).map (Int.castRingHom (ZMod 2)) = ⟨1, (k : ZMod 2), 0, 1, 0⟩ := by
  ext <;> simp only [WeierstrassCurve.map, map_one, map_zero, map_neg, eq_intCast]
  decide

private theorem isElliptic_zmod2_curve1_zero :
    (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).IsElliptic := by
  rw [isElliptic_iff]; decide

private theorem isElliptic_zmod2_curve1_one :
    (⟨1, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).IsElliptic := by
  rw [isElliptic_iff]; decide

private theorem isElliptic_zmod2_curve2_zero :
    (⟨1, 0, 0, 1, 0⟩ : WeierstrassCurve (ZMod 2)).IsElliptic := by
  rw [isElliptic_iff]; decide

private theorem isElliptic_zmod2_curve2_one :
    (⟨1, 1, 0, 1, 0⟩ : WeierstrassCurve (ZMod 2)).IsElliptic := by
  rw [isElliptic_iff]; decide

private theorem card_point_zmod2_curve1_zero :
    Nat.card (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point = 4 := by
  have hcount : Nat.card (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point =
      Fintype.card {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + 1} + 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isElliptic_zmod2_curve1_zero
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun xy : ZMod 2 × ZMod 2 ↦ xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + 1)
        fun xy ↦ by rw [Affine.equation_iff]; simp),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide

private theorem card_point_zmod2_curve1_one :
    Nat.card (⟨1, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point = 2 := by
  have hcount : Nat.card (⟨1, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point =
      Fintype.card {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + 1} + 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isElliptic_zmod2_curve1_one
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun xy : ZMod 2 × ZMod 2 ↦ xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + 1)
        fun xy ↦ by rw [Affine.equation_iff]; simp),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide

private theorem card_point_zmod2_curve2_zero :
    Nat.card (⟨1, 0, 0, 1, 0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point = 4 := by
  have hcount : Nat.card (⟨1, 0, 0, 1, 0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point =
      Fintype.card {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1} + 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isElliptic_zmod2_curve2_zero
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun xy : ZMod 2 × ZMod 2 ↦ xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1)
        fun xy ↦ by rw [Affine.equation_iff]; simp),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide

private theorem card_point_zmod2_curve2_one :
    Nat.card (⟨1, 1, 0, 1, 0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point = 2 := by
  have hcount : Nat.card (⟨1, 1, 0, 1, 0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point =
      Fintype.card {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + xy.1} + 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isElliptic_zmod2_curve2_one
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun xy : ZMod 2 × ZMod 2 ↦ xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + xy.1)
        fun xy ↦ by rw [Affine.equation_iff]; simp),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide

/-- **`#(nsCurve1 k)(𝔽₂) ∈ {2, 4}`** for every integer `k`. -/
theorem card_point_nsCurve1_zmod2_dvd_four (k : ℤ) :
    Nat.card ((nsCurve1 k).map (Int.castRingHom (ZMod 2))).toAffine.Point ∣ 4 := by
  rw [map_nsCurve1_zmod2]
  rcases zmod2_cast_eq_zero_or_one k with hk | hk <;> rw [hk]
  · rw [card_point_zmod2_curve1_zero]
  · rw [card_point_zmod2_curve1_one]; norm_num

/-- **`#(nsCurve2 k)(𝔽₂) ∈ {2, 4}`** for every integer `k`. -/
theorem card_point_nsCurve2_zmod2_dvd_four (k : ℤ) :
    Nat.card ((nsCurve2 k).map (Int.castRingHom (ZMod 2))).toAffine.Point ∣ 4 := by
  rw [map_nsCurve2_zmod2]
  rcases zmod2_cast_eq_zero_or_one k with hk | hk <;> rw [hk]
  · rw [card_point_zmod2_curve2_zero]
  · rw [card_point_zmod2_curve2_one]; norm_num

/-- **Uniform `a₂` condition**: for every `k : ℤ` and every odd prime `p`,
`a₂(nsCurve1 k) ∈ {1, −1}`, so `a₂ ≢ 3 (mod p)`. -/
theorem frobeniusTrace_nsCurve1_two_ne_three (k : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (((nsCurve1 k).baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3 := by
  have htr : ((nsCurve1 k).baseChange (ZMod 2)).frobeniusTrace = -1 ∨
      ((nsCurve1 k).baseChange (ZMod 2)).frobeniusTrace = 1 := by
    have hmap : (nsCurve1 k).baseChange (ZMod 2) = (nsCurve1 k).map (Int.castRingHom (ZMod 2)) := rfl
    rw [hmap, map_nsCurve1_zmod2]
    rcases zmod2_cast_eq_zero_or_one k with hk | hk <;> rw [hk]
    · left
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := isElliptic_zmod2_curve1_zero
      rw [frobeniusTrace_def, Nat.card_zmod, pointCount_eq_card_point, card_point_zmod2_curve1_zero]
      norm_num
    · right
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := isElliptic_zmod2_curve1_one
      rw [frobeniusTrace_def, Nat.card_zmod, pointCount_eq_card_point, card_point_zmod2_curve1_one]
      norm_num
  intro h
  rcases htr with htr | htr <;> rw [htr] at h
  · have h4 : ((4 : ℕ) : ZMod p) = 0 := by
      have h1 : (-1 : ZMod p) = 3 := by simpa using h
      have h0 : (4 : ZMod p) = 0 := by linear_combination -h1
      simpa using h0
    have hdvd : p ∣ 2 ^ 2 := by simpa using (ZMod.natCast_eq_zero_iff 4 p).mp h4
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
  · have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have h1 : (1 : ZMod p) = 3 := by simpa using h
      have h0 : (2 : ZMod p) = 0 := by linear_combination -h1
      simpa using h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2))

private theorem eq_zero_of_odd_prime_nsmul_eq_zero (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic]
    (hΔ_odd : ¬ (2 : ℤ) ∣ W.Δ)
    (hcard2 : Nat.card (W.map (Int.castRingHom (ZMod 2))).toAffine.Point ∣ 4)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : (W.baseChange ℚ).toAffine.Point}
    (hP : p • P = 0) : P = 0 := by
  classical
  by_contra hPne
  let v : HeightOneSpectrum ℤ :=
    HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two))
  have hv : v.asIdeal = Ideal.span {(2 : ℤ)} := rfl
  have _ := W.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [hv, Ideal.mem_span_singleton]; exact hΔ_odd)
  have hp_not_mem : (p : ℤ) ∉ v.asIdeal := by
    rw [hv, Ideal.mem_span_singleton]
    intro hdvd
    have hnat : 2 ∣ p := by exact_mod_cast hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hnat).symm
  have hdvd := Point.card_torsionBy_dvd_card_reduction (W := (W.baseChange ℚ).toAffine) v hp_not_mem
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [W.card_point_reduction_baseChange v 2 hv] at hdvd
  have hmem : P ∈ AddSubgroup.torsionBy (W.baseChange ℚ).toAffine.Point (p : ℕ) :=
    AddSubgroup.torsionBy.nsmul_iff.mpr hP
  have hord : addOrderOf (⟨P, hmem⟩ : AddSubgroup.torsionBy (W.baseChange ℚ).toAffine.Point (p : ℕ)) = p := by
    rw [← AddSubgroup.addOrderOf_coe (⟨P, hmem⟩ : AddSubgroup.torsionBy _ (p : ℕ))]
    have : Fact p.Prime := ⟨hp⟩
    exact addOrderOf_eq_prime hP hPne
  have hp_dvd : p ∣ Nat.card (AddSubgroup.torsionBy (W.baseChange ℚ).toAffine.Point (p : ℕ)) := by
    have h := addOrderOf_dvd_natCard
      (⟨P, hmem⟩ : AddSubgroup.torsionBy (W.baseChange ℚ).toAffine.Point (p : ℕ))
    rwa [hord] at h
  have hp4 : p ∣ 2 ^ 2 := by
    have := (hp_dvd.trans hdvd).trans hcard2
    simpa using this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp4))

private theorem exists_eq_two_pow_of_prime_dvd {m : ℕ} (hm : 0 < m)
    (hno : ∀ p : ℕ, p.Prime → p ∣ m → p = 2) : ∃ e : ℕ, m = 2 ^ e := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · have hp : m.minFac.Prime := Nat.minFac_prime hm1
      have hpm : m.minFac ∣ m := Nat.minFac_dvd m
      have h2 : m.minFac = 2 := hno m.minFac hp hpm
      have h2m : 2 ∣ m := h2 ▸ hpm
      obtain ⟨r, rfl⟩ := h2m
      have hr_pos : 0 < r := by omega
      have hr_lt : r < 2 * r := by omega
      obtain ⟨e, he⟩ := ih r hr_lt hr_pos fun p hp hpr ↦ hno p hp (dvd_mul_of_dvd_right hpr 2)
      exact ⟨e + 1, by rw [he, pow_succ']⟩

private theorem card_torsion_eq_two_of_two_descent (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic]
    (hΔ_odd : ¬ (2 : ℤ) ∣ W.Δ)
    (hcard2 : Nat.card (W.map (Int.castRingHom (ZMod 2))).toAffine.Point ∣ 4)
    (T : (W.baseChange ℚ).toAffine.Point) (hTne : T ≠ 0) (h2T : 2 • T = 0)
    (huniq2 : ∀ P : (W.baseChange ℚ).toAffine.Point, 2 • P = 0 → P = 0 ∨ P = T)
    (hndiv : ∀ Q : (W.baseChange ℚ).toAffine.Point, 2 • Q ≠ T) :
    Nat.card (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) = 2 := by
  have hall : ∀ P : (W.baseChange ℚ).toAffine.Point, IsOfFinAddOrder P → P = 0 ∨ P = T := by
    intro P hP
    set m := addOrderOf P
    have hm_pos : 0 < m := addOrderOf_pos_iff.mpr hP
    have hno_odd : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 := by
      intro p hp hpm
      by_contra hp2
      obtain ⟨r, hr⟩ := hpm
      have hrP : p • (r • P) = 0 := by
        rw [← mul_nsmul, mul_comm r p, ← hr]; exact addOrderOf_nsmul_eq_zero P
      have hr0 : r • P = 0 := eq_zero_of_odd_prime_nsmul_eq_zero W hΔ_odd hcard2 hp hp2 hrP
      have hmdvd : m ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hr0
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · simp at hr; omega
        · exact h
      have hle : m ≤ r := Nat.le_of_dvd hr_pos hmdvd
      have : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp.two_le
      omega
    obtain ⟨e, he⟩ := exists_eq_two_pow_of_prime_dvd hm_pos hno_odd
    by_cases he2 : 2 ≤ e
    · exfalso
      let Q := (2 ^ (e - 2)) • P
      have h4Q : 2 • (2 • Q) = 0 := by
        dsimp only [Q]
        rw [← mul_nsmul, ← mul_nsmul]
        have hpow : 2 ^ (e - 2) * (2 * 2) = m := by
          rw [he]
          have : e = e - 2 + 2 := (Nat.sub_add_cancel he2).symm
          conv_rhs => rw [this, pow_add]
          ring
        rw [hpow]
        exact addOrderOf_nsmul_eq_zero P
      have h2Q_ne : 2 • Q ≠ 0 := by
        intro h0
        dsimp only [Q] at h0
        rw [← mul_nsmul] at h0
        have hdvd : m ∣ 2 ^ (e - 2) * 2 := addOrderOf_dvd_of_nsmul_eq_zero h0
        have hlt : 2 ^ (e - 2) * 2 < m := by
          rw [he]
          have : e = e - 2 + 2 := (Nat.sub_add_cancel he2).symm
          conv_rhs => rw [this, pow_add]
          have hp0 : 0 < 2 ^ (e - 2) := by positivity
          omega
        exact (Nat.le_of_dvd (by positivity) hdvd).not_gt hlt
      rcases huniq2 (2 • Q) h4Q with h0 | hT
      · exact h2Q_ne h0
      · exact hndiv Q hT
    · have h2P : 2 • P = 0 := by
        interval_cases e
        · have hm1 : m = 1 := by simpa using he
          have hP0 : P = 0 := by
            have := addOrderOf_nsmul_eq_zero P
            change m • P = 0 at this
            rw [hm1, one_nsmul] at this
            exact this
          simp [hP0]
        · have hm2 : m = 2 := by simpa using he
          have := addOrderOf_nsmul_eq_zero P
          change m • P = 0 at this
          rwa [hm2] at this
      exact huniq2 P h2P
  have hTmem : T ∈ AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, h2T⟩)
  classical
  let e : Bool ≃ AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point :=
    { toFun := fun b ↦ if b then ⟨T, hTmem⟩ else 0
      invFun := fun P ↦ decide (P.1 = T)
      left_inv := fun b ↦ by
        cases b
        · simp [hTne.symm]
        · simp
      right_inv := fun P ↦ by
        rcases hall P.1 ((AddCommGroup.mem_torsion _).mp P.2) with h0 | hT
        · apply Subtype.ext; simp [h0, hTne.symm]
        · apply Subtype.ext; simp [hT] }
  rw [← Nat.card_congr e]
  simp

/-! ### 5. Unique 2-torsion and non-divisibility on `twoTorsionCurveQ`, giving `#E(ℚ)_tors = 2` -/

private theorem two_nsmul_eq_zero_twoTorsionCurveQ_of_not_isSquare_disc {a b : ℤ}
    [(twoTorsionCurveQ a b).IsElliptic] (hb : b ≠ 0)
    (hndisc : ¬ IsSquare ((a ^ 2 - 4 * b : ℤ) : ℚ))
    (P : (twoTorsionCurveQ a b).toAffine.Point) (h2P : 2 • P = 0) :
    P = 0 ∨ P = T0 a b hb := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y hns =>
    right
    rw [two_nsmul, Affine.Point.some_add_self_eq_zero_iff] at h2P
    have hy0 : y = 0 := by
      simp only [Affine.evalEval_polynomialY, twoTorsionCurveQ, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero, zero_mul, add_zero] at h2P
      linarith
    have heq := hns.1
    rw [Affine.equation_iff] at heq
    simp only [twoTorsionCurveQ, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_zero, zero_mul, add_zero, hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, eq_intCast] at heq
    have hfac : x * (x ^ 2 + (a : ℚ) * x + (b : ℚ)) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with hx0 | hquad
    · subst hx0; subst hy0; rfl
    · exfalso
      apply hndisc
      refine ⟨2 * x + (a : ℚ), ?_⟩
      push_cast
      linear_combination -4 * hquad

private theorem not_exists_two_nsmul_eq_T0
    {a b : ℤ} {W : WeierstrassCurve ℚ} [W.IsElliptic] [(twoTorsionCurveQ a b).IsElliptic]
    (hb : b ≠ 0) (hnsq : ¬ IsSquare (b : ℚ))
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0) :
    ∀ Q : (twoTorsionCurveQ a b).toAffine.Point, 2 • Q ≠ T0 a b hb := by
  intro Q hQ
  have hdeg' : ψ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdeg]
  have _ : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (ψ.dual.isSeparable_dual_and_self_iff.mpr (by rw [hdeg']; norm_num)).2
  have h2Q : (Hom.ofIsogeny ψ.dual).pointMap ((Hom.ofIsogeny ψ).pointMap Q) = 2 • Q := by
    have h := ψ.pointMap_dual_pointMap Q
    rw [hdeg] at h
    exact h
  have hk0 : ψ.dual.kummerMap (T0 a b hb) = 0 := by
    rw [Isogeny.kummerMap_eq_zero_iff]
    exact ⟨(Hom.ofIsogeny ψ).pointMap Q, h2Q.trans hQ⟩
  exact kummerMap_dual_T0_ne_zero hb hnsq hdeg hker hk0

private theorem not_isSquare_neg256 : ¬ IsSquare ((-256 : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have h := mul_self_nonneg r
  norm_num at hr
  linarith

/-- **`#(nsE1 k)(ℚ)_tors = 2`**, uniformly for every Neumann–Setzer prime `N = u² + 64`. -/
theorem card_torsion_nsE1 {k : ℤ} {N : ℕ} (hN : N.Prime)
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    Nat.card (AddCommGroup.torsion (nsE1 k).toAffine.Point) = 2 := by
  have hd2 : (nsU k) ^ 2 - 4 * (-16 : ℤ) ≠ 0 := by
    rw [ns_dual_short_disc hN_eq]; exact ns_short_b_ne_zero hN_eq
  have _ := isElliptic_twoTorsionCurveQ (a := nsU k) (b := -16) (by norm_num) hd2
  have _ := isElliptic_twoIsogenyTarget (a := nsU k) (b := -16) (by norm_num) hd2
  set ψ := twoIsogeny (nsU k) (-16) (by norm_num) hd2
  have hdeg : ψ.degree = 2 := degree_twoIsogeny (nsU k) (-16) (by norm_num) hd2
  have hdeg' : ψ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdeg]
  have hker_ψ' : (Hom.ofIsogeny ψ.dual).pointMap (T0 (-2 * nsU k) ((nsU k) ^ 2 - 4 * (-16)) hd2) = 0 :=
    pointMap_dual_twoIsogeny_T0 (nsU k) (-16) (by norm_num) hd2 not_isSquare_neg16_ns
  have hsmul : vc_nsE1_to_short k • nsE1 k = twoIsogenyTarget (nsU k) (-16) :=
    (vc_nsE1_to_short_smul hN_eq).trans (twoIsogenyTarget_ns_dual hN_eq).symm
  let e : (nsE1 k).toAffine.Point ≃+ (twoIsogenyTarget (nsU k) (-16)).toAffine.Point :=
    (Affine.Point.addEquivVariableChange (nsE1 k) (vc_nsE1_to_short k)).symm.trans
      (AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) hsmul)
  let T₀' := T0 (-2 * nsU k) ((nsU k) ^ 2 - 4 * (-16)) hd2
  let T₁ : (nsE1 k).toAffine.Point := e.symm T₀'
  have hT₁_ne : T₁ ≠ 0 := by
    intro h0
    have := congrArg e h0
    simp only [T₁, AddEquiv.apply_symm_apply, map_zero] at this
    exact Affine.Point.some_ne_zero _ this
  have h2T₁ : 2 • T₁ = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    simp only [T₁, AddEquiv.apply_symm_apply]
    exact two_nsmul_T0 _ _ _
  have huniq₁ : ∀ P : (nsE1 k).toAffine.Point, 2 • P = 0 → P = 0 ∨ P = T₁ := by
    intro P h2P
    have h2e : 2 • e P = 0 := by rw [← map_nsmul, h2P, map_zero]
    have hnd : ¬ IsSquare (((-2 * nsU k) ^ 2 - 4 * ((nsU k) ^ 2 - 4 * (-16)) : ℤ) : ℚ) := by
      have : (-2 * nsU k) ^ 2 - 4 * ((nsU k) ^ 2 - 4 * (-16)) = -256 := by ring
      rw [this]; exact not_isSquare_neg256
    rcases two_nsmul_eq_zero_twoTorsionCurveQ_of_not_isSquare_disc hd2 hnd (e P) h2e with h0 | hT
    · left; exact e.injective (by rwa [map_zero])
    · right; exact e.injective (by simpa [T₁, T₀'] using hT)
  have hndiv₁ : ∀ Q : (nsE1 k).toAffine.Point, 2 • Q ≠ T₁ := by
    intro Q hQ
    have h2e : 2 • e Q = T₀' := by rw [← map_nsmul, hQ]; simp [T₁]
    have hnsq_d : ¬ IsSquare ((((nsU k) ^ 2 - 4 * (-16) : ℤ)) : ℚ) := by
      rw [ns_dual_short_disc hN_eq]; exact not_isSquare_prime_rat hN
    exact not_exists_two_nsmul_eq_T0 hd2 hnsq_d hdeg' hker_ψ' (e Q) h2e
  have hΔ_odd : ¬ (2 : ℤ) ∣ (nsCurve1 k).Δ := by
    rw [Δ_nsCurve1 hN_eq]
    have hodd : (N : ℤ) % 2 = 1 := by have := ns_mod_eight hN_eq; omega
    intro ⟨m, hm⟩
    have hsq : ((N : ℤ) ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hodd]; norm_num
    omega
  exact card_torsion_eq_two_of_two_descent (nsCurve1 k) hΔ_odd
    (card_point_nsCurve1_zmod2_dvd_four k) T₁ hT₁_ne h2T₁ huniq₁ hndiv₁

/-- **`#(nsE2 k)(ℚ)_tors = 2`**, uniformly for every Neumann–Setzer prime `N = u² + 64`. -/
theorem card_torsion_nsE2 {k : ℤ} {N : ℕ} (hN : N.Prime)
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    Nat.card (AddCommGroup.torsion (nsE2 k).toAffine.Point) = 2 := by
  have hd2 : (nsU k) ^ 2 - 4 * (-16 : ℤ) ≠ 0 := by
    rw [ns_dual_short_disc hN_eq]; exact ns_short_b_ne_zero hN_eq
  have _ := isElliptic_twoTorsionCurveQ (a := nsU k) (b := -16) (by norm_num) hd2
  have _ := isElliptic_twoIsogenyTarget (a := nsU k) (b := -16) (by norm_num) hd2
  set ψ := twoIsogeny (nsU k) (-16) (by norm_num) hd2
  have hdeg : ψ.degree = 2 := degree_twoIsogeny (nsU k) (-16) (by norm_num) hd2
  have hker_ψ : (Hom.ofIsogeny ψ).pointMap (T0 (nsU k) (-16) (by norm_num)) = 0 :=
    pointMap_twoIsogeny_T0 (nsU k) (-16) (by norm_num) hd2
  let e : (twoTorsionCurveQ (nsU k) (-16)).toAffine.Point ≃+ (nsE2 k).toAffine.Point :=
    (Affine.Point.addEquivVariableChange (twoTorsionCurveQ (nsU k) (-16)) vc_short2_to_nsE2).symm.trans
      (AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) (vc_short2_to_nsE2_smul k))
  let T₂ : (nsE2 k).toAffine.Point := e (T0 (nsU k) (-16) (by norm_num))
  have hT₂_ne : T₂ ≠ 0 := by
    intro h0
    have := e.injective (h0.trans (map_zero e).symm)
    exact Affine.Point.some_ne_zero _ this
  have h2T₂ : 2 • T₂ = 0 := by
    change 2 • e _ = 0
    rw [← map_nsmul, two_nsmul_T0, map_zero]
  have huniq₂ : ∀ P : (nsE2 k).toAffine.Point, 2 • P = 0 → P = 0 ∨ P = T₂ := by
    intro P h2P
    have h2e : 2 • e.symm P = 0 := by rw [← map_nsmul, h2P, map_zero]
    have hnd : ¬ IsSquare (((nsU k) ^ 2 - 4 * (-16 : ℤ) : ℤ) : ℚ) := by
      rw [ns_dual_short_disc hN_eq]; exact not_isSquare_prime_rat hN
    rcases two_nsmul_eq_zero_twoTorsionCurveQ_of_not_isSquare_disc (by norm_num) hnd
        (e.symm P) h2e with h0 | hT
    · left; exact e.symm.injective (by rwa [map_zero])
    · right; exact e.symm.injective (by simpa [T₂] using hT)
  have hndiv₂ : ∀ Q : (nsE2 k).toAffine.Point, 2 • Q ≠ T₂ := by
    intro Q hQ
    have h2e : 2 • e.symm Q = T0 (nsU k) (-16) (by norm_num) := by
      rw [← map_nsmul, hQ]; simp [T₂]
    exact not_exists_two_nsmul_eq_T0 (by norm_num) not_isSquare_neg16_ns hdeg hker_ψ (e.symm Q) h2e
  have hΔ_odd : ¬ (2 : ℤ) ∣ (nsCurve2 k).Δ := by
    rw [Δ_nsCurve2 hN_eq]
    have hodd : (N : ℤ) % 2 = 1 := by have := ns_mod_eight hN_eq; omega
    omega
  exact card_torsion_eq_two_of_two_descent (nsCurve2 k) hΔ_odd
    (card_point_nsCurve2_zmod2_dvd_four k) T₂ hT₂_ne h2T₂ huniq₂ hndiv₂

/-! ### 6. Uniform split `I₂` / `I₁` reduction and Tamagawa numbers -/

private theorem zmod_two_ne_zero {N : ℕ} [Fact N.Prime] (hN2 : N ≠ 2) : (2 : ZMod N) ≠ 0 := by
  intro h
  have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h)
  exact hN2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)

private theorem zmod_nsU_ne_zero {k : ℤ} {N : ℕ} [Fact N.Prime]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) : ((nsU k : ℤ) : ZMod N) ≠ 0 := by
  intro h
  have hsq : ((nsU k : ℤ) : ZMod N) ^ 2 + 64 = 0 := by
    have h0 : ((N : ℤ) : ZMod N) = 0 := by simp
    rw [hN_eq] at h0
    simpa [nsU] using h0
  rw [h, zero_pow two_ne_zero, zero_add] at hsq
  have h2 : (2 : ZMod N) ^ 6 = 0 := by
    simpa [show (64 : ZMod N) = (2 : ZMod N) ^ 6 by norm_num] using hsq
  exact zmod_two_ne_zero (ns_ne_two hN_eq) (eq_zero_of_pow_eq_zero h2)

/-- **Uniform split multiplicative `I₂` node on `nsCurve1 k` modulo `N`**:
constructs `(x₀, y₀, α : ℤ)` with `4 x₀ ≡ −u`, `8 y₀ ≡ u`, `(2α + 1)² ≡ −2u (mod N)` using
`ZMod.exists_sq_eq_two_iff` (`N ≡ 1 mod 8`), proving both Kolyvagin's node divisibilities and
Tate's terminal `I₂` + tangent-root conditions. -/
theorem exists_nsCurve1_split_I2_node {k : ℤ} {N : ℕ} [hN : Fact N.Prime]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    ∃ x₀ y₀ α : ℤ,
      ((N : ℤ) ∣ (y₀ ^ 2 + (nsCurve1 k).a₁ * x₀ * y₀ + (nsCurve1 k).a₃ * y₀) -
        (x₀ ^ 3 + (nsCurve1 k).a₂ * x₀ ^ 2 + (nsCurve1 k).a₄ * x₀ + (nsCurve1 k).a₆)) ∧
      ((N : ℤ) ∣ 2 * y₀ + (nsCurve1 k).a₁ * x₀ + (nsCurve1 k).a₃) ∧
      ((N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * (nsCurve1 k).a₂ * x₀ + (nsCurve1 k).a₄ - (nsCurve1 k).a₁ * y₀) ∧
      ((N : ℤ) ∣ α ^ 2 + (nsCurve1 k).a₁ * α - (3 * x₀ + (nsCurve1 k).a₂)) ∧
      ((⟨1, x₀, 0, y₀⟩ : VariableChange ℤ) • nsCurve1 k).IsTateTerminal (N : ℤ) (.I 2) ∧
      ((⟨1, x₀, 0, y₀⟩ : VariableChange ℤ) • nsCurve1 k).HasTateTangentRoot (N : ℤ) := by
  have hN2 : N ≠ 2 := ns_ne_two hN_eq
  have h2z : (2 : ZMod N) ≠ 0 := zmod_two_ne_zero hN2
  have h4z : (4 : ZMod N) ≠ 0 := by
    have : (4 : ZMod N) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2z h2z
  have h8z : (8 : ZMod N) ≠ 0 := by
    have : (8 : ZMod N) = 4 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h4z h2z
  have h16z : (16 : ZMod N) ≠ 0 := by
    have : (16 : ZMod N) = 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h4z h4z
  have h64z : (64 : ZMod N) ≠ 0 := by
    have : (64 : ZMod N) = 8 * 8 := by norm_num
    rw [this]; exact mul_ne_zero h8z h8z
  have hu_sq : ((nsU k : ℤ) : ZMod N) ^ 2 = -64 := by
    have h0 : ((N : ℤ) : ZMod N) = 0 := by simp
    rw [hN_eq] at h0
    have h1 : ((nsU k : ℤ) : ZMod N) ^ 2 + 64 = 0 := by simpa [nsU] using h0
    linear_combination h1
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hN2).mpr (Or.inl (ns_mod_eight hN_eq))
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact h2z hs
  let xZ : ZMod N := -((nsU k : ℤ) : ZMod N) / 4
  let yZ : ZMod N := ((nsU k : ℤ) : ZMod N) / 8
  let rZ : ZMod N := (((nsU k : ℤ) : ZMod N) - 8) / (2 * s)
  let αZ : ZMod N := (rZ - 1) / 2
  refine ⟨(xZ.val : ℤ), (yZ.val : ℤ), (αZ.val : ℤ), ?_⟩
  have hxZ : ((xZ.val : ℤ) : ZMod N) = xZ := by simp
  have hyZ : ((yZ.val : ℤ) : ZMod N) = yZ := by simp
  have hαZ : ((αZ.val : ℤ) : ZMod N) = αZ := by simp
  have h4x : 4 * ((xZ.val : ℤ) : ZMod N) = -((nsU k : ℤ) : ZMod N) := by
    rw [hxZ]; dsimp only [xZ]; field_simp [h4z]
  have h8y : 8 * ((yZ.val : ℤ) : ZMod N) = ((nsU k : ℤ) : ZMod N) := by
    rw [hyZ]; dsimp only [yZ]; field_simp [h8z]
  have h4k : 4 * (k : ZMod N) = ((nsU k : ℤ) : ZMod N) - 1 := by
    simp only [nsU, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]; ring
  have hrZ_sq : rZ ^ 2 = -2 * ((nsU k : ℤ) : ZMod N) := by
    dsimp only [rZ]
    have h2s : (2 : ZMod N) * s ≠ 0 := mul_ne_zero h2z hs_ne
    have hs2 : s ^ 2 = 2 := by rw [sq, ← hs]
    field_simp [h2s]
    linear_combination hu_sq + 2 * ((nsU k : ℤ) : ZMod N) * (4 * hs2)
  have h2α : 2 * ((αZ.val : ℤ) : ZMod N) + 1 = rZ := by
    rw [hαZ]; dsimp only [αZ]; field_simp [h2z]; ring
  have hdy : (N : ℤ) ∣ 2 * (yZ.val : ℤ) + (nsCurve1 k).a₁ * (xZ.val : ℤ) + (nsCurve1 k).a₃ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ h4z
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_zero, one_mul]
    linear_combination h8y + h4x
  have hdx : (N : ℤ) ∣ 3 * (xZ.val : ℤ) ^ 2 + 2 * (nsCurve1 k).a₂ * (xZ.val : ℤ) +
      (nsCurve1 k).a₄ - (nsCurve1 k).a₁ * (yZ.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ h16z
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, one_mul]
    have h4x_sq : 16 * ((xZ.val : ℤ) : ZMod N) ^ 2 = ((nsU k : ℤ) : ZMod N) ^ 2 := by
      have := congrArg (· ^ 2) h4x; linear_combination this
    have h4k_4x : 16 * (k : ZMod N) * ((xZ.val : ℤ) : ZMod N) =
        -(((nsU k : ℤ) : ZMod N) - 1) * ((nsU k : ℤ) : ZMod N) := by
      have := congrArg₂ (· * ·) h4k h4x; linear_combination this
    linear_combination 3 * h4x_sq + 2 * h4k_4x - 2 * h8y + hu_sq
  have heq : (N : ℤ) ∣ ((yZ.val : ℤ) ^ 2 + (nsCurve1 k).a₁ * (xZ.val : ℤ) * (yZ.val : ℤ) +
      (nsCurve1 k).a₃ * (yZ.val : ℤ)) - ((xZ.val : ℤ) ^ 3 + (nsCurve1 k).a₂ * (xZ.val : ℤ) ^ 2 +
      (nsCurve1 k).a₄ * (xZ.val : ℤ) + (nsCurve1 k).a₆) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ h64z
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_one, zero_mul, add_zero, one_mul]
    have h4x3 : 64 * ((xZ.val : ℤ) : ZMod N) ^ 3 = -((nsU k : ℤ) : ZMod N) ^ 3 := by
      have := congrArg (· ^ 3) h4x; linear_combination this
    have h4k_x2 : 64 * (k : ZMod N) * ((xZ.val : ℤ) : ZMod N) ^ 2 =
        (((nsU k : ℤ) : ZMod N) - 1) * ((nsU k : ℤ) : ZMod N) ^ 2 := by
      have hsqx : 16 * ((xZ.val : ℤ) : ZMod N) ^ 2 = ((nsU k : ℤ) : ZMod N) ^ 2 := by
        have := congrArg (· ^ 2) h4x; linear_combination this
      have := congrArg₂ (· * ·) h4k hsqx; linear_combination this
    have h8y2 : 64 * ((yZ.val : ℤ) : ZMod N) ^ 2 = ((nsU k : ℤ) : ZMod N) ^ 2 := by
      have := congrArg (· ^ 2) h8y; linear_combination this
    have hxy : 64 * ((xZ.val : ℤ) : ZMod N) * ((yZ.val : ℤ) : ZMod N) =
        -2 * ((nsU k : ℤ) : ZMod N) ^ 2 := by
      have := congrArg₂ (· * ·) h4x h8y; linear_combination 2 * this
    have h64a6 : 64 * (4 * (k : ZMod N) + 1) = 64 * ((nsU k : ℤ) : ZMod N) := by
      linear_combination 64 * h4k
    linear_combination h8y2 + hxy - h4x3 - h4k_x2 - 64 * h4x - h64a6
  have hα : (N : ℤ) ∣ (αZ.val : ℤ) ^ 2 + (nsCurve1 k).a₁ * (αZ.val : ℤ) -
      (3 * (xZ.val : ℤ) + (nsCurve1 k).a₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ h4z
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, one_mul]
    have h2α_sq : (2 * ((αZ.val : ℤ) : ZMod N) + 1) ^ 2 = -2 * ((nsU k : ℤ) : ZMod N) := by
      rw [h2α, hrZ_sq]
    linear_combination h2α_sq - 3 * h4x - h4k
  have hb2_ndvd : ¬ (N : ℤ) ∣ (((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).b₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [variableChange_def, b₂, Units.val_one, inv_one, one_pow, one_mul,
      zero_mul, sub_zero, add_zero, mul_zero, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    intro h0
    have hval : (1 : ZMod N) + 4 * (k : ZMod N) + 12 * ((xZ.val : ℤ) : ZMod N) =
        -2 * ((nsU k : ℤ) : ZMod N) := by linear_combination h4k + 3 * h4x
    have hzero : -2 * ((nsU k : ℤ) : ZMod N) = 0 := by linear_combination h0 - hval
    have h2u : (2 : ZMod N) * ((nsU k : ℤ) : ZMod N) = 0 := by linear_combination -hzero
    exact (mul_ne_zero h2z (zmod_nsU_ne_zero hN_eq)) h2u
  have hΔ_vc : ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).Δ =
      -((N : ℤ) ^ 2) := by
    rw [variableChange_Δ, Δ_nsCurve1 hN_eq]
    simp
  have hterm : ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).IsTateTerminal
      (N : ℤ) (.I 2) := by
    rw [isTateTerminal_I_add_one]
    refine ⟨?_, ?_, ?_, hb2_ndvd, ?_, ?_⟩
    · have : ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).a₃ =
          2 * (yZ.val : ℤ) + (nsCurve1 k).a₁ * (xZ.val : ℤ) + (nsCurve1 k).a₃ := by
        simp only [variableChange_a₃, Units.val_one, inv_one, one_pow, one_mul]; ring
      rw [this]; exact hdy
    · have : ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).a₄ =
          3 * (xZ.val : ℤ) ^ 2 + 2 * (nsCurve1 k).a₂ * (xZ.val : ℤ) +
            (nsCurve1 k).a₄ - (nsCurve1 k).a₁ * (yZ.val : ℤ) := by
        simp only [variableChange_a₄, Units.val_one, inv_one, one_pow, one_mul, zero_mul]; ring
      rw [this]; exact hdx
    · have : ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).a₆ =
          -(((yZ.val : ℤ) ^ 2 + (nsCurve1 k).a₁ * (xZ.val : ℤ) * (yZ.val : ℤ) +
            (nsCurve1 k).a₃ * (yZ.val : ℤ)) - ((xZ.val : ℤ) ^ 3 + (nsCurve1 k).a₂ * (xZ.val : ℤ) ^ 2 +
            (nsCurve1 k).a₄ * (xZ.val : ℤ) + (nsCurve1 k).a₆)) := by
        simp only [variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul, zero_mul]; ring
      rw [this]; exact dvd_neg.mpr heq
    · rw [hΔ_vc]; exact dvd_neg.mpr dvd_rfl
    · rw [hΔ_vc]
      intro hdvd
      have hnat : N ^ 3 ∣ N ^ 2 := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa using this
      have hle : N ^ 3 ≤ N ^ 2 := Nat.le_of_dvd (pow_pos hN.out.pos 2) hnat
      have hN2' : 2 ≤ N := hN.out.two_le
      nlinarith [pow_pos hN.out.pos 2]
  have hroot : ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).HasTateTangentRoot
      (N : ℤ) := by
    refine ⟨(αZ.val : ℤ), ?_⟩
    have : (αZ.val : ℤ) ^ 2 + ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).a₁ *
        (αZ.val : ℤ) - ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve1 k).a₂ =
        (αZ.val : ℤ) ^ 2 + (nsCurve1 k).a₁ * (αZ.val : ℤ) - (3 * (xZ.val : ℤ) + (nsCurve1 k).a₂) := by
      simp only [variableChange_a₁, variableChange_a₂, Units.val_one, inv_one, one_pow, one_mul,
        zero_mul]; ring
    rw [this]; exact hα
  exact ⟨heq, hdy, hdx, hα, hterm, hroot⟩

/-- **`∏_v c_v(nsE1 k) = 2`**, uniformly for every Neumann–Setzer prime `N = u² + 64`. -/
theorem tamagawaProduct_nsE1 {k : ℤ} {N : ℕ} [hN : Fact N.Prime]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (nsE1 k).tamagawaProduct (R := ℤ) = 2 := by
  obtain ⟨x₀, y₀, _, _, _, _, _, hterm, hroot⟩ := exists_nsCurve1_split_I2_node hN_eq
  exact tamagawaProduct_of_split_Ik_abs (nsCurve1 k) (N := N) (k := 2) hN.out (by norm_num)
    (by rw [Δ_nsCurve1 hN_eq, abs_neg, abs_of_nonneg (sq_nonneg _)])
    ⟨1, x₀, 0, y₀⟩ hterm hroot

/-- **`∏_v c_v(nsE2 k) = 1`**, uniformly for every Neumann–Setzer prime `N = u² + 64`. -/
theorem tamagawaProduct_nsE2 {k : ℤ} {N : ℕ} [hN : Fact N.Prime]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64) :
    (nsE2 k).tamagawaProduct (R := ℤ) = 1 := by
  have hN2 : N ≠ 2 := ns_ne_two hN_eq
  have h2z : (2 : ZMod N) ≠ 0 := zmod_two_ne_zero hN2
  have h4z : (4 : ZMod N) ≠ 0 := by
    have : (4 : ZMod N) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2z h2z
  have h8z : (8 : ZMod N) ≠ 0 := by
    have : (8 : ZMod N) = 4 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h4z h2z
  have h16z : (16 : ZMod N) ≠ 0 := by
    have : (16 : ZMod N) = 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h4z h4z
  have h64z : (64 : ZMod N) ≠ 0 := by
    have : (64 : ZMod N) = 8 * 8 := by norm_num
    rw [this]; exact mul_ne_zero h8z h8z
  have h512z : (512 : ZMod N) ≠ 0 := by
    have : (512 : ZMod N) = 64 * 8 := by norm_num
    rw [this]; exact mul_ne_zero h64z h8z
  have hu_sq : ((nsU k : ℤ) : ZMod N) ^ 2 = -64 := by
    have h0 : ((N : ℤ) : ZMod N) = 0 := by simp
    rw [hN_eq] at h0
    have h1 : ((nsU k : ℤ) : ZMod N) ^ 2 + 64 = 0 := by simpa [nsU] using h0
    linear_combination h1
  let xZ : ZMod N := -((nsU k : ℤ) : ZMod N) / 8
  let yZ : ZMod N := ((nsU k : ℤ) : ZMod N) / 16
  have hxZ : ((xZ.val : ℤ) : ZMod N) = xZ := by simp
  have hyZ : ((yZ.val : ℤ) : ZMod N) = yZ := by simp
  have h8x : 8 * ((xZ.val : ℤ) : ZMod N) = -((nsU k : ℤ) : ZMod N) := by
    rw [hxZ]; dsimp only [xZ]; field_simp [h8z]
  have h16y : 16 * ((yZ.val : ℤ) : ZMod N) = ((nsU k : ℤ) : ZMod N) := by
    rw [hyZ]; dsimp only [yZ]; field_simp [h16z]
  have h4k : 4 * (k : ZMod N) = ((nsU k : ℤ) : ZMod N) - 1 := by
    simp only [nsU, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]; ring
  have hΔ_vc : ((⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ : VariableChange ℤ) • nsCurve2 k).Δ = (N : ℤ) := by
    rw [variableChange_Δ, Δ_nsCurve2 hN_eq]; simp
  refine tamagawaProduct_of_I1_abs (nsCurve2 k) (N := N) hN.out
    (by rw [Δ_nsCurve2 hN_eq, abs_of_nonneg (Nat.cast_nonneg N)])
    ⟨1, (xZ.val : ℤ), 0, (yZ.val : ℤ)⟩ ?_
  rw [isTateTerminal_I_add_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ h8z
    simp only [variableChange_def, Units.val_one, inv_one, one_pow, one_mul, zero_mul,
      sub_zero, add_zero, mul_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    linear_combination h8x + h16y
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ h64z
    simp only [variableChange_def, Units.val_one, inv_one, one_pow, one_mul, zero_mul,
      sub_zero, add_zero, mul_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg]
    have h8x2 : 64 * ((xZ.val : ℤ) : ZMod N) ^ 2 = ((nsU k : ℤ) : ZMod N) ^ 2 := by
      have := congrArg (· ^ 2) h8x; linear_combination this
    have h4k_8x : 32 * (k : ZMod N) * ((xZ.val : ℤ) : ZMod N) =
        -(((nsU k : ℤ) : ZMod N) - 1) * ((nsU k : ℤ) : ZMod N) := by
      have := congrArg₂ (· * ·) h4k h8x; linear_combination this
    linear_combination 3 * h8x2 + 4 * h4k_8x - 4 * h16y - hu_sq
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ h512z
    simp only [variableChange_def, Units.val_one, inv_one, one_pow, one_mul, zero_mul,
      sub_zero, add_zero, mul_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_one, Int.cast_neg, Int.cast_zero]
    have h8x3 : 512 * ((xZ.val : ℤ) : ZMod N) ^ 3 = -((nsU k : ℤ) : ZMod N) ^ 3 := by
      have := congrArg (· ^ 3) h8x; linear_combination this
    have h4k_x2 : 256 * (k : ZMod N) * ((xZ.val : ℤ) : ZMod N) ^ 2 =
        (((nsU k : ℤ) : ZMod N) - 1) * ((nsU k : ℤ) : ZMod N) ^ 2 := by
      have h8x2 : 64 * ((xZ.val : ℤ) : ZMod N) ^ 2 = ((nsU k : ℤ) : ZMod N) ^ 2 := by
        have := congrArg (· ^ 2) h8x; linear_combination this
      have := congrArg₂ (· * ·) h4k h8x2; linear_combination this
    have h16y2 : 256 * ((yZ.val : ℤ) : ZMod N) ^ 2 = ((nsU k : ℤ) : ZMod N) ^ 2 := by
      have := congrArg (· ^ 2) h16y; linear_combination this
    have hxy : 128 * ((xZ.val : ℤ) : ZMod N) * ((yZ.val : ℤ) : ZMod N) =
        -((nsU k : ℤ) : ZMod N) ^ 2 := by
      have := congrArg₂ (· * ·) h8x h16y; linear_combination this
    linear_combination h8x3 + 2 * h4k_x2 - 64 * h8x - 2 * h16y2 - 4 * hxy +
      ((nsU k : ℤ) : ZMod N) * hu_sq
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [variableChange_def, b₂, Units.val_one, inv_one, one_pow, one_mul,
      zero_mul, sub_zero, add_zero, mul_zero, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    intro h0
    have h2b : 2 * ((1 : ZMod N) + 4 * (k : ZMod N) + 12 * ((xZ.val : ℤ) : ZMod N)) =
        -((nsU k : ℤ) : ZMod N) := by linear_combination 2 * h4k + 3 * h8x
    have hu0 : ((nsU k : ℤ) : ZMod N) = 0 := by linear_combination h2b - 2 * h0
    exact zmod_nsU_ne_zero hN_eq hu0
  · rw [hΔ_vc]; simp
  · rw [hΔ_vc]
    intro hdvd
    have hnat : N ^ 2 ∣ N := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    have hle : N ^ 2 ≤ N := Nat.le_of_dvd hN.out.pos hnat
    have hN2' : 2 ≤ N := hN.out.two_le
    nlinarith

/-! ### 7. Unimodular integral identifications for `73, 89, 113, 233` -/

theorem ns_73a1 : nsCurve1 (-1) = ⟨1, -1, 0, 4, -3⟩ := rfl
theorem ns_73a2 : nsCurve2 (-1) = ⟨1, -1, 0, -1, 0⟩ := rfl
theorem ns_89b1 : nsCurve1 1 = ⟨1, 1, 0, 4, 5⟩ := rfl
theorem ns_89b2 : nsCurve2 1 = ⟨1, 1, 0, -1, 0⟩ := rfl

theorem ns_113a1 : (⟨1, 1, 0, 0⟩ : VariableChange ℤ) • nsCurve1 (-2) = ⟨1, 1, 1, 3, -4⟩ := by
  ext <;> decide

theorem ns_113a2 : (⟨1, 1, 0, 0⟩ : VariableChange ℤ) • nsCurve2 (-2) = ⟨1, 1, 1, -2, -2⟩ := by
  ext <;> decide

theorem ns_233a1 : (⟨1, -1, 0, 1⟩ : VariableChange ℤ) • nsCurve1 3 = ⟨1, 0, 1, 0, 11⟩ := by
  ext <;> decide

theorem ns_233a2 : (⟨1, -1, 0, 1⟩ : VariableChange ℤ) • nsCurve2 3 = ⟨1, 0, 1, -5, 3⟩ := by
  ext <;> decide

end TauTrack.NeumannSetzer