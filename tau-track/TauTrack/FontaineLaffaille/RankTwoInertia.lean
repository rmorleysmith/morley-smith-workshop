module

public import TauTrack.FontaineLaffaille.RankTwoNonsplit
import all Mathlib.Basic.Logic.Basic
import all Mathlib.NumberTheory.Padics.Complex
import all Mathlib.RingTheory.Valuation.Discrete.Basic
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
import all TauCeti.NumberTheory.LocalField.Uniformizer
import Aesop.Search.Queue
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.QuotSMulTop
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
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.GroupWithZero.Bounds
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Regular.Pi
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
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
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Factorial
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.Relrank
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.ConjAct
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Order.Fin.SuccAboveOrderIso
import Mathlib.Order.Monotone.Extension
import Mathlib.Order.Monotone.Odd
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.DivisionRing
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.CompatibleRoots
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.GroupAction.Equiv
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.ExteriorPower
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.Projective.Semilinear
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.ZMod.Span.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.Algebra.MonoidAlgebra.TensorProduct
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Ring.SpectralIdempotent
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.InnerProductSpace.StrictCauchySchwarz
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Finite.Dual
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Basic.Real.Sign
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Linear.Yoneda
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Multiset.Filter
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Nat.Carry
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.Embeddings
import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.FieldTheory.Separable.FractionRing.Basic
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.DoubleCoset.Cover
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.Ideals
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Reverse
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.Even
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Basic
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
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.TotallyRamified
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.Order.Hom.Basic
import TauCeti.Order.Interval.Set.Pi
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.NormSplit.PGroup
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Rep.Projective
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdjoinRoot.Idempotent
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.DiscreteValuationRing.Monogenic
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.Henselian.Factorization
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Radical
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.Henselization.Section
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Nakayama
import TauCeti.RingTheory.Idempotents.Polynomial
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.LocalRing.RamificationGroup.UnitFiltration
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.UniversalFactorizationRing
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.QuasiFinite.ZariskisMainTheorem
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Subsemiring.SpanSingleton
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.Unramified.Section.Idempotent
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Orthogonality
import TauCeti.RingTheory.Valuation.RootMonic
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.DirectedIntersection
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Burnside
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Step
import TauCeti.Topology.Algebra.Group.Profinite.Section
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all TauTrack.FontaineLaffaille.WildGalois

/-!
# Fontaine–Laffaille in rank two: `T*(M)` does not split on inertia

For `1 ≤ j ≤ p − 2`, `u₀, u, c ∈ 𝔽_p^×`, inertia acts on `T*(M) = Hom(M, crisPeriod)` by
`(ω^j, b; 0, 1)` (`RankTwoGalois`). Here `b` is not a coboundary on `I_{ℚ_p}`.

* **`isUniformizer_neg_p`**: `−p` is a uniformizer of `ℚ_p` (TauCeti's `IsUniformizer`).
* **`exists_mem_inertia_kummerRed_eq`**: `ζ̄ = ω` takes every value `a ∈ 𝔽_p^×` on `I_{ℚ_p}`.
  TauCeti's Kummer character of a uniformizer is onto (`inertiaKummerCharacter_surjective`), and a
  Teichmüller lift of `a` reduces to `a`. **`exists_mem_inertia_omega_eq`**: the same for Mathlib's
  `modularCyclotomicCharacter`.
* **`exists_mem_inertia_kummerRed_pow_ne_one`**: some `σ ∈ I_{ℚ_p}` has `ω(σ)^j ≠ 1`
  (take `ω(σ)` a generator of `𝔽_p^×`).
* `galWild_mul`: `σ ↦ galWild σ` is multiplicative.
* `gal_eq_self_of_inertia`: an inertia-stable line on which restriction to `M_0(u₀)` is nonzero is
  fixed pointwise, since inertia acts trivially on the quotient `T*(M_0(u₀))`.
* **`gal_eq_smul_of_inertia_fixed`**: a morphism `f` fixed by inertia, with `f ∘ ι ≠ 0`, spans a
  `G_{ℚ_p}`-stable line. For `τ ∈ G_{ℚ_p}`, `τ f − μ f` lies in `T*(M_j(u))` and is fixed by
  inertia (`I` is normal), while inertia acts there by `ω^j ≠ 1`.
* **`not_exists_inertia_splitting`**: for `c ≠ 0` no line of `T*(M)` outside the sub is stable
  under `I_{ℚ_p}`; with `not_exists_galois_splitting`.

Classical: inflation–restriction for `H^1(ℚ_p, 𝔽_p(ω^j))`, whose unramified part vanishes as
`ω^j` is nontrivial on inertia; the surjectivity of the tame character (Serre 1972, §1).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `ω` is onto on inertia -/

/-- **`−p` is a uniformizer of `ℚ_p`**: `−1` has normalized valuation `0`. -/
theorem isUniformizer_neg_p :
    IsUniformizer ℚ_[p]
      (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) := by
  have e : Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero)) =
      -1 * padicPrimeUnit p := Units.ext (by simp [coe_padicPrimeUnit])
  have h1 : normalizedValuation ℚ_[p] (-1) = 1 := by
    have h := map_mul (normalizedValuation ℚ_[p]) (-1) (-1)
    rw [neg_one_mul, neg_neg, map_one] at h
    have h' := congrArg Multiplicative.toAdd h
    rw [toAdd_mul, toAdd_one] at h'
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
  rw [isUniformizer_def, e, map_mul, h1, one_mul]
  exact isUniformizer_padicPrimeUnit p

/-- **`ζ̄ = ω` takes every value of `𝔽_p^×` on inertia.** -/
theorem exists_mem_inertia_kummerRed_eq {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {a : ZMod p} (ha : a ≠ 0) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      σ ∈ inertiaSubgroup ℚ_[p] ∧ kummerRed σ π = a := by
  obtain ⟨c, hc1, hc⟩ := exists_pow_eq_one_mk_eq ha
  have hc1' : (c : PadicAlgCl p) ^ (p - 1) = 1 := by
    rw [← SubmonoidClass.coe_pow, hc1, OneMemClass.coe_one]
  have : NeZero (p - 1) := ⟨by have := hp.out.two_le; omega⟩
  obtain ⟨⟨σ, hσ⟩, hσc⟩ := inertiaKummerCharacter_surjective (isUniformizer_neg_p (p := p))
    (p - 1) (coprime_ringChar_padic not_dvd_sub_one)
    (rootsOfUnity.mkOfPowEq (c : PadicAlgCl p) hc1')
  refine ⟨σ, hσ, ?_⟩
  rw [← redRoot_inertiaKummerCharacter_neg_p σ hπ hσ, hσc, rootsOfUnity.coe_mkOfPowEq]
  apply (algebraMap (ZMod p) 𝓀[PadicAlgCl p]).injective
  rw [← residue_eq_algebraMap_redRoot hc1, residue_eq_algebraMap_of_mk_eq hc]

/-- **`ω` is onto `𝔽_p^×` on inertia**, for Mathlib's `modularCyclotomicCharacter`. -/
theorem exists_mem_inertia_omega_eq (a : (ZMod p)ˣ) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] ∧
      modularCyclotomicCharacter (PadicAlgCl p)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv = a := by
  intro _ _
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  obtain ⟨σ, hσ, hk⟩ := exists_mem_inertia_kummerRed_eq hπ a.ne_zero
  exact ⟨σ, hσ, Units.ext ((kummerRed_eq_omega σ hπ).symm.trans hk)⟩

/-- **Some `σ ∈ I_{ℚ_p}` has `ω(σ)^j ≠ 1`** for `1 ≤ j ≤ p − 2`: take `ω(σ)` a generator of
`𝔽_p^×`, of order `p − 1`. -/
theorem exists_mem_inertia_kummerRed_pow_ne_one {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      σ ∈ inertiaSubgroup ℚ_[p] ∧ kummerRed σ π ^ j ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨σ, hσ, hk⟩ := exists_mem_inertia_kummerRed_eq hπ g.ne_zero
  refine ⟨σ, hσ, ?_⟩
  rw [hk, ← Units.val_pow_eq_pow_val, Ne, Units.val_eq_one]
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega)

/-! ## Inertia-stable lines -/

/-- `σ ↦ galWild σ` is multiplicative. -/
theorem galWild_mul (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : WildPeriod p) :
    galWild (σ * τ) x = galWild σ (galWild τ x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [galWild_mk, galWild_mk, galWild_mk]
  congr 1

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **An inertia-stable line with `f ∘ ι ≠ 0` is fixed by inertia**: inertia acts trivially on
`T*(M_0(u₀))` (`extIncl_comp_gal_of_inertia`), so the eigenvalue is `1`. -/
theorem gal_eq_self_of_inertia {j : ℕ} (hj1 : 1 ≤ j) {u₀ u c : ZMod p} (hu₀ : u₀ ≠ 0)
    (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) (hf : extIncl j hj1 u₀ u c ≫ f ≠ 0)
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {l : ZMod p}
    (hl : ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = l • f.hom m)
    (m : ZMod p × ZMod p) : (f ≫ crisPeriodGal σ hϖ).hom m = f.hom m := by
  have h := extIncl_comp_gal_of_inertia hϖ hj1 σ hσ hu₀ f
  have h1 : (f ≫ crisPeriodGal σ hϖ).hom ((1 : ZMod p), (0 : ZMod p)) =
      f.hom ((1 : ZMod p), (0 : ZMod p)) := congrArg (fun g ↦ g.hom (1 : ZMod p)) h
  have hx : f.hom ((1 : ZMod p), (0 : ZMod p)) ≠ 0 := fun h0 ↦
    hf (hom_ext (LinearMap.ext_ring h0))
  have hl1 : l = 1 := by
    have e : (l - 1) • f.hom ((1 : ZMod p), (0 : ZMod p)) = 0 := by
      rw [sub_smul, one_smul, ← hl, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hx)
  rw [hl m, hl1, one_smul]

/-- **A morphism fixed by inertia, with `f ∘ ι ≠ 0`, spans a `G_{ℚ_p}`-stable line.** Write
`f(e₀) = t mod p` with `t^{p−1} = u₀` and `τ t = η t`, `μ = η mod p`. Then `y = τ f(e_j) − μ f(e_j)`
has `φ_j y = u y`, so is a vector of `T*(M_j(u))`, and is fixed by inertia (`I` is normal). Inertia
acts on `T*(M_j(u))` by `ω^j`, which is not `1` on some `σ₀ ∈ I`. So `y = 0`. -/
theorem gal_eq_smul_of_inertia_fixed {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ)
    (hf : extIncl j hj1 u₀ u c ≫ f ≠ 0)
    (hfix : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] →
      ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = f.hom m)
    (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ μ : ZMod p, ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal τ hϖ).hom m = μ • f.hom m := by
  have hp2 := hp.out.two_le
  obtain ⟨h0, h1, hφ0, hφ1⟩ := (homExtEquiv hj1 (crisPeriod hϖ) f).2
  have h0' : f.hom ((1 : ZMod p), (0 : ZMod p)) ∈ (crisPeriod hϖ).fil 0 := h0
  have hφ0' : (crisPeriod hϖ).phi 0 ⟨f.hom (1, 0), h0'⟩ = u₀ • f.hom (1, 0) := hφ0
  have h1' : f.hom ((0 : ZMod p), (1 : ZMod p)) ∈ (crisPeriod hϖ).fil (j : ℤ) := h1
  have hφ1' : (crisPeriod hϖ).phi j ⟨f.hom (0, 1), h1'⟩ =
      c • f.hom (1, 0) + u • f.hom (0, 1) := hφ1
  obtain ⟨_, g1, _, gφ1⟩ := (homExtEquiv hj1 (crisPeriod hϖ) (f ≫ crisPeriodGal τ hϖ)).2
  have g1' : (f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) ∈
      (crisPeriod hϖ).fil (j : ℤ) := g1
  have gφ1' : (crisPeriod hϖ).phi j ⟨(f ≫ crisPeriodGal τ hϖ).hom (0, 1), g1'⟩ =
      c • (f ≫ crisPeriodGal τ hϖ).hom (1, 0) + u • (f ≫ crisPeriodGal τ hϖ).hom (0, 1) := gφ1
  have hx0 : f.hom ((1 : ZMod p), (0 : ZMod p)) ≠ 0 := fun h ↦
    hf (hom_ext (LinearMap.ext_ring h))
  obtain ⟨t, ht, htx⟩ := exists_lift_pow_eq hϖ hu₀ hx0 h0' hφ0'
  have hc : ‖(((u₀.val : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_mk_eq_algebraMap hu₀ (mk_natCast_val u₀)
  have ht0 : t ≠ 0 := fun h ↦ by
    have := norm_eq_one_of_pow_eq (n := p - 1) (x := (t : PadicAlgCl p)) (by omega)
      (by rw [← SubmonoidClass.coe_pow, ht]; exact hc)
    rw [h, ZeroMemClass.coe_zero, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨η, hη, hη1⟩ := exists_galInteger_eq_mul_of_pow τ ht0 (n := p - 1) (by
    rw [← SubmonoidClass.coe_pow, ht, Subring.coe_natCast, map_natCast])
  set μ := redRoot (η : PadicAlgCl p)
  have key : galWild τ (Ideal.Quotient.mk (pIdeal p) t) = μ • Ideal.Quotient.mk (pIdeal p) t := by
    rw [galWild_mk, hη, map_mul, mk_eq_algebraMap_redRoot hη1, Algebra.smul_def, mul_comm]
  have k0 : (f ≫ crisPeriodGal τ hϖ).hom ((1 : ZMod p), (0 : ZMod p)) = μ • f.hom (1, 0) :=
    (congrArg (galWild τ) htx.symm).trans (key.trans (congrArg (fun x : WildPeriod p ↦ μ • x)
      htx))
  -- `y = τ f(e_j) − μ f(e_j)` is a vector of `T*(M_j(u))`
  obtain ⟨y, hy⟩ : ∃ y : crisPeriod hϖ,
      y = (f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) - μ • f.hom (0, 1) :=
    ⟨_, rfl⟩
  have hym : y ∈ (crisPeriod hϖ).fil (j : ℤ) := by
    rw [hy]
    exact sub_mem g1' (Submodule.smul_mem _ μ h1')
  have hφy : (crisPeriod hϖ).phi j ⟨y, hym⟩ = u • y := by
    have e : (⟨y, hym⟩ : (crisPeriod hϖ).fil (j : ℤ)) =
        ⟨_, g1'⟩ - μ • (⟨_, h1'⟩ : (crisPeriod hϖ).fil (j : ℤ)) := Subtype.ext hy
    rw [e, map_sub, map_smul, gφ1', hφ1', k0, hy]
    module
  obtain ⟨gr, hgr⟩ : ∃ gr : concentrated (0 : ZMod p)
      (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶ crisPeriod hϖ, gr.hom 1 = y :=
    ⟨_, congrArg Subtype.val
      ((homRankOneEquiv (crisPeriod hϖ) u (j : ℤ)).apply_symm_apply ⟨y, hym, hφy⟩)⟩
  -- inertia fixes `y`, and acts on it by `ω^j`
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  obtain ⟨σ₀, hσ₀, hk⟩ := exists_mem_inertia_kummerRed_pow_ne_one hπ hj1 hj
  have e1 := hom_rankOne_cris_inertia hϖ σ₀ hπ hσ₀ hu hj gr
  have hconj : τ⁻¹ * σ₀ * τ ∈ inertiaSubgroup ℚ_[p] :=
    (show (inertiaSubgroup ℚ_[p]).Normal from inferInstance).conj_mem' σ₀ hσ₀ τ
  have A : (crisPeriodGal σ₀ hϖ).hom ((f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p))) =
      (f ≫ crisPeriodGal τ hϖ).hom (0, 1) := by
    have hfx : galWild (τ⁻¹ * σ₀ * τ) (f.hom ((0 : ZMod p), (1 : ZMod p))) = f.hom (0, 1) :=
      hfix _ hconj _
    calc galWild σ₀ (galWild τ (f.hom ((0 : ZMod p), (1 : ZMod p))))
        = galWild (σ₀ * τ) (f.hom ((0 : ZMod p), (1 : ZMod p))) := (galWild_mul _ _ _).symm
      _ = galWild (τ * (τ⁻¹ * σ₀ * τ)) (f.hom ((0 : ZMod p), (1 : ZMod p))) := by
          congr 1
          group
      _ = galWild τ (galWild (τ⁻¹ * σ₀ * τ) (f.hom ((0 : ZMod p), (1 : ZMod p)))) :=
          galWild_mul _ _ _
      _ = galWild τ (f.hom ((0 : ZMod p), (1 : ZMod p))) := by rw [hfx]
  have B : (crisPeriodGal σ₀ hϖ).hom (f.hom ((0 : ZMod p), (1 : ZMod p))) = f.hom (0, 1) :=
    hfix σ₀ hσ₀ _
  have e2 : (gr ≫ crisPeriodGal σ₀ hϖ).hom 1 = gr.hom 1 := by
    change (crisPeriodGal σ₀ hϖ).hom (gr.hom 1) = gr.hom 1
    rw [hgr, hy, map_sub, map_smul, A, B]
  have hy0 : y = 0 := by
    have e3 : (kummerRed σ₀ π ^ j - 1) • gr.hom 1 = 0 := by
      rw [sub_smul, one_smul, ← e1, e2, sub_self]
    rw [← hgr]
    exact (smul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hk)
  have k1 : (f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) = μ • f.hom (0, 1) := by
    rw [hy] at hy0
    exact sub_eq_zero.1 hy0
  refine ⟨μ, fun m ↦ ?_⟩
  have e4 : m.1 • (μ • f.hom ((1 : ZMod p), (0 : ZMod p))) +
      m.2 • (μ • f.hom ((0 : ZMod p), (1 : ZMod p))) =
        μ • (m.1 • f.hom ((1 : ZMod p), (0 : ZMod p)) +
          m.2 • f.hom ((0 : ZMod p), (1 : ZMod p))) := by
    rw [smul_add, smul_comm m.1 μ, smul_comm m.2 μ]
  exact (extHom_apply hj1 (f ≫ crisPeriodGal τ hϖ) m).trans
    ((congrArg₂ (fun a b : crisPeriod hϖ ↦ m.1 • a + m.2 • b) k0 k1).trans
      (e4.trans (congrArg (fun x : crisPeriod hϖ ↦ μ • x) (extHom_apply hj1 f m).symm)))

/-- **`T*(M)` does not split on inertia for `c ≠ 0`**: no line of `T*(M)` outside the sub
`T*(M_j(u))` is stable under `I_{ℚ_p}`. Equivalently, the cocycle `b` of `(ω^j, b; 0, 1)` is not
a coboundary on inertia. An inertia-stable line is fixed by inertia (`gal_eq_self_of_inertia`),
hence `G_{ℚ_p}`-stable (`gal_eq_smul_of_inertia_fixed`), against `not_exists_galois_splitting`. -/
theorem not_exists_inertia_splitting {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ, extIncl j hj1 u₀ u c ≫ f ≠ 0 ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] →
        ∃ l : ZMod p, ∀ m : ZMod p × ZMod p,
          (f ≫ crisPeriodGal σ hϖ).hom m = l • f.hom m := by
  rintro ⟨f, hf, hI⟩
  have hfix : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] →
      ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = f.hom m := fun σ hσ m ↦ by
    obtain ⟨l, hl⟩ := hI σ hσ
    exact gal_eq_self_of_inertia hϖ hj1 hu₀ f hf hσ hl m
  exact not_exists_galois_splitting hϖ hj1 hj hu₀ hu hc
    ⟨f, hf, gal_eq_smul_of_inertia_fixed hϖ hj1 hj hu₀ hu f hf hfix⟩

end TauTrack.FontaineLaffaille
