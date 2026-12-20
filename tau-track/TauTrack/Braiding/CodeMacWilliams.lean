module

public import TauTrack.Braiding.WorkedGluing
public import TauCeti.InformationTheory.Coding.Discriminant
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.CoordinateDiscriminant
public import TauCeti.Algebra.Group.AddChar.Basic
import all Mathlib.Algebra.Group.Subgroup.Defs
import all Mathlib.Algebra.Module.Submodule.Defs
import all Mathlib.Data.Fintype.Card
import all Mathlib.Data.Fintype.Defs
import all Mathlib.InformationTheory.Hamming
import all TauCeti.Algebra.AddCircle
import all TauCeti.Algebra.Module.ZLattice.Determinant
import all TauCeti.Algebra.Module.ZLattice.Dual
import all TauCeti.Algebra.Module.ZLattice.RealModel
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Coordinate
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.InformationTheory.Coding.EuclideanDual
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.CoordinatePower
import all TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Pi
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard
import all TauCeti.LinearAlgebra.IntegralLattice.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.CoordinateDiscriminant
import all TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
import all TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Signature
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import all TauTrack.Braiding.LatticeTheta
import all TauTrack.Braiding.Semion
import all TauTrack.Braiding.WorkedGluing
import all TauTrack.Hub.CodeTheta
import Aesop.Search.Queue
import Mathlib.Combinatorics.Quiver.SingleObj
import Mathlib.Data.Fintype.Shrink
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ShrinkingLemma
import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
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
import ImportGraph.Lean.Environment
import ImportGraph.Lean.List
import ImportGraph.Lean.PHashSet
import ImportGraph.Lean.Syntax
import ImportGraph.Util.Modules
import ImportGraph.WorkspaceModel.Summary.Cache
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.DirectSum.AddChar
import Mathlib.Algebra.Field.ModEq
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Antidiag.Tendsto
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Regular.Pi
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Control.Lawful
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Enum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.GroupTheory.Perm.ConjAct
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteSpan
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.ZMatrix
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.Logic.Equiv.Pairwise
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.QExpansionInjective
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Monotone.Odd
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.Probability.Independence.Integration
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.ENNReal
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring.NamePowerVars
import Mathlib.Tactic.Simproc.IsIndecomposable
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.ExtrClosure
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.WithTopology
import Plausible.ArbitraryFueled
import TauCeti.Algebra.BigOperators.Finset.Fiber
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Field.HalfInteger
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.Fourier.Poisson.Periodic
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Real.Sign
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Int.CongrAllPrimes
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
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Factorization.GcdSplit
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Totient
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Eight
import TauCeti.Data.ZMod.ExactDivisor
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.Data.ZMod.Units
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Rank
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.BilinearForm.Even.Henselian
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Odd.LocalRing
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum.AffineLagrangian
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.VanDerBlij
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.CosetNorm
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Metabolic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.LinearAlgebra.QuadraticForm.Even
import TauCeti.LinearAlgebra.QuadraticForm.FourSquares
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.SesquilinearForm.TorsionFree
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Unimodular
import TauCeti.NumberTheory.IntegralLattice.Localization.Characteristic
import TauCeti.NumberTheory.IntegralLattice.UnimodularGenus
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.Padics.BilinearForm.OddUnimodular
import TauCeti.NumberTheory.Padics.BilinearForm.Unimodular
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Preorder.Finite
import TauCeti.Order.SupIndep
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.Valuation.FinsetDvd
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Basic
import TauCeti.GroupTheory.Finiteness
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Metabolic

/-!
# Codes and MacWilliams: the Weil representation of `n` semions (S76)

A binary code `C ≤ (ℤ/2)^ι` is a subgroup of the discriminant module of `A(0) = 2ℤ^ι` (form
`x·y/2`): `n` semions, `(ℤ/2)^ι` with `q(a) = wt(a)/4` (Tau Ceti's `coordinatePower` and
`coordinatePower_zmodStandard_two_quadratic`). Its Weil operators act on the weight functions
`g_{X,Y}(a) = X^{n − wt a} Y^{wt a}` (`wordWeight`) by the substitutions of coding theory:

* `weilS_wordWeight`: `S g_{X,Y} = 2^{−n/2} g_{X+Y, X−Y}`;
* `weilT_wordWeight`: `T g_{X,Y} = g_{X, iY}`.

Poisson summation over a subgroup, `Σ_{h ∈ H} (S g)(h) = |A|^{−1/2} |H| Σ_{y ∈ H^⊥} g(y)`
(`sum_weilS_subgroup`; for isotropic `H` this is the `0`-row of condensation, `R S_A = S_B R`,
`isotropicRes_comp_weilS`, but no isotropy is needed), then gives

* **MacWilliams** for every binary code (`sum_wordWeight_add_sub`):
  `Σ_{c ∈ C} g_{X+Y, X−Y}(c) = |C| Σ_{y ∈ C^⊥} g_{X,Y}(y)`, and at `X = Y = 1`, `|C| |C^⊥| = 2^n`
  (`card_mul_card_orthogonalComplement_semions`);
* **Gleason's two invariances**: the weight enumerator of a self-dual code is invariant under
  `(X, Y) ↦ ((X + Y)/√2, (X − Y)/√2)` (`sum_wordWeight_gleasonS`), that of a doubly even code under
  `Y ↦ iY` (`sum_wordWeight_gleasonT`);
* **the length of a Type II code is a central charge**: the Gauss-sum invariant of `n` semions is
  `n mod 8` (`gaussSign_semions`), and a doubly even self-dual code is a Lagrangian, so `8 ∣ n`
  (`eight_dvd_card_of_lagrangian`).

On the theta side, the coset values of `A(0)` are `θ_{c̃ + A(0)} = Π_i θ_{c_i} =
θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}` (`thetaCoset_codeZero`, `thetaCoset_codeZero_eq_wordWeight`): the
theta vector of `A(0)` on the glue classes is the weight function `g_{θ₃(2τ), θ₂(2τ)}`, and
condensing it along a doubly even code (the glue route of `WorkedGluing`) is the weight enumerator
(`thetaSeries_codeLattice_eq_wordWeight`).

The theta vector of `A(0)` is the weight function on all of `(ℤ/2)^ι`. `semionsIsometry` identifies
`semions ι` with the module of the theta vector (`latticeModule`, `LatticeTheta`) by Tau Ceti's
reduction mod `2` and its real-model isometry, and `thetaVec_semionsIsometry` gives
`Θ_{A(0)}(τ)(c) = g_{θ₃(2τ), θ₂(2τ)}(c)`. The Weil operators are natural for isometries
(`weilS_isometry_apply`, `weilT_isometry_apply`), so the `S`- and `T`-laws of the theta vector
become MacWilliams' substitution and `Y ↦ iY` on `(θ₃(2τ), θ₂(2τ))`
(`wordWeight_cosetTheta_S_smul`, `wordWeight_cosetTheta_one_vadd`). At `n = 2` this is Jacobi's
inversion of `θ₃(2τ)`, `θ₂(2τ)` (`cosetTheta_S_smul_two`). Condensing along a Type II code,
Gleason's invariances give the `S`- and `T`-laws of `Θ_{A(C)}` from the coding side
(`thetaSeries_codeLattice_S_smul`, `thetaSeries_codeLattice_one_vadd`); for the Hamming code this
is the weight-`4` law of `E₄` (`thetaSeries_hamming8_S_smul`).

Classical: MacWilliams (1963), Gleason (1970), and the theta series of Construction A as the weight
enumerator at `(θ₃(2τ), θ₂(2τ))` (Broué–Enguehard 1972; Conway–Sloane, *SPLAG* Ch. 7 `[memory]`).
Tau Ceti proves MacWilliams over finite fields and rings by character sums
(`natCard_mul_weightEnumerator_euclideanDual`), both invariances as polynomial identities
(`aeval_weightEnumerator_add_sub_of_isSelfDual`, `IsDoublyEven.aeval_weightEnumerator_mul_I`) and
`8 ∣ n` from them (`IsTypeII.eight_dvd_card`), and the modularity of the theta series of even
unimodular lattices analytically; here they are the Weil `S`, `T` and the central charge of the
braiding of `n` semions, joined to the theta vector of `A(0)`.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauTrack.Braiding.WeilOwn
open TauCeti FiniteQuadraticModule Complex
open scoped UpperHalfPlane

/-! ## Poisson summation over a subgroup -/

section Poisson

variable {A : FiniteQuadraticModule} [Fintype A] {H : AddSubgroup A} [Fintype H]

/-- **Poisson summation over a subgroup**: `Σ_{h ∈ H} (S g)(h) = |A|^{−1/2} |H| Σ_{y ∈ H^⊥} g(y)`.
No isotropy is needed. -/
theorem sum_weilS_subgroup [Fintype (A.toFiniteBilinearModule.orthogonalComplement H)]
    (g : A → ℂ) :
    ∑ h : H, weilS A g h = (√(Nat.card A) : ℂ)⁻¹ * Fintype.card H *
      ∑ y : A.toFiniteBilinearModule.orthogonalComplement H, g y := by
  classical
  simp only [weilS_apply, finsum_eq_sum_of_fintype]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  congr 1
  have hterm (y : A) : ∑ h : H, expCircle (-A.toFiniteBilinearModule.pairing h y) * g y =
      if y ∈ A.toFiniteBilinearModule.orthogonalComplement H then Fintype.card H * g y
      else 0 := by
    rw [← Finset.sum_mul]
    split_ifs with hy
    · rw [sum_expCircle_pairing_of_mem hy]
    · rw [sum_expCircle_pairing_of_not_mem hy, zero_mul]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_subtype _ (fun y ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    fun y ↦ (Fintype.card H : ℂ) * g y

end Poisson

/-! ## `n` semions and weight functions -/

section Semions

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **`n` semions**: TauCeti's coordinate module `(ℤ/2)^ι` with `q(a) = wt(a)/4`, the discriminant
module of `A(0) = √2 ℤ^ι` (`ConstructionA.discriminantQuadraticIsometry`). -/
noncomputable abbrev semions : FiniteQuadraticModule :=
  (FiniteQuadraticModule.zmodStandard 2 even_two).coordinatePower ι

variable {ι}

/-- The weight function `a ↦ X^{n − wt a} Y^{wt a}`, as a product over the coordinates. -/
def wordWeight (X Y : ℂ) (a : ι → ZMod 2) : ℂ := ∏ i, if a i = 0 then X else Y

omit [DecidableEq ι] in
theorem wordWeight_eq (X Y : ℂ) (a : ι → ZMod 2) :
    wordWeight X Y a = X ^ (Fintype.card ι - hammingNorm a) * Y ^ hammingNorm a := by
  rw [wordWeight, TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm]

/-- The pairing character of one semion: `e(−ab/2) = (−1)^{ab}`. -/
theorem expCircle_neg_toRatAddCircle_two (t : ZMod 2) :
    expCircle (-(ZMod.toRatAddCircle 2 t)) = if t = 0 then 1 else -1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, neg_zero, AddChar.map_zero_eq_one]
    simp
  · have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have h10 : (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1 := by simp
    rw [key t ht, h10, ZMod.toRatAddCircle_one, AddChar.map_neg_eq_inv, expCircle_coe]
    have : 2 * ↑Real.pi * I * (((1 / (2 : ℕ) : ℚ)) : ℂ) = ↑Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    norm_num

theorem natCard_semions : Nat.card (semions ι) = 2 ^ Fintype.card ι := by
  simp [Nat.card_eq_fintype_card]

/-- **The Weil `S` of `n` semions acts on weight functions by the MacWilliams substitution**:
`S (X^{n−wt} Y^{wt}) = 2^{−n/2} (X + Y)^{n−wt} (X − Y)^{wt}`. -/
theorem weilS_wordWeight (X Y : ℂ) :
    weilS (semions ι) (wordWeight X Y) =
      (√(2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ • wordWeight (X + Y) (X - Y) := by
  funext a
  rw [weilS_apply, finsum_eq_sum_of_fintype, natCard_semions, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hchar (b : ι → ZMod 2) :
      expCircle (-(semions ι).toFiniteBilinearModule.pairing a b) =
        ∏ i, if a i * b i = 0 then (1 : ℂ) else -1 := by
    rw [FiniteQuadraticModule.coordinatePower_pairing, ← Finset.sum_neg_distrib,
      AddChar.map_sum_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change expCircle (-(ZMod.toRatAddCircle 2 (a i * b i))) = _
    rw [expCircle_neg_toRatAddCircle_two]
  simp_rw [hchar, wordWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (t : ZMod 2) ↦
    (if a i * t = 0 then (1 : ℂ) else -1) * if t = 0 then X else Y)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  generalize a i = u
  by_cases hu : u = 0
  · subst hu
    simp
  · have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    rw [key u hu]
    simp [sub_eq_add_neg]

/-- **MacWilliams from Poisson**: for any binary code `C ≤ (ℤ/2)^ι`,
`Σ_{c ∈ C} (X + Y)^{n − wt c} (X − Y)^{wt c} = |C| Σ_{y ∈ C^⊥} X^{n − wt y} Y^{wt y}`. -/
theorem sum_wordWeight_add_sub (C : AddSubgroup (semions ι)) [Fintype C]
    [Fintype ((semions ι).toFiniteBilinearModule.orthogonalComplement C)] (X Y : ℂ) :
    ∑ c : C, wordWeight (ι := ι) (X + Y) (X - Y) (c : semions ι) = Fintype.card C *
      ∑ y : (semions ι).toFiniteBilinearModule.orthogonalComplement C,
        wordWeight (ι := ι) X Y (y : semions ι) := by
  have h := sum_weilS_subgroup (A := semions ι) (H := C) (wordWeight X Y)
  rw [weilS_wordWeight, natCard_semions] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
  have h0 : (√(2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ ≠ 0 := by
    simp
  rw [mul_assoc] at h
  exact mul_left_cancel₀ h0 h

omit [DecidableEq ι] in
/-- **The Weil `T` of `n` semions multiplies `Y` by `i`**:
`T (X^{n−wt} Y^{wt}) = X^{n−wt} (iY)^{wt}`,
since `e(q(a)) = e(wt a / 4) = i^{wt a}`. -/
theorem weilT_wordWeight (X Y : ℂ) :
    weilT (semions ι) (wordWeight X Y) = wordWeight X (I * Y) := by
  funext a
  rw [weilT_apply, coordinatePower_zmodStandard_two_quadratic, expCircle_coe, wordWeight_eq,
    wordWeight_eq, mul_pow, mul_left_comm]
  congr 1
  have : 2 * ↑Real.pi * I * ((((hammingNorm a : ℚ) / 4 : ℚ)) : ℂ) =
      (hammingNorm a : ℕ) * (↑Real.pi / 2 * I) := by push_cast; ring
  rw [this, Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]

omit [DecidableEq ι] in
/-- Weight functions are homogeneous of degree `n`. -/
theorem wordWeight_mul (t X Y : ℂ) (a : ι → ZMod 2) :
    wordWeight (t * X) (t * Y) a = t ^ Fintype.card ι * wordWeight X Y a := by
  simp only [wordWeight, ← mul_ite]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

omit [DecidableEq ι] in
theorem wordWeight_one_one (a : ι → ZMod 2) : wordWeight 1 1 a = 1 := by
  simp [wordWeight]

omit [DecidableEq ι] in
theorem wordWeight_zero_right (X : ℂ) (a : ι → ZMod 2) :
    wordWeight X 0 a = if a = 0 then X ^ Fintype.card ι else 0 := by
  rw [wordWeight_eq]
  split_ifs with ha
  · rw [ha, hammingNorm_zero]
    simp
  · rw [zero_pow fun h ↦ ha (hammingNorm_eq_zero.mp h), mul_zero]

/-- `|C| |C^⊥| = 2^n`, read off MacWilliams at `X = Y = 1`. -/
theorem card_mul_card_orthogonalComplement_semions (C : AddSubgroup (semions ι)) [Fintype C]
    [Fintype ((semions ι).toFiniteBilinearModule.orthogonalComplement C)] :
    (Fintype.card C : ℂ) *
        Fintype.card ((semions ι).toFiniteBilinearModule.orthogonalComplement C) =
      2 ^ Fintype.card ι := by
  classical
  have h := sum_wordWeight_add_sub C 1 1
  simp only [wordWeight_one_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [← h, show (1 : ℂ) + 1 = 2 by norm_num, sub_self]
  simp only [wordWeight_zero_right]
  have hc (c : C) : ((c : semions ι) = 0) ↔ c = 0 := ZeroMemClass.coe_eq_zero
  simp_rw [hc]
  simp

/-- **Gleason's first invariance**: the weight enumerator of a self-dual binary code is invariant
under `(X, Y) ↦ ((X + Y)/√2, (X − Y)/√2)`, the Weil `S` of `n` semions. -/
theorem sum_wordWeight_gleasonS (C : AddSubgroup (semions ι)) [Fintype C]
    (hC : ∀ y, y ∈ (semions ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C)
    (X Y : ℂ) :
    ∑ c : C, wordWeight (ι := ι) ((√2 : ℂ)⁻¹ * (X + Y)) ((√2 : ℂ)⁻¹ * (X - Y)) (c : semions ι) =
      ∑ c : C, wordWeight (ι := ι) X Y (c : semions ι) := by
  classical
  have : Fintype ((semions ι).toFiniteBilinearModule.orthogonalComplement C) :=
    Fintype.ofFinite _
  let e : (semions ι).toFiniteBilinearModule.orthogonalComplement C ≃ C :=
    Equiv.subtypeEquivRight hC
  have hsum : ∑ y : (semions ι).toFiniteBilinearModule.orthogonalComplement C,
      wordWeight (ι := ι) X Y (y : semions ι) = ∑ c : C, wordWeight (ι := ι) X Y (c : semions ι) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hcard := card_mul_card_orthogonalComplement_semions C
  rw [Fintype.card_congr e] at hcard
  simp_rw [wordWeight_mul]
  rw [← Finset.mul_sum, sum_wordWeight_add_sub, hsum, ← mul_assoc]
  convert one_mul _
  rw [inv_pow, inv_mul_eq_one₀ (by simp), ← Complex.ofReal_pow, ← Complex.ofReal_natCast]
  have hR : (Fintype.card C : ℝ) ^ 2 = 2 ^ Fintype.card ι := by
    rw [← sq] at hcard
    exact_mod_cast hcard
  have h2 : (√2 ^ Fintype.card ι) ^ 2 = (2 : ℝ) ^ Fintype.card ι := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [(sq_eq_sq₀ (by positivity) (by positivity)).mp (h2.trans hR.symm)]

omit [DecidableEq ι] in
/-- **Gleason's second invariance**: the weight enumerator of a doubly even binary code is
invariant under `Y ↦ iY`, the Weil `T` of `n` semions. -/
theorem sum_wordWeight_gleasonT (C : AddSubgroup (ι → ZMod 2)) [Fintype C]
    (hC : ∀ c ∈ C, 4 ∣ hammingNorm c) (X Y : ℂ) :
    ∑ c : C, wordWeight X (I * Y) (c : ι → ZMod 2) = ∑ c : C, wordWeight X Y (c : ι → ZMod 2) := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨k, hk⟩ := hC c c.2
  rw [wordWeight_eq, wordWeight_eq, mul_pow, hk, pow_mul, Complex.I_pow_four, one_pow, one_mul]

omit [DecidableEq ι] in
/-- **The central charge of `n` semions is `n`**: the Gauss-sum invariant of `(ℤ/2)^ι` with
`q = wt/4` is `n mod 8` (Tau Ceti's `gaussSign_pi` and `gaussSign_zmodStandard_two`). -/
theorem gaussSign_semions : (semions ι).gaussSign = Fintype.card ι := by
  have h : (semions ι).gaussSign =
      (FiniteQuadraticModule.pi fun _ : ι ↦ zmodStandard 2 even_two).gaussSign := rfl
  rw [h, gaussSign_pi _ fun _ ↦ isNondegenerate_zmodStandard 2 even_two]
  simp

omit [DecidableEq ι] in
/-- **A Type II code has length divisible by `8`, as a central charge**: a doubly even self-dual
code is a Lagrangian of `n` semions, a metabolic module has Gauss-sum invariant `0` (Tau Ceti's
`gaussSign_eq_zero_of_isMetabolic`), and the invariant of `n` semions is `n mod 8`. -/
theorem eight_dvd_card_of_lagrangian (C : AddSubgroup (semions ι))
    (hE : ∀ c ∈ C, 4 ∣ hammingNorm (ι := ι) (β := fun _ ↦ ZMod 2) c)
    (hD : ∀ y, y ∈ (semions ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C) :
    8 ∣ Fintype.card ι := by
  have hL : (semions ι).IsLagrangian C :=
    ⟨(isIsotropic_coordinatePower_zmodStandard_two_iff C).mpr hE,
      AddSubgroup.ext fun y ↦ (hD y).symm⟩
  have h := gaussSign_eq_zero_of_isMetabolic ⟨C, hL⟩
  rw [gaussSign_semions] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

end Semions

/-! ## The theta side: coset values of `A(0) = 2ℤ^ι` -/

section CosetValues

open TauCeti.IntegralLattice ZLattice TauTrack.Hub.CodeTheta Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : AddSubgroup (ι → ZMod 2))
  (hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual)

omit [Fintype ι] [DecidableEq ι] in
theorem intCast_sub_codeLift_mem {c : ι → ZMod 2} (x : ι → ℤ)
    (hx : (fun i ↦ (x i : ZMod 2)) = c) :
    (fun i ↦ (x i : ℚ)) - codeLift 2 c ∈
      ConstructionA.lattice 2 (⊥ : AddSubgroup (ι → ZMod 2)) := by
  have : (fun i ↦ (x i : ℚ)) - codeLift 2 c = fun i ↦ ((x i - (c i).val : ℤ) : ℚ) := by
    ext i
    simp [codeLift]
  rw [this, ConstructionA.intCast_mem_lattice, AddSubgroup.mem_bot]
  ext i
  subst hx
  simp

/-- The coset `c̃ + A(0)`, parametrised by the integer vectors reducing to `c` mod `2`. -/
noncomputable def cosetEquiv (c : ι → ZMod 2) :
    {x : ι → ℤ // (fun i ↦ (x i : ZMod 2)) = c} ≃ codeZero 2 C hC :=
  Equiv.ofBijective
    (fun x ↦ ⟨_, realModelMap_mem_realModelSub (intCast_sub_codeLift_mem x.1 x.2)⟩) <| by
    constructor
    · intro x y h
      have := (ConstructionA.integralLattice 2 C hC).realModelMap_injective
        (ConstructionA.isPosDef_integralLattice 2 C hC) (congrArg Subtype.val h)
      rw [sub_left_inj] at this
      exact Subtype.ext (funext fun i ↦ by exact_mod_cast congrFun this i)
    · rintro ⟨v, hv⟩
      obtain ⟨y, hy, rfl⟩ := mem_realModelSub_iff.mp hv
      obtain ⟨w, hw, rfl⟩ := (ConstructionA.mem_lattice 2).mp hy
      refine ⟨⟨fun i ↦ w i + (c i).val, ?_⟩, Subtype.ext ?_⟩
      · rw [AddSubgroup.mem_bot] at hw
        ext i
        have := congrFun hw i
        simp only [Pi.zero_apply] at this
        simp [this]
      · show (ConstructionA.integralLattice 2 C hC).realModelMap _ _ =
          (ConstructionA.integralLattice 2 C hC).realModelMap _ _
        congr 1
        ext i
        simp [codeLift]

omit [DecidableEq ι] in
theorem codeVec_add_cosetEquiv (c : ι → ZMod 2)
    (x : {x : ι → ℤ // (fun i ↦ (x i : ZMod 2)) = c}) :
    codeVec 2 C hC c + (cosetEquiv C hC c x : CodeSpace 2 C hC) =
      (ConstructionA.integralLattice 2 C hC).realModelMap
        (ConstructionA.isPosDef_integralLattice 2 C hC) (fun i ↦ (x.1 i : ℚ)) := by
  show _ + (ConstructionA.integralLattice 2 C hC).realModelMap _ _ = _
  rw [← map_add, add_sub_cancel]

/-- **The coset values of `A(0) = 2ℤ^ι`**: `θ_{c̃ + A(0)} = Π_i θ_{c_i}`, with `θ_0 = θ₃(2τ)`,
`θ_1 = θ₂(2τ)` (`Hub.cosetTheta`), from `Hub.tsum_code_factor` on the one-word code `{c}`. -/
theorem thetaCoset_codeZero (c : ι → ZMod 2) (τ : ℍ) :
    thetaCoset (codeZero 2 C hC) (codeVec 2 C hC c) τ = ∏ i, cosetTheta (c i) τ := by
  rw [thetaCoset, ← (cosetEquiv C hC c).tsum_eq]
  have hterm (x : {x : ι → ℤ // (fun i ↦ (x i : ZMod 2)) = c}) :
      cexp (π * I * ((‖codeVec 2 C hC c + (cosetEquiv C hC c x : CodeSpace 2 C hC)‖ ^ 2 : ℝ) : ℂ)
        * τ) = ∏ i, cexp (π * I * (((x.1 i : ℤ) : ℂ) ^ 2 / 2) * τ) := by
    rw [codeVec_add_cosetEquiv, ← Complex.exp_sum]
    congr 1
    rw [← real_inner_self_eq_norm_sq, inner_realModelMap]
    have h1 : (ConstructionA.integralLattice 2 C hC).form (fun i ↦ (x.1 i : ℚ))
        (fun i ↦ (x.1 i : ℚ)) = ((∑ i, x.1 i ^ 2 : ℤ) : ℚ) / 2 := by
      rw [← IntegralLattice.norm_apply]
      exact_mod_cast ConstructionA.integralLattice_norm_intCast 2 C hC x.1
    rw [h1]
    push_cast
    simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  refine (tsum_subtype {x : ι → ℤ | (fun i ↦ (x i : ZMod 2)) = c}
    (fun x : ι → ℤ ↦ ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / 2) * τ))).trans ?_
  have hind (x : ι → ℤ) : Set.indicator {x : ι → ℤ | (fun i ↦ (x i : ZMod 2)) = c}
      (fun x ↦ ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / 2) * τ)) x =
      if (fun i ↦ ((x i : ℤ) : ZMod 2)) ∈ ({c} : Finset (ι → ZMod 2)) then
        ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / 2) * τ) else 0 := by
    rw [Set.indicator_apply]
    exact if_congr (by rw [Finset.mem_singleton]; rfl) rfl rfl
  simp_rw [hind]
  rw [tsum_code_factor (fun p : ℤ ↦ (p : ZMod 2)) {c}
    (fun _ p ↦ cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ)) fun _ ↦ summable_norm_halfTerm τ,
    Finset.sum_singleton]
  rfl

/-- The coset values are the semion weight function at `(θ₃(2τ), θ₂(2τ))`:
`θ_{c̃ + A(0)} = θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}`. -/
theorem thetaCoset_codeZero_eq_wordWeight (c : ι → ZMod 2) (τ : ℍ) :
    thetaCoset (codeZero 2 C hC) (codeVec 2 C hC c) τ =
      wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) c := by
  rw [thetaCoset_codeZero, wordWeight]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [h]
  · have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    rw [key _ h]

/-- **Condensing the theta vector of `A(0)` along a doubly even code gives its weight
enumerator**: `Θ_{A(C)} = Σ_{c ∈ C} θ_{c̃ + A(0)} = Σ_{c ∈ C} θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}`, by
the glue route (`thetaSeries_codeLattice`) and the coset values. -/
theorem thetaSeries_codeLattice_eq_wordWeight
    (hE : (ConstructionA.integralLattice 2 C hC).IsEven) (S : Finset (ι → ZMod 2))
    (hS : ∀ c, c ∈ S ↔ c ∈ C) (τ : ℍ) :
    thetaSeries (codeLattice 2 C hC) τ =
      ∑ c ∈ S, wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) c := by
  rw [thetaSeries_codeLattice 2 C hC hE S hS]
  exact Finset.sum_congr rfl fun c _ ↦ thetaCoset_codeZero_eq_wordWeight C hC c τ

end CosetValues

/-! ## Weil operators along an isometry -/

section Transport

variable {A B : FiniteQuadraticModule}

/-- An isometry of finite quadratic modules preserves the pairing. -/
theorem Isometry.pairing_apply (e : FiniteQuadraticModule.Isometry A B) (x y : A) :
    B.toFiniteBilinearModule.pairing (e x) (e y) = A.toFiniteBilinearModule.pairing x y := by
  rw [← B.polar_eq_pairing, ← A.polar_eq_pairing, QuadraticMap.polar, QuadraticMap.polar,
    ← map_add, e.map_app, e.map_app, e.map_app]

/-- **The Weil `S` is natural for isometries**: `(S_B g)(e a) = S_A (g ∘ e)(a)`. -/
theorem weilS_isometry_apply [Fintype A] [Fintype B] (e : FiniteQuadraticModule.Isometry A B)
    (g : B → ℂ) (a : A) : weilS B g (e a) = weilS A (g ∘ e) a := by
  rw [weilS_apply, weilS_apply, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Nat.card_congr e.toLinearEquiv.toEquiv]
  congr 1
  refine (Fintype.sum_equiv e.toLinearEquiv.toEquiv
    (fun y : A ↦ expCircle (-A.toFiniteBilinearModule.pairing a y) * (g ∘ e) y)
    (fun y : B ↦ expCircle (-B.toFiniteBilinearModule.pairing (e a) y) * g y) fun b ↦ ?_).symm
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
  rw [← Isometry.pairing_apply e a b]
  rfl

/-- **The Weil `T` is natural for isometries**: `(T_B g)(e a) = T_A (g ∘ e)(a)`. -/
theorem weilT_isometry_apply (e : FiniteQuadraticModule.Isometry A B) (g : B → ℂ) (a : A) :
    weilT B g (e a) = weilT A (g ∘ e) a := by
  rw [weilT_apply, weilT_apply, e.map_app]
  rfl

end Transport

/-! ## The theta vector of `A(0)` is the semion weight function -/

section ThetaVector

open TauCeti.IntegralLattice ZLattice TauTrack.Hub.CodeTheta Real Module

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bot_le_euclideanDual :
    AddSubgroup.toZModSubmodule 2 (⊥ : AddSubgroup (ι → ZMod 2)) ≤
      (AddSubgroup.toZModSubmodule 2 (⊥ : AddSubgroup (ι → ZMod 2))).euclideanDual := by
  simp

omit [DecidableEq ι] in
theorem isPosDef_zeroLattice : (ConstructionA.zeroLattice 2 ι).IsPosDef :=
  ConstructionA.isPosDef_integralLattice 2 ⊥ (bot_le_euclideanDual ι)

/-- `A(0) = √2 ℤ^ι` (Tau Ceti's `zeroLattice 2 ι`) in its real model space. -/
noncomputable abbrev aZero :
    Submodule ℤ ((ConstructionA.zeroLattice 2 ι).RealModelSpace (isPosDef_zeroLattice ι)) :=
  (ConstructionA.zeroLattice 2 ι).realModel (isPosDef_zeroLattice ι)

omit [DecidableEq ι] in
theorem isEven_aZero : IsEven (aZero ι) :=
  (isEven_realModel_iff _ _).mpr (ConstructionA.isEven_zeroLattice 2 ι even_two)

omit [DecidableEq ι] in
theorem codeZero_bot_eq :
    codeZero 2 ⊥ (bot_le_euclideanDual ι) = codeLattice 2 ⊥ (bot_le_euclideanDual ι) := by
  show realModelSub _ _ _ = IntegralLattice.realModel _ _
  rw [realModelSub, IntegralLattice.realModel, ConstructionA.integralLattice_carrier]

/-- The coset values of `A(0)` in Tau Ceti's `zeroLattice` form. -/
theorem thetaCoset_aZero (c : ι → ZMod 2) (τ : ℍ) :
    thetaCoset (aZero ι) ((ConstructionA.zeroLattice 2 ι).realModelMap (isPosDef_zeroLattice ι)
      (codeLift 2 c)) τ = wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) c := by
  have h := thetaCoset_codeZero_eq_wordWeight ⊥ (bot_le_euclideanDual ι) c τ
  rw [codeZero_bot_eq] at h
  exact h

/-- **`n` semions are the discriminant module of `A(0)`**, as the module of its theta vector:
Tau Ceti's reduction mod `2` (`ConstructionA.discriminantQuadraticIsometry`), followed by the
isometry of `A(0)` with the rational model of its real model (`ratModelRealModelIsometry`). -/
noncomputable def semionsIsometry :
    FiniteQuadraticModule.Isometry (semions ι) (latticeModule (isEven_aZero ι)) :=
  (ConstructionA.discriminantQuadraticIsometry 2 ι even_two).symm.trans
    (((ConstructionA.zeroLattice 2 ι).ratModelRealModelIsometry
      (isPosDef_zeroLattice ι)).discriminantQuadraticIsometry
        (ConstructionA.isEven_zeroLattice 2 ι even_two))

omit [DecidableEq ι] in
theorem latticeEquiv_symm_semionsIsometry (c : ι → ZMod 2) :
    (latticeEquiv (isEven_aZero ι)).symm (semionsIsometry ι c) =
      (ConstructionA.zeroLattice 2 ι).realModelDiscriminantGroupEquiv (isPosDef_zeroLattice ι)
        ((ConstructionA.discriminantEquiv 2 ι).symm c) := by
  apply (latticeEquiv (isEven_aZero ι)).injective
  rw [AddEquiv.apply_symm_apply]
  exact (ratModelDiscriminantGroupEquiv_realModelDiscriminantGroupEquiv _ _ _).symm

/-- **The theta vector of `A(0)` is the semion weight function at `(θ₃(2τ), θ₂(2τ))`**, on every
class: `Θ_{A(0)}(τ)(c) = θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}`. -/
theorem thetaVec_semionsIsometry (τ : ℍ) (c : ι → ZMod 2) :
    thetaVec (isEven_aZero ι) τ (semionsIsometry ι c) =
      wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) c := by
  have hc : c = fun i ↦ (((c i).val : ℤ) : ZMod 2) := by
    funext i
    simp
  rw [thetaVec, latticeEquiv_symm_semionsIsometry]
  conv_lhs => rw [hc, ConstructionA.discriminantEquiv_symm_intCast,
    realModelDiscriminantGroupEquiv_mk, thetaCosetClass_mk, coe_realModelDualEquiv,
    ConstructionA.coe_dualCarrierIntEquiv_apply]
  rw [← codeLift_eq_intCast]
  exact thetaCoset_aZero ι c τ

omit [DecidableEq ι] in
theorem finrank_aZeroSpace :
    finrank ℝ ((ConstructionA.zeroLattice 2 ι).RealModelSpace (isPosDef_zeroLattice ι)) =
      Fintype.card ι := by
  show finrank ℝ (TensorProduct ℚ ℝ (ι → ℚ)) = _
  rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card]

/-- **The `T`-law of `A(0)` in semion form**: `θ₃(2(τ+1)) = θ₃(2τ)`, `θ₂(2(τ+1)) = i θ₂(2τ)` on
weight functions, from `thetaVec_one_vadd` and `weilT_wordWeight`. -/
theorem wordWeight_cosetTheta_one_vadd (τ : ℍ) (c : ι → ZMod 2) :
    wordWeight (cosetTheta 0 ((1 : ℝ) +ᵥ τ)) (cosetTheta 1 ((1 : ℝ) +ᵥ τ)) c =
      wordWeight (cosetTheta 0 τ) (I * cosetTheta 1 τ) c := by
  have h := congrFun (thetaVec_one_vadd (isEven_aZero ι) τ) (semionsIsometry ι c)
  rw [thetaVec_semionsIsometry, weilT_isometry_apply] at h
  have hg : thetaVec (isEven_aZero ι) τ ∘ semionsIsometry ι =
      wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) :=
    funext (thetaVec_semionsIsometry ι τ)
  rw [hg, weilT_wordWeight] at h
  exact h

/-- **The `S`-law of `A(0)` is MacWilliams**: for `n = 2k`, the theta vector's `S`-law
(`thetaVec_S_smul`) read through `semionsIsometry` and `weilS_wordWeight` is
`g_{A,B}(−1/τ) = (−i)^k τ^k 2^{−n/2} g_{A+B, A−B}(τ)`, `A = θ₃(2τ)`, `B = θ₂(2τ)`. -/
theorem wordWeight_cosetTheta_S_smul {k : ℕ} (hk : Fintype.card ι = 2 * k) (τ : ℍ)
    (c : ι → ZMod 2) :
    wordWeight (cosetTheta 0 (ModularGroup.S • τ : ℍ)) (cosetTheta 1 (ModularGroup.S • τ : ℍ)) c =
      (-I) ^ k * (τ : ℂ) ^ k * ((√(2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ *
        wordWeight (cosetTheta 0 τ + cosetTheta 1 τ) (cosetTheta 0 τ - cosetTheta 1 τ) c) := by
  let _ : MeasurableSpace ((ConstructionA.zeroLattice 2 ι).RealModelSpace
    (isPosDef_zeroLattice ι)) := borel _
  have : BorelSpace ((ConstructionA.zeroLattice 2 ι).RealModelSpace
    (isPosDef_zeroLattice ι)) := ⟨rfl⟩
  have : Fintype (latticeModule (isEven_aZero ι)) :=
    Fintype.ofEquiv (semions ι) (semionsIsometry ι).toLinearEquiv.toEquiv
  have : Fintype (DiscriminantGroup (aZero ι)) :=
    Fintype.ofEquiv _ (latticeEquiv (isEven_aZero ι)).symm.toEquiv
  have h := congrFun (thetaVec_S_smul (isEven_aZero ι) ((finrank_aZeroSpace ι).trans hk) τ)
    (semionsIsometry ι c)
  rw [thetaVec_semionsIsometry, Pi.smul_apply, smul_eq_mul, weilS_isometry_apply] at h
  have hg : thetaVec (isEven_aZero ι) τ ∘ semionsIsometry ι =
      wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) :=
    funext (thetaVec_semionsIsometry ι τ)
  rw [hg, weilS_wordWeight, Pi.smul_apply, smul_eq_mul] at h
  convert h using 2

omit [Fintype ι] [DecidableEq ι] in
theorem sqrt_two_pow (n : ℕ) : √((2 ^ n : ℕ) : ℝ) = √2 ^ n := by
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mp ?_
  rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  push_cast
  rfl

/-- **Jacobi's inversion for `θ₃(2τ)`, `θ₂(2τ)`**, read off the `S`-law of `A(0) = √2 ℤ²` through
MacWilliams: `A(−1/τ)² = (−iτ/2)(A + B)²`, `A(−1/τ)B(−1/τ) = (−iτ/2)(A + B)(A − B)`,
`B(−1/τ)² = (−iτ/2)(A − B)²`. -/
theorem cosetTheta_S_smul_two (τ : ℍ) :
    cosetTheta 0 (ModularGroup.S • τ : ℍ) ^ 2 =
        -I * τ / 2 * (cosetTheta 0 τ + cosetTheta 1 τ) ^ 2 ∧
      cosetTheta 0 (ModularGroup.S • τ : ℍ) * cosetTheta 1 (ModularGroup.S • τ : ℍ) =
        -I * τ / 2 * ((cosetTheta 0 τ + cosetTheta 1 τ) * (cosetTheta 0 τ - cosetTheta 1 τ)) ∧
      cosetTheta 1 (ModularGroup.S • τ : ℍ) ^ 2 =
        -I * τ / 2 * (cosetTheta 0 τ - cosetTheta 1 τ) ^ 2 := by
  have h2 : (√((2 ^ Fintype.card (Fin 2) : ℕ) : ℝ) : ℂ) = 2 := by
    rw [sqrt_two_pow, Fintype.card_fin, Real.sq_sqrt (by norm_num)]
    norm_num
  have h := fun c ↦ wordWeight_cosetTheta_S_smul (Fin 2) (k := 1) rfl τ c
  have h00 := h 0
  have h01 := h ![0, 1]
  have h11 := h 1
  simp only [wordWeight, Fin.prod_univ_two, h2] at h00 h01 h11
  generalize (ModularGroup.S • τ : ℍ) = σ at h00 h01 h11 ⊢
  simp at h00 h01 h11
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h00
  · linear_combination h01
  · linear_combination h11

/-- **Gleason's `S`-invariance gives the `S`-law of `Θ_{A(C)}`** for a self-dual code, `n = 2k`:
`Σ_{c ∈ C} g_{A,B}(c)(−1/τ) = (−i)^k τ^k Σ_{c ∈ C} g_{A,B}(c)(τ)`. -/
theorem sum_wordWeight_cosetTheta_S_smul (C : AddSubgroup (semions ι)) [Fintype C]
    (hC : ∀ y, y ∈ (semions ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) (τ : ℍ) :
    ∑ c : C, wordWeight (ι := ι) (cosetTheta 0 (ModularGroup.S • τ : ℍ))
        (cosetTheta 1 (ModularGroup.S • τ : ℍ)) (c : semions ι) =
      (-I) ^ k * (τ : ℂ) ^ k *
        ∑ c : C, wordWeight (ι := ι) (cosetTheta 0 τ) (cosetTheta 1 τ) (c : semions ι) := by
  simp_rw [wordWeight_cosetTheta_S_smul ι hk τ]
  rw [← Finset.mul_sum, ← sum_wordWeight_gleasonS C hC]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [wordWeight_mul, inv_pow, sqrt_two_pow, Complex.ofReal_pow]

/-- **Gleason's `T`-invariance gives the `T`-law of `Θ_{A(C)}`** for a doubly even code. -/
theorem sum_wordWeight_cosetTheta_one_vadd (C : AddSubgroup (ι → ZMod 2)) [Fintype C]
    (hE : ∀ c ∈ C, 4 ∣ hammingNorm c) (τ : ℍ) :
    ∑ c : C, wordWeight (cosetTheta 0 ((1 : ℝ) +ᵥ τ)) (cosetTheta 1 ((1 : ℝ) +ᵥ τ))
        (c : ι → ZMod 2) =
      ∑ c : C, wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) (c : ι → ZMod 2) := by
  simp_rw [wordWeight_cosetTheta_one_vadd]
  exact sum_wordWeight_gleasonT C hE _ _

/-- **Modularity of `Θ_{A(C)}` from the coding side**: for a self-dual code `C` with `A(C)` even
(Type II) and `n = 2k`, `Θ_{A(C)}(−1/τ) = (−i)^k τ^k Θ_{A(C)}(τ)`. The route: `Θ_{A(C)}` is the
condensed theta vector `Σ_{c ∈ C} g_{A,B}(c)` (`thetaSeries_codeLattice_eq_wordWeight`), the
`S`-law of `A(0)` is MacWilliams (`wordWeight_cosetTheta_S_smul`), and Gleason's `S`-invariance
closes it. -/
theorem thetaSeries_codeLattice_S_smul (C : AddSubgroup (ι → ZMod 2))
    (hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual)
    (hE : (ConstructionA.integralLattice 2 C hC).IsEven)
    (hD : ∀ y, y ∈ (semions ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) (τ : ℍ) :
    thetaSeries (codeLattice 2 C hC) (ModularGroup.S • τ) =
      (-I) ^ k * (τ : ℂ) ^ k * thetaSeries (codeLattice 2 C hC) τ := by
  classical
  have hS : ∀ c, c ∈ Finset.univ.filter (· ∈ C) ↔ c ∈ C := by simp
  rw [thetaSeries_codeLattice_eq_wordWeight C hC hE _ hS,
    thetaSeries_codeLattice_eq_wordWeight C hC hE _ hS, Finset.sum_subtype _ hS,
    Finset.sum_subtype _ hS]
  exact sum_wordWeight_cosetTheta_S_smul ι C hD hk τ

/-- The `T`-law of `Θ_{A(C)}` from the coding side: `Θ_{A(C)}(τ + 1) = Θ_{A(C)}(τ)` for a doubly
even code, by Gleason's `T`-invariance. -/
theorem thetaSeries_codeLattice_one_vadd (C : AddSubgroup (ι → ZMod 2))
    (hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual)
    (hE : (ConstructionA.integralLattice 2 C hC).IsEven) (hDE : ∀ c ∈ C, 4 ∣ hammingNorm c)
    (τ : ℍ) :
    thetaSeries (codeLattice 2 C hC) ((1 : ℝ) +ᵥ τ) = thetaSeries (codeLattice 2 C hC) τ := by
  classical
  have hS : ∀ c, c ∈ Finset.univ.filter (· ∈ C) ↔ c ∈ C := by simp
  rw [thetaSeries_codeLattice_eq_wordWeight C hC hE _ hS,
    thetaSeries_codeLattice_eq_wordWeight C hC hE _ hS, Finset.sum_subtype _ hS,
    Finset.sum_subtype _ hS]
  exact sum_wordWeight_cosetTheta_one_vadd ι C hDE τ

/-- The Hamming code is its own orthogonal complement in `8` semions. -/
theorem mem_orthogonalComplement_hamming8 (y : semions (Fin 8)) :
    y ∈ (semions (Fin 8)).toFiniteBilinearModule.orthogonalComplement hamming8.toAddSubgroup ↔
      y ∈ hamming8.toAddSubgroup := by
  change y ∈ ((FiniteBilinearModule.zmodStandard 2).coordinatePower (Fin 8)).orthogonalComplement
    hamming8.toAddSubgroup ↔ _
  rw [orthogonalComplement_coordinatePower_zmodStandard, Submodule.mem_toAddSubgroup]
  conv_rhs => rw [Submodule.mem_toAddSubgroup, isSelfDual_hamming8]
  rfl

/-- **Witness**: for the Hamming code the hypotheses hold, and the coding-side `S`-law is the
weight-`4` law of `Θ_{E₈} = E₄`: `Θ(−1/τ) = τ⁴ Θ(τ)`. -/
theorem thetaSeries_hamming8_S_smul (τ : ℍ) :
    thetaSeries (codeLattice 2 hamming8.toAddSubgroup isSelfOrthogonal_hamming8)
        (ModularGroup.S • τ) =
      (τ : ℂ) ^ 4 *
        thetaSeries (codeLattice 2 hamming8.toAddSubgroup isSelfOrthogonal_hamming8) τ := by
  rw [thetaSeries_codeLattice_S_smul (Fin 8) _ isSelfOrthogonal_hamming8
    isEven_isUnimodular_e8Hamming.1 mem_orthogonalComplement_hamming8 (k := 4) rfl τ]
  have : (-I) ^ 4 = (1 : ℂ) := by rw [neg_pow, I_pow_four]; norm_num
  rw [this, one_mul]

end ThetaVector

end TauTrack.Braiding
