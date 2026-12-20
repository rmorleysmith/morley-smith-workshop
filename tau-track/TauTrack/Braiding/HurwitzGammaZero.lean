module

public import TauTrack.Braiding.HurwitzTheta
public import TauTrack.Braiding.ShimuraRayJoint
public import TauTrack.Braiding.Condensation
public import TauCeti.NumberTheory.Modular.FareySymbol.Generators
import all TauCeti.Algebra.Module.ZLattice.Dual
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Quotient
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.Modular.FareySymbol.Basic
import all TauCeti.NumberTheory.Modular.Generators
import all TauCeti.Topology.Circle.Degree
import all TauCeti.Topology.PathComponent
import all TauTrack.Braiding.HarmonicTheta
import all TauTrack.Braiding.HurwitzTheta
import all TauTrack.Braiding.LatticeTheta
import all TauTrack.Braiding.Metaplectic
import all TauTrack.Braiding.ShimuraRay
import all TauTrack.Braiding.WeilOwn
import all TauTrack.S54.Gauss32
import all TauTrack.S73.RotationAverage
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
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.Algebra.GroupAction.Equiv
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.ExteriorPower
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Fin.Three
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Algebra.Squarefree
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.SingularPointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Calculus.Deriv.Mobius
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
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.OneSidedDerivLimit
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Group
import TauCeti.Analysis.Complex.Fuchsian.Polygon.CuspDatum
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.IdealVertex.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.NormalForm
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.HorodiscChart
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Macbeath
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Neighbours
import TauCeti.Analysis.Complex.UpperHalfPlane.SemicircleHeight
import TauCeti.Analysis.Complex.UpperHalfPlane.Sqrt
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
import TauCeti.Analysis.Contour.Curve.Distance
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
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Poisson.Periodic
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.InnerProductSpace.StrictCauchySchwarz
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.Basic.Real.Sign
import TauCeti.CategoryTheory.Groupoid.SingleObj
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENat.Monoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Parity
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Range
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.Int.CongrAllPrimes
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
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Factorization.GcdSplit
import TauCeti.Data.Nat.Periodic.Basic
import TauCeti.Data.Nat.Totient
import TauCeti.Data.Set.Lattice
import TauCeti.Data.SignType.Basic
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Count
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
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Sqrt
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.JorgensenSequence
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.GroupTheory.Rank
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Reverse
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearIndependent.Fin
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
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.LinearAlgebra.QuadraticForm.Even
import TauCeti.LinearAlgebra.QuadraticForm.FourSquares
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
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
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.RpowLaplace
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
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.Bernoulli.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.FloorSum
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.Modular.Reduction
import TauCeti.NumberTheory.ModularForms.DedekindEta.Scaled.Kronecker
import TauCeti.NumberTheory.ModularForms.FiniteZeros
import TauCeti.NumberTheory.ModularForms.JacobiTheta.EtaQuotient
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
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
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import TauCeti.Order.Fin.Tuple
import TauCeti.Order.Hom.Basic
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Order.Preorder.Finite
import TauCeti.Order.WithBot
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.GradedAlgebra.Basic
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
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Norm.RCLike
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.LimUnder
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Closure
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.DiscreteSeparation
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Frontier
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.LimUnder
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Antilipschitz
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import TauCeti.Topology.MetricSpace.IsometricSMul
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import all TauCeti.NumberTheory.Modular.FareySymbol.Generators

/-!
# The Hurwitz theta series is a cusp form on `Γ₀(2)` (S76)

`HurwitzTheta.lean` proves that the `Q = P₄ ∘ Hopf`-weighted theta vector `Θ_Q` of `√2 ℤ⁴` is a
vector-valued modular form of weight `10` for `Mp₂(ℤ)`. This file descends the sum
`Θ_Q(0) + Θ_Q(h)` over the glue group `H = {0, h}`, `h = (1, 1, 1, 1)/√2`, to a scalar cusp form
on `Γ₀(2)`. The sum is the theta series of the overlattice `√2 𝒪 ≅ D₄` (`𝒪` the Hurwitz order).

* `mslash_eq_slashSL`: **in even weight `2w` the metaplectic slash is the `SL(2, ℤ)` slash**,
  `F ∣ g = (τ ↦ (cτ + d)^{−w} ρ(g)⁻¹ F(γτ))` with `γ = toSL g`; both sides are right actions of
  `Mp₂(ℤ)` and agree on the generators `s`, `r`.
* `isotropicRes_comp_weilRep`: **condensation intertwines the metaplectic Weil
  representations**, `R ρ_A(g) = ρ_B(g) R` for `B = H^⊥/H`, from `Condensation.lean` and the
  equality of Gauss-sum invariants (TauCeti's `gaussSign_orthogonalQuotient`).
* `quadratic_hClass`, `pairing_self_of_mem`, `glue_weilT_mul_self`: `h` is isotropic, and on
  `H^⊥` the pairing is alternating since `‖γ‖² ≡ ⟪γ, h⟫ (mod 1)` on `ℤ⁴/√2`. So every class of
  the `D₄` module `H^⊥/H` has `q ∈ ½ℤ/ℤ` and **`T² = 1`** there.
* `gamma0_two_le`: `Γ₀(2)` is generated by `−1`, `T` and `U = (1 0; 2 1)`, from TauCeti's Farey
  symbol of `Γ₀(2)` (`FareySymbol.comap_group_gamma0Two`).
* `gamma0_two_le_stab`: **`Θ_Q(0) + Θ_Q(h)` is invariant in weight `10` under `Γ₀(2)`**:
  `T` fixes the `0`-component, and `U = S T⁻² S⁻¹` acts on the `D₄` module by
  `ρ_B(s)ρ_B(t²)⁻¹ρ_B(s)⁻¹ = 1`.
* `mdifferentiable_thetaCosetH`, `isZeroAtImInfty_thetaCosetH`: harmonic coset theta series are
  holomorphic, and vanish at `i∞` in positive degree, by Gaussian majorants and dominated
  convergence.
* `thetaQ`: **`Θ_Q(0) + Θ_Q(h) ∈ S₁₀(Γ₀(2))`**, vanishing at every cusp because each slash is a
  linear combination of components of `Θ_Q`.
* `hasSum_thetaQ`: **`thetaQ = 768 ∑ a(n) qⁿ`** with
  `∑ a(n) n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹`, from
  `HurwitzTheta.hasSum_eulerProduct` and S73's `JointHecke.heckeRel_P4Z` (imported read-only).

Since `dim S₁₀(Γ₀(2)) = 1`, `thetaQ/768` is the newform of level `2` and weight `10`; that
identification (with `η(τ)⁸η(2τ)⁸ Θ_{D₄}(τ)` and the Sturm bound) is the joint step with
S73.

Classical: Schoeneberg (1939) and Hecke (1940) for harmonic theta series on `Γ₀(N)`; Eichler
(1955) for quaternion orders; the generation of `Γ₀(2)` is classical, here through Kulkarni's
Farey symbols (1991) in TauCeti. No novelty is claimed.
-/

@[expose] public section

open Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups Real ModularForm Manifold

namespace TauTrack.Braiding.HurwitzGammaZero

open TauTrack.Braiding.WeilOwn
open Metaplectic

section Bridge

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (w : ℕ) (ρ : Mp2Z →* (Module.End ℂ V)ˣ)

/-- The automorphy factor `cτ + d` is a cocycle on `SL(2, ℤ)`. -/
theorem denom_SL_mul (g h : SL(2, ℤ)) (τ : ℍ) :
    denom (↑(g * h) : GL (Fin 2) ℝ) τ =
      denom (↑g : GL (Fin 2) ℝ) ↑(h • τ) * denom (↑h : GL (Fin 2) ℝ) τ := by
  rw [show (↑(g * h) : GL (Fin 2) ℝ) = (↑g : GL (Fin 2) ℝ) * ↑h by simp,
    denom_cocycle_σ, ModularGroup.sl_moeb]
  simp [σ]

/-- The integral-weight slash `F ↦ (τ ↦ (cτ + d)^{−w} ρ(g)⁻¹ F(γτ))` with `γ = toSL g`. -/
noncomputable def slashSL (g : Mp2Z) (F : ℍ → V) : ℍ → V :=
  fun τ ↦ ((denom (↑(toSL g) : GL (Fin 2) ℝ) τ) ^ w)⁻¹ •
    (↑(ρ g)⁻¹ : Module.End ℂ V) (F (toSL g • τ))

theorem slashSL_one (F : ℍ → V) : slashSL w ρ 1 F = F := by
  funext τ
  simp [slashSL]

theorem slashSL_slashSL (a b : Mp2Z) (F : ℍ → V) :
    slashSL w ρ b (slashSL w ρ a F) = slashSL w ρ (a * b) F := by
  funext τ
  simp only [slashSL]
  rw [map_mul toSL a b, mul_smul, denom_SL_mul, map_mul ρ, mul_inv_rev, Units.val_mul,
    mul_apply_eq_comp, map_smul, smul_smul, mul_pow, mul_inv, mul_comm]

theorem denom_S (τ : ℍ) : denom (↑ModularGroup.S : GL (Fin 2) ℝ) τ = τ := by
  simp [denom, ModularGroup.coe_S]

theorem denom_R (τ : ℍ) : denom (↑TauCeti.ModularGroup.R : GL (Fin 2) ℝ) τ = τ + 1 := by
  simp [denom, TauCeti.ModularGroup.coe_R]

/-- **In even weight `2w` the metaplectic slash is the `SL(2, ℤ)` slash**:
`F ∣[w, ρ] g = (τ ↦ (cτ + d)^{−w} ρ(g)⁻¹ F(γτ))` with `γ = toSL g`. -/
theorem mslash_eq_slashSL (g : Mp2Z) (F : ℍ → V) : mslash (2 * w) ρ g F = slashSL w ρ g F := by
  let H : Subgroup Mp2Z :=
    { carrier := {g | ∀ F : ℍ → V, mslash (2 * w) ρ g F = slashSL w ρ g F}
      mul_mem' := fun {a b} ha hb F ↦ by
        rw [mslash_mul, ha, hb, slashSL_slashSL]
      one_mem' := fun F ↦ by rw [mslash_one, slashSL_one]
      inv_mem' := fun {a} ha F ↦ by
        have h1 : slashSL w ρ a (mslash (2 * w) ρ a⁻¹ F) = F := by
          rw [← ha, ← mslash_mul, inv_mul_cancel, mslash_one]
        calc mslash (2 * w) ρ a⁻¹ F
            = slashSL w ρ a⁻¹ (slashSL w ρ a (mslash (2 * w) ρ a⁻¹ F)) := by
              rw [slashSL_slashSL, mul_inv_cancel, slashSL_one]
          _ = slashSL w ρ a⁻¹ F := by rw [h1] }
  have hH : H = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · intro F
      funext τ
      change mslash (2 * w) ρ s F τ = slashSL w ρ s F τ
      rw [mslash_s]
      simp only [slashS, slashGen, LinearMap.coe_mk, AddHom.coe_mk, slashSL, toSL_s, denom_S,
        pow_mul, halfPow_sq]
    · intro F
      funext τ
      change mslash (2 * w) ρ r F τ = slashSL w ρ r F τ
      rw [mslash_r]
      simp only [slashR, slashGen, LinearMap.coe_mk, AddHom.coe_mk, slashSL, toSL_r, denom_R,
        pow_mul, halfPow_sq]
  exact (hH ▸ Subgroup.mem_top g : g ∈ H) F

end Bridge

section Condense

open TauCeti FiniteQuadraticModule

variable {A : FiniteQuadraticModule} [Fintype A] (hA : A.IsNondegenerate) {H : AddSubgroup A}
  [Fintype H] (hH : A.IsIsotropic H)

/-- **Condensation intertwines the metaplectic Weil representations**: for `H` isotropic and
`B = H^⊥/H`, `R ρ_A(g) = ρ_B(g) R` for every `g ∈ Mp₂(ℤ)`. The phases `e(−σ/8)` agree since
condensation keeps the Gauss-sum invariant. -/
theorem isotropicRes_comp_weilRep (g : Mp2Z) :
    isotropicRes A hH ∘ₗ (weilRep A hA g : Module.End ℂ (A → ℂ)) =
      (weilRep (A.orthogonalQuotient H hH)
        (IsNondegenerate.isNondegenerate_orthogonalQuotient A hA hH) g :
        Module.End ℂ _) ∘ₗ isotropicRes A hH := by
  set B := A.orthogonalQuotient H hH
  set hB := IsNondegenerate.isNondegenerate_orthogonalQuotient A hA hH
  set R := isotropicRes A hH
  have hph : phase B = phase A := by rw [phase, phase, gaussSign_orthogonalQuotient A hA hH]
  have hS : R ∘ₗ weilSMp A = weilSMp B ∘ₗ R := by
    rw [weilSMp, weilSMp, hph, LinearMap.comp_smul, LinearMap.smul_comp,
      isotropicRes_comp_weilS hH hA]
  have hT : R ∘ₗ weilT A = weilT B ∘ₗ R := isotropicRes_comp_weilT hH
  let K : Subgroup Mp2Z :=
    { carrier := {g | R ∘ₗ (weilRep A hA g : Module.End ℂ (A → ℂ)) =
        (weilRep B hB g : Module.End ℂ (B → ℂ)) ∘ₗ R}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul, Module.End.mul_eq_comp] at ha hb ⊢
        rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
      one_mem' := by
        simp [Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have e1 : (weilRep A hA a : Module.End ℂ (A → ℂ)) ∘ₗ
            (weilRep A hA a⁻¹ : Module.End ℂ (A → ℂ)) = LinearMap.id := by
          rw [← Module.End.mul_eq_comp, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
            Units.val_one, Module.End.one_eq_id]
        have e2 : (weilRep B hB a⁻¹ : Module.End ℂ (B → ℂ)) ∘ₗ
            (weilRep B hB a : Module.End ℂ (B → ℂ)) = LinearMap.id := by
          rw [← Module.End.mul_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
            Units.val_one, Module.End.one_eq_id]
        calc R ∘ₗ (weilRep A hA a⁻¹ : Module.End ℂ (A → ℂ))
            = ((weilRep B hB a⁻¹ : Module.End ℂ (B → ℂ)) ∘ₗ
                (weilRep B hB a : Module.End ℂ (B → ℂ))) ∘ₗ R ∘ₗ
                  (weilRep A hA a⁻¹ : Module.End ℂ (A → ℂ)) := by rw [e2, LinearMap.id_comp]
          _ = (weilRep B hB a⁻¹ : Module.End ℂ (B → ℂ)) ∘ₗ (R ∘ₗ
                (weilRep A hA a : Module.End ℂ (A → ℂ))) ∘ₗ
                  (weilRep A hA a⁻¹ : Module.End ℂ (A → ℂ)) := by
              rw [ha]; simp only [LinearMap.comp_assoc]
          _ = (weilRep B hB a⁻¹ : Module.End ℂ (B → ℂ)) ∘ₗ R := by
              rw [LinearMap.comp_assoc, e1, LinearMap.comp_id] }
  have hK : K = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change R ∘ₗ (weilRep A hA s : Module.End ℂ (A → ℂ)) =
        (weilRep B hB s : Module.End ℂ (B → ℂ)) ∘ₗ R
      rw [weilRep_s, weilRep_s, hS]
    · change R ∘ₗ (weilRep A hA r : Module.End ℂ (A → ℂ)) =
        (weilRep B hB r : Module.End ℂ (B → ℂ)) ∘ₗ R
      rw [weilRep_r, weilRep_r, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, hS, LinearMap.comp_assoc, hT, LinearMap.comp_assoc]
  exact (hK ▸ Subgroup.mem_top g : g ∈ K)

end Condense

section Glue

open TauCeti FiniteQuadraticModule ZLattice HurwitzTheta
open scoped RealInnerProductSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The discriminant module of `√2 ℤ⁴`. -/
local notation "QA" => latticeModule isEven_quatLattice

local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

noncomputable instance : Fintype QA := Fintype.ofFinite _

/-- **`‖γ‖² ≡ ⟪γ, h⟫ (mod 1)`** on `(√2 ℤ⁴)^∨ = ℤ⁴/√2`: with `γ = k/√2`, the difference is
`∑ k_j(k_j − 1)/2`. -/
theorem exists_inner_self_sub_inner_hvec (γ : dual quatLattice) :
    ∃ n : ℤ, ⟪(γ : E4), γ⟫ - ⟪(γ : E4), hvec⟫ = n := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hk : ∀ j, ∃ m : ℤ, (γ : E4) j * √2 = m := fun j ↦ by
    obtain ⟨m, hm⟩ := mem_dual.mp γ.2 _ (quatVec_mem (Pi.single j 1))
    refine ⟨m, ?_⟩
    rw [← hm]
    simp [PiLp.inner_apply, quatVec_apply, Pi.single_apply, mul_comm]
  choose k hk using hk
  have hc : ∀ j, (γ : E4) j = k j / √2 := fun j ↦ by rw [← hk j]; field_simp
  choose m hm using fun j ↦ Int.even_mul_pred_self (k j)
  refine ⟨∑ j, m j, ?_⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hvec, hurVec_apply,
    Pi.one_apply, Int.cast_one, hc, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := congrArg (fun z : ℤ ↦ (z : ℝ)) (hm j)
  push_cast at this
  field_simp
  rw [sqrt_two_sq]
  linear_combination this

/-- **`h` is isotropic**: `q(h) = ‖h‖²/2 = 1 ≡ 0`. -/
theorem quadratic_hClass : (QA).quadratic hClass = 0 := by
  rw [← expCircle_eq_one_iff, hClass, ← discriminantQuadraticChar_eq,
    IsEven.discriminantQuadraticChar_mk]
  have h : ‖hvec‖ ^ 2 = 2 := by
    rw [hvec, norm_sq_hurVec]
    norm_num
  simp only [h]
  push_cast
  rw [show (π : ℂ) * I * 2 = 2 * π * I by ring, Complex.exp_two_pi_mul_I]

/-- The glue group `H = {0, h}`. -/
noncomputable abbrev glueH : AddSubgroup QA := AddSubgroup.zmultiples hClass

theorem isIsotropic_glueH : (QA).IsIsotropic glueH :=
  ((QA).isIsotropic_zmultiples_iff hClass).mpr quadratic_hClass

noncomputable instance : Fintype glueH := Fintype.ofFinite _

theorem expCircle_pairing_mk (γ δ : dual quatLattice) :
    expCircle ((QA).toFiniteBilinearModule.pairing
      (latticeEquiv isEven_quatLattice (Submodule.Quotient.mk γ))
      (latticeEquiv isEven_quatLattice (Submodule.Quotient.mk δ))) =
      cexp (2 * π * I * (⟪(γ : E4), (δ : E4)⟫ : ℝ)) := by
  rw [← discriminantPairingChar_eq, IsIntegral.discriminantPairingChar_mk_mk]

/-- **On `H^⊥` the pairing is alternating**: `b(x, x) = b(x, h) = 0`. -/
theorem pairing_self_of_mem {x : QA}
    (hx : x ∈ (QA).toFiniteBilinearModule.orthogonalComplement glueH) :
    (QA).toFiniteBilinearModule.pairing x x = 0 := by
  have h0 := (FiniteBilinearModule.mem_orthogonalComplement_iff _ _ x).mp hx hClass
    (AddSubgroup.mem_zmultiples _)
  obtain ⟨y, rfl⟩ := (latticeEquiv isEven_quatLattice).surjective x
  obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← expCircle_eq_one_iff] at h0 ⊢
  rw [hClass, expCircle_pairing_mk] at h0
  rw [expCircle_pairing_mk]
  obtain ⟨n, hn⟩ := exists_inner_self_sub_inner_hvec γ
  rw [show ⟪(γ : E4), (γ : E4)⟫ = ⟪(γ : E4), hvec⟫ + n by linarith]
  push_cast
  rw [mul_add, Complex.exp_add, h0, one_mul, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

/-- **`2q = 0` on `H^⊥`**. -/
theorem two_zsmul_quadratic_of_mem {x : QA}
    (hx : x ∈ (QA).toFiniteBilinearModule.orthogonalComplement glueH) :
    (2 : ℤ) • (QA).quadratic x = 0 := by
  have hp := (QA).polar_eq_pairing x x
  rw [pairing_self_of_mem hx, QuadraticMap.polar, ← two_zsmul, QuadraticMap.map_smul] at hp
  rw [← hp]
  abel

/-- The condensed module `B = H^⊥/H`: the discriminant form of `D₄ = √2 𝒪`. -/
noncomputable abbrev glueB : FiniteQuadraticModule :=
  (QA).orthogonalQuotient glueH isIsotropic_glueH

/-- **`T² = 1` on the `D₄` module**: every class of `H^⊥/H` has `q ∈ ½ℤ/ℤ`. -/
theorem glue_weilT_mul_self : weilT glueB * weilT glueB = 1 := by
  refine LinearMap.ext fun f ↦ funext fun b ↦ ?_
  obtain ⟨x, rfl⟩ := (QA).orthogonalQuotientMk_surjective glueH isIsotropic_glueH b
  rw [mul_apply_eq_comp, weilT_apply, weilT_apply, orthogonalQuotient_quadratic_mk, ← mul_assoc,
    ← AddChar.map_add_eq_mul, ← two_zsmul, two_zsmul_quadratic_of_mem x.2,
    AddChar.map_zero_eq_one, one_mul, one_apply_eq_self]

/-- `2h = (1, 1, 1, 1)√2 ∈ √2 ℤ⁴`. -/
theorem hClass_add_self : hClass + hClass = 0 := by
  have hmem : hvec + hvec ∈ quatLattice := by
    have : hvec + hvec = quatVec 1 := by
      have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      ext j
      simp only [hvec, PiLp.add_apply, hurVec_apply, quatVec_apply, Pi.one_apply, Int.cast_one]
      field_simp
      rw [sqrt_two_sq]
      ring
    rw [this]
    exact quatVec_mem 1
  rw [hClass, ← map_add, ← Submodule.Quotient.mk_add, ← map_zero (latticeEquiv isEven_quatLattice),
    ← Submodule.Quotient.mk_zero]
  congr 1
  rw [discriminantGroup_mk_eq_mk_iff]
  simpa using hmem

/-- `h ∉ √2 ℤ⁴`: its coordinates are `1/√2`. -/
theorem hClass_ne_zero : hClass ≠ 0 := by
  intro h
  rw [hClass, ← map_zero (latticeEquiv isEven_quatLattice), (latticeEquiv _).injective.eq_iff,
    ← Submodule.Quotient.mk_zero, discriminantGroup_mk_eq_mk_iff] at h
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  obtain ⟨k, hk⟩ := quatEquiv.surjective ⟨hvec, h⟩
  have h0 := congrArg (fun x : E4 ↦ x 0) (congrArg Subtype.val hk)
  simp only [quatEquiv_apply, quatVec_apply, hvec, hurVec_apply, Pi.one_apply,
    Int.cast_one] at h0
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  field_simp at h0
  rw [sqrt_two_sq] at h0
  have : (2 * k 0 : ℤ) = 1 := by exact_mod_cast h0
  omega

/-- **The sum over `H = {0, h}`**. -/
theorem sum_glueH (f : QA → ℂ) : ∑ x : glueH, f x = f 0 + f hClass := by
  classical
  have hmem : hClass ∈ glueH := AddSubgroup.mem_zmultiples _
  have hne : (⟨0, zero_mem _⟩ : glueH) ≠ ⟨hClass, hmem⟩ := fun h ↦
    hClass_ne_zero (congrArg Subtype.val h).symm
  have huniv : (Finset.univ : Finset glueH) = {⟨0, zero_mem _⟩, ⟨hClass, hmem⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have h2 : (2 : ℤ) • hClass = 0 := by rw [two_zsmul, hClass_add_self]
    rw [← Int.emod_add_mul_ediv n 2, add_zsmul, mul_comm, mul_zsmul, h2, zsmul_zero, add_zero]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [h]
  rw [huniv, Finset.sum_pair hne]

end Glue

section Scalar

open TauCeti FiniteQuadraticModule ZLattice HurwitzTheta

local notation "QA" => latticeModule isEven_quatLattice

local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

/-- The Weil representation of `√2 ℤ⁴`. -/
local notation "ρA" => weilRep (latticeModule isEven_quatLattice)
  (isNondegenerate_latticeModule isEven_quatLattice)

/-- The Weil representation of the `D₄` module `H^⊥/H`. -/
local notation "ρB" => weilRep glueB (IsNondegenerate.isNondegenerate_orthogonalQuotient
  (latticeModule isEven_quatLattice) (isNondegenerate_latticeModule isEven_quatLattice)
  isIsotropic_glueH)

/-- **The condensed `0`-component**: `(R f)(0) = f(0) + f(h)`. -/
theorem isotropicRes_glue_zero (f : QA → ℂ) :
    isotropicRes (QA) isIsotropic_glueH f 0 = f 0 + f hClass := by
  have h0 : (0 : glueB) = (QA).orthogonalQuotientMk glueH isIsotropic_glueH 0 := (map_zero _).symm
  rw [h0, isotropicRes_orthogonalQuotientMk_eq_sum]
  simpa using sum_glueH f

/-- **The scalar form** `Θ_Q(0) + Θ_Q(h)`: the `P₄ ∘ Hopf`-weighted theta series of
`√2 𝒪 ≅ D₄`. -/
noncomputable def thetaQFun (τ : ℍ) : ℂ := hurThetaVec τ 0 + hurThetaVec τ hClass

theorem thetaQFun_eq (τ : ℍ) :
    thetaQFun τ = isotropicRes (QA) isIsotropic_glueH (hurThetaVec τ) 0 :=
  (isotropicRes_glue_zero _).symm

/-- **The theta vector under `SL(2, ℤ)`**: `Θ_Q(γτ) = (cτ + d)^{10} ρ(g) Θ_Q(τ)`, `γ = toSL g`. -/
theorem hurThetaVec_toSL_smul (g : Mp2Z) (τ : ℍ) :
    hurThetaVec (toSL g • τ) =
      (denom (↑(toSL g) : GL (Fin 2) ℝ) τ ^ 10) •
        (ρA g : Module.End ℂ (QA → ℂ)) (hurThetaVec τ) := by
  have h := congrFun (hurThetaVec_mslash g) τ
  rw [show (20 : ℕ) = 2 * 10 from rfl, mslash_eq_slashSL] at h
  simp only [slashSL] at h
  have hd : denom (↑(toSL g) : GL (Fin 2) ℝ) τ ^ 10 ≠ 0 := pow_ne_zero _ (denom_ne_zero _ _)
  rw [← h, map_smul, smul_smul, mul_inv_cancel₀ hd, one_smul, ← mul_apply_eq_comp,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self]

/-- **The slash of the scalar form by any `γ = toSL g`** is a component of the condensed vector:
`(Θ ∣[10] γ)(τ) = (ρ_B(g) R Θ_Q(τ))(0)`. -/
theorem thetaQFun_slash (g : Mp2Z) :
    thetaQFun ∣[(10 : ℤ)] toSL g = fun τ ↦
      (ρB g : Module.End ℂ (glueB → ℂ))
        (isotropicRes (QA) isIsotropic_glueH (hurThetaVec τ)) 0 := by
  funext τ
  rw [ModularForm.SL_slash_apply, thetaQFun_eq, hurThetaVec_toSL_smul, map_smul,
    ← LinearMap.comp_apply, isotropicRes_comp_weilRep, Pi.smul_apply, smul_eq_mul,
    LinearMap.comp_apply]
  have hd : denom (↑(toSL g) : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  field_simp

end Scalar

section HarmonicAnalytic

open HarmonicTheta Filter Topology
open UpperHalfPlane (atImInfty IsZeroAtImInfty ofComplex)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] (u v : E) (k : ℕ) (γ : E)

/-- The Gaussian majorant `‖λ(x)‖^k e^{−πy‖x‖²}` of a harmonic theta series is summable. -/
theorem summable_cform_pow_gauss {y : ℝ} (hy : 0 < y) :
    Summable fun ℓ : L ↦ ‖cform u v (γ + ℓ)‖ ^ k * Real.exp (-(π * y) * ‖γ + (ℓ : E)‖ ^ 2) := by
  have hb : 0 < ((π * y : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos hy
  refine (ZLattice.summable_norm_poisson_left L (powGauss hb u v k) γ).congr fun ℓ ↦ ?_
  rw [powGauss_apply, norm_mul, norm_pow, Complex.norm_exp]
  congr 2
  push_cast
  simp [← Complex.ofReal_pow]

omit [FiniteDimensional ℝ E] in
/-- On `{im τ ≥ y}` each term is bounded by the Gaussian majorant. -/
theorem norm_cform_pow_mul_exp_le {y : ℝ} (x : E) {z : ℂ} (hz : y ≤ z.im) :
    ‖cform u v x ^ k * cexp (π * I * (‖x‖ ^ 2 : ℝ) * z)‖ ≤
      ‖cform u v x‖ ^ k * Real.exp (-(π * y) * ‖x‖ ^ 2) := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hz)
    (by positivity)

/-- **Harmonic theta series are holomorphic** on the upper half-plane. -/
theorem mdifferentiable_thetaCosetH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaCosetH L u v k γ) := by
  refine UpperHalfPlane.mdifferentiable_iff.mpr fun z hz ↦ ?_
  set U : Set ℂ := {w : ℂ | z.im / 2 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := by
    simp only [U, Set.mem_ofPred_eq]
    exact half_lt_self hz
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' ℓ : L,
      cform u v (γ + ℓ) ^ k * cexp (π * I * (‖γ + (ℓ : E)‖ ^ 2 : ℝ) * w)) U :=
    differentiableOn_tsum_of_summable_norm (summable_cform_pow_gauss L u v k γ (half_pos hz))
      (fun ℓ ↦ (((differentiable_id.const_mul _).cexp).const_mul _).differentiableOn) hU
      fun ℓ w hw ↦ norm_cform_pow_mul_exp_le u v k _ (le_of_lt hw)
  refine ((hdiff z hzU).differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
    |>.differentiableWithinAt
  filter_upwards [hU.mem_nhds hzU] with w hw
  have hw' : 0 < w.im := lt_trans (half_pos hz) hw
  simp [thetaCosetH, UpperHalfPlane.ofComplex_apply_of_im_pos hw']

/-- **Harmonic theta series of positive degree vanish at `i∞`**: the term of `x = 0` is
`λ(0)^k = 0`, and every other term decays like `e^{−π‖x‖² im τ}`. -/
theorem isZeroAtImInfty_thetaCosetH (hk : 0 < k) : IsZeroAtImInfty (thetaCosetH L u v k γ) := by
  suffices h : Tendsto (fun τ : ℍ ↦ ∑' ℓ : L,
      cform u v (γ + ℓ) ^ k * cexp (π * I * (‖γ + (ℓ : E)‖ ^ 2 : ℝ) * τ)) atImInfty
      (𝓝 (∑' _ : L, (0 : ℂ))) by
    rw [tsum_zero] at h
    exact h
  refine tendsto_tsum_of_dominated_convergence (summable_cform_pow_gauss L u v k γ one_pos)
    (fun ℓ ↦ ?_) ?_
  · by_cases hx : γ + (ℓ : E) = 0
    · simp [hx, zero_pow hk.ne']
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_mul, Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im]
    rw [← mul_zero (‖cform u v (γ + ℓ) ^ k‖)]
    exact Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp <|
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hx) 2))))
  · filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | 1 ≤ τ.im}).mpr ⟨1, fun _ h ↦ h⟩]
      with τ hτ ℓ
    exact norm_cform_pow_mul_exp_le u v k _ hτ

end HarmonicAnalytic

section Gamma0Two

/-- `U = (1 0; 2 1)`. -/
def uMat : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

theorem toSL_u : toSL (s * (t * t)⁻¹ * s⁻¹) = uMat := by
  rw [map_mul, map_mul, map_inv, map_inv, map_mul, toSL_s, toSL_t]
  decide

open TauCeti.FareySymbol in
/-- **`Γ₀(2)` is generated by `−1`, `T` and `U = (1 0; 2 1)`**, from TauCeti's Farey symbol of
`Γ₀(2)` (generators `−T` and `(−1 1; −2 1) = −UT⁻¹`). -/
theorem gamma0_two_le {K : Subgroup SL(2, ℤ)} (hneg : -1 ∈ K) (hT : ModularGroup.T ∈ K)
    (hU : uMat ∈ K) : CongruenceSubgroup.Gamma0 2 ≤ K := by
  rw [← comap_group_gamma0Two]
  let B : SL(2, ℤ) := .mk !![-1, 1; -2, 1] (by decide)
  have hB : gamma0Two.evenSideSL ⟨1, by simp⟩ = B := Subtype.ext coe_evenSideSL_gamma0Two
  have hBK : B ∈ K := by
    have : B = -1 * uMat * ModularGroup.T⁻¹ := by decide
    rw [this]
    exact mul_mem (mul_mem hneg hU) (inv_mem hT)
  refine comap_group_le hneg ?_
  rintro x ⟨⟨i, hi⟩, h⟩
  have : i < 3 := by simpa using hi
  rcases h with ⟨hlab, rfl⟩ | ⟨hlab, rfl⟩ | ⟨⟨j, hj⟩, l, hij, hli, hlj, rfl⟩
  · rw [Fin.getElem_fin] at hlab
    interval_cases i <;> simp at hlab
    exact ⟨B, hBK, by simp [hB]⟩
  · rw [Fin.getElem_fin] at hlab
    interval_cases i <;> simp at hlab
  · rw [Fin.getElem_fin] at hli hlj
    rw [Fin.mk_lt_mk] at hij
    have : j < 3 := by simpa using hj
    interval_cases i <;> interval_cases j <;> try omega
    · simp at hlj
    · exact ⟨-ModularGroup.T, by rw [neg_eq_neg_one_mul]; exact mul_mem hneg hT,
        by rw [freeSideSL_gamma0Two]; rfl⟩
    · simp at hli

section Invariance

open TauCeti FiniteQuadraticModule HurwitzTheta

/-- The slash-stabiliser of the scalar form in weight `10`. -/
def stab : Subgroup SL(2, ℤ) where
  carrier := {γ | thetaQFun ∣[(10 : ℤ)] γ = thetaQFun}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [SlashAction.slash_mul, ha, hb]
  one_mem' := SlashAction.slash_one _ _
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

theorem neg_one_mem_stab : -1 ∈ stab := by
  change thetaQFun ∣[(10 : ℤ)] (-1 : SL(2, ℤ)) = thetaQFun
  funext τ
  rw [ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul, one_smul]
  simp [denom]
  norm_num

theorem T_mem_stab : ModularGroup.T ∈ stab := by
  change thetaQFun ∣[(10 : ℤ)] ModularGroup.T = thetaQFun
  rw [← toSL_t, thetaQFun_slash]
  funext τ
  rw [weilRep_t, weilT_apply, map_zero, AddChar.map_zero_eq_one, one_mul, thetaQFun_eq]

/-- `ρ_B(t²) = T_B² = 1` on the `D₄` module. -/
theorem weilRep_glue_t_mul_t (hB : glueB.IsNondegenerate) : weilRep glueB hB (t * t) = 1 :=
  Units.ext (by rw [map_mul, Units.val_mul, weilRep_t, glue_weilT_mul_self, Units.val_one])

theorem uMat_mem_stab : uMat ∈ stab := by
  change thetaQFun ∣[(10 : ℤ)] uMat = thetaQFun
  rw [← toSL_u, thetaQFun_slash]
  funext τ
  rw [map_mul (weilRep _ _) (s * (t * t)⁻¹) s⁻¹, map_mul (weilRep _ _) s (t * t)⁻¹, map_inv,
    map_inv, weilRep_glue_t_mul_t, inv_one, mul_one, mul_inv_cancel, Units.val_one,
    one_apply_eq_self, thetaQFun_eq]

/-- **`Θ_Q(0) + Θ_Q(h)` is invariant in weight `10` under `Γ₀(2)`.** -/
theorem gamma0_two_le_stab : CongruenceSubgroup.Gamma0 2 ≤ stab :=
  gamma0_two_le neg_one_mem_stab T_mem_stab uMat_mem_stab

end Invariance

end Gamma0Two

section CuspForm

open TauCeti FiniteQuadraticModule ZLattice HurwitzTheta HarmonicTheta Filter Topology
open UpperHalfPlane (atImInfty IsZeroAtImInfty)

local notation "E4" => EuclideanSpace ℝ (Fin 4)

local notation "QA" => latticeModule isEven_quatLattice

local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

/-- Every component of a harmonic theta vector of `√2 ℤ⁴` is a coset theta series. -/
theorem exists_thetaVecH_eq (u v : E4) (k : ℕ) (a : QA) :
    ∃ γ : E4,
      (fun τ ↦ thetaVecH isEven_quatLattice u v k τ a) = thetaCosetH quatLattice u v k γ := by
  obtain ⟨γ, hγ⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv isEven_quatLattice).symm a)
  exact ⟨γ, funext fun τ ↦ by simp only [thetaVecH, ← hγ, thetaClassH_mk]⟩

theorem hurThetaVec_apply_eq_sum (a : QA) :
    (fun τ ↦ hurThetaVec τ a) = ∑ p : (Fin 3 × Bool) × Fin 6, termCoef p •
      fun τ ↦ thetaVecH isEven_quatLattice (reV (termVec p)) (imV (termVec p)) 8 τ a := by
  funext τ
  simp [hurThetaVec, Finset.sum_apply]

/-- **Each component of `Θ_Q` is holomorphic.** -/
theorem mdifferentiable_hurThetaVec (a : QA) : MDiff (fun τ ↦ hurThetaVec τ a) := by
  rw [hurThetaVec_apply_eq_sum]
  refine MDifferentiable.sum fun p _ ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_thetaVecH_eq (reV (termVec p)) (imV (termVec p)) 8 a
  rw [hγ]
  exact (mdifferentiable_thetaCosetH _ _ _ _ _).const_smul _

/-- **Each component of `Θ_Q` vanishes at `i∞`** (degree `8 > 0`). -/
theorem isZeroAtImInfty_hurThetaVec (a : QA) : IsZeroAtImInfty (fun τ ↦ hurThetaVec τ a) := by
  rw [hurThetaVec_apply_eq_sum]
  have h := tendsto_finsetSum (Finset.univ : Finset ((Fin 3 × Bool) × Fin 6))
    (f := fun p τ ↦ termCoef p * thetaVecH isEven_quatLattice (reV (termVec p))
      (imV (termVec p)) 8 τ a) (a := fun _ ↦ 0) (x := atImInfty) fun p _ ↦ by
    obtain ⟨γ, hγ⟩ := exists_thetaVecH_eq (reV (termVec p)) (imV (termVec p)) 8 a
    have hz := (isZeroAtImInfty_thetaCosetH quatLattice (reV (termVec p)) (imV (termVec p)) 8 γ
      (by norm_num)).const_mul (termCoef p)
    rw [mul_zero] at hz
    rw [show (fun τ ↦ termCoef p * thetaVecH isEven_quatLattice (reV (termVec p))
      (imV (termVec p)) 8 τ a) = fun τ ↦ termCoef p * thetaCosetH quatLattice (reV (termVec p))
        (imV (termVec p)) 8 γ τ from funext fun τ ↦ by rw [← congrFun hγ τ]]
    exact hz
  simp only [Finset.sum_const_zero] at h
  refine (congrArg (fun F : ℍ → ℂ ↦ Tendsto F atImInfty (𝓝 0)) ?_).mpr h
  funext τ
  simp [Finset.sum_apply]

open Classical in
/-- A linear functional of `Θ_Q`, `τ ↦ φ(Θ_Q(τ))`, as a finite combination of components. -/
theorem linear_hurThetaVec_eq (φ : (QA → ℂ) →ₗ[ℂ] ℂ) :
    (fun τ ↦ φ (hurThetaVec τ)) =
      ∑ a : QA, (φ fun j ↦ if a = j then 1 else 0) • fun τ ↦ hurThetaVec τ a := by
  classical
  funext τ
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [Finset.sum_apply, mul_comm]

open Classical in
theorem mdifferentiable_linear_hurThetaVec (φ : (QA → ℂ) →ₗ[ℂ] ℂ) :
    MDiff (fun τ ↦ φ (hurThetaVec τ)) := by
  rw [linear_hurThetaVec_eq]
  exact MDifferentiable.sum fun a _ ↦ (mdifferentiable_hurThetaVec a).const_smul _

open Classical in
theorem isZeroAtImInfty_linear_hurThetaVec (φ : (QA → ℂ) →ₗ[ℂ] ℂ) :
    IsZeroAtImInfty (fun τ ↦ φ (hurThetaVec τ)) := by
  rw [linear_hurThetaVec_eq]
  have h := tendsto_finsetSum (Finset.univ : Finset QA)
    (f := fun a τ ↦ (φ fun j ↦ if a = j then 1 else 0) * hurThetaVec τ a) (a := fun _ ↦ 0)
    (x := atImInfty) fun a _ ↦ by
      simpa using (isZeroAtImInfty_hurThetaVec a).const_mul (φ fun j ↦ if a = j then 1 else 0)
  simp only [Finset.sum_const_zero] at h
  refine (congrArg (fun F : ℍ → ℂ ↦ Tendsto F atImInfty (𝓝 0)) ?_).mpr h
  funext τ
  simp [Finset.sum_apply]

/-- The condensed `0`-component as a linear functional, twisted by `ρ_B(g)`. -/
noncomputable def condFun (g : Mp2Z) : (QA → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (0 : glueB) ∘ₗ (weilRep glueB (IsNondegenerate.isNondegenerate_orthogonalQuotient
    _ (isNondegenerate_latticeModule isEven_quatLattice) isIsotropic_glueH) g :
      Module.End ℂ (glueB → ℂ)) ∘ₗ isotropicRes (QA) isIsotropic_glueH

theorem thetaQFun_slash_eq_condFun (g : Mp2Z) :
    thetaQFun ∣[(10 : ℤ)] toSL g = fun τ ↦ condFun g (hurThetaVec τ) := by
  rw [thetaQFun_slash]
  rfl

theorem thetaQFun_eq_condFun : thetaQFun = fun τ ↦ condFun 1 (hurThetaVec τ) := by
  funext τ
  simp [condFun, thetaQFun_eq]

theorem thetaQFun_slash_of_mem {γ : GL (Fin 2) ℝ}
    (hγ : γ ∈ (CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) :
    thetaQFun ∣[(10 : ℤ)] γ = thetaQFun := by
  obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.mp hγ
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
  exact gamma0_two_le_stab hδ

theorem mdifferentiable_thetaQFun : MDiff thetaQFun := by
  rw [thetaQFun_eq_condFun]
  exact mdifferentiable_linear_hurThetaVec _

theorem isZeroAtImInfty_thetaQFun_slash (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (thetaQFun ∣[(10 : ℤ)] γ) := by
  obtain ⟨g, rfl⟩ := toSL_surjective γ
  rw [thetaQFun_slash_eq_condFun]
  exact isZeroAtImInfty_linear_hurThetaVec _

/-- **`Θ_Q(0) + Θ_Q(h)` is a cusp form of weight `10` on `Γ₀(2)`**: the `P₄ ∘ Hopf`-weighted
theta series of the Hurwitz order `√2 𝒪 ≅ D₄`. -/
noncomputable def thetaQ :
    CuspForm ((CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 10 where
  toFun := thetaQFun
  slash_action_eq' _ hγ := thetaQFun_slash_of_mem hγ
  holo' := mdifferentiable_thetaQFun
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ isZeroAtImInfty_thetaQFun_slash γ

theorem coe_thetaQ : ⇑thetaQ = thetaQFun := rfl

theorem thetaQ_apply (τ : ℍ) : thetaQ τ = hurThetaVec τ 0 + hurThetaVec τ hClass := rfl

/-- **The `q`-expansion of `thetaQ`**: `thetaQ = 768 ∑ a(n) qⁿ`, `a(1) = 1`, with
`∑ a(n) n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹` (S73's `heckeRel_P4Z`). -/
theorem hasSum_thetaQ (τ : ℍ) :
    HasSum (fun n : ℕ ↦ 768 * (ShimuraRay.heckeEuler (ShimuraRay.lamW 16 S73.RotationAverage.lam)
      (ShimuraRay.cW 4) n : ℂ) * cexp (2 * π * I * n * τ)) (thetaQ τ) :=
  hasSum_eulerProduct _ S73.JointHecke.heckeRel_P4Z τ

end CuspForm

end TauTrack.Braiding.HurwitzGammaZero
