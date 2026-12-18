import TauTrack.Corners.Embeddings.AmplitudeRule
import TauTrack.Corners.Embeddings.BimoduleNorm
import TauTrack.Corners.Embeddings.BimoduleSplit
import TauTrack.Corners.Embeddings.EichlerTheorem
import TauTrack.Corners.Embeddings.EichlerTransitivity
import TauTrack.Corners.Embeddings.GeneralTrace
import TauTrack.Corners.Embeddings.GrossLink
import TauTrack.Corners.Embeddings.GrossProp64General
import TauTrack.Corners.Embeddings.GrossProp64Trace
import TauTrack.Corners.Embeddings.HasseMinkowski
import TauTrack.Corners.Embeddings.LevelsEichler
import TauTrack.Corners.Embeddings.LevelsGrossExtra
import TauTrack.Corners.Embeddings.LevelsGrossLarge
import TauTrack.Corners.Embeddings.LevelsGrossMed
import TauTrack.Corners.Embeddings.LevelsGrossSmall
import TauTrack.Corners.Embeddings.LevelsTrace
import TauTrack.Corners.Embeddings.LocalGluing
import TauTrack.Corners.Embeddings.MatrixLift
import TauTrack.Corners.Embeddings.PicAction
import TauTrack.Corners.Embeddings.RamifiedPrime
import TauTrack.Corners.Embeddings.Saturation

import TauTrack.Corners.InertTwists.ClassObstruction
import TauTrack.Corners.InertTwists.Parity
import TauTrack.Corners.InertTwists.RungFour
import TauTrack.Corners.InertTwists.TateSquare
import TauTrack.Corners.InertTwists.Corners
import TauTrack.Corners.InertTwists.MixedQuartic
import TauTrack.Corners.InertTwists.SharpDescent
import TauTrack.Corners.InertTwists.TwistDescent
import TauTrack.Corners.InertTwists.TwistModels
import TauTrack.Corners.InertTwists.PrimeTwistBSD
import TauTrack.Corners.InertTwists.Precision
import TauTrack.Corners.InertTwists.Simultaneous
import TauTrack.Corners.InertTwists.OddImage
import TauTrack.Corners.InertTwists.GraphBridge
import TauTrack.Corners.InertTwists.TwistTorsion
import TauTrack.Corners.InertTwists.TwistTamagawa
import TauTrack.Corners.InertTwists.PrimaryTest
import TauTrack.Corners.InertTwists.OddSelmer
import TauTrack.Corners.InertTwists.HalfAmplitude
import TauTrack.Corners.InertTwists.FamilyFactors
import TauTrack.Corners.InertTwists.OddBSD
import TauTrack.Corners.InertTwists.DeepBounds
import TauTrack.Corners.InertTwists.TwistLocal
import TauTrack.Corners.InertTwists.NodeIndex
import TauTrack.Corners.InertTwists.NodeDescent
import TauTrack.Corners.InertTwists.SemistableTwist
import TauTrack.Corners.InertTwists.GlobalInput
import TauTrack.Corners.InertTwists.Auxiliary
import TauTrack.Corners.InertTwists.TauScaling
import TauTrack.Corners.InertTwists.CommonScale
import TauTrack.Corners.InertTwists.GenusRoot
import TauTrack.Corners.InertTwists.TwistFrobenius
import TauTrack.Corners.InertTwists.RelativeTrace
import TauTrack.Corners.InertTwists.TwistMap
import TauTrack.Corners.InertTwists.CMChart
import TauTrack.Corners.InertTwists.HeegnerNorm
import TauTrack.Corners.InertTwists.TwistedPoint
import TauTrack.Corners.InertTwists.PrimeModels
import TauTrack.Corners.InertTwists.TwistedSystem
import TauTrack.Corners.InertTwists.TwistedOrbit
import TauTrack.Corners.InertTwists.TwistedDescent
import TauTrack.Corners.InertTwists.ConductorSquare
import TauTrack.Corners.InertTwists.RootFrobenius
import TauTrack.Corners.InertTwists.TwistCoords
import TauTrack.Corners.InertTwists.FrobeniusPair
import TauTrack.Corners.InertTwists.InertStep
import TauTrack.Corners.InertTwists.InertValue
import TauTrack.Corners.InertTwists.ChartFrobenius
import TauTrack.Corners.InertTwists.FrickeTwo
import TauTrack.Corners.InertTwists.AffineFrobenius
import TauTrack.Corners.InertTwists.TraceFrobenius
import TauTrack.Corners.InertTwists.SignedFrobenius
import TauTrack.Corners.InertTwists.FrobeniusTower
import TauTrack.Corners.InertTwists.MetaplecticTwists
import TauTrack.Corners.InertTwists.PencilTwists
import TauTrack.Corners.InertTwists.PencilSpectrum
import TauTrack.Corners.InertTwists.FamilyDatum
import TauTrack.Corners.InertTwists.TowerMatching
import TauTrack.Corners.InertTwists.PencilSign
import TauTrack.Corners.InertTwists.RealJ
import TauTrack.Corners.InertTwists.LevelProduct
import TauTrack.Corners.InertTwists.ChartConj
import TauTrack.Corners.InertTwists.ArtinSign
import TauTrack.Corners.InertTwists.TwistConj
import TauTrack.Corners.InertTwists.TraceConj
import TauTrack.Corners.InertTwists.SignedConj
import TauTrack.Corners.InertTwists.CompleteTower
import TauTrack.Corners.InertTwists.CommonTower
import TauTrack.Corners.InertTwists.QuaternarySum
import TauTrack.Corners.InertTwists.QuaternaryDatum
import TauTrack.Corners.InertTwists.QuaternaryEleven
import TauTrack.Corners.InertTwists.TraceLattice
import TauTrack.Corners.InertTwists.TraceMatching
import TauTrack.Corners.InertTwists.TraceIndex
import TauTrack.Corners.InertTwists.HeightLattice
import TauTrack.Corners.InertTwists.TraceDivision
import TauTrack.Corners.InertTwists.GrossCentral
import TauTrack.Corners.InertTwists.GrossComparison
import TauTrack.Corners.InertTwists.TracePrimes
import TauTrack.Corners.InertTwists.EtaShear
import TauTrack.Corners.InertTwists.HalfOrbit
import TauTrack.Corners.InertTwists.FrickeTrace
import TauTrack.Corners.InertTwists.TraceCusp
import TauTrack.Corners.InertTwists.TraceTwo
import TauTrack.Corners.InertTwists.TraceInertia
import TauTrack.Corners.InertTwists.InertAux
import TauTrack.Corners.InertTwists.FrobFour
import TauTrack.Corners.InertTwists.FrobEight
import TauTrack.Corners.InertTwists.GenusHalf
import TauTrack.Corners.InertTwists.InertTrace
import TauTrack.Corners.InertTwists.TraceDefect
import TauTrack.Corners.InertTwists.TracePrimitive
import TauTrack.Corners.InertTwists.CuspTest
import TauTrack.Corners.InertTwists.TraceNonvanishing
import TauTrack.Corners.InertTwists.NonzeroTower
import TauTrack.Corners.InertTwists.TraceSelmer
import TauTrack.Corners.InertTwists.FourNonvanishing
import TauTrack.Corners.InertTwists.TraceStability
import TauTrack.Corners.InertTwists.ThetaMinimum
import TauTrack.Corners.InertTwists.TernaryShell
import TauTrack.Corners.InertTwists.SelmerRestriction
import TauTrack.Corners.InertTwists.TraceStructure
import TauTrack.Corners.InertTwists.TraceExponent
import TauTrack.Corners.InertTwists.LinearSelmer
import TauTrack.Corners.InertTwists.TraceDetection
import TauTrack.Corners.InertTwists.LocalWitness
import TauTrack.Corners.InertTwists.SharpPrimary
import TauTrack.Corners.InertTwists.PairedRotation
import TauTrack.Corners.InertTwists.NormalizeTrace
import TauTrack.Corners.InertTwists.PrimitivePlace
import TauTrack.Corners.InertTwists.QuarterJet
import TauTrack.Corners.InertTwists.FixedDescent
import TauTrack.Corners.InertTwists.FixedSelmer
import TauTrack.Corners.InertTwists.CrossPairing
import TauTrack.Corners.InertTwists.SingletonLocal
import TauTrack.Corners.InertTwists.TwoClasses
import TauTrack.Corners.InertTwists.LocalOrder
import TauTrack.Corners.InertTwists.SingletonLower
import TauTrack.Corners.InertTwists.RingSingleton
import TauTrack.Corners.InertTwists.DerivativePoint
import TauTrack.Corners.InertTwists.DerivativeLower
import TauTrack.Corners.InertTwists.SingletonInput
import TauTrack.Corners.InertTwists.LowerMatching
import TauTrack.Corners.InertTwists.SingletonExponent
import TauTrack.Corners.InertTwists.SmallLocal
import TauTrack.Corners.InertTwists.OldPrimes
import TauTrack.Corners.InertTwists.KernelCount
import TauTrack.Corners.InertTwists.BranchDescent
import TauTrack.Corners.InertTwists.CrossFull
import TauTrack.Corners.InertTwists.LowerBranches
import TauTrack.Corners.InertTwists.EvenGrowth
import TauTrack.Corners.InertTwists.ChainData
import TauTrack.Corners.InertTwists.MaxChain
import TauTrack.Corners.InertTwists.ChainTrace
import TauTrack.Corners.InertTwists.DerivativePair
import TauTrack.Corners.InertTwists.PairChain
import TauTrack.Corners.InertTwists.ChainInput
import TauTrack.Corners.InertTwists.TerminalSupport
import TauTrack.Corners.InertTwists.ChainMatching
import TauTrack.Corners.InertTwists.KernelSplit
import TauTrack.Corners.InertTwists.SplitPath
import TauTrack.Corners.InertTwists.RepeatPrimitive
import TauTrack.Corners.InertTwists.FixedDetection
import TauTrack.Corners.InertTwists.MeanIteration
import TauTrack.Corners.InertTwists.DerivativeCongruence
import TauTrack.Corners.InertTwists.ExceptionalSupport
import TauTrack.Corners.InertTwists.FixedOrder
import TauTrack.Corners.InertTwists.NegativeLine
import TauTrack.Corners.InertTwists.PrimaryAlternative
import TauTrack.Corners.InertTwists.PrimaryCriterion
import TauTrack.Corners.InertTwists.SilentSource
import TauTrack.Corners.InertTwists.SilentSubsets
import TauTrack.Corners.InertTwists.SilentTower
import TauTrack.Corners.InertTwists.SingletonCriterion
import TauTrack.Corners.InertTwists.SupportRise
import TauTrack.Corners.InertTwists.TraceLine
import TauTrack.Corners.InertTwists.TraceSupport
import TauTrack.Corners.InertTwists.AuxiliaryShear
import TauTrack.Corners.InertTwists.EtaMoment
import TauTrack.Corners.InertTwists.LocalTraceLine
import TauTrack.Corners.InertTwists.NegativeBudget
import TauTrack.Corners.InertTwists.NegativeCases
import TauTrack.Corners.InertTwists.NegativeCube
import TauTrack.Corners.InertTwists.NegativeTest
import TauTrack.Corners.InertTwists.NormDerivative
import TauTrack.Corners.InertTwists.PairCriterion
import TauTrack.Corners.InertTwists.PairWitness
import TauTrack.Corners.InertTwists.StrictGain
import TauTrack.Corners.InertTwists.StrictRise
import TauTrack.Corners.InertTwists.TraceParity
import TauTrack.Corners.InertTwists.VisiblePair
import TauTrack.Corners.InertTwists.EtaZetaMoment
import TauTrack.Corners.InertTwists.PairInformation
import TauTrack.Corners.InertTwists.PairingCharge
import TauTrack.Corners.InertTwists.StrictCross
import TauTrack.Corners.InertTwists.StrictInformation
import TauTrack.Corners.InertTwists.StrictKernel
import TauTrack.Corners.InertTwists.StrictLine
import TauTrack.Corners.InertTwists.StrictReadings
import TauTrack.Corners.InertTwists.StrictSplit
import TauTrack.Corners.InertTwists.ThetaWave
import TauTrack.Corners.InertTwists.WalkCount
import TauTrack.Corners.InertTwists.WalkPrimary
import TauTrack.Corners.InertTwists.WalkSplit
import TauTrack.Corners.InertTwists.WalkTerminal
import TauTrack.Corners.InertTwists.FirstPairTest
import TauTrack.Corners.InertTwists.JointSteps
import TauTrack.Corners.InertTwists.LocalPeak
import TauTrack.Corners.InertTwists.MissBudget
import TauTrack.Corners.InertTwists.NegativeFactors
import TauTrack.Corners.InertTwists.PairFactors
import TauTrack.Corners.InertTwists.PeakAccount
import TauTrack.Corners.InertTwists.PeakDefect
import TauTrack.Corners.InertTwists.PeakMatching
import TauTrack.Corners.InertTwists.PeakSaturation
import TauTrack.Corners.InertTwists.PeakTower
import TauTrack.Corners.InertTwists.PrefixFactors
import TauTrack.Corners.InertTwists.QuadraticPeaks
import TauTrack.Corners.InertTwists.QuadraticTest
import TauTrack.Corners.InertTwists.SignedSize
import TauTrack.Corners.InertTwists.StrictCoordinate
import TauTrack.Corners.InertTwists.StrictInterlace
import TauTrack.Corners.InertTwists.TraceTower
import TauTrack.Corners.InertTwists.UniversalSteps
import TauTrack.Corners.InertTwists.AdjacentLower
import TauTrack.Corners.InertTwists.AdjacentReadings
import TauTrack.Corners.InertTwists.BoundedShadow
import TauTrack.Corners.InertTwists.FirstSquare
import TauTrack.Corners.InertTwists.JointLower
import TauTrack.Corners.InertTwists.MinimalSigned
import TauTrack.Corners.InertTwists.PointLower
import TauTrack.Corners.InertTwists.PrimitiveChildren
import TauTrack.Corners.InertTwists.PrimitiveHorizon
import TauTrack.Corners.InertTwists.QuadraticCases
import TauTrack.Corners.InertTwists.QuadraticGap
import TauTrack.Corners.InertTwists.QuadraticLower
import TauTrack.Corners.InertTwists.QuadraticWalk
import TauTrack.Corners.InertTwists.DetectDuality
import TauTrack.Corners.InertTwists.FreshComparison
import TauTrack.Corners.InertTwists.FrobeniusLine
import TauTrack.Corners.InertTwists.GlobalAxis
import TauTrack.Corners.InertTwists.OrthogonalBalance
import TauTrack.Corners.InertTwists.PrescribedSites
import TauTrack.Corners.InertTwists.RelaxSpace
import TauTrack.Corners.InertTwists.RelaxedDescent
import TauTrack.Corners.InertTwists.ResidualDuality
import TauTrack.Corners.InertTwists.ResidualTransfer
import TauTrack.Corners.InertTwists.ResidueMiss
import TauTrack.Corners.InertTwists.ResidueSource
import TauTrack.Corners.InertTwists.SiteAxes
import TauTrack.Corners.InertTwists.SiteDuality
import TauTrack.Corners.InertTwists.SitePlane
import TauTrack.Corners.InertTwists.SupportCount
import TauTrack.Corners.InertTwists.SupportedSites
import TauTrack.Corners.InertTwists.TateSymmetry
import TauTrack.Corners.InertTwists.RationalRelax
import TauTrack.Corners.InertTwists.RelaxedZero
import TauTrack.Corners.InertTwists.ResidualChild
import TauTrack.Corners.InertTwists.ResidualProbe
import TauTrack.Corners.InertTwists.RiseLine
import TauTrack.Corners.InertTwists.SignedPeak
import TauTrack.Corners.InertTwists.SilentSingletons
import TauTrack.Corners.InertTwists.SingularResidue
import TauTrack.Corners.InertTwists.TraceShortfall
import TauTrack.Corners.InertTwists.VisibleSupport

/-!
# Axiom audit for the T022 review and the inert twist families

Run under the workshop memory cap with `lake env lean ../scripts/check-derivative-kernels.lean`
from tau-track after building the imported modules. Walk the .olean constants to include
private theorems and compiler-generated declarations as well as the public statements.
Extends check-derivative-lower.lean through the finite walk formula and the pairing charge.
-/

open Lean

private def checkNamespace (pref : Name) (minMods minThms : Nat) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut total : Nat := 0
  let mut nmods : Nat := 0
  let mut nthms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless pref.isPrefixOf mod do continue
    nmods := nmods + 1
    for decl in data.constants do
      total := total + 1
      if let .thmInfo _ := decl then nthms := nthms + 1
      for ax in ← collectAxioms decl.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {decl.name}"
  logInfo m!"{pref} — {nmods} modules, {total} constants including {nthms} theorems"
  unless nmods ≥ minMods ∧ nthms ≥ minThms do throwError "incomplete audit"

run_cmd do
  checkNamespace `TauTrack.Corners.Embeddings 21 1203
  checkNamespace `TauTrack.Corners.InertTwists 289 2742
