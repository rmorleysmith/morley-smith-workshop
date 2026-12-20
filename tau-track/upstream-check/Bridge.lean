/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.GlobalPeriod
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.Regulator
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.Tamagawa
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
import TauTrack.BSDBridge.Statements

/-!
# The BSD statements of this repository are those of `google-deepmind/formal-conjectures`

`TauTrack/BSDBridge/Statements.lean` restates the definitions behind `WeakBSD` and `StrongBSD`
in the namespace `TauTrack.BSDBridge.FormalConjectures`. This file imports the upstream
definition files themselves and proves each restated definition equal to the upstream one.

It is not part of the `TauTrack` library and is not built by `lake build`: the upstream library
and Tau Ceti both declare `WeierstrassCurve.realPeriod`, and the upstream library declares
`ContinuousCohomology.tateShafarevich`, which Mathlib now has, so the two cannot be imported
into the modules that prove the theorems. `check.sh` in this folder fetches the upstream files
at a pinned commit, compiles them unchanged with this repository's toolchain and Mathlib, and
compiles this file against them.

* The six definition files of `FormalConjecturesForMathlib` are imported, not copied. One of
  them imports upstream's copy of `Mathlib.RepresentationTheory.Homological.ContCohomology.Sha`;
  `check.sh` verifies that copy against Mathlib's file and lets the import resolve to Mathlib's.
* `FormalConjectures/Wikipedia/HasseWeil.lean` and `FormalConjectures/Millennium/BSD.lean`
  import the whole upstream library and all of Mathlib, so their four definitions are copied
  between the markers below, and `check.sh` verifies that each copied declaration occurs in the
  upstream file.

The upstream `bsdQuotient` and `StrongBSD` take `[Module.Finite ℤ E.Point]` as an instance
argument. Here it is supplied by Tau Ceti's Mordell–Weil theorem.
-/

open TauTrack.BSDBridge
open IsDedekindDomain NumberField

namespace UpstreamCheck

/-! ## The definition files, imported from upstream -/

section Imported

variable {K : Type*} [Field K] [NumberField K]

theorem minimalDiscriminant_eq (W : WeierstrassCurve K) :
    FormalConjectures.minimalDiscriminant W = W.minimalDiscriminant := rfl

theorem realPeriod_eq (W : WeierstrassCurve ℝ) :
    FormalConjectures.realPeriod W = W.realPeriod := rfl

theorem complexPeriod_eq (W : WeierstrassCurve ℂ) :
    FormalConjectures.complexPeriod W = W.complexPeriod := rfl

theorem period_eq (E : WeierstrassCurve K) : FormalConjectures.period E = E.period := rfl

theorem canonicalHeight_eq [DecidableEq K] {W : WeierstrassCurve.Affine K} (P : W.Point) :
    FormalConjectures.canonicalHeight P = P.canonicalHeight := rfl

theorem regulator_eq [DecidableEq K] (W : WeierstrassCurve.Affine K)
    [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] :
    FormalConjectures.regulator W = WeierstrassCurve.Affine.Point.regulator W := rfl

theorem tamagawaProduct_eq (W : WeierstrassCurve.Projective K) :
    FormalConjectures.tamagawaProduct W = W.tamagawaProduct := rfl

omit [NumberField K] in
theorem galoisRepresentation_eq (W : WeierstrassCurve.Affine K) :
    FormalConjectures.galoisRepresentation W = W.galoisRepresentation := rfl

theorem tateShafarevich_eq (W : WeierstrassCurve.Affine K) :
    FormalConjectures.tateShafarevich W = W.tateShafarevich := rfl

end Imported

/-! ## The statements, in upstream's text -/

namespace Upstream

open WeierstrassCurve WeierstrassCurve.Affine

section

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K}

-- BEGIN upstream FormalConjectures/Wikipedia/HasseWeil.lean
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
-- END

end

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

-- BEGIN upstream FormalConjectures/Millennium/BSD.lean
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

noncomputable def bsdQuotient [E.IsElliptic] [Module.Finite ℤ E.Point] : ℝ :=
  E.period * Point.regulator E * Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def StrongBSD [E.IsElliptic] [Module.Finite ℤ E.Point] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E
-- END

end Upstream

/-! ## The comparison -/

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K)

/-- The weak statement of this repository is upstream's. -/
theorem weakBSD_iff : FormalConjectures.WeakBSD E ↔ Upstream.WeakBSD E := Iff.rfl

/-- The BSD quotient of this repository is upstream's. -/
theorem bsdQuotient_eq [E.IsElliptic] :
    FormalConjectures.bsdQuotient E = Upstream.bsdQuotient E := rfl

/-- The strong statement of this repository is upstream's. -/
theorem strongBSD_iff [E.IsElliptic] :
    FormalConjectures.StrongBSD E ↔ Upstream.StrongBSD E := Iff.rfl

end UpstreamCheck

#print axioms UpstreamCheck.weakBSD_iff
#print axioms UpstreamCheck.bsdQuotient_eq
#print axioms UpstreamCheck.strongBSD_iff
