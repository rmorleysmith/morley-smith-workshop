/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjectures.Millennium.BSD
import TauTrack.BSDBridge.Statements

/-!
# The BSD statements of this repository are those of `google-deepmind/formal-conjectures`

`TauTrack/BSDBridge/Statements.lean` restates the definitions behind `WeakBSD` and `StrongBSD`
in the namespace `TauTrack.BSDBridge.FormalConjectures`. This file imports upstream's
`FormalConjectures/Millennium/BSD.lean` itself, next to that restatement, and proves each
restated definition equal to the upstream one. The last three theorems are

* `weakBSD_iff : FormalConjectures.WeakBSD E ↔ WeierstrassCurve.Affine.NumberField.WeakBSD E`,
* `bsdQuotient_eq`, for the two BSD quotients, and
* `strongBSD_iff : FormalConjectures.StrongBSD E ↔ WeierstrassCurve.Affine.NumberField.StrongBSD E`,

each by reflexivity.

This file is not part of the `TauTrack` library, and `lake build` does not compile it. The
upstream library and Tau Ceti both declare `WeierstrassCurve.realPeriod`, so the upstream files
cannot be imported into the modules that prove this repository's theorems. They can be imported
next to `Statements.lean`, which is what this file does. `check.sh` in this folder fetches the
upstream files at a pinned commit, compiles them with this repository's Lean and Mathlib, and
compiles this file against them and against the compiled `Statements.lean` of the library.

Upstream's `bsdQuotient` and `StrongBSD` take `[Module.Finite ℤ E.Point]` as an instance
argument. Here Tau Ceti's proof of the Mordell–Weil theorem supplies it.
-/

open TauTrack.BSDBridge
open IsDedekindDomain NumberField

namespace UpstreamCheck

/-! ## The definitions behind the statements -/

section Definitions

variable {K : Type*} [Field K] [NumberField K]

theorem hasMeromorphicContinuation_iff (E : WeierstrassCurve K) (L : ℂ → ℂ) :
    FormalConjectures.HasMeromorphicContinuation E L ↔
      HasseWeil.HasMeromorphicContinuation E L := Iff.rfl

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

end Definitions

/-! ## The statements -/

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K)

/-- The weak statement of this repository is upstream's. -/
theorem weakBSD_iff :
    FormalConjectures.WeakBSD E ↔ WeierstrassCurve.Affine.NumberField.WeakBSD E := Iff.rfl

/-- The BSD quotient of this repository is upstream's. -/
theorem bsdQuotient_eq [E.IsElliptic] :
    FormalConjectures.bsdQuotient E = WeierstrassCurve.Affine.NumberField.bsdQuotient E := rfl

/-- The strong statement of this repository is upstream's. -/
theorem strongBSD_iff [E.IsElliptic] :
    FormalConjectures.StrongBSD E ↔ WeierstrassCurve.Affine.NumberField.StrongBSD E := Iff.rfl

end UpstreamCheck

#print axioms UpstreamCheck.weakBSD_iff
#print axioms UpstreamCheck.bsdQuotient_eq
#print axioms UpstreamCheck.strongBSD_iff
