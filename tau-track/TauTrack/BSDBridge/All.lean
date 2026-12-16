/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDBridge.AnalyticCurves
import TauTrack.BSDBridge.Main
import TauTrack.BSDBridge.WeakBSDCurves

/-!
# Umbrella entry point for `TauTrack.BSDBridge`

Imports the complete bridge between Tau Ceti's Birch–Swinnerton-Dyer formulation and the verbatim
statements of `google-deepmind/formal-conjectures`:

* `BSDBridge/Statements.lean`: verbatim restatement of `FormalConjectures/Millennium/BSD.lean` and
  its transitive definitions (`WeakBSD`, `StrongBSD`, `bsdQuotient`, `tateShafarevich`, `period`,
  `regulator`, `tamagawaProduct`, `HasMeromorphicContinuation`, `HasAnalyticContinuation`).
* `BSDBridge/LSeriesBridge.lean`: `E.LSeries` convergence for `Re s > 3/2`, continuation bridge,
  `meromorphicOrderAt`/`meromorphicTrailingCoeffAt` comparison, general `WeakBSD` bridge.
* `BSDBridge/InvariantsBridge.lean`: exact equalities over `ℚ` for `discr ℚ`, `canonicalHeight`,
  `neronTatePairing`, `regulator`, `minimalDiscriminant`, `period`, and `tamagawaProduct`.
* `BSDBridge/LocalApprox.lean` & `BSDBridge/ShaBridge.lean`: canonical additive isomorphism
  `FormalConjectures.tateShafarevich E.toAffine ≃+ E.sha` over every number field `K`.
* `BSDBridge/Main.lean`: `bsdQuotient_eq`, bidirectional `WeakBSD`/`StrongBSD` equivalences over
  `ℚ`, and unconditional `weakBSD_curve11a1` & `strongBSD_curve11a1`.
* `BSDBridge/WeakBSDCurves.lean`: unconditional `WeakBSD` for `27a3`, `32a2`, `288a1`, `37a1`,
  `389a1`, and Tunnell's criterion from `WeakBSD`.
* `BSDBridge/AnalyticCurves.lean`: entire continuations and central orders / parity for `17a1`,
  `19a1`, `37b1`, `43a1`, `53a1`, `61a1`, and the congruent-number family `congruentCurve n`
  (`n ≡ 3 (mod 8)` squarefree).
-/
