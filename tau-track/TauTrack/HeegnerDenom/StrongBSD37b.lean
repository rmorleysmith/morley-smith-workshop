/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.System37b
import TauTrack.HeegnerDenom.Saturation37b
import TauTrack.HeegnerDenom.ShaThree37b
import TauTrack.Bridge37b.StrongBSD

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `37b1`

Assembles the unconditional Strong Birch–Swinnerton-Dyer conjecture for Cremona's curve
`37b1 : y² + y = x³ + x² − 23x − 50` (`E37bQ`, conductor `37`, `Δ = 37³`) — the first elliptic
curve whose modular curve `X₀(37)` has genus `≥ 2` and whose modular parametrisation `X₀(37) → 37b1`
has non-cuspidal poles in the upper half-plane — by feeding the four Stage 4–5 results into
`Bridge37b.strongBSD_curve37b1_of_heegner` (STRUCTURES 1.292):

1. `sha_torsionBy_two_E37bQ`: `Ш(37b1)[2] = ⊥` (`ShaTwo37b.lean`).
2. `sha_torsionBy_three_E37bQ`: `Ш(37b1)[3] = ⊥` (`ShaThree37b.lean`).
3. `ringClassHeegnerPoints37b` with `finite_badPrimes37b`: the unconditional Heegner point system
   of sign `−1` over `Kneg7 = ℚ(√−7)` with finite bad-prime set `badPrimes37b` (`System37b.lean`).
4. `yK37b_not_mem_nsmul`: Kolyvagin's `(h5)` non-divisibility `p • Q ≠ yK37b` for every odd prime
   `p` (`Saturation37b.lean`).

## Main results (no hypotheses)

* `strongBSD_curve37b1_full`: `rank(37b1(ℚ)) = 0 ∧ Ш(37b1) = ⊥ ∧ BirchSwinnertonDyer ∧ StrongBSD`.
* `sha_E37bQ_eq_bot`: **`Ш(37b1) = ⊥`**.
* `birchSwinnertonDyer_E37bQ`: **`E37bQ.BirchSwinnertonDyer`**.
* **`strongBSD_curve37b1`**: **`FormalConjectures.StrongBSD E37bQ.toAffine`**.
-/

open TauTrack.BSDLadder.EichlerShimura37b TauTrack.Bridge37b TauTrack.BSDBridge TauTrack.Kolyvagin

namespace TauTrack.HeegnerDenom

attribute [local instance] TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

/-- **Full unconditional BSD package for `37b1 = [0, 1, 1, -23, -50]`**:
`rank 37b1(ℚ) = 0`, `Ш(37b1) = ⊥`, `E37bQ.BirchSwinnertonDyer`, and
`FormalConjectures.StrongBSD E37bQ.toAffine`, with no hypotheses. -/
theorem strongBSD_curve37b1_full :
    Module.finrank ℤ E37bQ.toAffine.Point = 0 ∧ E37bQ.sha = ⊥ ∧
      E37bQ.BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD E37bQ.toAffine :=
  strongBSD_curve37b1_of_heegner
    sha_torsionBy_two_E37bQ
    sha_torsionBy_three_E37bQ
    finrank_Kneg7
    hdiscr_Kneg7
    finite_badPrimes37b
    ringClassHeegnerPoints37b
    (fun {p} hp hndvd Q ↦
      yK37b_not_mem_nsmul hp (fun h2 ↦ hndvd (h2 ▸ by norm_num)) Q)

/-- **`Ш(37b1) = ⊥`**, unconditionally. -/
theorem sha_E37bQ_eq_bot : E37bQ.sha = ⊥ :=
  strongBSD_curve37b1_full.2.1

/-- **TauCeti's `BirchSwinnertonDyer` for `37b1`**, unconditionally. -/
theorem birchSwinnertonDyer_E37bQ : E37bQ.BirchSwinnertonDyer :=
  strongBSD_curve37b1_full.2.2.1

/-- **Unconditional `FormalConjectures.StrongBSD` for `37b1 = [0, 1, 1, -23, -50]`**,
with no hypotheses. -/
theorem strongBSD_curve37b1 : FormalConjectures.StrongBSD E37bQ.toAffine :=
  strongBSD_curve37b1_full.2.2.2

end TauTrack.HeegnerDenom
