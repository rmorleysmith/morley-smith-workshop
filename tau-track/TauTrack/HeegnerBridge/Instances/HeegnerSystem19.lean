/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerBridge.Congruence.FrobCong
import TauTrack.HeegnerBridge.Instances.Bridge19
import TauTrack.HeegnerBridge.Instances.QuadraticSplit

/-!
# The Heegner point system of `19a1` over `ℚ(√−31)` (and any Heegner field)

Assembles `TauTrack.Kolyvagin.RingClassHeegnerPoints` for the elliptic curve `E19Q = 19a1`
by combining:

* `bridge19`, `fricke19`, `hecke19`, and `isGamma0Fn_away2_bridge19_{x,y}` (T005,
  `HeegnerBridge/Instances/Bridge19.lean`),
* `ringClassHeegnerPointsOfBridgeAway` (T007, `HeegnerBridge/Congruence/FrobCong.lean`), and
* `Kneg31 = ℚ(√−31)` with `heegnerPrime19Neg31` (`HeegnerBridge/Instances/QuadraticSplit.lean`).

Main declarations:
* `ringClassHeegnerPoints19_of_field`: Heegner system of `19a1` over any imaginary quadratic field
  `K` with discriminant `≠ −3, −4` satisfying the Heegner hypothesis and non-degeneracy at `19`.
* `ringClassHeegnerPoints19`: the concrete Heegner system of `19a1` over `Kneg31 = ℚ(√−31)` with
  excluded prime set `badPrimes19 = {2, 19}` and Fricke sign `−1`.
-/

open IsDedekindDomain
open TauCeti
open TauTrack.BSDLadder.Level19
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open TauTrack.Kolyvagin
open scoped NumberField

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

private theorem not_dvd_two_of_not_mem_badPrimes19 (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes19) :
    ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (2 : ℤ)) := by
  intro hdvd
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    (Rat.HeightOneSpectrum.primesEquiv v).2
  have hnat : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ 2 := Int.ofNat_dvd.mp hdvd
  exact prime_ne_two_of_not_mem_badPrimes19 hv
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hnat)

/-- **Heegner point system of `19a1` over any imaginary quadratic field `K`** with
`discr K ≠ −4, −3` in which `19` splits into `H.𝔫 * H.𝔫' = (19)` with `[H.𝔫] ≠ [H.𝔫']` in
`Pic(O₁)`. Every axiom `(S1)`–`(S5)` is discharged unconditionally. -/
def ringClassHeegnerPoints19_of_field {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [NumberField.IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (ψ : SeparableClosure K →+* ℂ)
    (H : HeegnerPrime K 19)
    (hnd1 : H.cls hK 1 not_19_dvd_one ≠ H.cls' hK 1 not_19_dvd_one)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(19 : 𝓞 K)})
    (p : ℕ) [Fact p.Prime]
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) :
    RingClassHeegnerPoints hK hdiscr σ₀ E19Q p badPrimes19
      hasGoodReductionAt_E19Q_of_not_mem (-1)
      (heegnerYK hK hdiscr bridge19 ψ H p badPrimes19 not_19_dvd_one hnd1) :=
  ringClassHeegnerPointsOfBridgeAway hK hdiscr bridge19 ψ H
    (M := 2) (by norm_num) isGamma0Fn_away2_bridge19_x isGamma0Fn_away2_bridge19_y
    not_dvd_two_of_not_mem_badPrimes19 σ₀ hasGoodReductionAt_E19Q_of_not_mem (-1)
    not_19_dvd_one hnd1 hmul
    (fun q τ ↦ hecke19 q.1.v q.2 τ)
    fricke19

/-- **The Heegner point system `ringClassHeegnerPoints19` of `19a1` over `Kneg31 = ℚ(√−31)`**,
with excluded rational prime set `badPrimes19 = {2, 19}` and Fricke sign `−1`. -/
def ringClassHeegnerPoints19
    (ψ : SeparableClosure Kneg31 →+* ℂ)
    (p : ℕ) [Fact p.Prime]
    (σ₀ : Kneg31 →ₐ[ℚ] SeparableClosure ℚ) :
    RingClassHeegnerPoints finrank_Kneg31 discr_Kneg31_ne σ₀ E19Q p badPrimes19
      hasGoodReductionAt_E19Q_of_not_mem (-1)
      (heegnerYK finrank_Kneg31 discr_Kneg31_ne bridge19 ψ heegnerPrime19Neg31 p badPrimes19
        not_19_dvd_one heegnerPrime19Neg31_cls_ne_one) :=
  ringClassHeegnerPoints19_of_field finrank_Kneg31 discr_Kneg31_ne ψ heegnerPrime19Neg31
    heegnerPrime19Neg31_cls_ne_one heegnerPrime19Neg31_mul p σ₀

end TauTrack.HeegnerBridge.Instances
