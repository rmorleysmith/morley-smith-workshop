/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerBridge.Congruence.FrobCong
import TauTrack.HeegnerBridge.Instances.Bridge17
import TauTrack.HeegnerBridge.Instances.QuadraticSplit

/-!
# The Heegner point system of `17a1` over `ℚ(√−47)` (and any Heegner field)

Assembles `TauTrack.Kolyvagin.RingClassHeegnerPoints` for the elliptic curve `E17Q = 17a1`
by combining:

* `bridge17`, `fricke17`, `hecke17`, and `isGamma0Fn_away2_bridge17_{x,y}` (T005,
  `HeegnerBridge/Instances/Bridge17.lean`),
* `ringClassHeegnerPointsOfBridgeAway` (T007, `HeegnerBridge/Congruence/FrobCong.lean`), and
* `Kneg47 = ℚ(√−47)` with `heegnerPrime17Neg47` (`HeegnerBridge/Instances/QuadraticSplit.lean`).

Main declarations:
* `ringClassHeegnerPoints17_of_field`: Heegner system of `17a1` over any imaginary quadratic field
  `K` with discriminant `≠ −3, −4` satisfying the Heegner hypothesis and non-degeneracy at `17`.
* `ringClassHeegnerPoints17`: the concrete Heegner system of `17a1` over `Kneg47 = ℚ(√−47)` with
  excluded prime set `badPrimes17 = {2, 17}` and Fricke sign `−1`.
-/

open IsDedekindDomain
open TauCeti
open TauTrack.BSDLadder.Level17
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open TauTrack.Kolyvagin
open scoped NumberField

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

private theorem not_dvd_two_of_not_mem_badPrimes17 (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes17) :
    ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (2 : ℤ)) := by
  intro hdvd
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    (Rat.HeightOneSpectrum.primesEquiv v).2
  have hnat : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ 2 := Int.ofNat_dvd.mp hdvd
  exact prime_ne_two_of_not_mem_badPrimes17 hv
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hnat)

/-- **Heegner point system of `17a1` over any imaginary quadratic field `K`** with
`discr K ≠ −4, −3` in which `17` splits into `H.𝔫 * H.𝔫' = (17)` with `[H.𝔫] ≠ [H.𝔫']` in
`Pic(O₁)`. Every axiom `(S1)`–`(S5)` is discharged unconditionally. -/
def ringClassHeegnerPoints17_of_field {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [NumberField.IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (ψ : SeparableClosure K →+* ℂ)
    (H : HeegnerPrime K 17)
    (hnd1 : H.cls hK 1 not_17_dvd_one ≠ H.cls' hK 1 not_17_dvd_one)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(17 : 𝓞 K)})
    (p : ℕ) [Fact p.Prime]
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) :
    RingClassHeegnerPoints hK hdiscr σ₀ E17Q p badPrimes17
      hasGoodReductionAt_E17Q_of_not_mem (-1)
      (heegnerYK hK hdiscr bridge17 ψ H p badPrimes17 not_17_dvd_one hnd1) :=
  ringClassHeegnerPointsOfBridgeAway hK hdiscr bridge17 ψ H
    (M := 2) (by norm_num) isGamma0Fn_away2_bridge17_x isGamma0Fn_away2_bridge17_y
    not_dvd_two_of_not_mem_badPrimes17 σ₀ hasGoodReductionAt_E17Q_of_not_mem (-1)
    not_17_dvd_one hnd1 hmul
    (fun q τ ↦ hecke17 q.1.v q.2 τ)
    fricke17

/-- **The Heegner point system `ringClassHeegnerPoints17` of `17a1` over `Kneg47 = ℚ(√−47)`**,
with excluded rational prime set `badPrimes17 = {2, 17}` and Fricke sign `−1`. -/
def ringClassHeegnerPoints17
    (ψ : SeparableClosure Kneg47 →+* ℂ)
    (p : ℕ) [Fact p.Prime]
    (σ₀ : Kneg47 →ₐ[ℚ] SeparableClosure ℚ) :
    RingClassHeegnerPoints finrank_Kneg47 discr_Kneg47_ne σ₀ E17Q p badPrimes17
      hasGoodReductionAt_E17Q_of_not_mem (-1)
      (heegnerYK finrank_Kneg47 discr_Kneg47_ne bridge17 ψ heegnerPrime17Neg47 p badPrimes17
        not_17_dvd_one heegnerPrime17Neg47_cls_ne_one) :=
  ringClassHeegnerPoints17_of_field finrank_Kneg47 discr_Kneg47_ne ψ heegnerPrime17Neg47
    heegnerPrime17Neg47_cls_ne_one heegnerPrime17Neg47_mul p σ₀

end TauTrack.HeegnerBridge.Instances
