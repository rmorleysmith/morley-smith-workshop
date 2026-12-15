/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S56.EulerCoeffCurve

/-!
# The Euler factor at an additive prime, from minimality

`S56/EulerCoeffCurve.lean` proves that the Euler factor of `L(E, s)` at a prime of additive
reduction is `1` for an equation over `ℤ` with `p ∣ Δ`, `p ∣ c₄` and `p¹² ∤ Δ`; the last condition
is there only to make the equation minimal at `p`. This file replaces it by minimality itself, so
that equations with `v_p(Δ) ≥ 12` (for instance `I_n*` at `2`) are covered once their minimality is
known by other means (Tate's algorithm, `TwistFamily/Minimal17.lean`).

* `localPolynomial_baseChange_eq_one_of_isMinimal`: over a discrete valuation ring, an equation
  over `R`, minimal over the fraction field, with `ϖ ∣ Δ ≠ 0` and `ϖ ∣ c₄`, has local polynomial `1`.
* `LFunction_baseChange_prime_pow_succ_of_isMinimal`: **for an equation `E` over `ℤ` that is
  minimal at the places over `p`, with `p ∣ Δ ≠ 0` and `p ∣ c₄`, the coefficients of `L(E, s)` at
  `p^{e+1}` vanish.**
-/

open IsDedekindDomain NumberField IsLocalRing Polynomial
open Rat.HeightOneSpectrum WeierstrassCurve

namespace TauTrack.TwistFamily

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **An equation over `R`, minimal over the fraction field, with `ϖ ∣ Δ ≠ 0` and `ϖ ∣ c₄`, has
local polynomial `1`** (it has additive reduction). -/
theorem localPolynomial_baseChange_eq_one_of_isMinimal (W : WeierstrassCurve R) {ϖ : R}
    (hϖ : Irreducible ϖ) (hmin : IsMinimal R (W.baseChange K)) (hΔ0 : W.Δ ≠ 0) (hΔ : ϖ ∣ W.Δ)
    (hc₄ : ϖ ∣ W.c₄) : (W.baseChange K).localPolynomial R = 1 := by
  have hell : (W.baseChange K).IsElliptic := by
    rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hΔ0
  have hval (r : R) (hr : ϖ ∣ r) :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K r) < 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    show r ∈ IsLocalRing.maximalIdeal R
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact hr
  refine localPolynomial_eq_one_of_hasAdditiveReduction R _ ⟨?_, ?_⟩
  · rw [WeierstrassCurve.baseChange, map_Δ]
    exact hval _ hΔ
  · rw [WeierstrassCurve.baseChange, map_c₄]
    exact hval _ hc₄

end DVR

section Rat

variable (E : WeierstrassCurve ℤ)

/-- At a place `v` of `ℚ` at which `E` is minimal, with `p ∣ Δ ≠ 0` and `p ∣ c₄` for the prime `p`
below `v`, the coefficients of `L(E, s)` at the powers `p^{e+1}` vanish. -/
theorem LFunction_rat_of_isMinimal (v : HeightOneSpectrum (𝓞 ℚ))
    (hmin : IsMinimal (v.adicCompletionIntegers ℚ)
      ((E.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange (v.adicCompletion ℚ)))
    (hΔ0 : E.Δ ≠ 0) (hΔ : ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ)
    (hc₄ : ((primesEquiv v : ℕ) : ℤ) ∣ E.c₄) (e : ℕ) :
    (E.baseChange ℚ).LFunction ((primesEquiv v : ℕ) ^ (e + 1)) = 0 := by
  have hloc : ((E.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange
      (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
    refine localPolynomial_baseChange_eq_one_of_isMinimal (v.adicCompletionIntegers ℚ) _
      (irreducible_algebraMap_integers v) hmin ?_ ?_ ?_
    · rw [map_Δ]
      exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ _)).mpr hΔ0
    · rw [map_Δ]
      simpa using (pow_dvd_algebraMap_integers_iff v 1 E.Δ).2 (by simpa using hΔ)
    · rw [map_c₄]
      simpa using (pow_dvd_algebraMap_integers_iff v 1 E.c₄).2 (by simpa using hc₄)
  rw [LFunction_apply_prime_pow, localPowerSeries, baseChange_baseChange_adicCompletion, hloc,
    Polynomial.coe_one]
  have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [h1, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero e)]

/-- **At a prime `p` of additive reduction the coefficients of `L(E, s)` at its powers vanish**,
for an equation `E` over `ℤ` that is minimal at the places over `p`, with `p ∣ Δ ≠ 0` and
`p ∣ c₄`. Unlike `LFunction_baseChange_prime_pow_succ_of_additive`, no bound on `v_p(Δ)` is
assumed. -/
theorem LFunction_baseChange_prime_pow_succ_of_isMinimal (p : ℕ) (hp : p.Prime)
    (hmin : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((primesEquiv v : Nat.Primes) : ℕ) = p →
      IsMinimal (v.adicCompletionIntegers ℚ)
        ((E.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange (v.adicCompletion ℚ)))
    (hΔ0 : E.Δ ≠ 0) (hΔ : (p : ℤ) ∣ E.Δ) (hc₄ : (p : ℤ) ∣ E.c₄) (e : ℕ) :
    (E.baseChange ℚ).LFunction (p ^ (e + 1)) = 0 := by
  obtain ⟨v, rfl⟩ := exists_place_of_prime p hp
  exact LFunction_rat_of_isMinimal E v (hmin v rfl) hΔ0 hΔ hc₄ e

end Rat

end TauTrack.TwistFamily
