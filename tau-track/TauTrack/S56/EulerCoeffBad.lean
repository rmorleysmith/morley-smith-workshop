module

public import TauTrack.S56.EulerCoeff

/-!
# The Euler factor at a prime of bad reduction, and the factor of 11a2 at 11

`S56/EulerCoeffCurve.lean` evaluates Mathlib's `WeierstrassCurve.LFunction` over `ℚ` at the primes
of good reduction and of additive reduction. This file treats every bad prime at once, through
TauCeti's `localPolynomial_eq_of_not_hasGoodReduction`: at bad reduction the local polynomial is
`1 − aT`, with `a` the trace of Frobenius of the (singular) reduction of the minimal equation,
`a = 1, −1, 0` for split multiplicative, nonsplit multiplicative and additive reduction.

**Over a discrete valuation ring `R` with finite residue field:**
* `localPolynomial_baseChange_of_dvd`: for an equation `W` over `R` with `ϖ ∣ Δ` and `ϖ¹² ∤ Δ`
  (so `W` is minimal with bad reduction), **the local polynomial is `1 − aT`** with `a` the trace
  of Frobenius of `W` read over the residue field.
* `coeff_invOfUnit_linear`: the coefficients of `1/(1 − aT)` are `aᵉ`.

**Over `ℚ`:**
* `LFunction_baseChange_prime_pow_of_dvd`: for an equation `E` over `ℤ` and a prime `p` with
  `p ∣ Δ`, `p¹² ∤ Δ`: **`a(pᵉ) = a_pᵉ`**, `a_p` the trace of `E mod p`.
* `frobeniusTrace_curve11a2_eleven`: `y² + y = x³ − x² − 10x − 20` has `10` affine points over
  `𝔽₁₁` (a node at `(5, 5)`, with tangents defined over `𝔽₁₁`), so `a₁₁ = 1`: split multiplicative
  reduction.
* `LFunction_E11Q_eleven_pow`: **`a(11ᵉ) = 1` for 11a2** (Cremona 11a1, `E11Q` of S48). With
  `LFunction_E11Q_prime` and `LFunction_E11Q_prime_pow_add_two` (`EulerCoeff.lean`), every Euler
  factor of `L(E11Q, s)` is now evaluated.

The reduction types and the uniform formula are TauCeti's (`LocalPolynomial.lean`); Mathlib's
`localPolynomial` is the definition. S75, task T2.2 (`docs/ZETA-TATE-CONSOLIDATION.md`).
-/

@[expose] public section

open IsDedekindDomain NumberField ArithmeticFunction IsLocalRing Polynomial
open Rat.HeightOneSpectrum

namespace WeierstrassCurve

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The local polynomial at a prime of bad reduction** of an equation over `R` that is minimal
(`ϖ¹² ∤ Δ`) with `ϖ ∣ Δ`: `1 − aT`, `a` the trace of Frobenius of the equation read over the
residue field. -/
theorem localPolynomial_baseChange_of_dvd (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    (h12 : ¬ ϖ ^ 12 ∣ W.Δ) (hΔ : ϖ ∣ W.Δ) :
    (W.baseChange K).localPolynomial R = 1 - C (W.map (residue R)).frobeniusTrace * X := by
  have hI : IsIntegral R (W.baseChange K) := ⟨⟨W, rfl⟩⟩
  have hint : integralModel R (W.baseChange K) = W := integralModel_eq_of_baseChange_eq rfl
  have hmin : IsMinimal R (W.baseChange K) :=
    isMinimal_baseChange_of_not_pow_twelve_dvd_Δ R W hϖ h12
  have hΔ0 : W.Δ ≠ 0 := fun h0 ↦ h12 (h0 ▸ dvd_zero _)
  have hell : (W.baseChange K).IsElliptic := by
    rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hΔ0
  obtain ⟨D, hD⟩ := (W.baseChange K).exists_smul_eq_minimal R
  have hbad : ¬ ((W.baseChange K).minimal R).HasGoodReduction R := by
    rw [hasGoodReduction_minimal_iff, valuation_Δ_eq_of_isMinimal_smul R D hD,
      WeierstrassCurve.baseChange, map_Δ]
    have hlt : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K W.Δ) < 1 := by
      rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
      show W.Δ ∈ IsLocalRing.maximalIdeal R
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
      exact hΔ
    exact hlt.ne
  rw [localPolynomial_eq_of_not_hasGoodReduction R _ hbad]
  obtain ⟨D', hD'⟩ := exists_smul_reduction_eq_of_isMinimal_smul R D hD
  have htr : (((W.baseChange K).minimal R).reduction R).frobeniusTrace =
      (W.map (residue R)).frobeniusTrace := by
    rw [← hD', frobeniusTrace_def, frobeniusTrace_def, variableChange_pointCount, reduction, hint]
  rw [htr]

end DVR

/-- The coefficients of `1/(1 − aT)`: `aᵉ`. -/
theorem coeff_invOfUnit_linear (a : ℤ) (e : ℕ) :
    (PowerSeries.invOfUnit ((1 - C a * X : ℤ[X]) : PowerSeries ℤ) 1).coeff e = a ^ e := by
  set f : PowerSeries ℤ := ((1 - C a * X : ℤ[X]) : PowerSeries ℤ) with hf
  set g := PowerSeries.invOfUnit f 1 with hg
  have hf' : f = 1 - PowerSeries.C a * PowerSeries.X := by
    rw [hf]; push_cast; rfl
  have hfg : f * g = 1 := PowerSeries.mul_invOfUnit f 1 (by rw [hf']; simp)
  have key : g = 1 + PowerSeries.C a * (PowerSeries.X * g) := by
    rw [hf'] at hfg
    linear_combination hfg
  induction e with
  | zero =>
    rw [hg, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    simp
  | succ e ih =>
    rw [key, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, ← pow_one PowerSeries.X,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 1 ≤ e + 1), Nat.add_sub_cancel, ih,
      ite_eq_right (Nat.succ_ne_zero e), zero_add, pow_succ]
    ring

section Rat

/-- The algebra structure `ℚ → ℚ_v` of Mathlib's `WeierstrassCurve.LFunction` (as in
`EulerCoeffCurve.lean`). -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletionBad
    (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local instance factPrimesEquivBad (v : HeightOneSpectrum (𝓞 ℚ)) :
    Fact ((primesEquiv v : Nat.Primes) : ℕ).Prime := ⟨(primesEquiv v).property⟩

variable (E : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ))

/-- **The local polynomial at a prime of bad reduction** of an equation over `ℤ` with `p ∣ Δ`,
`p¹² ∤ Δ`: `1 − a_p T`, `a_p` the trace of `E mod p`. -/
theorem localPolynomial_rat_of_dvd (hΔ : ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ)
    (h12 : ¬ ((primesEquiv v : ℕ) : ℤ) ^ 12 ∣ E.Δ) :
    ((E.baseChange ℚ).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) =
      1 - C (E.map (Int.castRingHom (ZMod (primesEquiv v : ℕ)))).frobeniusTrace * X := by
  rw [baseChange_baseChange_adicCompletion,
    localPolynomial_baseChange_of_dvd (v.adicCompletionIntegers ℚ) _
      (irreducible_algebraMap_integers v)
      (by rw [map_Δ, pow_dvd_algebraMap_integers_iff]; exact h12)
      (by rw [map_Δ]; simpa using (pow_dvd_algebraMap_integers_iff v 1 E.Δ).2 (by simpa using hΔ)),
    map_residue_integers, frobeniusTrace_map_ringEquiv]

theorem LFunction_rat_of_dvd (hΔ : ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ)
    (h12 : ¬ ((primesEquiv v : ℕ) : ℤ) ^ 12 ∣ E.Δ) (e : ℕ) :
    (E.baseChange ℚ).LFunction ((primesEquiv v : ℕ) ^ e) =
      (E.map (Int.castRingHom (ZMod (primesEquiv v : ℕ)))).frobeniusTrace ^ e := by
  rw [LFunction_apply_prime_pow, localPowerSeries, localPolynomial_rat_of_dvd E v hΔ h12,
    coeff_invOfUnit_linear]

/-- **At a prime of bad reduction `a(pᵉ) = a_pᵉ`**, for an equation over `ℤ` with `p ∣ Δ` and
`p¹² ∤ Δ`; `a_p ∈ {1, −1, 0}` is the trace of the singular cubic `E mod p`. -/
theorem LFunction_baseChange_prime_pow_of_dvd (p : ℕ) [hp : Fact p.Prime] (hΔ : (p : ℤ) ∣ E.Δ)
    (h12 : ¬ (p : ℤ) ^ 12 ∣ E.Δ) (e : ℕ) :
    (E.baseChange ℚ).LFunction (p ^ e) = (E.map (Int.castRingHom (ZMod p))).frobeniusTrace ^ e := by
  obtain ⟨v, rfl⟩ := exists_place_of_prime p hp.out
  exact LFunction_rat_of_dvd E v hΔ h12 e

end Rat

end WeierstrassCurve

namespace TauTrack.S56

open WeierstrassCurve TauCeti TauCeti.WorkedExamples TauTrack.S48

theorem curve11a2_equation_iff (x y : ZMod 11) :
    (curve11a2.map (Int.castRingHom (ZMod 11))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `y² + y = x³ − x² − 10x − 20` has ten affine points over `𝔽₁₁`. -/
theorem card_curve11a2_eleven :
    Nat.card {q : ZMod 11 × ZMod 11 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1 ^ 2 - 10 * q.1 - 20} =
      10 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- **`a₁₁ = 1`**: the reduction of 11a2 at 11 is split multiplicative. -/
theorem frobeniusTrace_curve11a2_eleven :
    (curve11a2.map (Int.castRingHom (ZMod 11))).frobeniusTrace = 1 := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod 11 × ZMod 11 ↦
      curve11a2_equation_iff q.1 q.2),
    card_curve11a2_eleven, Nat.card_zmod]
  norm_num

/-- **The Euler factor of 11a2 at 11 is `1/(1 − 11^{−s})`**: `a(11ᵉ) = 1` for every `e`. -/
theorem LFunction_E11Q_eleven_pow (e : ℕ) : E11Q.LFunction (11 ^ e) = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [LFunction_baseChange_prime_pow_of_dvd curve11a2 11 (by rw [Δ_curve11a2]; norm_num)
    (by rw [Δ_curve11a2]; norm_num) e]
  rw [frobeniusTrace_curve11a2_eleven, one_pow]

end TauTrack.S56
