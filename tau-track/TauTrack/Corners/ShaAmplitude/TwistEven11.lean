/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.TwoAdicIff11
public import TauTrack.CentralValue32.CongruentCurveTwo
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Even discriminants at `11a1`: the Euler factor at `2` and the Birch–Swinnerton-Dyer equivalence

For an even fundamental discriminant `D` the twist `E^D` of `E = 11a1` has additive reduction at
`2`, so its local factor at `2` is `1`: `a_{2^{e+1}}(E^D) = 0 = χ_D(2^{e+1}) a_{2^{e+1}}(E)`. With
this the coefficient identity `aₙ(E^D) = χ_D(n) aₙ(f₁₁)` holds for every `n`, the analytic datum
of `E^D` is built as for odd `D`, and TauCeti's Birch–Swinnerton-Dyer statement for `E^D` becomes
the squared-amplitude identity with the `2`-adic factor of `TwoAdic11` and `TwoAdicIff11`.

There are two cases.

* `D = 8k`, `k` odd: the minimal equation is `W₈(k)` with `v₂(Δ) = 6` and `2 ∣ c₄ = 2⁶·31·k²`,
  so S56's additive-reduction lemma applies (`LFunction_W8_two_pow_succ`). The twist model
  `E.quadraticTwistOf 0 (−2k)` is carried to `W₈(k)` by `u = 2`, an isomorphism over `ℚ`, and
  TauCeti's isogeny invariance of the `L`-function (`Isogeny.LFunction_eq`,
  `Isogeny.variableChangeIsogeny`) transports the vanishing.
* `D = 4m`, `m ≡ 3 (mod 4)`: the twist model is `W₄(m)` itself, with `v₂(Δ) = 12`. It is minimal
  at `2` over the `2`-adic completion by the obstruction of `TwoAdicIff11`
  (`isMinimal_W4_adic_two`, Step 11 of Tate's algorithm), and `2 ∣ c₄ = 2⁸·31·m²`; the
  congruent-number lemma `LFunction_rat_of_isMinimal` (`CentralValue32.CongruentCurveTwo`) gives
  the vanishing (`LFunction_W4_two_pow_succ`).

## Main results

* `LFunction_twist_of_two`: `aₙ(E₀ ⊗ χ_D) = χ_D(n) aₙ(E₀)` for every fundamental `D` prime to the
  conductor, given the identity at the powers of `2`.
* `LFunction_twist11_eight`, `LFunction_twist11_four`: the coefficient identity at `11a1` for
  `D = 8k` and `D = 4m`.
* `birchSwinnertonDyer_twist11_eight_iff`: **for `D = 8k < 0` fundamental with `χ_D(11) = −1`
  and `m₁₁(D) ≠ 0`, BSD for `E^D` with finite `Ш` holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
  finite and `#Ш · ∏ c_p / #tors² = m₁₁(D)²/8`.**
* `birchSwinnertonDyer_twist11_four_iff`: the same for `D = 4m`, `m` odd, with right side
  `m₁₁(D)²/4`.
* `birchSwinnertonDyer_m56_iff`, `birchSwinnertonDyer_m20_iff`: the instances `D = −56`
  (right side `2`) and `D = −20` (right side `1`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauCeti.Multiquadratic
open IsDedekindDomain NumberField Rat.HeightOneSpectrum ArithmeticFunction
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Corners.Twists (AnalyticRankZeroTwist)

namespace TauTrack.Corners.ShaAmplitude

/-! ### The twist rule with the prime `2` supplied -/

/-- An odd prime `p` has `p² ∤ D` for every fundamental discriminant `D`. -/
theorem not_sq_dvd_of_isFundamentalDiscr_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ^ 2 ∣ D := by
  intro h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨-, hsq⟩ | ⟨h0, hsq, -⟩
  · exact hpZ.not_isUnit (hsq _ (by rw [← sq]; exact h))
  · have hcop : IsCoprime ((p : ℤ) ^ 2) 4 := by
      have hc : Nat.Coprime (p ^ 2) (2 ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
      have := Nat.isCoprime_iff_coprime.mpr hc
      push_cast at this
      exact this
    have hD4 : D = 4 * (D / 4) := by omega
    rw [hD4] at h
    exact hpZ.not_isUnit (hsq _ (by rw [← sq]; exact hcop.dvd_of_dvd_mul_left h))

/-- **`aₙ(E₀ ⊗ χ_D) = χ_D(n) aₙ(E₀)` for every `n`, given the identity at the powers of `2`.**
`D` is a fundamental discriminant prime to the prime conductor `N` of `E₀`, and the twist model is
`E₀.quadraticTwistOf t n` with `t² − 4n = D`; at the odd primes the argument of
`LFunction_twist_odd` runs unchanged (`p² ∤ D` for odd `p`). -/
theorem LFunction_twist_of_two (E₀ : WeierstrassCurve ℤ) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {N : ℕ} (hND : ¬ (N : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    (hE₀ : ∀ p : ℕ, p.Prime → p ≠ N → ¬ (p : ℤ) ∣ E₀.Δ)
    (hE₀N : (N : ℤ) ∣ E₀.Δ) (hE₀N12 : ¬ (N : ℤ) ^ 12 ∣ E₀.Δ)
    (h2 : ∀ i : ℕ, ((E₀.quadraticTwistOf t n).baseChange ℚ).LFunction (2 ^ i) =
      chiZ hD 2 ^ i * (E₀.baseChange ℚ).LFunction (2 ^ i))
    (m : ℕ) :
    ((E₀.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (E₀.baseChange ℚ).LFunction m := by
  set E := E₀.quadraticTwistOf t n with hEdef
  have hΔE : E.Δ = D ^ 6 * E₀.Δ := by rw [hEdef, Δ_quadraticTwistOf, htn]
  have hc₄E : E.c₄ = D ^ 2 * E₀.c₄ := by rw [hEdef, c₄_quadraticTwistOf, htn]
  let χ : ArithmeticFunction ℤ := ⟨fun k ↦ if k = 0 then 0 else chiZ hD k, by simp⟩
  have hχ : ∀ k, k ≠ 0 → χ k = chiZ hD k := fun k hk ↦ by simp [χ, hk]
  have hχmul : χ.IsMultiplicative := by
    refine ⟨by simp [χ, chiZ_one], fun {a b} _ ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [χ]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [χ]
    rw [hχ _ (mul_ne_zero ha hb), hχ _ ha, hχ _ hb, chiZ_mul]
  have key : (E.baseChange ℚ).LFunction = χ.pmul (E₀.baseChange ℚ).LFunction := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (E.baseChange ℚ).isMultiplicative_LFunction _
      (hχmul.pmul (E₀.baseChange ℚ).isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rw [pmul_apply, hχ _ (pow_ne_zero i hp.ne_zero), chiZ_pow]
    by_cases hp2 : p = 2
    · subst hp2
      exact h2 i
    by_cases hpD : (p : ℤ) ∣ D
    · -- additive reduction at an odd `p ∣ D`
      have hpN : p ≠ N := by rintro rfl; exact hND hpD
      cases i with
      | zero => simp [(E₀.baseChange ℚ).isMultiplicative_LFunction.map_one]
      | succ e =>
        have hΔ0 : ¬ (p : ℤ) ^ 6 ∣ E₀.Δ := fun h ↦
          hE₀ p hp hpN (dvd_trans (dvd_pow_self _ (by norm_num)) h)
        have h12 : ¬ (p : ℤ) ^ 12 ∣ E.Δ := by
          rw [hΔE]
          exact not_pow_twelve_dvd_mul hpZ (not_sq_dvd_of_isFundamentalDiscr_odd hD p hp hp2) hΔ0
        rw [LFunction_baseChange_prime_pow_succ_of_additive E p hp
            (by rw [hΔE]; exact dvd_mul_of_dvd_left (dvd_pow hpD (by norm_num)) _)
            (by rw [hc₄E]; exact dvd_mul_of_dvd_left (dvd_pow hpD (by norm_num)) _) h12 e,
          chiZ_eq_zero hD hp hpD, zero_pow (Nat.succ_ne_zero e), zero_mul]
    have htrp : (E.map (Int.castRingHom (ZMod p))).frobeniusTrace =
        chiZ hD p * (E₀.map (Int.castRingHom (ZMod p))).frobeniusTrace :=
      frobeniusTrace_twist_odd E₀ hD htn hp2
    by_cases hpN : p = N
    · subst hpN
      have hN12 : ¬ (p : ℤ) ^ 12 ∣ E.Δ := by
        rw [hΔE]
        intro h
        have hcop : IsCoprime ((p : ℤ) ^ 12) (D ^ 6) :=
          ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hpD).pow
        exact hE₀N12 (hcop.dvd_of_dvd_mul_left h)
      rw [LFunction_baseChange_prime_pow_of_dvd E p (by rw [hΔE]; exact dvd_mul_of_dvd_right hE₀N _)
          hN12 i,
        LFunction_baseChange_prime_pow_of_dvd E₀ p hE₀N hE₀N12 i, htrp, mul_pow]
    · have hE' := hE₀ p hp hpN
      have hM' : ¬ (p : ℤ) ∣ E.Δ := by
        rw [hΔE]
        intro h
        rcases hpZ.dvd_or_dvd h with h' | h'
        · exact hpD (hpZ.dvd_of_dvd_pow h')
        · exact hE' h'
      have hc2 := chiZ_sq hD hp hpD
      induction i using Nat.twoStepInduction with
      | zero => simp [(E₀.baseChange ℚ).isMultiplicative_LFunction.map_one]
      | one =>
        simp only [pow_one]
        rw [LFunction_baseChange_prime E p hM', LFunction_baseChange_prime E₀ p hE', htrp]
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two E p hM' e, ih0, ih1,
          LFunction_baseChange_prime_pow_add_two E₀ p hE' e, htrp]
        set c : ℤ := chiZ hD p
        linear_combination ((E₀.baseChange ℚ).LFunction (p ^ e) * (p : ℤ) * c ^ e) * hc2
  rw [key, pmul_apply]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [hχ _ hm]

/-- At an even `D`, the identity at the powers of `2` is the vanishing of `a_{2^{e+1}}(E^D)`
(`χ_D(2) = 0`). -/
theorem twist_two_pow_of_even (E₀ : WeierstrassCurve ℤ) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h2D : (2 : ℤ) ∣ D) {t n : ℤ}
    (h0 : ∀ e : ℕ, ((E₀.quadraticTwistOf t n).baseChange ℚ).LFunction (2 ^ (e + 1)) = 0)
    (i : ℕ) :
    ((E₀.quadraticTwistOf t n).baseChange ℚ).LFunction (2 ^ i) =
      chiZ hD 2 ^ i * (E₀.baseChange ℚ).LFunction (2 ^ i) := by
  cases i with
  | zero =>
    simp [(E₀.baseChange ℚ).isMultiplicative_LFunction.map_one]
  | succ e =>
    rw [h0 e, chiZ_eq_zero hD Nat.prime_two (by exact_mod_cast h2D),
      zero_pow (Nat.succ_ne_zero e), zero_mul]

namespace Level11

/-! ### The prime `2` for `D = 8k` -/

theorem c₄_W8 (k : ℤ) : (W8 k).c₄ = 2 ^ 6 * 31 * k ^ 2 := by
  simp only [W8, c₄, b₂, b₄]
  ring

/-- **`a_{2^{e+1}}(W₈(k)) = 0`** for odd `k`: `v₂(Δ) = 6` and `2 ∣ c₄`, additive reduction. -/
theorem LFunction_W8_two_pow_succ {k : ℤ} (hk : k % 2 = 1) (e : ℕ) :
    ((W8 k).baseChange ℚ).LFunction (2 ^ (e + 1)) = 0 := by
  have h2 : Prime ((2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  refine LFunction_baseChange_prime_pow_succ_of_additive (W8 k) 2 Nat.prime_two ?_ ?_ ?_ e
  · rw [Δ_W8]
    exact ⟨k ^ 6 * -(2 ^ 5 * 11 ^ 5), by push_cast; ring⟩
  · rw [c₄_W8]
    exact ⟨2 ^ 5 * 31 * k ^ 2, by push_cast; ring⟩
  · rw [Δ_W8]
    refine not_pow_twelve_dvd_mul' h2 (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
    · obtain ⟨c, hc⟩ := h
      push_cast at hc
      omega
    · obtain ⟨c, hc⟩ := h
      push_cast at hc
      omega
    · obtain ⟨c, hc⟩ := h
      push_cast at hc
      omega

theorem baseChange_twist11_eight (k : ℤ) :
    (curve11a2.quadraticTwistOf 0 (-2 * k)).baseChange ℚ =
      E11Q.quadraticTwistOf 0 (-2 * (k : ℚ)) := by
  rw [baseChange_twist11]
  push_cast
  rfl

/-- The `L`-function of the twist model by `D = 8k` is that of `W₈(k)`: the change of variables
`u = 2` is an isomorphism over `ℚ` (TauCeti's `Isogeny.variableChangeIsogeny`), and isogenous
curves have the same `L`-function (`Isogeny.LFunction_eq`). -/
theorem LFunction_twist11_eight_eq_W8 {k : ℤ} (hk : k ≠ 0) :
    (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).LFunction = ((W8 k).baseChange ℚ).LFunction := by
  have := isElliptic_twist11_eight hk
  have : ((W8 k).baseChange ℚ).IsElliptic := by
    rw [← smul_twist11_eight]; infer_instance
  exact (Isogeny.variableChangeIsogeny C2 (smul_twist11_eight k)).LFunction_eq

theorem LFunction_twist11_eight_two_pow_succ {k : ℤ} (hk : k % 2 = 1) (e : ℕ) :
    ((curve11a2.quadraticTwistOf 0 (-2 * k)).baseChange ℚ).LFunction (2 ^ (e + 1)) = 0 := by
  rw [baseChange_twist11_eight, LFunction_twist11_eight_eq_W8 (by omega)]
  exact LFunction_W8_two_pow_succ hk e

/-! ### The prime `2` for `D = 4m` -/

theorem c₄_W4 (m : ℤ) : (W4 m).c₄ = 2 ^ 8 * 31 * m ^ 2 := by
  simp only [W4, c₄, b₂, b₄]
  ring

/-- **`W₄(m)` is minimal over the `2`-adic integers** for `m ≡ 3 (mod 4)`: the obstruction of
`TwoAdicIff11` read over `ℤ₂` through Step 11 of Tate's algorithm. -/
theorem isMinimal_W4_adic_two {m : ℤ} (hm : m % 4 = 3) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((primesEquiv v : Nat.Primes) : ℕ) = 2) :
    IsMinimal (v.adicCompletionIntegers ℚ)
      (((W4 m).map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange
        (v.adicCompletion ℚ)) := by
  set R := v.adicCompletionIntegers ℚ
  have hϖ : Irreducible (2 : R) := by
    have h := irreducible_algebraMap_integers v
    rw [hv] at h
    simpa using h
  by_contra hmin
  obtain ⟨r, s, t, -, h₂, h₃, -, h₆⟩ :=
    exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal
      (irreducible_algebraMap_integers v) _ hmin
  have e2 : algebraMap ℤ R (((primesEquiv v : Nat.Primes) : ℕ) : ℤ) = 2 := by
    rw [hv]; simp
  rw [e2] at h₂ h₃ h₆
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hM : (m : R) ^ 3 = 3 + 4 * ((16 * q ^ 3 + 36 * q ^ 2 + 27 * q + 6 : ℤ) : R) := by
    rw [hq]; push_cast; ring
  have e₂ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₂ =
      -4 * (m : R) + 3 * r - s ^ 2 := by
    rw [variableChange_a₂]; simp [W4]
  have e₃ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₃ = 2 * t := by
    rw [variableChange_a₃]; simp [W4]
  have e₆ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₆ =
      -1264 * (m : R) ^ 3 - 160 * (m : R) ^ 2 * r - 4 * (m : R) * r ^ 2 + r ^ 3 - t ^ 2 := by
    rw [variableChange_a₆]; simp [W4]; ring
  rw [e₂] at h₂
  rw [e₃] at h₃
  rw [e₆] at h₆
  exact two_adic_obstruction hϖ.prime hM h₂ h₃ h₆

/-- **`a_{2^{e+1}}(W₄(m)) = 0`** for `m ≡ 3 (mod 4)`: minimal at `2`, `2 ∣ Δ`, `2 ∣ c₄`. -/
theorem LFunction_W4_two_pow_succ {m : ℤ} (hm : m % 4 = 3) (e : ℕ) :
    ((W4 m).baseChange ℚ).LFunction (2 ^ (e + 1)) = 0 := by
  obtain ⟨v, hv⟩ := exists_place_of_prime 2 Nat.prime_two
  have hm0 : m ≠ 0 := by omega
  have hΔ0 : (W4 m).Δ ≠ 0 := by
    rw [Δ_W4]
    exact mul_ne_zero (pow_ne_zero _ hm0) (by norm_num)
  have h := WeierstrassCurve.LFunction_rat_of_isMinimal (W4 m) v hΔ0
    (isMinimal_W4_adic_two hm v hv)
    (by rw [hv, Δ_W4]; exact ⟨m ^ 6 * -(2 ^ 11 * 11 ^ 5), by push_cast; ring⟩)
    (by rw [hv, c₄_W4]; exact ⟨2 ^ 7 * 31 * m ^ 2, by push_cast; ring⟩) e
  rwa [hv] at h

/-! ### The coefficient identity at `11a1` for even `D` -/

/-- **`aₙ(E^D) = χ_D(n) aₙ(11a1)` for every even fundamental `D` prime to `11`**, given the
vanishing at the powers of `2`. -/
theorem LFunction_twist11_even {D : ℤ} (hD : Int.IsFundamentalDiscr D) (h2D : (2 : ℤ) ∣ D)
    (h11 : ¬ ((11 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    (h0 : ∀ e : ℕ, ((curve11a2.quadraticTwistOf t n).baseChange ℚ).LFunction (2 ^ (e + 1)) = 0)
    (m : ℕ) :
    ((curve11a2.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve11a2.baseChange ℚ).LFunction m :=
  LFunction_twist_of_two curve11a2 hD (N := 11) h11 htn not_dvd_Δ_curve11a2
    (by rw [Δ_curve11a2_eq]; norm_num) (by rw [Δ_curve11a2_eq]; norm_num)
    (twist_two_pow_of_even curve11a2 hD h2D h0) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(11a1)` for `D = 8k`.** -/
theorem LFunction_twist11_eight {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h11 : ¬ ((11 : ℕ) : ℤ) ∣ D) {k : ℤ} (hDk : D = 8 * k) (m : ℕ) :
    ((curve11a2.quadraticTwistOf 0 (-2 * k)).baseChange ℚ).LFunction m =
      chiZ hD m * (curve11a2.baseChange ℚ).LFunction m := by
  obtain ⟨hk, -⟩ := odd_sq_of_eight hD hDk
  exact LFunction_twist11_even hD ⟨4 * k, by omega⟩ h11 (by rw [hDk]; ring)
    (LFunction_twist11_eight_two_pow_succ hk) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(11a1)` for `D = 4m`, `m` odd.** -/
theorem LFunction_twist11_four {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h11 : ¬ ((11 : ℕ) : ℤ) ∣ D) {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) (j : ℕ) :
    ((curve11a2.quadraticTwistOf 0 (-m)).baseChange ℚ).LFunction j =
      chiZ hD j * (curve11a2.baseChange ℚ).LFunction j := by
  obtain ⟨hm, -⟩ := sq_of_four hD hDm hodd
  refine LFunction_twist11_even hD ⟨2 * m, by omega⟩ h11 (by rw [hDm]; ring) (fun e ↦ ?_) j
  rw [twist_eq_W4]
  exact LFunction_W4_two_pow_succ hm e

theorem hcoeff_twist11_eight {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h11 : ¬ ((11 : ℕ) : ℤ) ∣ D) {k : ℤ} (hDk : D = 8 * k) (m : ℕ) :
    ((E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).LFunction m : ℂ) =
      chiD hD m * (qExpansion 1 TauTrack.eta11Form).coeff m := by
  rw [← baseChange_twist11_eight]
  refine hcoeff_twist_odd hD (fun j ↦ ?_) (LFunction_twist11_eight hD h11 hDk) m
  rw [show curve11a2.baseChange ℚ = E11Q from rfl, Szpiro.EichlerShimura.modularity_E11Q,
    TauTrack.newform11_spec]

theorem hcoeff_twist11_four {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h11 : ¬ ((11 : ℕ) : ℤ) ∣ D) {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) (j : ℕ) :
    ((E11Q.quadraticTwistOf 0 (-(m : ℚ))).LFunction j : ℂ) =
      chiD hD j * (qExpansion 1 TauTrack.eta11Form).coeff j := by
  rw [← baseChange_W4, ← twist_eq_W4]
  refine hcoeff_twist_odd hD (fun i ↦ ?_) (LFunction_twist11_four hD h11 hDm hodd) j
  rw [show curve11a2.baseChange ℚ = E11Q from rfl, Szpiro.EichlerShimura.modularity_E11Q,
    TauTrack.newform11_spec]

/-! ### The analytic data and Tate's side -/

/-- **The rank-zero twist datum of `11a1 ⊗ χ_D`, `D = 8k`**, when `m₁₁(D) ≠ 0`. -/
noncomputable def analytic11_eight {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {k : ℤ} (hDk : D = 8 * k) [(E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).IsElliptic]
    (hm : grossM11 D ≠ 0) : AnalyticRankZeroTwist where
  N := 11
  f := TauTrack.eta11Form
  D := D
  hD := hD_fund
  hL := by
    intro h0
    have h := eight_mul_L_twist_eta11_eight hD_neg hD_fund hχ11 hDk
    rw [h0, mul_zero] at h
    have hΩ : ((E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).minimalRealPeriod : ℂ) ≠ 0 := by
      exact_mod_cast (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).minimalRealPeriod_pos.ne'
    exact mul_ne_zero hΩ (pow_ne_zero 2 (by exact_mod_cast hm)) h.symm
  E := E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))
  hcoeff := hcoeff_twist11_eight hD_fund (not_dvd_of_chiD_eleven hD_fund hχ11) hDk

/-- **The rank-zero twist datum of `11a1 ⊗ χ_D`, `D = 4m`, `m` odd**, when `m₁₁(D) ≠ 0`. -/
noncomputable def analytic11_four {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) [(E11Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    (hm : grossM11 D ≠ 0) : AnalyticRankZeroTwist where
  N := 11
  f := TauTrack.eta11Form
  D := D
  hD := hD_fund
  hL := by
    intro h0
    have h := four_mul_L_twist_eta11_four hD_neg hD_fund hχ11 hDm hodd
    rw [h0, mul_zero] at h
    have hΩ : ((E11Q.quadraticTwistOf 0 (-(m : ℚ))).minimalRealPeriod : ℂ) ≠ 0 := by
      exact_mod_cast (E11Q.quadraticTwistOf 0 (-(m : ℚ))).minimalRealPeriod_pos.ne'
    exact mul_ne_zero hΩ (pow_ne_zero 2 (by exact_mod_cast hm)) h.symm
  E := E11Q.quadraticTwistOf 0 (-(m : ℚ))
  hcoeff := hcoeff_twist11_four hD_fund (not_dvd_of_chiD_eleven hD_fund hχ11) hDm hodd

/-- **Tate's side of `11a1 ⊗ χ_D` for `8 ∣ D`.** For every negative fundamental `D = 8k` with
`χ_D(11) = −1` and `m₁₁(D) ≠ 0`: TauCeti's Birch–Swinnerton-Dyer statement for
`E^D = E.quadraticTwistOf 0 (−2k)` together with finiteness of `Ш(E^D)` holds exactly when
`rank E^D(ℚ) = 0`, `Ш(E^D)` is finite and `#Ш · ∏ c_p / #tors² = m₁₁(D)²/8`. -/
theorem birchSwinnertonDyer_twist11_eight_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {k : ℤ} (hDk : D = 8 * k) [(E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).IsElliptic]
    (hm : grossM11 D ≠ 0) :
    (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).BirchSwinnertonDyer ∧
        Finite (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).sha,
          shaQuotient (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))) = (grossM11 D : ℝ) ^ 2 / 8 := by
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic11_eight hD_neg hD_fund hχ11 hDk hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).sha := hfin
    exact ⟨h0, this, (bsdQuotient_twist11_eight_iff hD_neg hD_fund hχ11 hDk h0).mp hq⟩
  · rintro ⟨h0, hfin, hs⟩
    exact ⟨h0, hfin, (bsdQuotient_twist11_eight_iff hD_neg hD_fund hχ11 hDk h0).mpr hs⟩

/-- **Tate's side of `11a1 ⊗ χ_D` for `D = 4m`, `m` odd.** For every negative fundamental
`D = 4m` with `m` odd, `χ_D(11) = −1` and `m₁₁(D) ≠ 0`: BSD for `E^D = E.quadraticTwistOf 0 (−m)`
with finite `Ш` holds exactly when `rank E^D(ℚ) = 0`, `Ш` is finite and
`#Ш · ∏ c_p / #tors² = m₁₁(D)²/4`. -/
theorem birchSwinnertonDyer_twist11_four_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) [(E11Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    (hm : grossM11 D ≠ 0) :
    (E11Q.quadraticTwistOf 0 (-(m : ℚ))).BirchSwinnertonDyer ∧
        Finite (E11Q.quadraticTwistOf 0 (-(m : ℚ))).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 0 (-(m : ℚ))).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 0 (-(m : ℚ))).sha,
          shaQuotient (E11Q.quadraticTwistOf 0 (-(m : ℚ))) = (grossM11 D : ℝ) ^ 2 / 4 := by
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic11_four hD_neg hD_fund hχ11 hDm hodd hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E11Q.quadraticTwistOf 0 (-(m : ℚ))).sha := hfin
    exact ⟨h0, this, (bsdQuotient_twist11_four_iff hD_neg hD_fund hχ11 hDm hodd h0).mp hq⟩
  · rintro ⟨h0, hfin, hs⟩
    exact ⟨h0, hfin, (bsdQuotient_twist11_four_iff hD_neg hD_fund hχ11 hDm hodd h0).mpr hs⟩

/-- **Every Siegel–metaplectic datum of `11a1 ⊗ χ_D`, `8 ∣ D`**: `MatchesTateBSD` is
`rank = 0`, `Ш` finite and `#Ш · ∏ c_p / #tors² = m₁₁(D)²/8`. -/
theorem matchesTateBSD_twist11_eight_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {k : ℤ} (hDk : D = 8 * k) [(E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).IsElliptic]
    (hm : grossM11 D ≠ 0)
    (d : SiegelMetaplecticBSDDatum (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ)))) :
    d.MatchesTateBSD ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).sha,
          shaQuotient (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))) = (grossM11 D : ℝ) ^ 2 / 8 :=
  d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.trans
    (birchSwinnertonDyer_twist11_eight_iff hD_neg hD_fund hχ11 hDk hm)

/-- **Every Siegel–metaplectic datum of `11a1 ⊗ χ_D`, `D = 4m`, `m` odd**: `MatchesTateBSD` is
`rank = 0`, `Ш` finite and `#Ш · ∏ c_p / #tors² = m₁₁(D)²/4`. -/
theorem matchesTateBSD_twist11_four_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) [(E11Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    (hm : grossM11 D ≠ 0) (d : SiegelMetaplecticBSDDatum (E11Q.quadraticTwistOf 0 (-(m : ℚ)))) :
    d.MatchesTateBSD ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 0 (-(m : ℚ))).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 0 (-(m : ℚ))).sha,
          shaQuotient (E11Q.quadraticTwistOf 0 (-(m : ℚ))) = (grossM11 D : ℝ) ^ 2 / 4 :=
  d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.trans
    (birchSwinnertonDyer_twist11_four_iff hD_neg hD_fund hχ11 hDm hodd hm)

/-! ### `D = −56` and `D = −20` -/

set_option linter.concreteInstances false in
/-- **`11a1 ⊗ χ₋₅₆`** (`E^{−56} = E.quadraticTwistOf 0 14`): BSD with finite `Ш` holds exactly
when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = m₁₁(−56)²/8 = 2`. -/
theorem birchSwinnertonDyer_m56_iff :
    (E11Q.quadraticTwistOf 0 14).BirchSwinnertonDyer ∧ Finite (E11Q.quadraticTwistOf 0 14).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 0 14).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 0 14).sha,
          shaQuotient (E11Q.quadraticTwistOf 0 14) = 2 := by
  have key : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E11Q.quadraticTwistOf 0 (-2 * ((-7 : ℤ) : ℚ)) = E →
      (E.BirchSwinnertonDyer ∧ Finite E.sha ↔ Module.finrank ℤ E.toAffine.Point = 0 ∧
        ∃ _ : Finite E.sha, shaQuotient E = (grossM11 (-56) : ℝ) ^ 2 / 8) := by
    intro E _ hE
    subst hE
    exact birchSwinnertonDyer_twist11_eight_iff (D := -56) (by norm_num) fund_m56 chi11_m56
      (k := -7) (by norm_num) (by rw [grossM11_m56]; norm_num)
  rw [key _ (by norm_num), grossM11_m56]
  norm_num

set_option linter.concreteInstances false in
/-- **`11a1 ⊗ χ₋₂₀`** (`E^{−20} = E.quadraticTwistOf 0 5`): BSD with finite `Ш` holds exactly
when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = m₁₁(−20)²/4 = 1`. -/
theorem birchSwinnertonDyer_m20_iff :
    (E11Q.quadraticTwistOf 0 5).BirchSwinnertonDyer ∧ Finite (E11Q.quadraticTwistOf 0 5).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 0 5).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 0 5).sha,
          shaQuotient (E11Q.quadraticTwistOf 0 5) = 1 := by
  have key : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E11Q.quadraticTwistOf 0 (-((-5 : ℤ) : ℚ)) = E →
      (E.BirchSwinnertonDyer ∧ Finite E.sha ↔ Module.finrank ℤ E.toAffine.Point = 0 ∧
        ∃ _ : Finite E.sha, shaQuotient E = (grossM11 (-20) : ℝ) ^ 2 / 4) := by
    intro E _ hE
    subst hE
    exact birchSwinnertonDyer_twist11_four_iff (D := -20) (by norm_num) fund_m20 chi11_m20
      (m := -5) (by norm_num) (by norm_num) (by rw [grossM11_m20]; norm_num)
  rw [key _ (by norm_num), grossM11_m20]
  norm_num

end Level11

end TauTrack.Corners.ShaAmplitude
