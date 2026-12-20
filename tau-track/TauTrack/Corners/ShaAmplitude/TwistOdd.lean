/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.TwistRule
public import TauTrack.RankTwoTwist.PairRule
public import TauTrack.Corners.Twists.RankZero
public import TauTrack.Corners.ShaAmplitude.Minimal

/-!
# `aₙ(E^D) = χ_D(n) aₙ(E)` for every odd squarefree `D`, and Tate's side at rank `0`

`RankTwoTwist.Rule.LFunction_twist` proves the coefficient identity of a quadratic twist when
`D = −q` for a prime `q ≡ 3 (mod 4)`. The same argument runs for every fundamental discriminant
`D` that is odd (so squarefree, `D ≡ 1 mod 4`) and prime to the conductor `N` of `E₀`, with the
twist model `E^D = E₀.quadraticTwistOf t n`, `t² − 4n = D`:

* `frobeniusTrace_twist_odd`: **`a_p(E^D) = χ_D(p) a_p(E₀)` at every odd prime `p`**, good or
  bad (TauCeti's `frobeniusTrace_quadraticTwistOf` and
  `fundamentalDiscriminantChar_natCast_eq_legendreSym`).
* `frobeniusTrace_two_twist`: at `p = 2`, the reduction of the model is the twist of `E₀ mod 2`
  by `x² + x + n`, so the trace relation at `2` is two finite checks, `n` even and `n` odd
  (`χ_D(2) = (−1)ⁿ` because `D ≡ 1 − 4n (mod 8)`).
* `LFunction_twist_odd`: **`aₙ(E^D) = χ_D(n) aₙ(E₀)` for every `n`**: `E^D` is additive at the
  primes of `D` (`p | Δ = D⁶Δ₀`, `p | c₄ = D²c₄₀`, `v_p(Δ) = 6`), multiplicative at `N` and good
  elsewhere.

Tate's side for a curve whose `L`-series is a twist with `L(f ⊗ χ_D, 1) ≠ 0`:

* `AnalyticRankZeroTwist.birchSwinnertonDyer_and_finite_iff`: **TauCeti's
  `BirchSwinnertonDyer` for `E`, with `Ш(E/ℚ)` finite, holds exactly when `rank E(ℚ) = 0`, `Ш` is
  finite and `L(f ⊗ χ_D, 1) = bsdQuotient(E)`.** The analytic half (order of vanishing `0`,
  leading coefficient the value) is proved; nothing is assumed about `E` beyond its coefficients.
-/

@[expose] public section

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti TauCeti.Multiquadratic ArithmeticFunction ModularForm
open TauTrack.S75.TwistFricke (chiD)

namespace TauTrack.Corners.ShaAmplitude

/-! ### The integer character -/

/-- The integer-valued character `χ_D` at a natural number. -/
abbrev chiZ {D : ℤ} (hD : Int.IsFundamentalDiscr D) (k : ℕ) : ℤ :=
  fundamentalDiscriminantChar D hD (k : ZMod D.natAbs)

theorem chiZ_mul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (a b : ℕ) :
    chiZ hD (a * b) = chiZ hD a * chiZ hD b := by
  simp only [chiZ, Nat.cast_mul, map_mul]

theorem chiZ_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) : chiZ hD 1 = 1 := by
  simp only [chiZ, Nat.cast_one, map_one]

theorem chiZ_pow {D : ℤ} (hD : Int.IsFundamentalDiscr D) (a i : ℕ) :
    chiZ hD (a ^ i) = chiZ hD a ^ i := by
  simp only [chiZ, Nat.cast_pow, map_pow]

/-- `χ_D(p) = 0` at a prime `p ∣ D`. -/
theorem chiZ_eq_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) {p : ℕ} (hp : p.Prime)
    (hpD : (p : ℤ) ∣ D) : chiZ hD p = 0 := by
  refine MulChar.map_nonunit _ fun hu ↦ ?_
  rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp] at hu
  exact hu (Int.natCast_dvd.mp hpD)

/-- `χ_D(p)² = 1` at a prime `p ∤ D`. -/
theorem chiZ_sq {D : ℤ} (hD : Int.IsFundamentalDiscr D) {p : ℕ} (hp : p.Prime)
    (hpD : ¬ (p : ℤ) ∣ D) : chiZ hD p ^ 2 = 1 := by
  have hu : IsUnit ((p : ℕ) : ZMod D.natAbs) := by
    rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp]
    exact fun h ↦ hpD (Int.natCast_dvd.mpr h)
  exact Int.isUnit_sq (hu.map (fundamentalDiscriminantChar D hD))

/-! ### The trace relation -/

/-- **`a_p(E^D) = χ_D(p) a_p(E₀)` at every odd prime `p`.** -/
theorem frobeniusTrace_twist_odd (E₀ : WeierstrassCurve ℤ) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((E₀.quadraticTwistOf t n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chiZ hD p * (E₀.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  rw [map_quadraticTwistOf,
    frobeniusTrace_quadraticTwistOf _ (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2), chiZ,
    show ((p : ℕ) : ZMod D.natAbs) = ((p : ℤ) : ZMod D.natAbs) by push_cast; rfl,
    fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2, legendreSym]
  congr 2
  have h := congrArg (Int.castRingHom (ZMod p)) htn
  simpa using h

/-- **The trace relation at `2`** for an odd `D = t² − 4n`: two finite checks on the reductions of
`E₀.quadraticTwistOf 1 0` and `E₀.quadraticTwistOf 1 1` modulo `2`. -/
theorem frobeniusTrace_two_twist (E₀ : WeierstrassCurve ℤ) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (ht : t % 2 = 1)
    (h0 : ((E₀.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (E₀.map (Int.castRingHom (ZMod 2))).frobeniusTrace)
    (h1 : ((E₀.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(E₀.map (Int.castRingHom (ZMod 2))).frobeniusTrace) :
    ((E₀.quadraticTwistOf t n).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      chiZ hD 2 * (E₀.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have e : (2 * k + 1) ^ 2 - 4 * n = 8 * j + 1 - 4 * n := by linear_combination 4 * hj
  have hcast : ∀ a b : ℤ, a % 2 = b % 2 → (Int.castRingHom (ZMod 2)) a = (Int.castRingHom (ZMod 2)) b :=
    fun a b h ↦ by
      simp only [eq_intCast]
      rw [← ZMod.intCast_mod a 2, ← ZMod.intCast_mod b 2]
      exact congrArg _ (by exact_mod_cast h)
  rw [map_quadraticTwistOf] at h0 h1 ⊢
  rw [hcast (2 * k + 1) 1 (by omega)]
  have hχ : chiZ hD 2 = fundamentalDiscriminantChar D hD 2 := by simp [chiZ]
  rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · rw [hcast n 0 (by omega), h0, hχ, (fundamentalDiscriminantChar_two_eq_one_iff hD).mpr (by omega),
      one_mul]
  · rw [hcast n 1 (by omega), h1, hχ,
      (fundamentalDiscriminantChar_two_eq_neg_one_iff hD).mpr (by omega), neg_one_mul]

/-! ### The coefficients -/

/-- **`aₙ(E^D) = χ_D(n) aₙ(E₀)` for every `n`**, for an odd squarefree fundamental `D = t² − 4n`
prime to the conductor `N` of `E₀` (multiplicative at `N`, good elsewhere), given the trace
relation at `2` (`frobeniusTrace_two_twist`). -/
theorem LFunction_twist_odd (E₀ : WeierstrassCurve ℤ) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ D) {N : ℕ} (hN : N.Prime) (hND : ¬ (N : ℤ) ∣ D)
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    (hE₀ : ∀ p : ℕ, p.Prime → p ≠ N → ¬ (p : ℤ) ∣ E₀.Δ)
    (hE₀N : (N : ℤ) ∣ E₀.Δ) (hE₀N12 : ¬ (N : ℤ) ^ 12 ∣ E₀.Δ)
    (h2 : ((E₀.quadraticTwistOf t n).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      chiZ hD 2 * (E₀.map (Int.castRingHom (ZMod 2))).frobeniusTrace)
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
  have htr : ∀ (p : ℕ) [Fact p.Prime], (E.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chiZ hD p * (E₀.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
    intro p _
    by_cases hp2 : p = 2
    · subst hp2; exact h2
    · exact frobeniusTrace_twist_odd E₀ hD htn hp2
  have key : (E.baseChange ℚ).LFunction = χ.pmul (E₀.baseChange ℚ).LFunction := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (E.baseChange ℚ).isMultiplicative_LFunction _
      (hχmul.pmul (E₀.baseChange ℚ).isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rw [pmul_apply, hχ _ (pow_ne_zero i hp.ne_zero), chiZ_pow]
    by_cases hpD : (p : ℤ) ∣ D
    · -- additive reduction at `p ∣ D`
      have hpN : p ≠ N := by rintro rfl; exact hND hpD
      cases i with
      | zero => simp [(E₀.baseChange ℚ).isMultiplicative_LFunction.map_one]
      | succ e =>
        have hΔ0 : ¬ (p : ℤ) ^ 6 ∣ E₀.Δ := fun h ↦
          hE₀ p hp hpN (dvd_trans (dvd_pow_self _ (by norm_num)) h)
        rw [LFunction_baseChange_prime_pow_succ_of_additive E p hp
            (by rw [hΔE]; exact dvd_mul_of_dvd_left (dvd_pow hpD (by norm_num)) _)
            (by rw [hc₄E]; exact dvd_mul_of_dvd_left (dvd_pow hpD (by norm_num)) _)
            (by rw [hΔE]; exact not_pow_twelve_dvd_mul hpZ (hsq _ hpZ) hΔ0) e,
          chiZ_eq_zero hD hp hpD, zero_pow (Nat.succ_ne_zero e), zero_mul]
    have htrp := htr p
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

/-- **The twist's coefficients against the newform**: with `aₙ(E₀) = aₙ(f)`, the twist model has
`aₙ(E^D) = χ_D(n) aₙ(f)`, the coefficients of `f ⊗ χ_D` (`twistChiD`). -/
theorem hcoeff_twist_odd {E₀ : WeierstrassCurve ℤ} {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {N : ℕ} {f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2}
    {t n : ℤ}
    (hmod : ∀ m : ℕ, ((E₀.baseChange ℚ).LFunction m : ℂ) = (qExpansion 1 f).coeff m)
    (htw : ∀ m : ℕ, ((E₀.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (E₀.baseChange ℚ).LFunction m) (m : ℕ) :
    (((E₀.quadraticTwistOf t n).baseChange ℚ).LFunction m : ℂ) =
      chiD hD m * (qExpansion 1 f).coeff m := by
  rw [htw, ← hmod, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

/-! ### Tate's side at rank `0` -/

namespace AnalyticRankZeroTwist'

open TauTrack.Corners.Twists

variable (C : AnalyticRankZeroTwist) [C.E.IsElliptic]

/-- **TauCeti's Birch–Swinnerton-Dyer statement for a curve whose `L`-series is a twist with
`L(f ⊗ χ_D, 1) ≠ 0`**: `BSD ∧ Ш finite` holds exactly when `rank E(ℚ) = 0`, `Ш` is finite and
`L(f ⊗ χ_D, 1) = bsdQuotient(E)`. -/
theorem birchSwinnertonDyer_and_finite_iff :
    C.E.BirchSwinnertonDyer ∧ Finite C.E.sha ↔
      Module.finrank ℤ C.E.toAffine.Point = 0 ∧ ∃ _ : Finite C.E.sha,
        (C.E.bsdQuotient : ℂ) = ModularForm.L two_pos C.F 1 := by
  have hval : ∀ ⦃G : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G U → (1 : ℂ) ∈ U →
        iteratedDeriv (analyticOrderNatAt G 1) G 1 / (analyticOrderNatAt G 1).factorial =
          ModularForm.L two_pos C.F 1 := by
    intro G U hG h₁
    have h0 : analyticOrderNatAt G 1 = 0 := by
      rw [analyticOrderNatAt, C.analyticOrderAt_continuation hG h₁]; rfl
    rw [h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact C.continuation_eq_L hG h₁
  obtain ⟨G, hG⟩ := C.exists_isContinuationOn_univ
  constructor
  · rintro ⟨hB, hfin⟩
    have hrank := hB.analyticOrderAt_eq_finrank hG (Set.mem_univ 1)
    rw [C.analyticOrderAt_continuation hG (Set.mem_univ 1)] at hrank
    refine ⟨by exact_mod_cast hrank.symm, hfin, ?_⟩
    rw [← hB.leadingCoeff_eq_bsdQuotient hG (Set.mem_univ 1)]
    exact hval hG (Set.mem_univ 1)
  · rintro ⟨hrank, hfin, hq⟩
    refine ⟨⟨?_, ?_⟩, hfin⟩
    · intro F U hF h₁
      rw [C.analyticOrderAt_continuation hF h₁, hrank]; rfl
    · intro _ F U hF h₁
      rw [hval hF h₁, hq]

end AnalyticRankZeroTwist'

end TauTrack.Corners.ShaAmplitude
