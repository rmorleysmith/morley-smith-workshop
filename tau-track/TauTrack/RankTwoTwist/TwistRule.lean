/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GrossPrime.PrimeD
public import TauTrack.TwistFamily.TwistLFunction

/-!
# `aₙ(E^D) = χ_D(n) aₙ(E)` for a quadratic twist by `D = −q`, in general

Let `E₀` be an integral model of a curve of prime conductor `N` (multiplicative at `N`, good
elsewhere), `q ≡ 3 (mod 4)` a prime different from `N`, and `E` an integral model with
`C • E₀.quadraticTwistOf t n = E` for a change of variables `C` over `ℤ` and `t² − 4n = −q`
(TauCeti's integral twist). If `E` is good outside `{N, q}`, multiplicative at `N` and additive
at `q`, and the traces of `E` and `E₀` modulo 2 agree up to `χ₋q(2)`, then

  `aₙ(E) = χ₋q(n) aₙ(E₀)` for every `n`  (`LFunction_twist`),

with `χ₋q = (−q/·)` TauCeti's `fundamentalDiscriminantChar`. This is `Twist.lean` (the twist of
`19a1` by `−23`) with the level and the discriminant as parameters:

* `chi_natCast`: **`χ₋q(n) = (n/q)`**, computed by Euler's criterion (`GrossPrime.eulerChi`).
* `frobeniusTrace_twist`: **`a_p(E) = χ₋q(p) a_p(E₀)` at every odd prime `p`**, good or bad
  (TauCeti's `frobeniusTrace_quadraticTwistOf`).
* `LFunction_twist`: the coefficients, prime power by prime power: the Hecke recurrence at the
  good primes, `a(Nᵉ) = a_Nᵉ` at `N`, `a(qᵉ⁺¹) = 0` at `q`.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic ArithmeticFunction

namespace TauTrack.RankTwoTwist.Rule

/-! ### The character `χ₋q` -/

section Chi

variable {q : ℕ} [hq : Fact q.Prime]

/-- `−q` is a fundamental discriminant for a prime `q ≡ 3 (mod 4)`. -/
theorem isFundamentalDiscr_neg (hq4 : q % 4 = 3) : Int.IsFundamentalDiscr (-(q : ℤ)) :=
  (TauTrack.GrossPrime.isPrimeDiscriminant_neg_prime (q := q) hq.out hq4 rfl).isFundamentalDiscr

/-- **`χ₋q(n) = (n/q)`**, by Euler's criterion. -/
theorem chi_natCast_of_eq (hq4 : q % 4 = 3) {D : ℤ} (hDq : D = -(q : ℤ))
    (hD : Int.IsFundamentalDiscr D) (n : ℕ) :
    fundamentalDiscriminantChar D hD ((n : ℕ) : ZMod D.natAbs) =
      TauTrack.GrossPrime.eulerChi q n := by
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq4
  have e : D = oddPrimeDiscriminant q := by
    rw [hDq, oddPrimeDiscriminant_def]; simp [hq4]
  subst e
  rw [show ((n : ℕ) : ZMod (oddPrimeDiscriminant q).natAbs) = ((n : ℤ) : ZMod _) by
      push_cast; rfl,
    fundamentalDiscriminantChar_oddPrimeDiscriminant (Nat.Prime.odd_of_ne_two hq.out hq2),
    TauTrack.GrossPrime.legendreSym_eq_eulerChi hq2]

theorem chi_natCast (hq4 : q % 4 = 3) (hD : Int.IsFundamentalDiscr (-(q : ℤ))) (n : ℕ) :
    fundamentalDiscriminantChar (-(q : ℤ)) hD ((n : ℕ) : ZMod (-(q : ℤ)).natAbs) =
      TauTrack.GrossPrime.eulerChi q n :=
  chi_natCast_of_eq hq4 rfl hD n

omit hq in
theorem eulerChi_sq_of_not_dvd {n : ℕ} (hn : n % q ≠ 0) :
    TauTrack.GrossPrime.eulerChi q n ^ 2 = 1 := by
  rw [TauTrack.GrossPrime.eulerChi]
  simp only [hn, ↓reduceIte]
  split_ifs <;> norm_num

omit hq in
theorem eulerChi_self : TauTrack.GrossPrime.eulerChi q q = 0 := by
  simp [TauTrack.GrossPrime.eulerChi]

omit hq in
/-- `χ₋q(p) = (−q/p)` at an odd prime `p`. -/
theorem chi_prime_eq_legendreSym (hD : Int.IsFundamentalDiscr (-(q : ℤ))) {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) :
    fundamentalDiscriminantChar (-(q : ℤ)) hD (p : ZMod (-(q : ℤ)).natAbs) =
      legendreSym p (-(q : ℤ)) := by
  rw [← fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2]
  push_cast
  rfl

end Chi

/-! ### The twist -/

section Twist

variable {E₀ E : WeierstrassCurve ℤ} {N q : ℕ} [Fact q.Prime]

omit [Fact q.Prime] in
/-- **`a_p(E) = χ₋q(p) a_p(E₀)` at every odd prime `p`**, good or bad. -/
theorem frobeniusTrace_twist (hD : Int.IsFundamentalDiscr (-(q : ℤ))) (C : VariableChange ℤ)
    {t n : ℤ} (htn : t ^ 2 - 4 * n = -(q : ℤ))
    (hC : C • E₀.quadraticTwistOf t n = E) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (E.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      fundamentalDiscriminantChar (-(q : ℤ)) hD (p : ZMod (-(q : ℤ)).natAbs) *
        (E₀.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  rw [← hC, ← map_variableChange, variableChange_frobeniusTrace, map_quadraticTwistOf,
    frobeniusTrace_quadraticTwistOf _ (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2),
    chi_prime_eq_legendreSym hD hp2, legendreSym]
  congr 2
  have h := congrArg (Int.castRingHom (ZMod p)) htn
  simpa using h

/-- **`aₙ(E) = χ₋q(n) aₙ(E₀)` for every `n`**: the quadratic twist by `−q` of a curve of prime
conductor `N`, from the trace identity, the reduction types at `N` and `q`, and the traces
modulo 2. -/
theorem LFunction_twist (hq4 : q % 4 = 3) (hN : N.Prime) (hqN : q ≠ N)
    (C : VariableChange ℤ) {t n : ℤ} (htn : t ^ 2 - 4 * n = -(q : ℤ))
    (hC : C • E₀.quadraticTwistOf t n = E)
    (hE₀ : ∀ p : ℕ, p.Prime → p ≠ N → ¬ (p : ℤ) ∣ E₀.Δ)
    (hE : ∀ p : ℕ, p.Prime → p ≠ N → p ≠ q → ¬ (p : ℤ) ∣ E.Δ)
    (hE₀N : (N : ℤ) ∣ E₀.Δ) (hE₀N12 : ¬ (N : ℤ) ^ 12 ∣ E₀.Δ)
    (hEN : (N : ℤ) ∣ E.Δ) (hEN12 : ¬ (N : ℤ) ^ 12 ∣ E.Δ)
    (hEq : (q : ℤ) ∣ E.Δ) (hEqc : (q : ℤ) ∣ E.c₄) (hEq12 : ¬ (q : ℤ) ^ 12 ∣ E.Δ)
    (h2 : (E.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi q 2 * (E₀.map (Int.castRingHom (ZMod 2))).frobeniusTrace)
    (m : ℕ) :
    (E.baseChange ℚ).LFunction m =
      TauTrack.GrossPrime.eulerChi q m * (E₀.baseChange ℚ).LFunction m := by
  have hq := (Fact.out : q.Prime)
  have hD := isFundamentalDiscr_neg (q := q) hq4
  let χ : ArithmeticFunction ℤ :=
    ⟨fun k ↦ if k = 0 then 0 else TauTrack.GrossPrime.eulerChi q k, by simp⟩
  have hχ : ∀ k, k ≠ 0 → χ k = TauTrack.GrossPrime.eulerChi q k := fun k hk ↦ by
    simp [χ, hk]
  have hχmul : χ.IsMultiplicative := by
    refine ⟨by simp [χ, TauTrack.GrossPrime.eulerChi, Nat.mod_eq_of_lt hq.one_lt], fun {a b} _ ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [χ]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [χ]
    rw [hχ _ (mul_ne_zero ha hb), hχ _ ha, hχ _ hb, ← chi_natCast hq4 hD, ← chi_natCast hq4 hD,
      ← chi_natCast hq4 hD, Nat.cast_mul, map_mul]
  -- the trace identity at every prime
  have htr : ∀ (p : ℕ) [Fact p.Prime], (E.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi q p * (E₀.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
    intro p _
    by_cases hp2 : p = 2
    · subst hp2; exact h2
    · rw [frobeniusTrace_twist hD C htn hC hp2, chi_natCast hq4 hD]
  have key : (E.baseChange ℚ).LFunction = χ.pmul (E₀.baseChange ℚ).LFunction := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (E.baseChange ℚ).isMultiplicative_LFunction _
      (hχmul.pmul (E₀.baseChange ℚ).isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [pmul_apply, hχ _ (pow_ne_zero i hp.ne_zero), ← chi_natCast hq4 hD, Nat.cast_pow,
      map_pow (fundamentalDiscriminantChar (-(q : ℤ)) hD) (p : ZMod (-(q : ℤ)).natAbs) i,
      chi_natCast hq4 hD]
    have htrp := htr p
    by_cases hpq : p = q
    · subst hpq
      cases i with
      | zero => simp [(E₀.baseChange ℚ).isMultiplicative_LFunction.map_one]
      | succ e =>
        rw [LFunction_baseChange_prime_pow_succ_of_additive E p hp hEq hEqc hEq12 e,
          eulerChi_self, zero_pow (Nat.succ_ne_zero e), zero_mul]
    by_cases hpN : p = N
    · subst hpN
      rw [LFunction_baseChange_prime_pow_of_dvd E p hEN hEN12 i,
        LFunction_baseChange_prime_pow_of_dvd E₀ p hE₀N hE₀N12 i, htrp, mul_pow]
    · have hM' := hE p hp hpN hpq
      have hE' := hE₀ p hp hpN
      have hc2 : TauTrack.GrossPrime.eulerChi q p ^ 2 = 1 := by
        refine eulerChi_sq_of_not_dvd fun h ↦ hpq ?_
        exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      induction i using Nat.twoStepInduction with
      | zero => simp [(E₀.baseChange ℚ).isMultiplicative_LFunction.map_one]
      | one =>
        simp only [pow_one]
        rw [LFunction_baseChange_prime E p hM', LFunction_baseChange_prime E₀ p hE', htrp]
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two E p hM' e, ih0, ih1,
          LFunction_baseChange_prime_pow_add_two E₀ p hE' e, htrp]
        set c : ℤ := TauTrack.GrossPrime.eulerChi q p
        linear_combination ((E₀.baseChange ℚ).LFunction (p ^ e) * (p : ℤ) * c ^ e) * hc2
  rw [key, pmul_apply]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [hχ _ hm]

end Twist

end TauTrack.RankTwoTwist.Rule
