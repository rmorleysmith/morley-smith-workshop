/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistDescent
public import TauTrack.Corners.BSD99.Invariants

/-!
# Tamagawa factors of the inert twists

On the short target of the 2-isogeny, Tate's algorithm gives type I₀* at the twist
prime q. The cubic has one rational root because −1 is nonsquare. At the other
bad prime p we have type I₂ or, for 17a1, nonsplit I₄. In either case both local
indices are 2. We only use the short model at these odd primes, since it need
not be minimal at 2.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti Polynomial
open TauTrack.IsogenyBSD TauTrack.CongruentDescent TauTrack.Szpiro.Places
open scoped WithZero

namespace TauTrack.Corners.InertTwists

noncomputable local instance (priority := 2000) algebraRatAdicCompletionTwist
    (v : HeightOneSpectrum ℤ) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

local instance finiteQuotientIntTwist (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

-- Integral places as in IsogenyBSD.Transfer.

private noncomputable def primeInt (N : ℕ) (hN : N.Prime) : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hN))

private theorem eq_primeInt_of_mem {N : ℕ} (hN : N.Prime) (v : HeightOneSpectrum ℤ)
    (hv : (N : ℤ) ∈ v.asIdeal) : v = primeInt N hN := by
  apply HeightOneSpectrum.ext
  have hle : (primeInt N hN).asIdeal ≤ v.asIdeal := by
    change Ideal.span {(N : ℤ)} ≤ v.asIdeal
    rwa [Ideal.span_singleton_le_iff_mem]
  exact ((primeInt N hN).isMaximal.eq_of_le v.isPrime.ne_top hle).symm

private theorem irreducible_natCast_primeInt {N : ℕ} (hN : N.Prime) :
    Irreducible (N : 𝒪[(primeInt N hN).adicCompletion ℚ]) := by
  refine irreducible_natCast_of_valued (primeInt N hN) N ?_
  have hval : Valued.v (algebraMap ℚ ((primeInt N hN).adicCompletion ℚ) (N : ℚ)) =
      WithZero.exp (-1 : ℤ) := by
    refine ((primeInt N hN).valuedAdicCompletion_eq_valuation' (K := ℚ) (N : ℚ)).trans ?_
    have h : (N : ℚ) = algebraMap ℤ ℚ (N : ℤ) := by norm_cast
    rw [h, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton (primeInt N hN)
        (Nat.cast_ne_zero.mpr hN.ne_zero) rfl]
  simpa [map_natCast] using hval

variable {q p : ℕ} [hq : Fact q.Prime] {u : ℤ}

private abbrev shortTarget (u : ℤ) (q : ℕ) :=
  twoTorsionCurve (q * (2*u)) ((q : ℤ)^2 * (u^2 + 64))

private theorem shortTarget_eq (u : ℤ) (q : ℕ) :
    (shortTarget u q).baseChange ℚ = twoIsogenyTarget (lhsA u q) (lhsB q) := by
  unfold shortTarget twoIsogenyTarget twoTorsionCurveQ lhsA lhsB
  congr 2 <;> ring

private theorem not_dvd_next {r b : ℤ} (hr : r ≠ 0) (hb : ¬ r ∣ b) (n : ℕ) :
    ¬ r ^ (n + 1) ∣ r ^ n * b := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n hr)]
  exact hb

private theorem not_dvd_two (hp : p.Prime) (h : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  have hs : ¬ p ∣ 2 := fun hd ↦ h ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
  exact_mod_cast hs

private theorem not_dvd_other (hp : p.Prime) (hne : q ≠ p) : ¬ (p : ℤ) ∣ q := by
  rw [Int.natCast_dvd_natCast]
  exact fun hd ↦ hne ((hq.out.dvd_iff_eq hp.ne_one).mp hd)

private theorem terminal_q (h4 : q % 4 = 3) (hn : ¬ (q : ℤ) ∣ u ^ 2 + 64) :
    (shortTarget u q).IsTateTerminal (q : ℤ) (.IStar 0) := by
  rw [isTateTerminal_IStar_zero]
  refine ⟨dvd_zero _, dvd_mul_right _ _, dvd_zero _, dvd_mul_right _ _, dvd_zero _, ?_⟩
  have hqz := Nat.prime_iff_prime_int.mp hq.out
  have h2 := not_dvd_two hq.out (by omega)
  simp only [Cubic.discr]
  convert not_dvd_next hqz.ne_zero
    (hqz.not_dvd_mul (show ¬ (q : ℤ) ∣ -(2^8) by
      rw [dvd_neg]; exact fun h ↦ h2 (hqz.dvd_of_dvd_pow h))
      (show ¬ (q : ℤ) ∣ (u^2+64)^2 from fun h ↦ hn (hqz.dvd_of_dvd_pow h))) 6 using 2
  ring

private theorem residual_quadratic (u : ℤ) (h4 : q % 4 = 3) (x : ZMod q) :
    (x + u)^2 + 64 ≠ 0 := by
  intro h
  apply not_isSquare_mul_sq (not_isSquare_neg_one_of_mod_four h4)
    (pow_ne_zero 3 (two_ne_zero_zmod (p := q) (by omega)))
  refine ⟨x + u, ?_⟩
  linear_combination -h

private theorem roots_q {R : Type*} [CommRing R] [IsDomain R]
    (u : ℤ) (h4 : q % 4 = 3) (h : Prime (q : R))
    (hR : ∀ x : R, ∃ n : ℤ, (q : R) ∣ x - n) :
    ((shortTarget u q).map (Int.castRingHom R)).tateCubicRoots (q : R) = {0} := by
  ext t
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [mk_mem_tateCubicRoots_iff (b₂ := 2 * (u : R)) (b₄ := (u : R)^2 + 64) (b₆ := 0)
    h.ne_zero (by simp [shortTarget, twoTorsionCurve]) (by simp [shortTarget, twoTorsionCurve])
    (by simp [shortTarget, twoTorsionCurve]), Set.mem_singleton_iff, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  rw [show x ^ 3 + 2 * u * x ^ 2 + ((u : R) ^ 2 + 64) * x + 0 =
    x * ((x + u)^2 + 64) by ring]
  refine ⟨fun hd ↦ (h.dvd_or_dvd hd).resolve_right ?_, fun hd ↦ dvd_mul_of_dvd_left hd _⟩
  intro hd
  exact hq.out.not_dvd_eval_map_of_forall_ne_zero (R := R)
    (f := (X + C u)^2 + C 64) h.not_isUnit hR (by simpa using residual_quadratic u h4) x
    (by simpa using hd)

private theorem local_q (h4 : q % 4 = 3) (hn : ¬ (q : ℤ) ∣ u ^ 2 + 64) :
    ((shortTarget u q).baseChange ℚ).tamagawaNumberAt (primeInt q hq.out) = 2 := by
  have : ((shortTarget u q).baseChange ℚ).IsElliptic := by
    rw [shortTarget_eq]
    exact isElliptic_twoIsogenyTarget (lhsB_ne q) (disc_ne u q)
  have h := irreducible_natCast_primeInt hq.out
  have hterm : ((1 : VariableChange ℤ) • shortTarget u q).IsTateTerminal (q : ℤ) (.IStar 0) := by
    rw [one_smul]
    exact terminal_q h4 hn
  rw [BSD99.tamagawaNumberAt_eq_tateLocalIndex_int _ _ hq.out h 1 hterm,
    one_smul, tateLocalIndex_IStar_zero,
    roots_q u h4 h.prime (BSD99.exists_intCast_dvd_sub _ h.maximalIdeal_eq), Nat.card_unique]

private theorem terminal_p (hp : p.Prime) (hp2 : p ≠ 2) (hne : q ≠ p) {e : ℕ}
    (he : u ^ 2 + 64 = (p : ℤ) ^ (e+1)) :
    (shortTarget u q).IsTateTerminal (p : ℤ) (.I (2*e+1+1)) := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have h2 := not_dvd_two hp hp2
  have hpq := not_dvd_other hp hne
  have hpP : (p : ℤ) ∣ u^2 + 64 := by rw [he]; exact dvd_pow_self _ (by omega)
  have hpu : ¬ (p : ℤ) ∣ u := by
    intro h
    have hd : (p : ℤ) ∣ 2 ^ 6 := by
      convert dvd_sub hpP (dvd_pow h (by decide : 2 ≠ 0)) using 1
      ring
    exact h2 (hpz.dvd_of_dvd_pow hd)
  rw [isTateTerminal_I_add_one]
  refine ⟨dvd_zero _, dvd_mul_of_dvd_right hpP _, dvd_zero _, ?_, ?_⟩
  · rw [show (shortTarget u q).b₂ = (2 : ℤ)^3 * u * q by simp [b₂]; ring]
    exact hpz.not_dvd_mul (hpz.not_dvd_mul (fun h ↦ h2 (hpz.dvd_of_dvd_pow h)) hpu) hpq
  · have hΔ : (shortTarget u q).Δ = (p : ℤ)^(2*e+1+1) * (-(2^12) * (q : ℤ)^6) := by
      rw [show 2*e+1+1 = (e+1)*2 by omega, pow_mul, ← he, shortTarget, Δ_twoTorsionCurve]
      ring
    rw [hΔ]
    refine ⟨dvd_mul_right _ _, not_dvd_next hpz.ne_zero (hpz.not_dvd_mul ?_ ?_) _⟩
    · rw [dvd_neg]
      exact fun h ↦ h2 (hpz.dvd_of_dvd_pow h)
    · exact fun h ↦ hpq (hpz.dvd_of_dvd_pow h)

private theorem nonsplit17 (h4 : q % 4 = 3) (hi : ¬ IsSquare ((17 : ℕ) : ZMod q)) :
    ∀ x : ZMod 17, x ^ 2 - q * (2 * (-15 : ZMod 17)) ≠ 0 := by
  have hn : ¬ IsSquare (q : ZMod 17) := fun hs ↦ hi
    ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := q)
      (by decide) (by omega)).mp hs)
  intro x hx
  apply not_isSquare_mul_sq hn (by decide : (2 : ZMod 17) ≠ 0)
  refine ⟨x, ?_⟩
  rw [show (2 : ZMod 17)^2 = 2 * -15 by decide, ← sq, sub_eq_zero.mp hx]


private theorem local_p (hp : p.Prime) (h4 : q % 4 = 3)
    (hi : ¬ IsSquare (p : ZMod q)) (hne : q ≠ p)
    (he : u ^ 2 + 64 = p ∨ (p = 17 ∧ u = -15)) :
    ((shortTarget u q).baseChange ℚ).tamagawaNumberAt (primeInt p hp) = 2 := by
  have : ((shortTarget u q).baseChange ℚ).IsElliptic := by
    rw [shortTarget_eq]
    exact isElliptic_twoIsogenyTarget (lhsB_ne q) (disc_ne u q)
  have h := irreducible_natCast_primeInt hp
  rcases he with he | ⟨rfl, rfl⟩
  · have hp2 : p ≠ 2 := by nlinarith [sq_nonneg u]
    have hterm := terminal_p (u := u) hp hp2 hne (e := 0) (by simpa using he)
    rw [BSD99.tamagawaNumberAt_eq_tateLocalIndex_int _ _ hp h 1 (by
      rw [one_smul]; exact hterm : ((1 : VariableChange ℤ) • shortTarget u q).IsTateTerminal
        (p : ℤ) (.I (1+1))), one_smul]
    by_cases ht : ((shortTarget u q).map (Int.castRingHom 𝒪[(primeInt p hp).adicCompletion ℚ])
        ).HasTateTangentRoot (p : 𝒪[(primeInt p hp).adicCompletion ℚ])
    · exact tateLocalIndex_I_add_one_of_hasTateTangentRoot ht 1
    · rw [tateLocalIndex_I_add_one_of_not_hasTateTangentRoot ht]
      decide
  · have hterm := terminal_p (u := -15) hp (by decide) hne (e := 1) (by decide)
    rw [BSD99.tamagawaNumberAt_eq_tateLocalIndex_int _ _ hp h 1 (by
      rw [one_smul]; exact hterm : ((1 : VariableChange ℤ) • shortTarget (-15) q).IsTateTerminal
        (17 : ℤ) (.I (3+1))), one_smul]
    refine (tateLocalIndex_I_add_one_of_not_hasTateTangentRoot ?_ 3).trans (by decide)
    rw [hasTateTangentRoot_def]
    rintro ⟨x, hx⟩
    exact hp.not_dvd_eval_map_of_forall_ne_zero (f := X ^ 2 - C ((q : ℤ) * (2 * -15)))
      h.not_isUnit (BSD99.exists_intCast_dvd_sub _ h.maximalIdeal_eq)
      (by simpa [show (2 : ZMod 17)*15 = 30 by decide] using nonsplit17 h4 hi) x
      (by simpa [shortTarget, twoTorsionCurve] using hx)


/-- Both odd bad places contribute 2. The rational change of variables is
only used at p and q. The given discriminant controls every other place. -/
theorem tamagawaProduct_twist (hp : p.Prime) (h4 : q % 4 = 3) (hi : ¬ IsSquare (p : ZMod q))
    (he : u^2 + 64 = p ∨ (p = 17 ∧ u = -15))
    (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (hΔ : W.Δ = -((u^2 + 64)^2 * (q : ℤ)^6))
    (C : VariableChange ℚ) (hC : C • W.baseChange ℚ = twoIsogenyTarget (lhsA u q) (lhsB q)) :
    (W.baseChange ℚ).tamagawaProduct (R := ℤ) = 4 := by
  classical
  have hne : q ≠ p := by
    rintro rfl
    exact hi (by simp)
  have hpd : ¬ (q : ℤ) ∣ p := not_dvd_other (q := p) (hq := ⟨hp⟩) hq.out hne.symm
  have hn : ¬ (q : ℤ) ∣ u ^ 2 + 64 := by
    rcases he with he | ⟨rfl, rfl⟩
    · rwa [he]
    · rw [show (-15 : ℤ)^2 + 64 = ((17 : ℕ) : ℤ)^2 by decide]
      exact fun h ↦ hpd ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)
  have hvne : primeInt p hp ≠ primeInt q hq.out := by
    intro h
    have hmem : (p : ℤ) ∈ (primeInt q hq.out).asIdeal := by
      rw [← h]
      exact Ideal.mem_span_singleton_self _
    exact hpd (Ideal.mem_span_singleton.mp hmem)
  have good (v : HeightOneSpectrum ℤ) (hv : v ∉ ({primeInt p hp, primeInt q hq.out} : Finset _)) :
      (W.baseChange ℚ).tamagawaNumberAt v = 1 := by
    apply BSD99.tamagawaNumberAt_eq_one_of_Δ_notMem
    intro hd
    rw [hΔ, neg_mem_iff] at hd
    apply hv
    rcases v.isPrime.mem_or_mem hd with h | h
    · have hP := v.isPrime.mem_of_pow_mem 2 h
      have hpv : (p : ℤ) ∈ v.asIdeal := by
        rcases he with he | ⟨rfl, rfl⟩
        · rwa [← he]
        · rw [show (-15 : ℤ)^2 + 64 = ((17 : ℕ) : ℤ)^2 by decide] at hP
          exact v.isPrime.mem_of_pow_mem 2 hP
      simp [eq_primeInt_of_mem hp v hpv]
    · simp [eq_primeInt_of_mem hq.out v (v.isPrime.mem_of_pow_mem 6 h)]
  have bad (v : HeightOneSpectrum ℤ) : (W.baseChange ℚ).tamagawaNumberAt v =
      ((shortTarget u q).baseChange ℚ).tamagawaNumberAt v := by
    rw [shortTarget_eq, ← hC, tamagawaNumberAt_smul]
  rw [tamagawaProduct_eq_prod _ _ good, Finset.prod_pair hvne, bad, bad,
    local_p hp h4 hi hne he, local_q h4 hn]
  decide

end TauTrack.Corners.InertTwists
