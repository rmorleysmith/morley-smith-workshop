/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Level11

/-!
# Global minimality of twist models for every odd fundamental discriminant

Let `W` be an integral Weierstrass equation with `v_p(Δ_W) < 6` at every prime `p`, and
`D = t² − 4n` with `p² ∤ D` at every prime. The twist model `W.quadraticTwistOf t n` has
discriminant `D⁶ Δ_W` (TauCeti's `Δ_quadraticTwistOf`), of valuation `6 v_p(D) + v_p(Δ_W) ≤ 11`
at every prime, so it is globally minimal: a change of variables with `v_p(u) > 0` would lower the
valuation by `12`. No common factor of `Δ` and `c₄` needs to be exhibited.

* `isGlobalMinimal_of_forall_not_pow_twelve_dvd`: **`p¹² ∤ Δ` at every prime `p` gives global
  minimality over `ℤ`.**
* `not_pow_twelve_dvd_mul`: `p² ∤ D` and `p⁶ ∤ Δ` give `p¹² ∤ D⁶ Δ`.
* `isGlobalMinimal_quadraticTwistOf`: **the twist model is globally minimal.**
* `not_sq_dvd_of_isFundamentalDiscr`: an odd fundamental discriminant is squarefree.

At `11a1` (`Δ = −11⁵`): `isGlobalMinimal_twist11`, and `four_mul_L_twist_eta11_odd`:

  `4 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`

for **every** odd negative fundamental `D` with `χ_D(11) = −1` and every `t, n ∈ ℤ` with
`t² − 4n = D`, with no minimality hypothesis (`|u_D| = 1`). The Bézout certificates of round one
(`isGlobalMinimal_twist_m3`, `isGlobalMinimal_twist_m67`) are the cases `D = −3, −67`.
-/

@[expose] public section

open Complex WeierstrassCurve IsDedekindDomain TauCeti TauCeti.WorkedExamples
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.S75.TwistFricke (chiD)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude

/-- **Global minimality from `p¹² ∤ Δ` at every prime.** Every height-one prime of `ℤ` is
`(p)` for a prime `p`, and at `(p)` the valuation of `Δ` is below `12`. -/
theorem isGlobalMinimal_of_forall_not_pow_twelve_dvd (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] (h : ∀ p : ℤ, Prime p → ¬ p ^ 12 ∣ W.Δ) :
    IsGlobalMinimal ℤ (W.baseChange ℚ) := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hg' : v.asIdeal = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simpa using hg')
  have hpg : Prime g := (Ideal.span_singleton_prime hg0).mp (hg' ▸ v.isPrime)
  rw [hg', Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  exact h g hpg

/-- `p² ∤ D` and `p⁶ ∤ Δ` give `p¹² ∤ D⁶ Δ`. -/
theorem not_pow_twelve_dvd_mul {p : ℤ} (hp : Prime p) {D Δ : ℤ} (hD : ¬ p ^ 2 ∣ D)
    (hΔ : ¬ p ^ 6 ∣ Δ) : ¬ p ^ 12 ∣ D ^ 6 * Δ := by
  intro h
  by_cases hpD : p ∣ D
  · obtain ⟨D', rfl⟩ := hpD
    have hpD' : ¬ p ∣ D' := fun ⟨k, hk⟩ ↦ hD ⟨k, by rw [hk]; ring⟩
    have hcop : IsCoprime (p ^ 6) (D' ^ 6) :=
      ((Irreducible.coprime_iff_not_dvd hp.irreducible).2 hpD').pow
    have h6 : p ^ 6 ∣ D' ^ 6 * Δ := by
      have e : (p * D') ^ 6 * Δ = p ^ 6 * (D' ^ 6 * Δ) := by ring
      rw [e, show p ^ 12 = p ^ 6 * p ^ 6 by ring] at h
      exact (mul_dvd_mul_iff_left (pow_ne_zero 6 hp.ne_zero)).mp h
    exact hΔ (hcop.dvd_of_dvd_mul_left h6)
  · have hcop : IsCoprime (p ^ 12) (D ^ 6) :=
      ((Irreducible.coprime_iff_not_dvd hp.irreducible).2 hpD).pow
    exact hΔ ((pow_dvd_pow p (by norm_num : 6 ≤ 12)).trans (hcop.dvd_of_dvd_mul_left h))

/-- **The twist model is globally minimal** when `p² ∤ t² − 4n` and `p⁶ ∤ Δ_W` at every prime. -/
theorem isGlobalMinimal_quadraticTwistOf (W : WeierstrassCurve ℤ) {t n : ℤ}
    [((W.quadraticTwistOf t n).baseChange ℚ).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) (hW : ∀ p : ℤ, Prime p → ¬ p ^ 6 ∣ W.Δ) :
    IsGlobalMinimal ℤ ((W.quadraticTwistOf t n).baseChange ℚ) :=
  isGlobalMinimal_of_forall_not_pow_twelve_dvd _ fun p hp ↦ by
    rw [Δ_quadraticTwistOf]
    exact not_pow_twelve_dvd_mul hp (hD p hp) (hW p hp)

/-- **An odd fundamental discriminant is squarefree**: `p² ∤ D` at every prime `p`. -/
theorem not_sq_dvd_of_isFundamentalDiscr {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (p : ℤ) (hp : Prime p) : ¬ p ^ 2 ∣ D := by
  intro h
  have hq : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp
  have h' : ((p.natAbs : ℕ) : ℤ) ^ 2 ∣ D := by rwa [Int.natAbs_sq]
  rcases hq.eq_two_or_odd' with h2 | hodd'
  · rw [h2] at h'
    obtain ⟨k, hk⟩ := h'
    omega
  · exact hD.2.2 _ hq hodd' h'

/-- `p⁶ ∤ ±N^a` for a prime `N` and `a < 6`. -/
theorem not_pow_six_dvd_of_eq_pow {Δ : ℤ} {N : ℕ} (hN : N.Prime) {a : ℕ} (ha : a < 6)
    (hΔ : Δ = (N : ℤ) ^ a ∨ Δ = -((N : ℤ) ^ a)) (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ Δ := by
  intro h
  have h' : p ^ 6 ∣ (N : ℤ) ^ a := by rcases hΔ with rfl | rfl <;> simpa using h
  have hpN : p ∣ (N : ℤ) := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by norm_num)) h')
  have hNp : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
  obtain ⟨u, hu⟩ : Associated p (N : ℤ) :=
    hp.irreducible.associated_of_dvd hNp.irreducible hpN
  rw [← hu, mul_pow] at h'
  have h6 : p ^ 6 ∣ p ^ a := (IsUnit.dvd_mul_right (u.isUnit.pow a)).mp h'
  obtain ⟨k, hk⟩ := h6
  have e : p ^ a * (p ^ (6 - a) * k) = p ^ a * 1 := by
    rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha.le, ← hk]
  have h1 := mul_left_cancel₀ (pow_ne_zero a hp.ne_zero) e
  have hu1 : IsUnit (p ^ (6 - a)) := IsUnit.of_mul_eq_one _ h1
  exact hp.not_isUnit ((isUnit_pow_iff (by omega)).mp hu1)

namespace Level11

/-- `p⁶ ∤ Δ(11a1) = −11⁵`. -/
theorem not_pow_six_dvd_Δ_curve11a2 (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ curve11a2.Δ :=
  not_pow_six_dvd_of_eq_pow (N := 11) (by norm_num) (a := 5) (by norm_num)
    (Or.inr (by rw [Δ_curve11a2]; norm_num)) p hp

theorem baseChange_twist11 (t n : ℤ) :
    (curve11a2.quadraticTwistOf t n).baseChange ℚ = E11Q.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `11a1` is globally minimal.** -/
theorem isGlobalMinimal_twist11 {t n : ℤ} [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : ((curve11a2.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist11]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf curve11a2 hD not_pow_six_dvd_Δ_curve11a2
  convert h using 1
  rw [one_smul, baseChange_twist11]

/-- **The twisted central values of `11a1` for every odd `D`, with `|u_D| = 1`.** For every odd
negative fundamental discriminant `D` with `χ_D(11) = −1` and every `t, n ∈ ℤ` with
`t² − 4n = D`: `4 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`. -/
theorem four_mul_L_twist_eta11_odd {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] :
    4 * ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      ((E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod : ℂ) * (grossM11 D : ℂ) ^ 2 := by
  have hC := isGlobalMinimal_twist11 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  have h := four_mul_L_twist_eta11 hD_neg hD_fund hχ11 (t := (t : ℚ)) (n := (n : ℚ))
    (by exact_mod_cast htn) hC
  simpa [VariableChange.one_def] using h

end Level11

end TauTrack.Corners.ShaAmplitude
