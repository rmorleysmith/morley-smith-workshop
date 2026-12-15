/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Twist19
import TauTrack.TwistFamily.TwistLFunction

/-!
# The `L`-function of the twist of `19a1` by `−8`

`M19 : y² = x³ − 2x² − 36x + 118` (conductor `1216 = 2⁶ · 19`) is the twist of `19a1` by
`χ₋₈`. This file identifies its `L`-function with the twist of the newform `f₁₉` and reads off the
analytic side of BSD as far as the root number (`TwistLFunction.lean` for the general statements).

* `frobeniusTrace_M19_zmod`: **`a_p(M19) = (−8/p) a_p(19a1)` at every odd prime `p`**: over `𝔽_p`
  the scaling `(X, Y) ↦ (X/4, Y/8)` carries `M19` to TauCeti's twist of `19a1` by `X² + 2`
  (`frobeniusTrace_quadraticTwistOf`).
* `LFunction_M19`: **`aₙ(M19) = χ₋₈(n) aₙ(19a1)` for every `n`**: at `2` the reduction of `M19`
  is additive (`2⁶ ∥ Δ`, `2 ∣ c₄`), at `19` both curves have multiplicative reduction, and at the
  good primes the Hecke recurrence carries the twist.
* `qExpansion_twist19_coeff`: **modularity of `M19`**: its `L`-coefficients are those of
  `f₁₉ ⊗ χ₋₈ ∈ S₂(Γ₁(1216))`.
* `exists_isContinuationOn_univ_M19`, `continuation_M19_eq_L`: **`L(M19, s)` is entire** and every
  continuation agrees with `L(f₁₉ ⊗ χ₋₈, s)`.
* `L_twist19_one_eq_zero`: **`L(f₁₉ ⊗ χ₋₈, 1) = 0`**: the root number of the twist is
  `w(f₁₉) χ₋₈(−19) = −1` (`−19 ≡ 5 (mod 8)`).
* `continuation_M19_one_eq_zero`, `analyticOrderAt_M19_ne_zero`: **`L(M19, 1) = 0`**, so the order
  of vanishing at `1` is at least `1 = rank M19(ℚ)`.
* `weakBSD_M19_of_deriv_ne_zero`: **weak BSD for `M19`** from `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`
  (numerically `L′(M19, 1) = 1.7390246…`, `scripts/numerics/twist_family_check.py`).
-/

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti ModularForm
open TauTrack.HeegnerBridge.Instances TauTrack.BSDLadder.Level19

namespace TauTrack.TwistFamily

/-! ### Traces of Frobenius -/

/-- Over a field in which `2` is invertible, the scaling by `2` carries `M19` to the twist of
`19a1` by a root of `X² + 2`. -/
theorem quadraticTwistOf_curve19a1_map {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (curve19a1.map (Int.castRingHom F)).quadraticTwistOf 0 2 =
      (⟨(Units.mk0 2 h2)⁻¹, 0, 0, 0⟩ : VariableChange F) • M19.map (Int.castRingHom F) := by
  ext <;> simp [quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆] <;> ring_nf
  simp

/-- **`a_p(M19) = (−8/p) a_p(19a1)` at every odd prime `p`** (good or bad). -/
theorem frobeniusTrace_M19_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (M19.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chi8 (p : ZMod (-8 : ℤ).natAbs) *
        (curve19a1.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  exact frobeniusTrace_eq_chi8_mul_of_smul curve19a1 M19 hp2 _ (quadraticTwistOf_curve19a1_map h2)

/-! ### The coefficients of `L(M19, s)` -/

private theorem not_dvd_Δ_M19 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19) :
    ¬ (p : ℤ) ∣ M19.Δ := by
  rw [Δ_M19]
  intro h
  have h' : p ∣ 2 ^ 6 * 19 ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  rcases (Nat.Prime.dvd_mul hp).mp h' with h | h
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact hp19 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))

private theorem not_dvd_Δ_curve19a1 {p : ℕ} (hp : p.Prime) (hp19 : p ≠ 19) :
    ¬ (p : ℤ) ∣ curve19a1.Δ := by
  rw [Δ_curve19a1]
  intro h
  have h' : p ∣ 19 ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  exact hp19 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h'))

private theorem c₄_M19 : M19.c₄ = 1792 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

/-- **`aₙ(M19) = χ₋₈(n) aₙ(19a1)` for every `n`.** -/
theorem LFunction_M19 (n : ℕ) :
    (M19⁄ℚ).LFunction n = chi8 (n : ZMod (-8 : ℤ).natAbs) * E19Q.LFunction n :=
  LFunction_eq_chi8_mul_of_traces curve19a1 M19 (N := 19) (by norm_num)
    (fun _ hp _ h19 ↦ not_dvd_Δ_curve19a1 hp h19) (fun _ hp h2 h19 ↦ not_dvd_Δ_M19 hp h2 h19)
    (by rw [Δ_curve19a1]; norm_num) (by rw [Δ_curve19a1]; norm_num)
    (by rw [Δ_M19]; norm_num) (by rw [Δ_M19]; norm_num)
    (fun _ _ hp2 ↦ frobeniusTrace_M19_zmod hp2)
    (fun e ↦ LFunction_baseChange_prime_pow_succ_of_additive M19 2 Nat.prime_two
      (by rw [Δ_M19]; norm_num) (by rw [c₄_M19]; norm_num) (by rw [Δ_M19]; norm_num) e) n

/-! ### Modularity, the continuation and the root number -/

/-- `f₁₉ ⊗ χ₋₈ ∈ S₂(Γ₁(19 · 8²))`. -/
noncomputable abbrev twist19 := twistEight data19

/-- **Modularity of `M19`**: `aₙ(M19)` is the `n`-th coefficient of `f₁₉ ⊗ χ₋₈`. -/
theorem qExpansion_twist19_coeff (n : ℕ) :
    ((M19⁄ℚ).LFunction n : ℂ) = (qExpansion 1 twist19).coeff n := by
  rw [qExpansion_twistEight_coeff, ← modularity19, LFunction_M19]
  push_cast
  rfl

/-- **`L(M19, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ_M19 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F Set.univ :=
  exists_isContinuationOn_univ_of_twist data19 qExpansion_twist19_coeff

/-- **Every continuation of `L(M19, s)` agrees with `L(f₁₉ ⊗ χ₋₈, s)` on its domain.** -/
theorem continuation_M19_eq_L {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos twist19) U :=
  continuation_eq_L_of_twist data19 qExpansion_twist19_coeff hF

private theorem coprime_19 : Nat.Coprime 19 (-8 : ℤ).natAbs := by decide

/-- `χ₋₈(−19) = χ₋₈(5) = −1`. -/
theorem chi8_neg_19 : chi8 (-((19 : ℕ) : ZMod (-8 : ℤ).natAbs)) = -1 := by
  rw [show (-((19 : ℕ) : ZMod (-8 : ℤ).natAbs)) = ((5 : ℕ) : ZMod (-8 : ℤ).natAbs) by decide,
    chi8_natCast]
  norm_num

/-- **`L(f₁₉ ⊗ χ₋₈, 1) = 0`**: the root number of the twist is `w(f₁₉) χ₋₈(−19) = −1`. -/
theorem L_twist19_one_eq_zero : ModularForm.L two_pos twist19 1 = 0 :=
  L_twistEight_one_eq_zero data19 coprime_19 chi8_neg_19

/-- **`L(M19, 1) = 0`**: every continuation of `L(M19, s)` to a set containing `1` vanishes there. -/
theorem continuation_M19_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 :=
  continuation_one_eq_zero_of_twist data19 qExpansion_twist19_coeff coprime_19 chi8_neg_19 hF h₁

/-- **`ord_{s=1} L(M19, s) ≥ 1 = rank M19(ℚ)`.** -/
theorem analyticOrderAt_M19_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 ≠ 0 :=
  analyticOrderAt_ne_zero_of_twist data19 qExpansion_twist19_coeff coprime_19 chi8_neg_19 hF h₁

/-- **Weak BSD for `M19` from `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`**: with `rank M19(ℚ) = 1`
(`finrank_point_twist19_eq_one`), the entire continuation and `L(M19, 1) = 0`, the only input left
is the nonvanishing of the derivative (numerically `1.7390246…`). -/
theorem weakBSD_M19_of_deriv_ne_zero
    (hderiv : deriv (ModularForm.L two_pos twist19) 1 ≠ 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD (M19⁄ℚ).toAffine :=
  weakBSD_of_twist data19 qExpansion_twist19_coeff coprime_19 chi8_neg_19
    finrank_point_twist19_eq_one hderiv

end TauTrack.TwistFamily
