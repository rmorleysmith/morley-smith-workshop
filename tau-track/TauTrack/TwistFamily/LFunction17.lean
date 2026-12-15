/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Twist17
import TauTrack.TwistFamily.TwistLFunction

/-!
# The `L`-function of the twist of `17a1` by `−8`

`M17 : y² = x³ − 44x + 7120` (conductor `1088 = 2⁶ · 17`) is the twist of `17a1` by `χ₋₈`.

* `frobeniusTrace_M17_zmod`: **`a_p(M17) = (−8/p) a_p(17a1)` at every odd prime `p`**: over `𝔽_p`
  the translation `X ↦ X + 2` carries `M17` to TauCeti's twist of `17a1` by `X² + 2`.
* `LFunction_M17_of_two`: **`aₙ(M17) = χ₋₈(n) aₙ(17a1)` for every `n`, given that the
  coefficients of `L(M17, s)` at the powers of `2` vanish.** The model `M17` has `2¹⁸ ∥ Δ`,
  `2⁶ ∥ c₄`, `2⁹ ∥ c₆`; it is minimal at `2` (PARI: Kodaira type `I₈*`, `c₂ = 2`), so its Euler
  factor at `2` is `1`, but the corpus's criterion for the Euler factor at an additive prime needs
  `2¹² ∤ Δ`, and the minimality of `M17` at `2` (`v(Δ) = 18`, `v(c₄) = 6`, `v(c₆) = 9`) is not
  available from TauCeti's criteria (`isMinimal_of_exp_neg_twelve_lt_valuation_Δ`,
  `isMinimal_of_valuation_c₄_eq_one`). The vanishing is therefore an explicit hypothesis here.
* `L_twist17_one_eq_zero`: **`L(f₁₇ ⊗ χ₋₈, 1) = 0`**: the root number of the twist is
  `w(f₁₇) χ₋₈(−17) = −1` (`−17 ≡ 7 (mod 8)`). Unconditional.
* Given the coefficients at `2`: the entire continuation, `L(M17, 1) = 0`, and weak BSD for `M17`
  from `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0` (numerically `L′(M17, 1) = 2.5250261…`).
-/

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti ModularForm
open TauTrack.HeegnerBridge.Instances TauTrack.BSDLadder.Level17

namespace TauTrack.TwistFamily

/-! ### Traces of Frobenius -/

/-- Over any field, the translation `X ↦ X + 2` carries `M17` to the twist of `17a1` by a root of
`X² + 2`. -/
theorem quadraticTwistOf_curve17a1_map {F : Type*} [Field F] :
    (curve17a1.map (Int.castRingHom F)).quadraticTwistOf 0 2 =
      (⟨1, 2, 0, 0⟩ : VariableChange F) • M17.map (Int.castRingHom F) := by
  ext <;> simp [quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆] <;> ring

/-- **`a_p(M17) = (−8/p) a_p(17a1)` at every odd prime `p`** (good or bad). -/
theorem frobeniusTrace_M17_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (M17.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chi8 (p : ZMod (-8 : ℤ).natAbs) *
        (curve17a1.map (Int.castRingHom (ZMod p))).frobeniusTrace :=
  frobeniusTrace_eq_chi8_mul_of_smul curve17a1 M17 hp2 _ quadraticTwistOf_curve17a1_map

/-! ### The coefficients of `L(M17, s)` -/

private theorem not_dvd_Δ_M17 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17) :
    ¬ (p : ℤ) ∣ M17.Δ := by
  rw [Δ_M17]
  intro h
  have h' : p ∣ 2 ^ 18 * 17 ^ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  rcases (Nat.Prime.dvd_mul hp).mp h' with h | h
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))

private theorem not_dvd_Δ_curve17a1 {p : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) :
    ¬ (p : ℤ) ∣ curve17a1.Δ := by
  rw [Δ_curve17a1]
  intro h
  have h' : p ∣ 17 ^ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h'))

/-- **`aₙ(M17) = χ₋₈(n) aₙ(17a1)` for every `n`**, given `a_{2^k}(M17) = 0` for `k ≥ 1`. -/
theorem LFunction_M17_of_two (h2 : ∀ e : ℕ, (M17⁄ℚ).LFunction (2 ^ (e + 1)) = 0) (n : ℕ) :
    (M17⁄ℚ).LFunction n = chi8 (n : ZMod (-8 : ℤ).natAbs) * E17Q.LFunction n :=
  LFunction_eq_chi8_mul_of_traces curve17a1 M17 (N := 17) (by norm_num)
    (fun _ hp _ h17 ↦ not_dvd_Δ_curve17a1 hp h17) (fun _ hp h2 h17 ↦ not_dvd_Δ_M17 hp h2 h17)
    (by rw [Δ_curve17a1]; norm_num) (by rw [Δ_curve17a1]; norm_num)
    (by rw [Δ_M17]; norm_num) (by rw [Δ_M17]; norm_num)
    (fun _ _ hp2 ↦ frobeniusTrace_M17_zmod hp2) h2 n

/-! ### Modularity, the continuation and the root number -/

/-- `f₁₇ ⊗ χ₋₈ ∈ S₂(Γ₁(17 · 8²))`. -/
noncomputable abbrev twist17 := twistEight data17

/-- **Modularity of `M17`**, given the coefficients at `2`. -/
theorem qExpansion_twist17_coeff (h2 : ∀ e : ℕ, (M17⁄ℚ).LFunction (2 ^ (e + 1)) = 0) (n : ℕ) :
    ((M17⁄ℚ).LFunction n : ℂ) = (qExpansion 1 twist17).coeff n := by
  rw [qExpansion_twistEight_coeff, ← modularity17, LFunction_M17_of_two h2]
  push_cast
  rfl

private theorem coprime_17 : Nat.Coprime 17 (-8 : ℤ).natAbs := by decide

/-- `χ₋₈(−17) = χ₋₈(7) = −1`. -/
theorem chi8_neg_17 : chi8 (-((17 : ℕ) : ZMod (-8 : ℤ).natAbs)) = -1 := by
  rw [show (-((17 : ℕ) : ZMod (-8 : ℤ).natAbs)) = ((7 : ℕ) : ZMod (-8 : ℤ).natAbs) by decide,
    chi8_natCast]
  norm_num

/-- **`L(f₁₇ ⊗ χ₋₈, 1) = 0`**: the root number of the twist is `w(f₁₇) χ₋₈(−17) = −1`. -/
theorem L_twist17_one_eq_zero : ModularForm.L two_pos twist17 1 = 0 :=
  L_twistEight_one_eq_zero data17 coprime_17 chi8_neg_17

/-- `L(M17, s)` has an entire continuation, given the coefficients at `2`. -/
theorem exists_isContinuationOn_univ_M17_of_two
    (h2 : ∀ e : ℕ, (M17⁄ℚ).LFunction (2 ^ (e + 1)) = 0) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (M17⁄ℚ).LFunction) F Set.univ :=
  exists_isContinuationOn_univ_of_twist data17 (qExpansion_twist17_coeff h2)

/-- `L(M17, 1) = 0`, given the coefficients at `2`. -/
theorem continuation_M17_one_eq_zero_of_two
    (h2 : ∀ e : ℕ, (M17⁄ℚ).LFunction (2 ^ (e + 1)) = 0) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M17⁄ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 :=
  continuation_one_eq_zero_of_twist data17 (qExpansion_twist17_coeff h2) coprime_17 chi8_neg_17
    hF h₁

/-- **Weak BSD for `M17`** from the coefficients at `2` and `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0`; the rank is
`finrank_point_twist17_eq_one`. -/
theorem weakBSD_M17_of_two_of_deriv_ne_zero
    (h2 : ∀ e : ℕ, (M17⁄ℚ).LFunction (2 ^ (e + 1)) = 0)
    (hderiv : deriv (ModularForm.L two_pos twist17) 1 ≠ 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD (M17⁄ℚ).toAffine :=
  weakBSD_of_twist data17 (qExpansion_twist17_coeff h2) coprime_17 chi8_neg_17
    finrank_point_twist17_eq_one hderiv

end TauTrack.TwistFamily
