/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Additive
import TauTrack.TwistFamily.AdditiveMinimal
import TauTrack.TwistFamily.LFunction17

/-!
# `M17` is minimal at `2`, and `L(M17, s) = L(f₁₇ ⊗ χ₋₈, s)` unconditionally

`M17 : y² = x³ − 44x + 7120` has `v₂(Δ) = 18`, `v₂(c₄) = 6`, `v₂(c₆) = 9`, so none of the
valuation criteria for minimality applies. Tate's algorithm decides it: by TauCeti's converse of
Step 11 (`exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal`), a non-minimal equation
over `ℤ₂` is carried by a translation `x ↦ x + r`, `y ↦ y + s x + t` (`r, s, t ∈ ℤ₂`) to one with
`2 ∣ a₁`, `4 ∣ a₂`, `8 ∣ a₃`, `16 ∣ a₄`, `64 ∣ a₆`. For `M17` the translated coefficients are

  `a₂ = 3r − s²`, `a₃ = 2t`, `a₄ = −44 + 3r² − 2st`,

and reduction modulo `8` already gives a contradiction: `2t ≡ 0` kills `2st`, so `3r² ≡ 44`, which
forces `r ≡ 2 (mod 4)`; then `s² ≡ 3r ≡ 2 (mod 4)`, which no square satisfies.

* `isMinimal_M17_two`: **`M17` is minimal at `2`.**
* `LFunction_M17_two_pow`: **`a_{2^{e+1}}(M17) = 0`** (additive reduction at a minimal model).
* `LFunction_M17`: **`aₙ(M17) = χ₋₈(n) aₙ(17a1)` for every `n`**, with no hypothesis.
* `exists_isContinuationOn_univ_M17`, `continuation_M17_one_eq_zero`,
  `weakBSD_M17_of_deriv_ne_zero`: the entire continuation, `L(M17, 1) = 0`, and weak BSD for
  `M17` from `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0` alone.
-/

open UpperHalfPlane hiding I
open IsDedekindDomain NumberField ModularForm
open Rat.HeightOneSpectrum WeierstrassCurve TauTrack.HeegnerBridge.Instances
open TauTrack.BSDLadder.Level17

namespace TauTrack.TwistFamily

/-- The prime below a place of `ℚ` is prime (as an instance, for `ℤ_[p]`). -/
local instance factPrimesEquivTwo (v : HeightOneSpectrum (𝓞 ℚ)) :
    Fact ((primesEquiv v : Nat.Primes) : ℕ).Prime := ⟨(primesEquiv v).property⟩

/-- Reduction modulo `8` of the integers of the completion of `ℚ` at the place over `2`. -/
theorem exists_ringHom_zmod_eight (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((primesEquiv v : Nat.Primes) : ℕ) = 2) :
    Nonempty (v.adicCompletionIntegers ℚ →+* ZMod 8) :=
  ⟨(ZMod.castHom (show 8 ∣ ((primesEquiv v : Nat.Primes) : ℕ) ^ 3 by rw [hv]; norm_num)
    (ZMod 8)).comp ((PadicInt.toZModPow 3).comp (integersEquivPadicInt v).toRingHom)⟩

/-- **The congruence obstruction for `M17` at `2`**: modulo `8`, `3r − s² ≡ 0 (mod 4)` and
`3r² ≡ 44` have no common solution. -/
theorem M17_mod_eight : ∀ r s c : ZMod 8, 3 * r - s ^ 2 = 4 * c → -44 + 3 * r ^ 2 ≠ 0 := by
  decide

/-- **`M17 : y² = x³ − 44x + 7120` is minimal at `2`** (`v₂(Δ) = 18`; Kodaira type `I₈*`). -/
theorem isMinimal_M17_two (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((primesEquiv v : Nat.Primes) : ℕ) = 2) :
    IsMinimal (v.adicCompletionIntegers ℚ)
      ((M17.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange (v.adicCompletion ℚ)) := by
  by_contra h
  obtain ⟨r, s, t, -, h₂, h₃, h₄, -⟩ :=
    exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal
      (irreducible_algebraMap_integers v) _ h
  obtain ⟨φ⟩ := exists_ringHom_zmod_eight v hv
  have hφ : φ (algebraMap ℤ (v.adicCompletionIntegers ℚ) ((primesEquiv v : ℕ) : ℤ)) = 2 := by
    rw [eq_intCast, map_intCast, hv]
    rfl
  replace h₂ := map_dvd φ h₂
  replace h₃ := map_dvd φ h₃
  replace h₄ := map_dvd φ h₄
  rw [map_pow, hφ] at h₂ h₃ h₄
  rw [show (2 : ZMod 8) ^ 3 = 0 by decide, zero_dvd_iff] at h₃
  rw [show (2 : ZMod 8) ^ 4 = 0 by decide, zero_dvd_iff] at h₄
  obtain ⟨c, hc⟩ := h₂
  simp only [variableChange_a₂, variableChange_a₃, variableChange_a₄, map_a₁, map_a₂, map_a₃,
    map_a₄, M17, inv_one, Units.val_one, one_pow, one_mul, map_zero, mul_zero, sub_zero, zero_add,
    add_zero, map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg] at hc h₃ h₄
  refine M17_mod_eight (φ r) (φ s) c (by linear_combination hc) ?_
  linear_combination h₄ + φ s * h₃

/-! ### The coefficients at `2` and the consequences -/

private theorem c₄_M17 : M17.c₄ = 2112 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

/-- **`a_{2^{e+1}}(M17) = 0`**: `M17` is minimal at `2` with `2 ∣ Δ` and `2 ∣ c₄`, so its reduction
at `2` is additive and the Euler factor is `1`. -/
theorem LFunction_M17_two_pow (e : ℕ) : (M17⁄ℚ).LFunction (2 ^ (e + 1)) = 0 :=
  LFunction_baseChange_prime_pow_succ_of_isMinimal M17 2 Nat.prime_two
    (fun v hv ↦ isMinimal_M17_two v hv) (by rw [Δ_M17]; norm_num) (by rw [Δ_M17]; norm_num)
    (by rw [c₄_M17]; norm_num) e

/-- **`aₙ(M17) = χ₋₈(n) aₙ(17a1)` for every `n`.** -/
theorem LFunction_M17 (n : ℕ) :
    (M17⁄ℚ).LFunction n = chi8 (n : ZMod (-8 : ℤ).natAbs) * E17Q.LFunction n :=
  LFunction_M17_of_two LFunction_M17_two_pow n

/-- **Modularity of `M17`**: `aₙ(M17)` is the `n`-th coefficient of `f₁₇ ⊗ χ₋₈`. -/
theorem qExpansion_twist17_coeff' (n : ℕ) :
    ((M17⁄ℚ).LFunction n : ℂ) = (qExpansion 1 twist17).coeff n :=
  qExpansion_twist17_coeff LFunction_M17_two_pow n

/-- **`L(M17, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ_M17 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (M17⁄ℚ).LFunction) F Set.univ :=
  exists_isContinuationOn_univ_M17_of_two LFunction_M17_two_pow

/-- **Every continuation of `L(M17, s)` agrees with `L(f₁₇ ⊗ χ₋₈, s)` on its domain.** -/
theorem continuation_M17_eq_L {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M17⁄ℚ).LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos twist17) U :=
  continuation_eq_L_of_twist data17 qExpansion_twist17_coeff' hF

private theorem coprime_seventeen : Nat.Coprime 17 (-8 : ℤ).natAbs := by decide

/-- **`L(M17, 1) = 0`**: every continuation of `L(M17, s)` to a set containing `1` vanishes there. -/
theorem continuation_M17_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M17⁄ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 :=
  continuation_M17_one_eq_zero_of_two LFunction_M17_two_pow hF h₁

/-- **`ord_{s=1} L(M17, s) ≥ 1 = rank M17(ℚ)`.** -/
theorem analyticOrderAt_M17_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M17⁄ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 ≠ 0 :=
  analyticOrderAt_ne_zero_of_twist data17 qExpansion_twist17_coeff' coprime_seventeen chi8_neg_17
    hF h₁

/-- **Weak BSD for `M17` from `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0`** (numerically `2.5250261…`); the rank is
`finrank_point_twist17_eq_one`. -/
theorem weakBSD_M17_of_deriv_ne_zero
    (hderiv : deriv (ModularForm.L two_pos twist17) 1 ≠ 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD (M17⁄ℚ).toAffine :=
  weakBSD_M17_of_two_of_deriv_ne_zero LFunction_M17_two_pow hderiv

end TauTrack.TwistFamily
