/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Twist19
import TauTrack.CentralValue32.TwistFrickeLevel
import TauTrack.S56.EulerCoeffBad
import TauTrack.BSDBridge.LSeriesBridge
import TauTrack.Zeta12.Twists

/-!
# The `L`-function of the twist of `19a1` by `−8`

`M19 : y² = x³ − 2x² − 36x + 118` (conductor `1216 = 2⁶ · 19`) is the twist of `19a1` by
`χ₋₈`. This file identifies its `L`-function with the twist of the newform `f₁₉` and reads off the
analytic side of BSD as far as the root number.

* `frobeniusTrace_M19_zmod`: **`a_p(M19) = (−8/p) a_p(19a1)` at every odd prime `p`**: over `𝔽_p`
  the scaling `(X, Y) ↦ (X/4, Y/8)` carries `M19` to TauCeti's twist of `19a1` by `X² + 2`
  (`frobeniusTrace_quadraticTwistOf`).
* `LFunction_M19`: **`aₙ(M19) = χ₋₈(n) aₙ(19a1)` for every `n`**: both sides are multiplicative;
  at `2` the reduction of `M19` is additive (`2⁶ ∥ Δ`, `2 ∣ c₄`), at `19` both curves have
  multiplicative reduction and `aₚ = ±1` is twisted like any trace, and at the good primes the
  Hecke recurrence carries the twist.
* `qExpansion_twist19_coeff`: **modularity of `M19`**: its `L`-coefficients are those of
  `f₁₉ ⊗ χ₋₈ ∈ S₂(Γ₁(1216))` (`FrickeLevel.twistForm`).
* `exists_isContinuationOn_univ_M19`, `continuation_M19_eq_L`: **`L(M19, s)` is entire** and every
  continuation agrees with `L(f₁₉ ⊗ χ₋₈, s)`.
* `cusp19_frickeGL_smul`: `f₁₉(−1/(19z)) = −19 z² f₁₉(z)` (Fricke sign `−1`, root number `+1`).
* `L_twist19_one_eq_zero`: **`L(f₁₉ ⊗ χ₋₈, 1) = 0`**: by Birch's twisting lemma the root number of
  the twist is `w(f₁₉) χ₋₈(−19) = −1` (`χ₋₈(5) = −1`).
* `continuation_M19_one_eq_zero`, `analyticOrderAt_M19_ne_zero`: **`L(M19, 1) = 0`**, so the order
  of vanishing at `1` is at least `1 = rank M19(ℚ)`.
* `weakBSD_M19_of_deriv_ne_zero`: **weak BSD for `M19`** from `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`
  (numerically `L′(M19, 1) = 1.7390246…`, `scripts/numerics/twist_family_check.py`).
-/

open UpperHalfPlane hiding I
open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup
  Matrix.SpecialLinearGroup ArithmeticFunction
open TauTrack.HeegnerBridge.Instances TauTrack.BSDLadder.Level19
open TauTrack.S75.TwistFricke (chiD)
open scoped MatrixGroups

namespace TauTrack.TwistFamily

/-! ### The character `χ₋₈` -/

/-- `−8` is a fundamental discriminant. -/
theorem hD8 : Int.IsFundamentalDiscr (-8) := isPrimeDiscriminant_neg_eight.isFundamentalDiscr

instance neZero_natAbs_neg_eight : NeZero (-8 : ℤ).natAbs := ⟨by decide⟩

/-- The character `χ₋₈`, with integer values. -/
noncomputable abbrev chi8 : DirichletCharacter ℤ (-8 : ℤ).natAbs := fundamentalDiscriminantChar (-8) hD8

/-- `χ₋₈(d)` from `d mod 8`. -/
theorem chi8_natCast (d : ℕ) :
    chi8 (d : ZMod (-8 : ℤ).natAbs) =
      if d % 2 = 0 then 0 else if d % 8 = 1 ∨ d % 8 = 3 then 1 else -1 := by
  rw [show ((d : ℕ) : ZMod (-8 : ℤ).natAbs) = ((d : ℤ) : ZMod (-8 : ℤ).natAbs) by push_cast; rfl,
    chi8, fundamentalDiscriminantChar_neg_eight, ZMod.χ₈'_int_eq_if_mod_eight]
  have h2 : ((d : ℤ) % 2 = 0) ↔ d % 2 = 0 := by omega
  have h8 : ((d : ℤ) % 8 = 1 ∨ (d : ℤ) % 8 = 3) ↔ (d % 8 = 1 ∨ d % 8 = 3) := by omega
  simp only [h2, h8]

theorem chi8_sq_of_odd {d : ℕ} (hd : d % 2 = 1) : chi8 (d : ZMod (-8 : ℤ).natAbs) ^ 2 = 1 := by
  rw [chi8_natCast]
  split_ifs <;> omega

/-- `χ₋₈(p) = (−8/p)` at an odd prime. -/
theorem chi8_prime_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    chi8 (p : ZMod (-8 : ℤ).natAbs) = legendreSym p (-8) := by
  rw [← fundamentalDiscriminantChar_natCast_eq_legendreSym hD8 hp2]
  push_cast
  rfl

/-- `χ₋₈` as a multiplicative arithmetic function. -/
noncomputable def chi8AF : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n = 0 then 0 else chi8 n, by simp⟩

theorem chi8AF_apply {n : ℕ} (hn : n ≠ 0) : chi8AF n = chi8 n := by
  simp [chi8AF, hn]

theorem isMultiplicative_chi8AF : chi8AF.IsMultiplicative := by
  refine ⟨by simp [chi8AF], fun {m n} _ ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [chi8AF]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [chi8AF]
  simp [chi8AF, hm, hn, mul_ne_zero hm hn]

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
      chi8 (p : ZMod (-8 : ℤ).natAbs) * (curve19a1.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  have hF := TauTrack.Zeta12.ringChar_zmod_ne_two p hp2
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  rw [← variableChange_frobeniusTrace _ (⟨(Units.mk0 2 h2)⁻¹, 0, 0, 0⟩ : VariableChange (ZMod p)),
    ← quadraticTwistOf_curve19a1_map h2, frobeniusTrace_quadraticTwistOf _ hF,
    chi8_prime_eq_legendreSym hp2, legendreSym]
  congr 2
  push_cast
  ring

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
    (M19⁄ℚ).LFunction n = chi8 (n : ZMod (-8 : ℤ).natAbs) * E19Q.LFunction n := by
  have key : (M19⁄ℚ).LFunction = chi8AF.pmul E19Q.LFunction := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (M19⁄ℚ).isMultiplicative_LFunction _
      (isMultiplicative_chi8AF.pmul E19Q.isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [pmul_apply, chi8AF_apply (pow_ne_zero i hp.ne_zero), Nat.cast_pow,
      map_pow chi8 (p : ZMod (-8 : ℤ).natAbs) i]
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero => simp [E19Q.isMultiplicative_LFunction.map_one]
      | succ e =>
        rw [LFunction_baseChange_prime_pow_succ_of_additive M19 2 Nat.prime_two
          (by rw [Δ_M19]; norm_num) (by rw [c₄_M19]; norm_num) (by rw [Δ_M19]; norm_num) e]
        have h0 : chi8 ((2 : ℕ) : ZMod (-8 : ℤ).natAbs) = 0 := by rw [chi8_natCast]; norm_num
        rw [h0, zero_pow (Nat.succ_ne_zero e), zero_mul]
    by_cases hp19 : p = 19
    · subst hp19
      rw [LFunction_baseChange_prime_pow_of_dvd M19 19 (by rw [Δ_M19]; norm_num)
          (by rw [Δ_M19]; norm_num) i,
        LFunction_baseChange_prime_pow_of_dvd curve19a1 19 (by rw [Δ_curve19a1]; norm_num)
          (by rw [Δ_curve19a1]; norm_num) i,
        frobeniusTrace_M19_zmod (by norm_num), mul_pow]
    · have hM := not_dvd_Δ_M19 hp hp2 hp19
      have hE := not_dvd_Δ_curve19a1 hp hp19
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hc2 := chi8_sq_of_odd hodd
      induction i using Nat.twoStepInduction with
      | zero => simp [E19Q.isMultiplicative_LFunction.map_one]
      | one =>
        simp only [pow_one]
        rw [LFunction_baseChange_prime M19 p hM,
          LFunction_baseChange_prime curve19a1 p hE, frobeniusTrace_M19_zmod hp2]
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two M19 p hM e, ih0, ih1,
          LFunction_baseChange_prime_pow_add_two curve19a1 p hE e, frobeniusTrace_M19_zmod hp2]
        set c : ℤ := chi8 (p : ZMod (-8 : ℤ).natAbs)
        linear_combination (E19Q.LFunction (p ^ e) * (p : ℤ) * c ^ e) * hc2
  rw [key, pmul_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chi8AF_apply hn]

/-! ### Modularity and the entire continuation -/

/-- `f₁₉ ⊗ χ₋₈ ∈ S₂(Γ₁(19 · 8²))`. -/
noncomputable abbrev twist19 :
    CuspForm ((Gamma1 (19 * (-8 : ℤ).natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  TauTrack.CentralValue32.FrickeLevel.twistForm cusp19 (chiD hD8)

/-- **Modularity of `M19`**: `aₙ(M19)` is the `n`-th coefficient of `f₁₉ ⊗ χ₋₈`. -/
theorem qExpansion_twist19_coeff (n : ℕ) :
    (qExpansion 1 twist19).coeff n = ((M19⁄ℚ).LFunction n : ℂ) := by
  rw [TauTrack.CentralValue32.FrickeLevel.qExpansion_twistForm_coeff, ← modularity19,
    LFunction_M19, Int.cast_mul, chiD, fundamentalDiscriminantCharCast_apply]

/-- **`L(M19, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ_M19 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff twist19
  rw [strictWidthInfty_Gamma1] at h
  have ha : (fun m ↦ (qExpansion 1 twist19).coeff m) = ((↑) ∘ (M19⁄ℚ).LFunction : ℕ → ℂ) := by
    funext m
    exact qExpansion_twist19_coeff m
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **Every continuation of `L(M19, s)` agrees with `L(f₁₉ ⊗ χ₋₈, s)` on its domain.** -/
theorem continuation_M19_eq_L {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos twist19) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos twist19) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos twist19 (s := s)
    (by norm_num; linarith)
  rw [strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos twist19 s =
      LSeries (fun m ↦ (qExpansion 1 twist19).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact qExpansion_twist19_coeff m

/-! ### The root number -/

/-- **`f₁₉(−1/(19z)) = −19 z² f₁₉(z)`**: the Fricke sign of `f₁₉` is `−1`. -/
theorem cusp19_frickeGL_smul (z : ℍ) :
    cusp19 (frickeGL ℝ 19 • z) = -19 * (z : ℂ) ^ 2 * cusp19 z := by
  have h := newform19.normalizedFrickeOperatorCusp_eq_frickeSign_smul data19.newform_χ
  rw [frickeSign_newform19] at h
  have hz := DFunLike.congr_fun h z
  rw [coe_normalizedFrickeOperatorCusp] at hz
  have hdet : (0 : ℝ) < ((frickeGL ℝ 19).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ 19) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ 19) z = ((19 : ℕ) : ℂ) * z := by
    simp [denom]
  have hnorm : atkinLehnerNormalizer 19 2 = 1 := by simp [atkinLehnerNormalizer_def]
  have hz0 : (z : ℂ) ≠ 0 := ne_zero z
  rw [Pi.smul_apply, hnorm, one_smul, ModularForm.slash_apply, hσ, hden, val_det_frickeGL]
    at hz
  simp only [ContinuousAlgEquiv.refl_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    coe_newform19] at hz
  push_cast at hz
  rw [abs_of_nonneg (by norm_num)] at hz
  field_simp at hz
  norm_num at hz
  linear_combination hz / 19

/-- **`L(f₁₉ ⊗ χ₋₈, 1) = 0`**: the root number of the twist is `w(f₁₉) χ₋₈(−19) = −1`. -/
theorem L_twist19_one_eq_zero : ModularForm.L two_pos twist19 1 = 0 := by
  have hcop : Nat.Coprime 19 (-8 : ℤ).natAbs := by decide
  refine TauTrack.CentralValue32.FrickeLevel.L_twistForm_one_eq_zero cusp19 (c₀ := -19)
    cusp19_frickeGL_smul (isPrimitive_fundamentalDiscriminantCharCast hD8)
    (fundamentalDiscriminantCharCast_isQuadratic hD8) hcop ?_
  have e : (-((19 : ℕ) : ZMod (-8 : ℤ).natAbs)) = ((5 : ℕ) : ZMod (-8 : ℤ).natAbs) := by decide
  have h5 : chi8 ((5 : ℕ) : ZMod (-8 : ℤ).natAbs) = -1 := by rw [chi8_natCast]; norm_num
  rw [e, chiD, fundamentalDiscriminantCharCast_apply, h5]
  norm_num

/-- **`L(M19, 1) = 0`**: every continuation of `L(M19, s)` to a set containing `1` vanishes there. -/
theorem continuation_M19_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 := by
  rw [continuation_M19_eq_L hF h₁, L_twist19_one_eq_zero]

/-- **`ord_{s=1} L(M19, s) ≥ 1 = rank M19(ℚ)`.** -/
theorem analyticOrderAt_M19_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (M19⁄ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 ≠ 0 := by
  rw [Ne, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, not_not]
  exact continuation_M19_one_eq_zero hF h₁

/-! ### Weak BSD from the derivative -/

/-- `ord_{s=1} L(f₁₉ ⊗ χ₋₈, s) = 1` when `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`. -/
theorem analyticOrderAt_L_twist19_eq_one
    (hderiv : deriv (ModularForm.L two_pos twist19) 1 ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos twist19) 1 = 1 := by
  have hA := (CuspForm.differentiable_L two_pos twist19).analyticAt (1 : ℂ)
  have h := hA.analyticOrderAt_deriv_add_one
  simp only [L_twist19_one_eq_zero, sub_zero] at h
  rw [← h, hA.deriv.analyticOrderAt_eq_zero.2 hderiv, zero_add]

/-- **Weak BSD for `M19` from `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`**: with `rank M19(ℚ) = 1`
(`finrank_point_twist19_eq_one`), the entire continuation and `L(M19, 1) = 0`, the only input left
is the nonvanishing of the derivative (numerically `1.7390246…`). -/
theorem weakBSD_M19_of_deriv_ne_zero
    (hderiv : deriv (ModularForm.L two_pos twist19) 1 ≠ 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD (M19⁄ℚ).toAffine := by
  refine TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank (M19⁄ℚ)
    exists_isContinuationOn_univ_M19 fun F U hF h₁ ↦ ?_
  have hev : F =ᶠ[nhds 1] ModularForm.L two_pos twist19 :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (continuation_M19_eq_L hF)
  rw [analyticOrderAt_congr hev, analyticOrderAt_L_twist19_eq_one hderiv,
    finrank_point_twist19_eq_one, Nat.cast_one]

end TauTrack.TwistFamily
