/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CentralValue32.TwistFrickeLevel
public import TauTrack.S56.EulerCoeffBad
public import TauTrack.BSDBridge.LSeriesBridge
public import TauTrack.BSDLadder.NewformHalfDiff
public import TauTrack.Zeta12.Twists

/-!
# The `L`-function of a twist by `χ₋₈` of a curve of prime conductor

Let `f = (θ_a − θ_b)/2` be the newform of a `HalfDiffData N` (prime level `N ≥ 5`, `a_N = 1`), and
`M` a Weierstrass curve over `ℚ` with `aₙ(M) = χ₋₈(n) aₙ(f)`. This file proves, for every such
pair:

* `exists_isContinuationOn_univ_of_twist`, `continuation_eq_L_of_twist`: `L(M, s)` is entire and
  every continuation agrees with `L(f ⊗ χ₋₈, s)`.
* `halfDiff_cusp_frickeGL_smul`: `f(−1/(Nz)) = −N z² f(z)` (the Fricke sign `−1` of
  `HalfDiffData.frickeSign_newform`, read pointwise).
* `L_twistForm_halfDiff_one_eq_zero`: **if `χ₋₈(−N) = −1`, i.e. `N ≡ 1, 3 (mod 8)`, then
  `L(f ⊗ χ₋₈, 1) = 0`**: the root number of the twist is `w(f) χ₋₈(−N) = −1` (Birch's twisting
  lemma, `FrickeLevel.L_twistForm_one_eq_zero`).
* `continuation_one_eq_zero_of_twist`, `weakBSD_of_twist`: `L(M, 1) = 0`, and **weak BSD for `M`
  from `rank M(ℚ) = 1` and `L′(f ⊗ χ₋₈, 1) ≠ 0`**.

The coefficient identity itself is `LFunction_eq_chi8_mul_of_traces`: for integral equations `E`
(bad only at `N`) and `M` (bad only at `2` and `N`), with `N ∥ Δ` to a power below `12`, the traces
`a_p(M) = χ₋₈(p) a_p(E)` at the odd primes and `a_{2^k}(M) = 0` give `aₙ(M) = χ₋₈(n) aₙ(E)` for
every `n` (multiplicativity, the Hecke recurrence at the good primes, `a(N^e) = a_N^e` at `N`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup
  Matrix.SpecialLinearGroup ArithmeticFunction
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.BSDLadder (HalfDiffData)
open scoped MatrixGroups

namespace TauTrack.TwistFamily

/-! ### The character `χ₋₈` -/

/-- `−8` is a fundamental discriminant. -/
theorem hD8 : Int.IsFundamentalDiscr (-8) := isPrimeDiscriminant_neg_eight.isFundamentalDiscr

instance neZero_natAbs_neg_eight : NeZero (-8 : ℤ).natAbs := ⟨by decide⟩

/-- The character `χ₋₈`, with integer values. -/
noncomputable abbrev chi8 : DirichletCharacter ℤ (-8 : ℤ).natAbs :=
  fundamentalDiscriminantChar (-8) hD8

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

/-- The twist of the trace by `χ₋₈` through TauCeti's twist by a root of `X² + 2`: if over `𝔽_p`
the reduction of `M` is a change of variables of the twist of the reduction of `E`, then
`a_p(M) = χ₋₈(p) a_p(E)`. -/
theorem frobeniusTrace_eq_chi8_mul_of_smul (E M : WeierstrassCurve ℤ) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (C : VariableChange (ZMod p))
    (hC : (E.map (Int.castRingHom (ZMod p))).quadraticTwistOf 0 2 =
      C • M.map (Int.castRingHom (ZMod p))) :
    (M.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chi8 (p : ZMod (-8 : ℤ).natAbs) * (E.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  rw [← variableChange_frobeniusTrace _ C, ← hC,
    frobeniusTrace_quadraticTwistOf _ (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2),
    chi8_prime_eq_legendreSym hp2, legendreSym]
  congr 2
  push_cast
  ring

/-! ### The coefficients -/

/-- **The coefficients of a twist by `χ₋₈`.** -/
theorem LFunction_eq_chi8_mul_of_traces (E M : WeierstrassCurve ℤ) {N : ℕ} [Fact N.Prime]
    (hN2 : N ≠ 2)
    (hE : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ N → ¬ (p : ℤ) ∣ E.Δ)
    (hM : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ N → ¬ (p : ℤ) ∣ M.Δ)
    (hEN : (N : ℤ) ∣ E.Δ) (hEN12 : ¬ (N : ℤ) ^ 12 ∣ E.Δ)
    (hMN : (N : ℤ) ∣ M.Δ) (hMN12 : ¬ (N : ℤ) ^ 12 ∣ M.Δ)
    (htr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (M.map (Int.castRingHom (ZMod p))).frobeniusTrace =
        chi8 (p : ZMod (-8 : ℤ).natAbs) * (E.map (Int.castRingHom (ZMod p))).frobeniusTrace)
    (h2 : ∀ e : ℕ, (M⁄ℚ).LFunction (2 ^ (e + 1)) = 0) (n : ℕ) :
    (M⁄ℚ).LFunction n = chi8 (n : ZMod (-8 : ℤ).natAbs) * (E⁄ℚ).LFunction n := by
  have key : (M⁄ℚ).LFunction = chi8AF.pmul (E⁄ℚ).LFunction := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (M⁄ℚ).isMultiplicative_LFunction _
      (isMultiplicative_chi8AF.pmul (E⁄ℚ).isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [pmul_apply, chi8AF_apply (pow_ne_zero i hp.ne_zero), Nat.cast_pow,
      map_pow chi8 (p : ZMod (-8 : ℤ).natAbs) i]
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero => simp [(E⁄ℚ).isMultiplicative_LFunction.map_one]
      | succ e =>
        have h0 : chi8 ((2 : ℕ) : ZMod (-8 : ℤ).natAbs) = 0 := by rw [chi8_natCast]; norm_num
        rw [h2 e, h0, zero_pow (Nat.succ_ne_zero e), zero_mul]
    by_cases hpN : p = N
    · subst hpN
      rw [LFunction_baseChange_prime_pow_of_dvd M p hMN hMN12 i,
        LFunction_baseChange_prime_pow_of_dvd E p hEN hEN12 i, htr p hp2, mul_pow]
    · have hM' := hM p hp hp2 hpN
      have hE' := hE p hp hp2 hpN
      have hc2 := chi8_sq_of_odd (hp.eq_two_or_odd.resolve_left hp2)
      induction i using Nat.twoStepInduction with
      | zero => simp [(E⁄ℚ).isMultiplicative_LFunction.map_one]
      | one =>
        simp only [pow_one]
        rw [LFunction_baseChange_prime M p hM', LFunction_baseChange_prime E p hE', htr p hp2]
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two M p hM' e, ih0, ih1,
          LFunction_baseChange_prime_pow_add_two E p hE' e, htr p hp2]
        set c : ℤ := chi8 (p : ZMod (-8 : ℤ).natAbs)
        linear_combination ((E⁄ℚ).LFunction (p ^ e) * (p : ℤ) * c ^ e) * hc2
  rw [key, pmul_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chi8AF_apply hn]

/-! ### The twisted newform -/

section HalfDiff

variable {N : ℕ} [NeZero N] (D : HalfDiffData N)

/-- **The Fricke relation of a half-difference newform**: `f(−1/(Nz)) = −N z² f(z)`. -/
theorem halfDiff_cusp_frickeGL_smul (z : ℍ) :
    D.cusp (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * D.cusp z := by
  have h := D.newform.normalizedFrickeOperatorCusp_eq_frickeSign_smul D.newform_χ
  rw [D.frickeSign_newform] at h
  have hz := DFunLike.congr_fun h z
  rw [coe_normalizedFrickeOperatorCusp] at hz
  have hdet : (0 : ℝ) < ((frickeGL ℝ N).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ N) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ N) z = (N : ℂ) * z := by
    simp [denom]
  have hnorm : atkinLehnerNormalizer N 2 = 1 := by simp [atkinLehnerNormalizer_def]
  have hz0 : (z : ℂ) ≠ 0 := ne_zero z
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Pi.smul_apply, hnorm, one_smul, ModularForm.slash_apply, hσ, hden, val_det_frickeGL]
    at hz
  simp only [ContinuousAlgEquiv.refl_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    D.coe_newform] at hz
  push_cast at hz
  rw [abs_of_nonneg (by positivity)] at hz
  field_simp at hz
  apply mul_right_cancel₀ hN0
  linear_combination hz

/-- `f ⊗ χ₋₈ ∈ S₂(Γ₁(N · 8²))`. -/
noncomputable abbrev twistEight : CuspForm ((Gamma1 (N * (-8 : ℤ).natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  TauTrack.CentralValue32.FrickeLevel.twistForm D.cusp (chiD hD8)

theorem qExpansion_twistEight_coeff (n : ℕ) :
    (qExpansion 1 (twistEight D)).coeff n =
      ((chi8 (n : ZMod (-8 : ℤ).natAbs) : ℤ) : ℂ) * (qExpansion 1 D.cusp).coeff n := by
  rw [TauTrack.CentralValue32.FrickeLevel.qExpansion_twistForm_coeff, chiD,
    fundamentalDiscriminantCharCast_apply]

/-- **The root number of `f ⊗ χ₋₈` is `−1` when `χ₋₈(−N) = −1`**: `L(f ⊗ χ₋₈, 1) = 0`. -/
theorem L_twistEight_one_eq_zero (hcop : Nat.Coprime N (-8 : ℤ).natAbs)
    (hχ : chi8 (-(N : ZMod (-8 : ℤ).natAbs)) = -1) :
    ModularForm.L two_pos (twistEight D) 1 = 0 := by
  refine TauTrack.CentralValue32.FrickeLevel.L_twistForm_one_eq_zero D.cusp (c₀ := -(N : ℂ))
    (halfDiff_cusp_frickeGL_smul D) (isPrimitive_fundamentalDiscriminantCharCast hD8)
    (fundamentalDiscriminantCharCast_isQuadratic hD8) hcop ?_
  rw [chiD, fundamentalDiscriminantCharCast_apply, hχ]
  push_cast
  ring

/-- `ord_{s=1} L(f ⊗ χ₋₈, s) = 1` from `L(f ⊗ χ₋₈, 1) = 0` and `L′(f ⊗ χ₋₈, 1) ≠ 0`. -/
theorem analyticOrderAt_L_twistEight_eq_one (h1 : ModularForm.L two_pos (twistEight D) 1 = 0)
    (hderiv : deriv (ModularForm.L two_pos (twistEight D)) 1 ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos (twistEight D)) 1 = 1 := by
  have hA := (CuspForm.differentiable_L two_pos (twistEight D)).analyticAt (1 : ℂ)
  have h := hA.analyticOrderAt_deriv_add_one
  simp only [h1, sub_zero] at h
  rw [← h, hA.deriv.analyticOrderAt_eq_zero.2 hderiv, zero_add]

/-! ### A curve whose coefficients are those of `f ⊗ χ₋₈` -/

variable {M : WeierstrassCurve ℚ}
  (hM : ∀ n : ℕ, (M.LFunction n : ℂ) = (qExpansion 1 (twistEight D)).coeff n)
include hM

/-- **`L(M, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ_of_twist :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ M.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff (twistEight D)
  rw [strictWidthInfty_Gamma1] at h
  have ha : (fun m ↦ (qExpansion 1 (twistEight D)).coeff m) = ((↑) ∘ M.LFunction : ℕ → ℂ) := by
    funext m
    exact (hM m).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **Every continuation of `L(M, s)` agrees with `L(f ⊗ χ₋₈, s)` on its domain.** -/
theorem continuation_eq_L_of_twist {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ M.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos (twistEight D)) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos (twistEight D)) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos (twistEight D) (s := s)
    (by norm_num; linarith)
  rw [strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos (twistEight D) s =
      LSeries (fun m ↦ (qExpansion 1 (twistEight D)).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact (hM m).symm

/-- **`L(M, 1) = 0`** when `χ₋₈(−N) = −1`. -/
theorem continuation_one_eq_zero_of_twist (hcop : Nat.Coprime N (-8 : ℤ).natAbs)
    (hχ : chi8 (-(N : ZMod (-8 : ℤ).natAbs)) = -1) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ M.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 := by
  rw [continuation_eq_L_of_twist D hM hF h₁, L_twistEight_one_eq_zero D hcop hχ]

/-- `ord_{s=1} L(M, s) ≥ 1`. -/
theorem analyticOrderAt_ne_zero_of_twist (hcop : Nat.Coprime N (-8 : ℤ).natAbs)
    (hχ : chi8 (-(N : ZMod (-8 : ℤ).natAbs)) = -1) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ M.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 ≠ 0 := by
  rw [Ne, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, not_not]
  exact continuation_one_eq_zero_of_twist D hM hcop hχ hF h₁

/-- **Weak BSD for `M`** from `rank M(ℚ) = 1` and `L′(f ⊗ χ₋₈, 1) ≠ 0`, when `χ₋₈(−N) = −1`. -/
theorem weakBSD_of_twist (hcop : Nat.Coprime N (-8 : ℤ).natAbs)
    (hχ : chi8 (-(N : ZMod (-8 : ℤ).natAbs)) = -1)
    (hrank : Module.finrank ℤ M.toAffine.Point = 1)
    (hderiv : deriv (ModularForm.L two_pos (twistEight D)) 1 ≠ 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD M.toAffine := by
  refine TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank M
    (exists_isContinuationOn_univ_of_twist D hM) fun F U hF h₁ ↦ ?_
  have hev : F =ᶠ[nhds 1] ModularForm.L two_pos (twistEight D) :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (continuation_eq_L_of_twist D hM hF)
  rw [analyticOrderAt_congr hev,
    analyticOrderAt_L_twistEight_eq_one D (L_twistEight_one_eq_zero D hcop hχ) hderiv, hrank,
    Nat.cast_one]

end HalfDiff

end TauTrack.TwistFamily
