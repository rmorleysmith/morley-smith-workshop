module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Parseval for absolutely convergent Fourier series on `[0, 1]`

For `c : ℕ → ℂ` with `∑ |cₙ| < ∞` and `g(x) = ∑ cₙ e^{2πinx}`,

`∫₀¹ |g(x)|² dx = ∑ |cₙ|²`   (`integral_norm_sq_tsum_fourier`).

Proof: expand `g ḡ` as a double series, exchange sum and integral (the double series of norms is
`(∑ |cₙ|)²`), and use `∫₀¹ e^{2πi(m−n)x} dx = δ_{mn}` (`integral_fourierChar_mul_conj`).
Applied to a `q`-expansion at height `y` it gives `∫₀¹ |f(x + iy)|² dx = ∑ |aₙ|² e^{−4πny}`, the
inner integral of the Rankin–Selberg method.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, step 5).
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped ComplexConjugate Real ENNReal

namespace TauTrack.RankinSelberg

/-- `e_n(x) = e^{2πinx}`. -/
noncomputable def fourierChar (n : ℕ) (x : ℝ) : ℂ := cexp (2 * π * I * n * x)

theorem norm_fourierChar (n : ℕ) (x : ℝ) : ‖fourierChar n x‖ = 1 := by
  rw [fourierChar, norm_exp]
  simp

theorem continuous_fourierChar (n : ℕ) : Continuous (fourierChar n) := by
  unfold fourierChar
  fun_prop

theorem fourierChar_mul_conj (m n : ℕ) (x : ℝ) :
    fourierChar m x * conj (fourierChar n x) = cexp (2 * π * I * ((m : ℂ) - n) * x) := by
  rw [fourierChar, fourierChar, ← exp_conj, ← exp_add]
  congr 1
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, map_natCast]
  ring

/-- **Orthogonality**: `∫₀¹ e_m ē_n = δ_{mn}`. -/
theorem integral_fourierChar_mul_conj (m n : ℕ) :
    ∫ x in Ioc (0 : ℝ) 1, fourierChar m x * conj (fourierChar n x) =
      if m = n then 1 else 0 := by
  simp_rw [fourierChar_mul_conj]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h
  · subst h
    simp
  · have hc : (2 * π * I * ((m : ℂ) - n)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact sub_ne_zero.mpr (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * ((m : ℂ) - n) * ((1 : ℝ) : ℂ)) = 1 := by
      have : (2 * π * I * ((m : ℂ) - n) * ((1 : ℝ) : ℂ)) = ((m - n : ℤ) : ℂ) * (2 * π * I) := by
        push_cast
        ring
      rw [this, exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

theorem summable_norm_mul_fourierChar {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖) (x : ℝ) :
    Summable fun n ↦ ‖c n * fourierChar n x‖ := by
  simpa [norm_mul, norm_fourierChar] using hc

/-- `∫₀¹ g ḡ = ∑ cₙ c̄ₙ` for an absolutely convergent Fourier series `g = ∑ cₙ eₙ`. -/
theorem integral_tsum_fourier_mul_conj {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖) :
    ∫ x in Ioc (0 : ℝ) 1, (∑' n, c n * fourierChar n x) * conj (∑' n, c n * fourierChar n x) =
      ∑' n, c n * conj (c n) := by
  set F : ℕ × ℕ → ℝ → ℂ := fun p x ↦
    (c p.1 * fourierChar p.1 x) * conj (c p.2 * fourierChar p.2 x) with hF
  have hpt : ∀ x : ℝ, (∑' n, c n * fourierChar n x) * conj (∑' n, c n * fourierChar n x) =
      ∑' p, F p x := by
    intro x
    rw [Complex.conj_tsum]
    exact tsum_mul_tsum_of_summable_norm (summable_norm_mul_fourierChar hc x)
      (by simpa using summable_norm_mul_fourierChar hc x)
  simp_rw [hpt]
  have hmeas : ∀ p, AEStronglyMeasurable (F p) (volume.restrict (Ioc (0 : ℝ) 1)) := fun p ↦
    (((continuous_const.mul (continuous_fourierChar _)).mul
      (Complex.continuous_conj.comp (continuous_const.mul (continuous_fourierChar _))))).aestronglyMeasurable
  have hnorm : ∀ p x, ‖F p x‖ₑ = ‖c p.1‖ₑ * ‖c p.2‖ₑ := by
    intro p x
    simp only [hF, enorm_mul, RCLike.enorm_conj]
    rw [show ‖fourierChar p.1 x‖ₑ = 1 by
        rw [← ofReal_norm, norm_fourierChar, ENNReal.ofReal_one],
      show ‖fourierChar p.2 x‖ₑ = 1 by
        rw [← ofReal_norm, norm_fourierChar, ENNReal.ofReal_one], mul_one, mul_one]
  have hfin : ∑' p : ℕ × ℕ, ∫⁻ x in Ioc (0 : ℝ) 1, ‖F p x‖ₑ ≠ ∞ := by
    simp only [hnorm, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [tsum_prod (f := fun a b ↦ ‖c a‖ₑ * ‖c b‖ₑ)]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    have h : ∑' n, ‖c n‖ₑ = ENNReal.ofReal (∑' n, ‖c n‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc]
      simp [ofReal_norm]
    rw [h]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [integral_tsum hmeas hfin]
  have hint : ∀ p : ℕ × ℕ, ∫ x in Ioc (0 : ℝ) 1, F p x =
      if p.1 = p.2 then c p.1 * conj (c p.1) else 0 := by
    intro p
    have : ∀ x, F p x = (c p.1 * conj (c p.2)) * (fourierChar p.1 x * conj (fourierChar p.2 x)) := by
      intro x
      simp only [hF, map_mul]
      ring
    simp_rw [this]
    rw [integral_const_mul, integral_fourierChar_mul_conj]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  simp_rw [hint]
  rw [← (Function.Injective.tsum_eq (g := fun n : ℕ ↦ (n, n))
    (fun a b h ↦ (Prod.mk.inj h).1) ?_)]
  · simp
  · intro p hp
    by_cases h : p.1 = p.2
    · exact ⟨p.1, by rw [Prod.ext_iff]; exact ⟨rfl, h⟩⟩
    · simp [h] at hp

/-- **Parseval**: `∫₀¹ |∑ cₙ e^{2πinx}|² dx = ∑ |cₙ|²` for `∑ |cₙ| < ∞`. -/
theorem integral_norm_sq_tsum_fourier {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖) :
    ∫ x in Ioc (0 : ℝ) 1, ‖∑' n, c n * fourierChar n x‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_tsum]
  have h1 : ∀ x : ℝ, ((‖∑' n, c n * fourierChar n x‖ ^ 2 : ℝ) : ℂ) =
      (∑' n, c n * fourierChar n x) * conj (∑' n, c n * fourierChar n x) := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ∀ n, ((‖c n‖ ^ 2 : ℝ) : ℂ) = c n * conj (c n) := by
    intro n
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, h2]
  exact integral_tsum_fourier_mul_conj hc

end TauTrack.RankinSelberg
