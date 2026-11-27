import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The distribution relation of Siegel functions, in the vertical direction

TauCeti's `siegelFunction r τ` is the Siegel function
`g_r(τ) = −e^{πiB₂(r₁)τ}·e^{πi r₂(r₁ − 1)}·(1 − w)·∏_{n ≥ 1}(1 − qⁿw)(1 − qⁿw⁻¹)`,
`q = e^{2πiτ}`, `w = e^{2πi(r₁τ + r₂)}`. The Siegel functions `g_s` with `N·s ≡ r` are the modular
analogue of the numbers `1 − ζ` with `ζ^N = η`, and their product is again a Siegel function
(Kubert–Lang, *Modular Units*, ch. 2). This file proves the half of that relation in which the
second coordinate is divided.

* `prod_one_sub_pow_mul`: `∏_{b<N}(1 − ζᵇy) = 1 − y^N` for a primitive `N`-th root of unity `ζ`.
* `prod_tprod_one_sub_pow_mul`: `∏_{b<N} ∏_{n≥1}(1 − qⁿζᵇv) = ∏_{n≥1}(1 − q^{Nn}v^N)`.
* `siegelFunction_prod_vertical`: **`∏_{b<N} g_{(r₁, (r₂+b)/N)}(τ) = c·g_{(r₁, r₂)}(Nτ)`**, with
  the constant `c = (−1)^{N+1}·e^{πi(r₁ − 1)(N − 1)/2}`.

The other half (dividing the first coordinate, which brings `Nτ` back to `τ`) is the next
sub-step, 7(c)(ii) (`docs/S52-PROGRESS.md`). S52 step 7(c)(i).
-/

open Complex Polynomial
open scoped Real

namespace TauTrack.S52

open TauCeti.ModularForm

/-- `∏_{b<N}(1 − ζᵇy) = 1 − y^N` for a primitive `N`-th root of unity `ζ`. -/
theorem prod_one_sub_pow_mul {R : Type*} [CommRing R] [IsDomain R] {ζ : R} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (y : R) :
    ∏ b ∈ Finset.range N, (1 - ζ ^ b * y) = 1 - y ^ N := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hN (rfl : y ^ N = y ^ N))
  simpa [Polynomial.eval_prod] using h.symm

/-- `∏_{b<N} ∏_{n≥1}(1 − qⁿζᵇv) = ∏_{n≥1}(1 − q^{Nn}v^N)`. -/
theorem prod_tprod_one_sub_pow_mul {q : ℂ} (hq : ‖q‖ < 1) {ζ : ℂ} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (v : ℂ) :
    ∏ b ∈ Finset.range N, ∏' n : ℕ, (1 - q ^ (n + 1) * (ζ ^ b * v)) =
      ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * v ^ N) := by
  rw [← Multipliable.tprod_finsetProd fun b _ ↦ TauCeti.multipliable_one_sub_pow_mul hq _]
  refine tprod_congr fun n ↦ ?_
  have h := prod_one_sub_pow_mul hζ hN (q ^ (n + 1) * v)
  have e : (q ^ (n + 1) * v) ^ N = (q ^ N) ^ (n + 1) * v ^ N := by ring
  rw [e] at h
  rw [← h]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  ring

theorem sum_range_natCast (N : ℕ) : ∑ b ∈ Finset.range N, (b : ℂ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The distribution relation in the vertical direction**:
`∏_{b<N} g_{(r₁, (r₂+b)/N)}(τ) = (−1)^{N+1}·e^{πi(r₁ − 1)(N − 1)/2}·g_{(r₁, r₂)}(Nτ)`. -/
theorem siegelFunction_prod_vertical (r₀ r₁ : ℝ) {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ b ∈ Finset.range N, siegelFunction ![r₀, (r₁ + b) / N] τ =
      (-1) ^ (N + 1) * cexp (π * I * (r₀ - 1) * ((N - 1) / 2)) *
        siegelFunction ![r₀, r₁] (N * τ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNτ : 0 < ((N : ℂ) * τ).im := by
    rw [Complex.mul_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hN) hτ
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hζ : IsPrimitiveRoot (cexp (2 * π * I / N)) N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hζ' : IsPrimitiveRoot (cexp (2 * π * I / N))⁻¹ N := hζ.inv
  -- the three exponentials of the member `b`, in terms of `ζᵇ`
  have hw : ∀ b : ℕ, cexp (2 * π * I * (r₀ * τ + (((r₁ + b) / N : ℝ) : ℂ))) =
      cexp (2 * π * I / N) ^ b * cexp (2 * π * I * (r₀ * τ + r₁ / N)) := by
    intro b
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hv : ∀ b : ℕ, cexp (-(2 * π * I * (r₀ * τ + (((r₁ + b) / N : ℝ) : ℂ)))) =
      (cexp (2 * π * I / N))⁻¹ ^ b * cexp (-(2 * π * I * (r₀ * τ + r₁ / N))) := by
    intro b
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hterm : ∀ b ∈ Finset.range N, siegelFunction ![r₀, (r₁ + b) / N] τ =
      -cexp (π * I * bernoulliFun 2 r₀ * τ) * cexp (π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1)) *
        (1 - cexp (2 * π * I / N) ^ b * cexp (2 * π * I * (r₀ * τ + r₁ / N))) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) *
            (cexp (2 * π * I / N) ^ b * cexp (2 * π * I * (r₀ * τ + r₁ / N))))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) *
            ((cexp (2 * π * I / N))⁻¹ ^ b * cexp (-(2 * π * I * (r₀ * τ + r₁ / N)))))) := by
    intro b _
    rw [siegelFunction_eq_mul_tprod_mul_tprod _ hτ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hw b, hv b]
  -- the pieces at `Nτ`
  have hQ : cexp (2 * π * I * (N * τ)) = cexp (2 * π * I * τ) ^ N := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have hW : cexp (2 * π * I * (r₀ * (N * τ) + r₁)) = cexp (2 * π * I * (r₀ * τ + r₁ / N)) ^ N := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    field_simp
  have hV : cexp (-(2 * π * I * (r₀ * (N * τ) + r₁))) =
      cexp (-(2 * π * I * (r₀ * τ + r₁ / N))) ^ N := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    field_simp
  have hE : ∏ _ ∈ Finset.range N, -cexp (π * I * bernoulliFun 2 r₀ * τ) =
      (-1) ^ N * cexp (π * I * bernoulliFun 2 r₀ * (N * τ)) := by
    rw [Finset.prod_const, Finset.card_range, neg_pow, ← Complex.exp_natCast_mul]
    congr 2
    ring
  have hP : ∏ b ∈ Finset.range N, cexp (π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1)) =
      cexp (π * I * (r₀ - 1) * ((N - 1) / 2)) * cexp (π * I * r₁ * (r₀ - 1)) := by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hs : ∑ b ∈ Finset.range N, π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1) =
        π * I * (r₀ - 1) / N * (N * r₁ + ∑ b ∈ Finset.range N, (b : ℂ)) := by
      have hb : ∀ b ∈ Finset.range N, π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1) =
          π * I * (r₀ - 1) / N * r₁ + π * I * (r₀ - 1) / N * (b : ℂ) := by
        intro b _
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        ← Finset.mul_sum, nsmul_eq_mul]
      ring
    rw [hs, sum_range_natCast]
    field_simp
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hE, hP, prod_one_sub_pow_mul hζ hN,
    prod_tprod_one_sub_pow_mul hq hζ hN, prod_tprod_one_sub_pow_mul hq hζ' hN,
    siegelFunction_eq_mul_tprod_mul_tprod _ hNτ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hQ, hW, hV, pow_succ]
  ring

end TauTrack.S52
