module

public import TauTrack.S56.RungEuler
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic

/-!
# The Euler product of the rungs at `i`

With `rungCoeff j n = c_j(n) = rung4 j n / 2` (the multiplicative function `rungFun j` of
`RungEuler.lean`, as complex numbers):

* `rung_eulerProduct`: **for every `j`**, wherever the Dirichlet series `Σ c_j(n)·n^{−s}` converges
  absolutely, it is the product over the primes of the local series `Σ_e c_j(pᵉ)·p^{−es}`. This is
  Mathlib's `EulerProduct.eulerProduct_hasProd` applied to `rungFun_isMultiplicative`; the local
  series are determined by `rungFun_split_pow`, `rungFun_inert_even`, `rungFun_inert_odd`,
  `rungFun_two_pow` (`RungEuler.lean`).
* `eulerProduct_of_hasSum`: if `Σ rung4 j n · n^{−s}` has sum `2a`, then `a` is that Euler product.
  With `hasSum_L_rung4_two`, `hasSum_L_rung4_four` (`RungForms.lean`) this makes
  `L(η(4z)⁶, s)` and `L(η(4z)¹⁴/η(8z)⁴, s)` Euler products; the one-line corollaries are not in
  this file, because a module importing both `RungForms` and this file makes `lake` abort (its
  replayed import warnings overflow its stack); they are checked with `lake env lean`.

Absolute convergence is a hypothesis of `rung_eulerProduct`; `rungCoeff_summable` supplies it for
every `j` on the crude half-plane `Re s > j/2 + 3` (from `|α|ʲ = n^{j/2}` and at most `(2n + 1)²`
points; the true half-plane is `Re s > j/2 + 1`), giving `rung_eulerProduct_of_re` from the lattice
alone. The closed form of the local factor, `1/(1 − c_j(p)p^{−s} + χ₄(p)^{j+1}p^{j−2s})`, is
derived from the recurrences in `RungBell.lean` (`bell_rungFun`, `rungFun_eq_eulerProduct`).
S56 stage 4(d).
-/

@[expose] public section

open Complex

namespace TauTrack.S56

/-- `c_j(n) = rung4 j n / 2`, as a complex number. -/
noncomputable def rungCoeff (j n : ℕ) : ℂ := ((rungFun j n : ℤ) : ℂ)

theorem term_rungCoeff (j : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (rungCoeff j) s n = 2⁻¹ * (((rung4 j n : ℤ) : ℂ) / (n : ℂ) ^ s) := by
  rw [← two_mul_rungFun]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, ArithmeticFunction.map_zero]
    simp
  · rw [LSeries.term_of_ne_zero hn, rungCoeff]
    push_cast
    ring

theorem term_rungCoeff_one (j : ℕ) (s : ℂ) : LSeries.term (rungCoeff j) s 1 = 1 := by
  rw [LSeries.term_of_ne_zero one_ne_zero, rungCoeff, (rungFun_isMultiplicative j).1]
  simp

theorem term_rungCoeff_mul (j : ℕ) (s : ℂ) {m n : ℕ} (h : m.Coprime n) :
    LSeries.term (rungCoeff j) s (m * n) =
      LSeries.term (rungCoeff j) s m * LSeries.term (rungCoeff j) s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn, rungCoeff, rungCoeff, rungCoeff,
    (rungFun_isMultiplicative j).2 h, Nat.cast_mul, natCast_mul_cpow]
  push_cast
  rw [mul_div_mul_comm]

/-- **The Euler product of every rung at `i`**, where its Dirichlet series converges absolutely. -/
theorem rung_eulerProduct (j : ℕ) {s : ℂ} (hs : LSeriesSummable (rungCoeff j) s) :
    HasProd (fun p : Nat.Primes ↦ ∑' e, LSeries.term (rungCoeff j) s (p ^ e))
      (LSeries (rungCoeff j) s) :=
  EulerProduct.eulerProduct_hasProd (term_rungCoeff_one j s) (term_rungCoeff_mul j s)
    hs.norm (LSeries.term_zero _ _)

theorem lseriesHasSum_of_hasSum (j : ℕ) {s a : ℂ}
    (h : HasSum (fun n : ℕ ↦ ((rung4 j n : ℤ) : ℂ) / (n : ℂ) ^ s) (2 * a)) :
    LSeriesHasSum (rungCoeff j) s a := by
  have h' := h.mul_left (2⁻¹ : ℂ)
  rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at h'
  have e : LSeries.term (rungCoeff j) s =
      fun n : ℕ ↦ 2⁻¹ * (((rung4 j n : ℤ) : ℂ) / (n : ℂ) ^ s) := funext (term_rungCoeff j s)
  show HasSum (LSeries.term (rungCoeff j) s) a
  rw [e]
  exact h'

theorem eulerProduct_of_hasSum (j : ℕ) {s a : ℂ}
    (h : HasSum (fun n : ℕ ↦ ((rung4 j n : ℤ) : ℂ) / (n : ℂ) ^ s) (2 * a)) :
    HasProd (fun p : Nat.Primes ↦ ∑' e, LSeries.term (rungCoeff j) s (p ^ e)) a := by
  have h1 := lseriesHasSum_of_hasSum j h
  have h2 := rung_eulerProduct j h1.LSeriesSummable
  rwa [h1.LSeries_eq] at h2

/-! ### Absolute convergence from the lattice, for every `j` -/

local notation "ℤ[i]" => GaussianInt

theorem card_fib_le (n : ℕ) : (fib (n : ℤ)).card ≤ (2 * n + 1) ^ 2 := by
  have hsub : fib (n : ℤ) ⊆ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := by
    rintro ⟨A, B⟩ hv
    rw [fib, Set.Finite.mem_toFinset] at hv
    have h1 : A ^ 2 + 4 * B ^ 2 = (n : ℤ) := hv.1
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg (B - 1), sq_nonneg (B + 1),
        sq_nonneg A, sq_nonneg B]
  have hc : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  calc (fib (n : ℤ)).card ≤ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).card :=
        Finset.card_le_card hsub
    _ = (2 * n + 1) ^ 2 := by rw [Finset.card_product, hc, sq]

/-- `|c_j(n)| ≤ (number of points)·n^{j/2}`, with the crude count `(2n + 1)²`. -/
theorem norm_rungCoeff_le (j n : ℕ) :
    ‖rungCoeff j n‖ ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt n ^ j := by
  have h0 : rungCoeff j n = GaussianInt.toComplex (cG j (n : ℤ)) := by
    conv_rhs => rw [cG_eq_cast j n]
    exact (map_intCast GaussianInt.toComplex _).symm
  have hpt : ∀ v ∈ fib (n : ℤ), ‖GaussianInt.toComplex (toG v) ^ j‖ = Real.sqrt n ^ j := by
    intro v hv
    obtain ⟨hn, -⟩ := mem_fib.mp hv
    have h1 : (toG v).norm = (n : ℤ) := by
      apply intCast_inj'
      rw [Zsqrtd.norm_eq_mul_conj, hn]
    have h2 := GaussianInt.intCast_real_norm (toG v)
    rw [h1] at h2
    rw [norm_pow, Complex.norm_def, ← h2]
    norm_cast
  rw [h0, cG, map_sum]
  simp only [map_pow]
  calc ‖∑ v ∈ fib (n : ℤ), GaussianInt.toComplex (toG v) ^ j‖
      ≤ ∑ v ∈ fib (n : ℤ), ‖GaussianInt.toComplex (toG v) ^ j‖ := norm_sum_le _ _
    _ = (fib (n : ℤ)).card * Real.sqrt n ^ j := by
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt n ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.sqrt_nonneg _) j)
        exact_mod_cast card_fib_le n

/-- **Absolute convergence on `Re s > j/2 + 3`** (a crude half-plane, from the count
`(2n + 1)²` of the points; the true one is `Re s > j/2 + 1`). -/
theorem rungCoeff_summable (j : ℕ) {s : ℂ} (hs : (j : ℝ) / 2 + 3 < s.re) :
    LSeriesSummable (rungCoeff j) s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨9, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := norm_rungCoeff_le j n
  have e1 : Real.sqrt n ^ j = (n : ℝ) ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  have e2 : (n : ℝ) ^ ((j : ℝ) / 2 + 3 - 1) = (n : ℝ) ^ 2 * (n : ℝ) ^ ((j : ℝ) / 2) := by
    rw [show (j : ℝ) / 2 + 3 - 1 = 2 + (j : ℝ) / 2 by ring, Real.rpow_add hn0, Real.rpow_two]
  rw [e2]
  rw [e1] at h
  have hc : ((2 * n + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hr : (0 : ℝ) ≤ (n : ℝ) ^ ((j : ℝ) / 2) := Real.rpow_nonneg hn0.le _
  calc ‖rungCoeff j n‖ ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((j : ℝ) / 2) := h
    _ ≤ 9 * (n : ℝ) ^ 2 * (n : ℝ) ^ ((j : ℝ) / 2) := mul_le_mul_of_nonneg_right hc hr
    _ = 9 * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((j : ℝ) / 2)) := by ring

/-- **The Euler product of every rung at `i`, from the lattice alone**, on `Re s > j/2 + 3`. -/
theorem rung_eulerProduct_of_re (j : ℕ) {s : ℂ} (hs : (j : ℝ) / 2 + 3 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' e, LSeries.term (rungCoeff j) s (p ^ e))
      (LSeries (rungCoeff j) s) :=
  rung_eulerProduct j (rungCoeff_summable j hs)

end TauTrack.S56
