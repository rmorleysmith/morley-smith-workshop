import TauTrack.ShimuraKohnen.CohenEisenstein
import TauCeti.NumberTheory.Bernoulli.Values
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# The Shimura lift of the Eisenstein line is a modular form (stage 3, Eisenstein half)

For a coefficient function `c` in the plus space that is an eigenvector of every `T(p²)` with
`c(0) ≠ 0` (the Eisenstein line: Cohen's `H_{k−½}`, the plus form of `E_{k,1}`), the Shimura lift of
every fundamental class `t·□` is the `q`-expansion of a level-one modular form of weight
`2k − 2`:

* **`shimura_eisenstein_modular`**: there is `F ∈ M_{2k−2}(SL₂(ℤ))` with
  `a_F(n) = A_t(n) = Σ_{d ∣ n} (−t/d)d^{k−2}c(tn²/d²)` for every `n ≥ 1`, namely
  `F = c(t)·(−B_{2k−2}/(2(2k − 2)))·E_{2k−2}` with Mathlib's normalised Eisenstein series
  `EisensteinSeries.E` and its expansion `E_qExpansion_coeff`.

The proof joins `CohenEisenstein.shimuraLift_of_coeff_zero` (`A_t = c(t)σ_{2k−3}`, from the
constant term and the Euler product) with Mathlib's `q`-expansion of `E_{2k−2}`; TauCeti's
`bernoulli_two_mul_ne_zero` makes the normalising constant invertible. This is the Eisenstein half
of the weight-`2k − 2` modularity of the Shimura lift; the cusp half is the theta lift of
`ThetaKernel.lean`. `sigmaC_natCast` matches the corpus's `σ_ν` with Mathlib's `σ`.

Classical: Shimura (1973), Cohen (1975), Kohnen (1980) `[memory]`. No novelty is claimed.
-/

open ArithmeticFunction ModularForm EisensteinSeries ModularFormClass UpperHalfPlane
open scoped MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-- The corpus's `σ_ν` at a natural exponent is Mathlib's `σ`. -/
theorem sigmaC_natCast (j n : ℕ) : sigmaC (j : ℂ) n = (sigma j n : ℂ) := by
  rw [sigmaC_apply, sigma_apply]
  push_cast
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Complex.cpow_natCast]

/-- **The Shimura lift of the Eisenstein line is a level-one modular form of weight `2k − 2`.** -/
theorem shimura_eisenstein_modular {k : ℕ} (hk : 3 ≤ k) {c : ℤ → ℂ} (hc : DiscSupported c)
    (h0 : c 0 ≠ 0) {lam : ℕ → ℂ} (hlam : ∀ p : ℕ, p.Prime → kohnenT k p c = lam p • c)
    {t : ℤ} (ht : PlusFundamental t) :
    ∃ F : ModularForm 𝒮ℒ ((2 * k - 2 : ℕ) : ℤ),
      ∀ n : ℕ, 0 < n → (qExpansion 1 F).coeff n = shimuraLift k c t n := by
  have hK3 : 3 ≤ 2 * k - 2 := by omega
  have hKe : Even (2 * k - 2) := ⟨k - 1, by omega⟩
  set β : ℂ := -(2 * ((2 * k - 2 : ℕ) : ℂ) / (bernoulli (2 * k - 2) : ℂ))
  have hβ : β ≠ 0 := by
    have hb : (bernoulli (2 * k - 2) : ℂ) ≠ 0 := by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega]
      exact_mod_cast TauCeti.bernoulli_two_mul_ne_zero (k - 1)
    have hK : ((2 * k - 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k - 2 ≠ 0 by omega)
    simp only [β, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero two_ne_zero hK) hb
  refine ⟨(c t / β) • E hK3, fun n hn ↦ ?_⟩
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul,
    E_qExpansion_coeff hK3 hKe, ite_eq_right hn.ne',
    shimuraLift_of_coeff_zero (by omega) hc h0 hlam ht,
    show 2 * k - 3 = 2 * k - 2 - 1 by omega, sigmaC_natCast, smul_eq_mul]
  field_simp
  simp only [β]
  ring

end TauTrack.ShimuraKohnen
