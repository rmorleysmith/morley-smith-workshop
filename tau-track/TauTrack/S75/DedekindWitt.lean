import TauTrack.S75.RieszWeil
import TauTrack.Hub.ArithmeticZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.NormCoeff
import Mathlib.Tactic

/-!
# The prime side of Dedekind's `ζ_K` is the Witt vector of `Spec 𝓞_K` (S75)

The explicit formula for the Dedekind zeta function `ζ_K` of a number field (TauCeti's first
Riesz formula, `S75/RieszWeil.lean`) has prime side the coefficients `Λ_K(n)` of
`−ζ_K'/ζ_K(s) = Σ_n Λ_K(n) n^{−s}`, TauCeti's `normCoeff K vonMangoldt`: the ideal von Mangoldt
function summed over the ideals of norm `n`. The Hub (`Hub/ArithmeticZeta.lean`) writes `ζ_K` as
the arithmetic zeta of the Witt family `x_p = Σ_{𝔭 ∣ p} V_{f_𝔭}[1]` (`numberFieldWitt`), whose
ghost components count points: `w_k(x_p) = #Spec(𝓞_K/p)_red(𝔽_{pᵏ}) = Σ_{𝔭 ∣ p, f_𝔭 ∣ k} f_𝔭`
(`ghost_numberField`). This file joins the two:

`Λ_K(pᵏ) = log p · w_k(x_p)`, and `Λ_K(n) = 0` off prime powers,

so the prime side of the explicit formula for `ζ_K` is read off the Witt vectors of `Spec 𝓞_K`,
exactly as for a cellular scheme (`S75/CellularExplicit.lean`, `wittVonMangoldt`).

The proof: an ideal of norm `pᵏ` with nonzero von Mangoldt weight is a power `𝔭ʲ` of one prime
`𝔭 ∣ p`, with `f_𝔭 j = k`; its weight is `log N𝔭 = f_𝔭 log p`. TauCeti counts these powers
(`normCoeff_vonMangoldtTransform_prime_pow`); the rest is matching the type of primes over `p`
with the Hub's finite set `primesOverFinset`.

## Main results

* `normCoeff_vonMangoldt_prime_pow_eq_sum`: **the point-count form**,
  `Λ_K(pᵏ) = log p · Σ_{𝔭 ∣ p, f_𝔭 ∣ k} f_𝔭`.
* `normCoeff_vonMangoldt_prime_pow`: **the Witt form**, `Λ_K(pᵏ) = log p · w_k(x_p)`.
* `normCoeff_vonMangoldt_eq_zero_of_not_isPrimePow`: `Λ_K(n) = 0` off prime powers.

Classical: Dedekind's prime decomposition `p𝓞_K = ∏ 𝔭^{e_𝔭}` with `N𝔭 = p^{f_𝔭}`, which makes
`−ζ_K'/ζ_K` a sum over the closed points of `Spec 𝓞_K`, weighted by their residue degrees; the
point counts of `Spec(𝓞_K/p)_red` over `𝔽_{pᵏ}` are the classical reading of the Euler factor
`∏_{𝔭 ∣ p} (1 − p^{−f_𝔭 s})⁻¹` as a local zeta function.
-/

namespace TauTrack.S75

open Ideal IsDedekindDomain
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- **The point-count form**: `Λ_K(pᵏ) = log p · Σ_{𝔭 ∣ p, f_𝔭 ∣ k} f_𝔭`, the logarithm of `p`
times the number of `𝔽_{pᵏ}`-points of `Spec(𝓞_K/p)_red`. -/
theorem normCoeff_vonMangoldt_prime_pow_eq_sum (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (hk : k ≠ 0) :
    TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt (p ^ k) =
      (Real.log p : ℂ) * ∑ 𝔭 ∈ (primesOverFinset (span {(p : ℤ)}) (𝓞 K)).filter
        (fun 𝔭 ↦ 𝔭.inertiaDeg ℤ ∣ k), (𝔭.inertiaDeg ℤ : ℂ) := by
  classical
  rw [← TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one,
    TauCeti.IdealArithmeticFunction.normCoeff_vonMangoldtTransform_prime_pow _
      (Nat.pos_of_ne_zero hk),
    Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_subtype (primesOverFinset (span {(p : ℤ)}) (𝓞 K))
      (p := (· ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
      (fun _ ↦ mem_primesOverFinset_iff (span_singleton_natCast_ne_bot hp.out.ne_zero) (𝓞 K))]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  split_ifs
  · rw [Pi.one_apply, one_mul, ← pow_inertiaDeg p P.val, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  · rfl

/-- **`Λ_K(pᵏ) = log p · w_k(Spec 𝓞_K at p)`**: the prime-power coefficients of `−ζ_K'/ζ_K` are
`log p` times the ghost components of the Hub's Witt vector `Σ_{𝔭 ∣ p} V_{f_𝔭}[1]`. -/
theorem normCoeff_vonMangoldt_prime_pow (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt (p ^ k) =
      (Real.log p : ℂ) *
        TauCeti.BigWitt.ghostPolynomial k (TauTrack.Hub.numberFieldWitt K p).coeff := by
  rw [normCoeff_vonMangoldt_prime_pow_eq_sum K p hk,
    TauTrack.Hub.ghost_numberField K hp.out hk, Finset.sum_filter]

/-- `Λ_K(n) = 0` when `n` is not a prime power. -/
theorem normCoeff_vonMangoldt_eq_zero_of_not_isPrimePow {n : ℕ} (hn : ¬ IsPrimePow n) :
    TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n = 0 := by
  rw [← TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one]
  exact TauCeti.IdealArithmeticFunction.normCoeff_vonMangoldtTransform_eq_zero_of_not_isPrimePow
    _ hn

end TauTrack.S75
