import TauTrack.S75.ArchCompareDedekind
import TauTrack.S75.KurodaPrimeSide
import TauTrack.S62.IdealSum
import Mathlib.Tactic

/-!
# The Tate part of `L(H²(E_i × E_i)/ℚ(i), s)` in Weil's explicit formula (S75, link B1)

S62 writes the central object as sums over the ideals of `ℤ[i]` (`S62/IdealSum.lean`):
`L(H²/ℚ(i), s) = ζ_{ℚ(i)}(s − 1)⁴ · L(ψ, s) L(ψ̄, s)` (`LH2Gauss`, `LH2Gauss_eq`), with the pole of
order `4 = rank NS(E_i × E_i)` at `s = 2` (`tate_EiEi_ideals`). This file joins its Tate part to
account §7.7's `dedekindExplicitFormula` by the Tate twist `ExplicitFormulaFor.twist`
(`S75/ExplicitFormula.lean`).

* `normCoeff_vonMangoldt_gauss` (`S75/KurodaPrimeSide.lean`): **the prime side of `ζ_{ℚ(i)}` is
  the sum of those of `ζ` and `L(χ₋₄)`**, `Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₄(n))`. From S62's
  factorisation `ζ_{ℚ(i)} = ζ · L(χ₋₄)` (`dedekindZeta_gaussian`) by logarithmic derivatives on
  `Re s > 1` and the uniqueness of Dirichlet coefficients. Read prime by prime: a split prime
  carries two ideals of norm `p`, an inert prime one of norm `p²`, and `2` one of norm `2`.
* `tatePart_explicitFormula`: **Weil's explicit formula for the Tate part
  `ζ_{ℚ(i)}(s − 1)^r`**, `r = rank NS(E_i × E_i)` as S62 computes it, the Galois-fixed part of the
  Néron–Severi lattice at the split primes (`finrank_galoisInv_splitPrimes`, `r = 4`). The polar
  term is `r(û(1) + û(2))`: the pole at `s = 2` enters Weil's formula with Tate's multiplicity, and
  the prime coefficients are `r · m Λ(m)(1 + χ₋₄(m))`.

The transcendental factor `L(ψ, s)²` is not covered: `ψ` has infinity type `≠ 0` (weight 3), and
account §7.10's archimedean match covers `Γ_ℝ(s)`, `Γ_ℝ(s + 1)` and `Γ_ℂ(s)` only. That extension is
the proposal "non-zero infinity type" of account §8.
-/

open Complex NumberField TauCeti TauCeti.LFunctions ArithmeticFunction
open scoped ComplexConjugate LSeries.notation

namespace TauTrack.S75

section Gauss

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-! ### The Tate part of the central object -/

/-- **Weil's explicit formula for the Tate part `ζ_{ℚ(i)}(s − 1)^r` of `L(H²(E_i × E_i)/ℚ(i), s)`**,
with `r = rank NS(E_i × E_i)` as the Galois-fixed part of the Néron–Severi lattice at the split
primes (S62; `r = 4`, `finrank_galoisInv_splitPrimes`). Zeros `ρ + 1` of `ξ_{ℚ(i)}`, the polar term
`r(û(1) + û(2))` (the pole of order `r` at `s = 2`, `tate_EiEi_ideals`), the archimedean term of
`ζ_{ℚ(i)}` against `u(x)eˣ`, and the prime coefficients `r · m Λ(m)(1 + χ₋₄(m))`. -/
theorem tatePart_explicitFormula {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    (Module.finrank ℤ (S62.galoisInv S62.splitPrimes) : ℂ) *
        ∑' ρ : {ρ : ℂ // dedekindXi K ρ = 0},
          (analyticOrderNatAt (dedekindXi K) ρ.1 : ℂ) * bilatFourier u (ρ.1 + 1) =
      (Module.finrank ℤ (S62.galoisInv S62.splitPrimes) : ℂ) *
        (bilatFourier u 1 + bilatFourier u 2 + dedekindArchSide K (fun x ↦ u x * cexp x) -
          primeSide (fun m ↦ (m : ℂ) * ((Λ m : ℂ) + chiFour m * Λ m))
            (fun m ↦ ((Λ m : ℂ) + chiFour m * Λ m) / m) u) := by
  have h := ExplicitFormulaFor.twist (dedekindExplicitFormula K) 1 hu hus
  have hprime : primeSide (fun m ↦ normCoeff K IdealArithmeticFunction.vonMangoldt m *
        (m : ℂ) ^ 1)
      (fun m ↦ conj (normCoeff K IdealArithmeticFunction.vonMangoldt m) / (m : ℂ) ^ 1) u =
      primeSide (fun m ↦ (m : ℂ) * ((Λ m : ℂ) + chiFour m * Λ m))
        (fun m ↦ ((Λ m : ℂ) + chiFour m * Λ m) / m) u := by
    unfold primeSide
    refine tsum_congr fun m ↦ ?_
    dsimp only
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [normCoeff_vonMangoldt_gauss K hm, map_add, map_mul, conj_chiFour_apply, conj_ofReal,
        pow_one, mul_comm _ (m : ℂ)]
  rw [zetaPoleSide, bilatFourier_mul_exp, bilatFourier_mul_exp] at h
  simp only [Nat.cast_one, one_mul, zero_add, one_add_one_eq_two] at h
  rw [h, hprime]

end Gauss

end TauTrack.S75
