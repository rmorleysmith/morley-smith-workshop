import TauTrack.S75.ArchCompareDedekind
import TauTrack.S62.IdealSum
import Mathlib.Tactic

/-!
# The Tate part of `L(H²(E_i × E_i)/ℚ(i), s)` in Weil's explicit formula (S75, link B1)

S62 writes the central object as sums over the ideals of `ℤ[i]` (`S62/IdealSum.lean`):
`L(H²/ℚ(i), s) = ζ_{ℚ(i)}(s − 1)⁴ · L(ψ, s) L(ψ̄, s)` (`LH2Gauss`, `LH2Gauss_eq`), with the pole of
order `4 = rank NS(E_i × E_i)` at `s = 2` (`tate_EiEi_ideals`). This file joins its Tate part to
account §7.7's `dedekindExplicitFormula`.

* `LSeries_normCoeff_vonMangoldt_gauss`, `normCoeff_vonMangoldt_gauss`: **the prime side of
  `ζ_{ℚ(i)}` is the sum of those of `ζ` and `L(χ₋₄)`**, `Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₄(n))`. From
  S62's factorisation `ζ_{ℚ(i)} = ζ · L(χ₋₄)` (`dedekindZeta_gaussian`) by logarithmic derivatives
  on `Re s > 1` and the uniqueness of Dirichlet coefficients. Read prime by prime: a split prime
  carries two ideals of norm `p`, an inert prime one of norm `p²`, and `2` one of norm `2`.
* `ExplicitFormulaFor.twist`: **the Tate twist of any explicit formula**. Testing against
  `u(x)eˣʲ` moves the zeros to `ρ + j`, and the prime coefficients become `a(m)mʲ`, `b(m)m⁻ʲ`.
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

/-! ### The Tate twist of an explicit formula -/

/-- **The Tate twist of an explicit formula**: apply it to `u(x)e^{jx}`. The zeros move to
`ρ + j` and the prime coefficients become `a(m)mʲ` and `b(m)m⁻ʲ`. -/
theorem ExplicitFormulaFor.twist {ξ : ℂ → ℂ} {pole arch : (ℝ → ℂ) → ℂ} {a b : ℕ → ℂ}
    (h : ExplicitFormulaFor ξ pole arch a b) (j : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    ∑' ρ : {ρ : ℂ // ξ ρ = 0}, (analyticOrderNatAt ξ ρ.1 : ℂ) * bilatFourier u (ρ.1 + j) =
      pole (fun x ↦ u x * cexp ((j : ℂ) * x)) + arch (fun x ↦ u x * cexp ((j : ℂ) * x)) -
        primeSide (fun m ↦ a m * (m : ℂ) ^ j) (fun m ↦ b m / (m : ℂ) ^ j) u := by
  have h' := h _ (contDiff_mul_exp hu j) (hasCompactSupport_mul_exp hus j)
  simp only [zeroSide, bilatFourier_mul_exp, primeSide_mul_exp] at h'
  exact h'

section Gauss

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-! ### The prime side of `ζ_{ℚ(i)}` -/

/-- **`−ζ_{ℚ(i)}′/ζ_{ℚ(i)} = −ζ′/ζ − L′/L(χ₋₄)`** as Dirichlet series on `Re s > 1`. -/
theorem LSeries_normCoeff_vonMangoldt_gauss {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s =
      LSeries (fun n ↦ (Λ n : ℂ) + chiFour n * Λ n) s := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
  have hK := (regroupByNorm K (hasSum_idealTerm_vonMangoldt (K := K) hs)).LSeries_eq
  have hEq : dedekindZeta K =ᶠ[nhds s] fun z ↦ riemannZeta z * chiFour.LFunction z := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      hs] with z hz
    exact dedekindZeta_gaussian K hz
  have hζd := differentiableAt_riemannZeta hs1
  have hLd := chiFour.differentiableAt_LFunction s (.inl hs1)
  have hζ0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hL0 := chiFour.LFunction_ne_zero_of_one_le_re (.inr hs1) hs.le
  have hderiv : deriv (dedekindZeta K) s = deriv riemannZeta s * chiFour.LFunction s +
      riemannZeta s * deriv chiFour.LFunction s := by
    rw [hEq.deriv_eq]
    exact deriv_mul hζd hLd
  have hval : dedekindZeta K s = riemannZeta s * chiFour.LFunction s :=
    dedekindZeta_gaussian K hs
  have hχ : LSeries ((fun n : ℕ ↦ chiFour n) * fun n : ℕ ↦ (Λ n : ℂ)) s =
      -deriv chiFour.LFunction s / chiFour.LFunction s := by
    rw [chiFour.deriv_LFunction_eq_deriv_LSeries hs, chiFour.LFunction_eq_LSeries hs]
    exact chiFour.LSeries_twist_vonMangoldt_eq hs
  have hadd := LSeries_add (LSeriesSummable_vonMangoldt hs)
    (chiFour.LSeriesSummable_twist_vonMangoldt hs)
  have hfun : (fun n : ℕ ↦ (Λ n : ℂ) + chiFour n * Λ n) =
      (fun n : ℕ ↦ (Λ n : ℂ)) + (fun n : ℕ ↦ chiFour n) * fun n : ℕ ↦ (Λ n : ℂ) := rfl
  rw [hfun, hadd, hK, hderiv, hval, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, hχ]
  field_simp
  ring

/-- **`Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₄(n))` over `ℤ[i]`**: the prime side of `ζ_{ℚ(i)}` is the
sum of those of `ζ` and `L(χ₋₄)`. -/
theorem normCoeff_vonMangoldt_gauss {n : ℕ} (hn : n ≠ 0) :
    normCoeff K IdealArithmeticFunction.vonMangoldt n = (Λ n : ℂ) + chiFour n * Λ n := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  refine LSeries.eq_of_LSeries_eventually_eq (f := normCoeff K IdealArithmeticFunction.vonMangoldt)
    (g := fun n : ℕ ↦ (Λ n : ℂ) + chiFour n * Λ n) ?_ ?_ ?_ hn
  · exact (regroupByNorm K (hasSum_idealTerm_vonMangoldt (K := K) h2)).LSeriesSummable
      |>.abscissaOfAbsConv_le |>.trans_lt (EReal.coe_lt_top _)
  · exact ((LSeriesSummable_vonMangoldt h2).add
      (chiFour.LSeriesSummable_twist_vonMangoldt h2)).abscissaOfAbsConv_le.trans_lt
        (EReal.coe_lt_top _)
  · filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    exact LSeries_normCoeff_vonMangoldt_gauss K (by simpa using hx)

theorem conj_chiFour (n : ℕ) : conj (chiFour n) = chiFour n := by
  simp [chiFour]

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
  have h := (dedekindExplicitFormula K).twist 1 hu hus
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
    · rw [normCoeff_vonMangoldt_gauss K hm, map_add, map_mul, conj_chiFour, conj_ofReal, pow_one,
        mul_comm _ (m : ℂ)]
  rw [zetaPoleSide, bilatFourier_mul_exp, bilatFourier_mul_exp] at h
  simp only [Nat.cast_one, one_mul, zero_add, one_add_one_eq_two] at h
  rw [h, hprime]

end Gauss

end TauTrack.S75
