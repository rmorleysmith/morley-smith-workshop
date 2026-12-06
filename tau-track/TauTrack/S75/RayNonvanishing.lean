module

public import TauTrack.S75.HeckeClassZeros
import Mathlib.Tactic

/-!
# `L(s, χ) ≠ 0` on `Re s ≥ 1` for a ray class character (S75)

Let `χ ≠ 1` be a ray class character of a number field `K` for any modulus `𝔪`. Suppose its
Hecke L-function `L(s, χ)` is entire and is its Dirichlet series on `Re s > 1`. Stage H4 of
`docs/S75-RAMIFIED-HECKE.md` proves both facts for `χ` primitive. Then `L(s, χ) ≠ 0` on `Re s ≥ 1`
(`heckeLFunctionC_ne_zero_of_one_le_re_of_entire`).

* Away from quadratic `χ` at `s = 1`, this is TauCeti's nonvanishing for every modulus
  (`RayClassCharacter.continuedLFunctionOfWeight_toUnitaryIdealWeight_ne_zero`). It needs only
  the bridge `L(s, χ) = continuedLFunctionOfWeight` on `Re s > 1 − 1/n`, which holds by the
  identity theorem once `L` is entire (`heckeLFunctionC_eq_continuedLFunctionOfWeight_of_entire`).
* For quadratic `χ` at `s = 1` we run Landau's argument, as `HeckeClassZeros` does for conductor
  one. The coefficients of `ζ_K(s) L(s, χ)` at `𝔭ⁿ` are `1 + ε + ⋯ + εⁿ` with `ε = χ(𝔭)`. They are
  nonnegative because `ε = ±1` at the primes prime to `𝔪` and `ε = 0` at the primes dividing `𝔪`
  (`rayZetaMulCoeff_nonneg`). If `L(1, χ) = 0` the product is entire, so positive on the real line
  by Landau's theorem, but it vanishes at the trivial zero `−2` of `ζ_K`
  (`heckeLFunctionC_one_ne_zero_of_sq_eq_one_of_entire`).

Classical: Hecke (1917, 1920); Landau (1905) for positivity.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
  TauCeti.GlobalNumberFields IsDedekindDomain
open scoped ComplexConjugate nonZeroDivisors Topology ComplexOrder

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- If `L(s, χ)` is entire and is its Dirichlet series on `Re s > 1`, it agrees with TauCeti's
continuation `continuedLFunctionOfWeight` on `Re s > 1 − 1/n`, `n = [K : ℚ]`. -/
theorem heckeLFunctionC_eq_continuedLFunctionOfWeight_of_entire {χ : RayClassCharacter 𝔪}
    (hχ : χ ≠ 1)
    (hEq : EqOn (heckeLFunctionC χ)
      (LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) {s | 1 < s.re})
    (hA : ∀ s, AnalyticAt ℂ (heckeLFunctionC χ) s) {s : ℂ}
    (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) :
    heckeLFunctionC χ s = continuedLFunctionOfWeight χ.toUnitaryIdealWeight s := by
  have hc := RayClassCharacter.hasCancellation_toUnitaryIdealWeight_iff.mpr hχ
  have hF : Differentiable ℂ (heckeLFunctionC χ) := fun z ↦ (hA z).differentiableAt
  refine hF.differentiableOn.eqOn_of_eqOn_re_gt (differentiableOn_continuedLFunctionOfWeight hc)
    (b := 1) (fun z hz ↦ ?_) hs
  rw [hEq hz, continuedLFunctionOfWeight_eq_LSeries _ hz]

/-! ### Landau's argument for quadratic `χ` -/

/-- The coefficients `Σ_{𝔟 ∣ 𝔞} χ(𝔟)` of `ζ_K(s) L(s, χ)`. -/
noncomputable def rayZetaMulCoeff (χ : RayClassCharacter 𝔪) : IdealArithmeticFunction K :=
  IdealArithmeticFunction.convolution 1 χ.toUnitaryIdealWeight.toIdealArithmeticFunction

/-- For `χ² = 1`, `χ(𝔭)` is `0` at a prime dividing `𝔪` and squares to `1` elsewhere. -/
theorem toUnitaryIdealWeight_prime_eq_zero_or_sq_eq_one {χ : RayClassCharacter 𝔪}
    (hsq : χ ^ 2 = 1) (P : HeightOneSpectrum (𝓞 K)) :
    χ.toUnitaryIdealWeight.val P.asIdeal = 0 ∨
      χ.toUnitaryIdealWeight.val P.asIdeal * χ.toUnitaryIdealWeight.val P.asIdeal = 1 := by
  rw [RayClassCharacter.val_toUnitaryIdealWeight]
  by_cases hP : Ideal.IsPrimeTo P.asIdeal 𝔪.support
  · right
    have h := congrArg (fun ψ : RayClassCharacter 𝔪 ↦ ψ.toMultiplicativeIdealWeight P.asIdeal)
      hsq
    simp only [pow_two, RayClassCharacter.toMultiplicativeIdealWeight_mul,
      MultiplicativeIdealWeight.mul_apply] at h
    rw [h, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hP]
    simp [RayClassCharacter.onIdeals_apply]
  · left
    exact RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo χ hP

theorem rayZetaMulCoeff_primeIdealPow_nonneg {χ : RayClassCharacter 𝔪} (hsq : χ ^ 2 = 1)
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) : 0 ≤ rayZetaMulCoeff χ (P.primeIdealPow n) := by
  set ε := χ.toUnitaryIdealWeight.val P.asIdeal with hε_def
  have hsum : rayZetaMulCoeff χ (P.primeIdealPow n) = ∑ k ∈ Finset.range (n + 1), ε ^ k := by
    rw [rayZetaMulCoeff, IdealArithmeticFunction.convolution_primeIdealPow]
    simp only [Pi.one_apply, one_mul, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      HeightOneSpectrum.coe_primeIdealPow, map_pow, ← hε_def]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun e ↦ ε ^ e.1) n
  rw [hsum]
  rcases toUnitaryIdealWeight_prime_eq_zero_or_sq_eq_one hsq P with h0 | hε
  · rw [← hε_def] at h0
    simp only [h0, Finset.sum_range_succ', ne_eq, Nat.add_one_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, pow_zero, zero_add, zero_le_one]
  · rw [← hε_def] at hε
    rcases mul_self_eq_one_iff.mp hε with h | h
    · simp only [h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.zero_le _
    · rw [h, neg_one_geom_sum]
      split_ifs
      · exact le_rfl
      · exact zero_le_one

theorem isMultiplicative_rayZetaMulCoeff (χ : RayClassCharacter 𝔪) :
    (rayZetaMulCoeff χ).IsMultiplicative :=
  IdealArithmeticFunction.isMultiplicative_one.convolution
    χ.toUnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction

/-- For quadratic `χ`, the coefficients `Σ_{𝔟 ∣ 𝔞} χ(𝔟)` are nonnegative. -/
theorem rayZetaMulCoeff_nonneg {χ : RayClassCharacter 𝔪} (hsq : χ ^ 2 = 1)
    (A : (Ideal (𝓞 K))⁰) : 0 ≤ rayZetaMulCoeff χ A := by
  obtain ⟨S, e, hA⟩ := Ideal.exists_eq_prod_pow (mem_nonZeroDivisors_iff_ne_zero.mp A.2)
  rw [(isMultiplicative_rayZetaMulCoeff χ).map_prod_pow S e A hA]
  refine Finset.prod_nonneg fun P _ ↦ ?_
  have hP : (⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩ :
      (Ideal (𝓞 K))⁰) = P.primeIdealPow (e P) :=
    Subtype.ext (HeightOneSpectrum.coe_primeIdealPow P (e P)).symm
  rw [hP]
  exact rayZetaMulCoeff_primeIdealPow_nonneg hsq P (e P)

theorem summable_idealTerm_rayZetaMulCoeff (χ : RayClassCharacter 𝔪) {s : ℂ}
    (hs : 1 < s.re) : Summable (idealTerm K (rayZetaMulCoeff χ) s) :=
  summable_idealTerm_convolution (summable_idealTerm_one_iff.mpr hs)
    (summable_idealTerm_of_unitary_of_one_lt_re χ.toUnitaryIdealWeight hs)

/-- Where `L(s, χ)` is its Dirichlet series, `ζ_K(s) L(s, χ)` is the Dirichlet series of
`rayZetaMulCoeff χ`. -/
theorem dedekindZetaC_mul_heckeLFunctionC_eq_LSeries_ray {χ : RayClassCharacter 𝔪}
    (hEq : EqOn (heckeLFunctionC χ)
      (LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) {s | 1 < s.re})
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaC K s * heckeLFunctionC χ s = LSeries (normCoeff K (rayZetaMulCoeff χ)) s := by
  have h1 := summable_idealTerm_one_iff (K := K) |>.mpr hs
  have hw := summable_idealTerm_of_unitary_of_one_lt_re χ.toUnitaryIdealWeight hs
  rw [dedekindZetaC_eq_dedekindZeta K hs, dedekindZeta_eq_LSeries_normCoeff_one,
    hEq hs, LSeries_normCoeff K h1, LSeries_normCoeff K hw,
    LSeries_normCoeff K (summable_idealTerm_rayZetaMulCoeff χ hs), rayZetaMulCoeff,
    tsum_idealTerm_convolution h1 hw]

/-- **`L(1, χ) ≠ 0` for a quadratic ray class character**, given that `L(s, χ)` is entire and is
its Dirichlet series on `Re s > 1`. Landau's argument: otherwise `ζ_K(s) L(s, χ)` is entire with
nonnegative Dirichlet coefficients, hence positive on the real line, but it vanishes at the
trivial zero `−2` of `ζ_K`. -/
theorem heckeLFunctionC_one_ne_zero_of_sq_eq_one_of_entire {χ : RayClassCharacter 𝔪}
    (hsq : χ ^ 2 = 1)
    (hEq : EqOn (heckeLFunctionC χ)
      (LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) {s | 1 < s.re})
    (hLan : ∀ s, AnalyticAt ℂ (heckeLFunctionC χ) s) :
    heckeLFunctionC χ 1 ≠ 0 := by
  intro hL
  have hm : Meromorphic fun s ↦ dedekindZetaC K s * heckeLFunctionC χ s := fun s ↦
    (meromorphic_dedekindZetaC K s).mul (meromorphic_heckeLFunctionC χ s)
  set F : ℂ → ℂ := toMeromorphicNFOn (fun s ↦ dedekindZetaC K s * heckeLFunctionC χ s) univ
    with hF_def
  have hFeq {s : ℂ} (hs : s ≠ 1) : F s = dedekindZetaC K s * heckeLFunctionC χ s :=
    toMeromorphicNFOn_apply_of_analyticAt hm ((analyticAt_dedekindZetaC K hs).mul (hLan s))
  have hF : Differentiable ℂ F := by
    intro s
    apply AnalyticAt.differentiableAt
    rw [← (meromorphicNFOn_toMeromorphicNFOn _ univ (mem_univ s)
      ).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hm.meromorphicOn (mem_univ s)]
    rcases eq_or_ne s 1 with rfl | hs
    · have ht : Tendsto (heckeLFunctionC χ) (𝓝[≠] 1) (𝓝 0) := by
        rw [← hL]
        exact (hLan 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos (meromorphic_heckeLFunctionC χ 1)).mp ht
      rw [fun_meromorphicOrderAt_mul (meromorphic_dedekindZetaC K 1)
        (meromorphic_heckeLFunctionC χ 1), meromorphicOrderAt_dedekindZetaC_one]
      generalize meromorphicOrderAt (heckeLFunctionC χ) 1 = m at hpos ⊢
      induction m using WithTop.recTopCoe with
      | top => simp
      | coe m =>
        have hm' : (0 : ℤ) < m := by exact_mod_cast hpos
        rw [← WithTop.coe_add]
        exact_mod_cast (by omega : (0 : ℤ) ≤ -1 + m)
    · exact ((analyticAt_dedekindZetaC K hs).mul (hLan s)).meromorphicOrderAt_nonneg
  have hpos := ArithmeticFunction.LSeries_positive_of_differentiable_of_eqOn
    (a := normCoeff K (rayZetaMulCoeff χ)) (fun n ↦ by
      show 0 ≤ normCoeff K (rayZetaMulCoeff χ) n
      rw [normCoeff_eq_sum_absNormFiber]
      exact Finset.sum_nonneg fun I _ ↦ rayZetaMulCoeff_nonneg hsq I)
    (by
      rw [normCoeff_apply_one, (isMultiplicative_rayZetaMulCoeff χ).map_one]
      exact zero_lt_one)
    hF (x := 1)
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_normCoeff K (summable_idealTerm_rayZetaMulCoeff χ (by simpa using hy)))
    (fun s (hs : 1 < s.re) ↦ by
      rw [hFeq (fun h ↦ by simp [h] at hs)]
      exact dedekindZetaC_mul_heckeLFunctionC_eq_LSeries_ray hEq hs) (-2)
  rw [show ((-2 : ℝ) : ℂ) = -2 by push_cast; ring, hFeq (by norm_num), dedekindZetaC_neg_two,
    zero_mul] at hpos
  exact lt_irrefl _ hpos

/-- **`L(s, χ) ≠ 0` on `Re s ≥ 1`** for every nontrivial ray class character whose L-function is
entire and is its Dirichlet series on `Re s > 1`. -/
theorem heckeLFunctionC_ne_zero_of_one_le_re_of_entire {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1)
    (hEq : EqOn (heckeLFunctionC χ)
      (LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) {s | 1 < s.re})
    (hA : ∀ s, AnalyticAt ℂ (heckeLFunctionC χ) s) {s : ℂ} (hs : 1 ≤ s.re) :
    heckeLFunctionC χ s ≠ 0 := by
  by_cases hq : χ ^ 2 = 1 ∧ s = 1
  · obtain ⟨hsq, rfl⟩ := hq
    exact heckeLFunctionC_one_ne_zero_of_sq_eq_one_of_entire hsq hEq hA
  · have hd : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      positivity
    rw [heckeLFunctionC_eq_continuedLFunctionOfWeight_of_entire hχ hEq hA (by linarith)]
    exact RayClassCharacter.continuedLFunctionOfWeight_toUnitaryIdealWeight_ne_zero hχ hs
      (not_and_or.mp hq)

end TauTrack.S75
