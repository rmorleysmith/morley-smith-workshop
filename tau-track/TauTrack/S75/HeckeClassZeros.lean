module

public import TauTrack.S75.HeckeClassXi
public import TauCeti.NumberTheory.LFunctions.Hecke.Nonvanishing
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.TrivialZeros
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Growth
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Pair
public import TauCeti.NumberTheory.LFunctions.Theta.UnitFundamentalDomain
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.Analysis.Meromorphic.Continuation
public import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Tactic

/-!
# Zeros of Hecke's completion `ξ_χ` for an ideal class character (S75)

Let `K` be a number field with `r₁` real and `r₂` complex places, let `χ ≠ 1` be a character of
its ideal class group, and let `ξ_χ` be Hecke's completion (`heckeClassXi`,
`TauTrack/S75/HeckeClassXi.lean`). This file proves the analytic facts about `ξ_χ` that a
Riesz–Weil explicit formula consumes.

* **Order one.** `s(s − 1) ξ_χ(s) = Σ_c χ(c) s(s − 1) Z(I_c, s)` is a finite sum of TauCeti's
  entire lattice completions, each bounded by `exp (C (1 + ‖s‖) log (2 + ‖s‖))`. Dividing by
  the polynomial `s(s − 1)` does not change the order (`heckeClassXi_orderLE_one`).
* **`L(s, χ) ≠ 0` on `Re s ≥ 1`.** TauCeti proves this except at `s = 1` for quadratic `χ`.
  There we run Landau's argument. If `L(1, χ) = 0`, then
  `ζ_K(s) L(s, χ) = Σ_𝔞 (Σ_{𝔟 ∣ 𝔞} χ(𝔟)) N𝔞^{-s}` is entire. Its coefficients are
  multiplicative, with value `1 + ε + ⋯ + εⁿ ≥ 0` at `𝔭ⁿ`, where `ε = χ(𝔭) = ±1`. By Landau's
  theorem the product is positive on the real line, but it vanishes at the trivial zero
  `s = −2` of `ζ_K` (`heckeLFunctionC_one_ne_zero_of_sq_eq_one`,
  `heckeLFunctionC_ne_zero_of_one_le_re`).
* **The critical strip.** Hence `ξ_χ` has no zeros on `Re s ≥ 1`, and by the functional
  equation `ξ_χ(1 − s) = W(χ) ξ_{χ⁻¹}(s)` none on `Re s ≤ 0`
  (`re_mem_Ioo_of_heckeClassXi_eq_zero`).
* **The trivial zero at `0`.** `Γ_ℝ^{r₁} Γ_ℂ^{r₂}` has a pole of order `r₁ + r₂` at `0` and
  `ξ_χ(0) ≠ 0`, so `L(s, χ)` vanishes at `0` to order exactly `r₁ + r₂`
  (`untop₀_meromorphicOrderAt_heckeLFunctionC_zero`).
* **GRH transfer.** In the open strip the zeros of `ξ_χ` are zeros of `L(s, χ)`, so
  `HeckeGRH χ` puts them on `Re s = 1/2` (`re_eq_half_of_heckeClassXi_eq_zero`).
* **Logarithmic derivative.** On `Re s > 0` away from the zeros of `L(s, χ)`,
  `ξ_χ'/ξ_χ = ½ log |d_K| + r₁ Γ_ℝ'/Γ_ℝ + r₂ Γ_ℂ'/Γ_ℂ + L'/L` (`logDeriv_heckeClassXi_eq`).

The quadratic case follows the proof of `LFunction_apply_one_ne_zero_of_quadratic` for
Dirichlet characters in Mathlib's `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`, and uses
Mathlib's form of Landau's theorem, `ArithmeticFunction.LSeries_positive_of_differentiable_of_eqOn`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper*, Nachr. Ges. Wiss.
  Göttingen (1917), 77–89.
* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der
  Primzahlen*, Math. Z. 6 (1920), 11–51.
* E. Landau, *Über einen Satz von Tschebyschef*, Math. Ann. 61 (1905), 527–550.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5–§8.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
  TauCeti.GlobalNumberFields IsDedekindDomain
open scoped ComplexConjugate nonZeroDivisors Topology ComplexOrder

variable {K : Type*} [Field K] [NumberField K]

/-! ### `L(1, χ) ≠ 0` for quadratic `χ` -/

section Quadratic

variable {χ : RayClassCharacter (Modulus.one K)}

/-- The coefficients `Σ_{𝔟 ∣ 𝔞} χ(𝔟)` of `ζ_K(s) L(s, χ)`. -/
noncomputable def zetaMulCoeff (χ : RayClassCharacter (Modulus.one K)) :
    IdealArithmeticFunction K :=
  IdealArithmeticFunction.convolution 1 χ.toUnitaryIdealWeight.toIdealArithmeticFunction

theorem toUnitaryIdealWeight_apply_sq (hsq : χ ^ 2 = 1) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    χ.toUnitaryIdealWeight.val I ^ 2 = 1 := by
  have h := congrArg (fun ψ : RayClassCharacter (Modulus.one K) ↦
    ψ.toUnitaryIdealWeight.val I) hsq
  simp only [pow_two, RayClassCharacter.toUnitaryIdealWeight_mul, UnitaryIdealWeight.val_mul,
    MultiplicativeIdealWeight.mul_apply, RayClassCharacter.toUnitaryIdealWeight_one,
    UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply, hI, ite_false] at h
  rw [pow_two]
  exact h

theorem zetaMulCoeff_primeIdealPow_nonneg (hsq : χ ^ 2 = 1) (P : HeightOneSpectrum (𝓞 K))
    (n : ℕ) : 0 ≤ zetaMulCoeff χ (P.primeIdealPow n) := by
  set ε := χ.toUnitaryIdealWeight.val P.asIdeal with hε_def
  have hε : ε * ε = 1 := by rw [← pow_two]; exact toUnitaryIdealWeight_apply_sq hsq P.ne_bot
  have hsum : zetaMulCoeff χ (P.primeIdealPow n) = ∑ k ∈ Finset.range (n + 1), ε ^ k := by
    rw [zetaMulCoeff, IdealArithmeticFunction.convolution_primeIdealPow]
    simp only [Pi.one_apply, one_mul, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      HeightOneSpectrum.coe_primeIdealPow, map_pow, ← hε_def]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun e ↦ ε ^ e.1) n
  rw [hsum]
  rcases mul_self_eq_one_iff.mp hε with h | h
  · simp only [h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.zero_le _
  · rw [h, neg_one_geom_sum]
    split_ifs
    · exact le_rfl
    · exact zero_le_one

theorem isMultiplicative_zetaMulCoeff (χ : RayClassCharacter (Modulus.one K)) :
    (zetaMulCoeff χ).IsMultiplicative :=
  IdealArithmeticFunction.isMultiplicative_one.convolution
    χ.toUnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction

/-- For quadratic `χ`, the coefficients `Σ_{𝔟 ∣ 𝔞} χ(𝔟)` are nonnegative. -/
theorem zetaMulCoeff_nonneg (hsq : χ ^ 2 = 1) (A : (Ideal (𝓞 K))⁰) : 0 ≤ zetaMulCoeff χ A := by
  obtain ⟨S, e, hA⟩ := Ideal.exists_eq_prod_pow (mem_nonZeroDivisors_iff_ne_zero.mp A.2)
  rw [(isMultiplicative_zetaMulCoeff χ).map_prod_pow S e A hA]
  refine Finset.prod_nonneg fun P _ ↦ ?_
  have hP : (⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩ :
      (Ideal (𝓞 K))⁰) = P.primeIdealPow (e P) :=
    Subtype.ext (HeightOneSpectrum.coe_primeIdealPow P (e P)).symm
  rw [hP]
  exact zetaMulCoeff_primeIdealPow_nonneg hsq P (e P)

theorem summable_idealTerm_zetaMulCoeff (χ : RayClassCharacter (Modulus.one K)) {s : ℂ}
    (hs : 1 < s.re) : Summable (idealTerm K (zetaMulCoeff χ) s) :=
  summable_idealTerm_convolution (summable_idealTerm_one_iff.mpr hs)
    (summable_idealTerm_of_unitary_of_one_lt_re χ.toUnitaryIdealWeight hs)

/-- On `Re s > 1`, `ζ_K(s) L(s, χ)` is the Dirichlet series of `zetaMulCoeff χ`. -/
theorem dedekindZetaC_mul_heckeLFunctionC_eq_LSeries (χ : RayClassCharacter (Modulus.one K))
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaC K s * heckeLFunctionC χ s = LSeries (normCoeff K (zetaMulCoeff χ)) s := by
  have h1 := summable_idealTerm_one_iff (K := K) |>.mpr hs
  have hw := summable_idealTerm_of_unitary_of_one_lt_re χ.toUnitaryIdealWeight hs
  rw [dedekindZetaC_eq_dedekindZeta K hs, dedekindZeta_eq_LSeries_normCoeff_one,
    heckeLFunctionC_eq_LSeries_of_modulus_one χ hs, LSeries_normCoeff K h1,
    LSeries_normCoeff K hw, LSeries_normCoeff K (summable_idealTerm_zetaMulCoeff χ hs),
    zetaMulCoeff, tsum_idealTerm_convolution h1 hw]

/-- The Dedekind zeta function vanishes at `-2`. -/
theorem dedekindZetaC_neg_two (K : Type*) [Field K] [NumberField K] :
    dedekindZetaC K (-2) = 0 := by
  have h := meromorphicOrderAt_dedekindZetaC_one_sub_nat K (n := 3) (by norm_num)
  have h3 : (1 : ℂ) - ((3 : ℕ) : ℂ) = -2 := by norm_num
  rw [h3] at h
  simp only [show ¬ Even 3 by decide, ite_false] at h
  have hpos : 0 < nrRealPlaces K + nrComplexPlaces K := by
    have := NumberField.Units.rank_add_one_eq_nrRealPlaces_add_nrComplexPlaces K
    omega
  have han := analyticAt_dedekindZetaC K (s := -2) (by norm_num)
  by_contra hne
  have h0 := han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
  rw [h0] at h
  have : ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℤ) = 0 := by exact_mod_cast h.symm
  omega

/-- **`L(1, χ) ≠ 0` for a nontrivial quadratic ideal class character.** Landau's argument:
otherwise `ζ_K(s) L(s, χ)` is entire with nonnegative Dirichlet coefficients, hence positive on
the real line, but it vanishes at the trivial zero `-2` of `ζ_K`. -/
theorem heckeLFunctionC_one_ne_zero_of_sq_eq_one (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    heckeLFunctionC χ 1 ≠ 0 := by
  intro hL
  have hLan := analyticAt_heckeLFunctionC_of_modulus_one hχ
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
    (a := normCoeff K (zetaMulCoeff χ)) (fun n ↦ by
      show 0 ≤ normCoeff K (zetaMulCoeff χ) n
      rw [normCoeff_eq_sum_absNormFiber]
      exact Finset.sum_nonneg fun I _ ↦ zetaMulCoeff_nonneg hsq I)
    (by
      rw [normCoeff_apply_one, (isMultiplicative_zetaMulCoeff χ).map_one]
      exact zero_lt_one)
    hF (x := 1)
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_normCoeff K (summable_idealTerm_zetaMulCoeff χ (by simpa using hy)))
    (fun s (hs : 1 < s.re) ↦ by
      rw [hFeq (fun h ↦ by simp [h] at hs)]
      exact dedekindZetaC_mul_heckeLFunctionC_eq_LSeries χ hs) (-2)
  rw [show ((-2 : ℝ) : ℂ) = -2 by push_cast; ring, hFeq (by norm_num), dedekindZetaC_neg_two,
    zero_mul] at hpos
  exact lt_irrefl _ hpos

/-- **`L(s, χ) ≠ 0` on `Re s ≥ 1`** for every nontrivial ideal class character. -/
theorem heckeLFunctionC_ne_zero_of_one_le_re (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    heckeLFunctionC χ s ≠ 0 := by
  by_cases hq : χ ^ 2 = 1 ∧ s = 1
  · obtain ⟨hsq, rfl⟩ := hq
    exact heckeLFunctionC_one_ne_zero_of_sq_eq_one hχ hsq
  · have hd : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      positivity
    rw [heckeLFunctionC_eq_continuedLFunctionOfWeight_of_modulus_one hχ (by linarith)]
    exact RayClassCharacter.continuedLFunctionOfWeight_toUnitaryIdealWeight_ne_zero hχ hs
      (not_and_or.mp hq)

end Quadratic

/-! ### Order at most one -/

section Zeros

variable {χ : RayClassCharacter (Modulus.one K)}

theorem inv_ne_one_of_ne_one (hχ : χ ≠ 1) : χ⁻¹ ≠ 1 := fun h ↦ hχ (MonoidHom.ext fun c ↦ by
  simpa [MonoidHom.inv_apply] using DFunLike.congr_fun h c)

open NumberField.mixedEmbedding in
/-- **`ξ_χ` has order at most one.** The pole-cleared product `s(s − 1) ξ_χ(s)` is the class
sum `Σ_c χ(c) s(s − 1) Z(I_c, s)` of TauCeti's entire lattice completions, each bounded by
`exp (C (1 + ‖s‖) log (2 + ‖s‖))`, and the polynomial factor does not change the order. -/
theorem heckeClassXi_orderLE_one (hχ : χ ≠ 1) : OrderLE (heckeClassXi χ) 1 := by
  classical
  let _ := Fintype.ofFinite (RayClassGroup (Modulus.one K))
  obtain ⟨I, hI⟩ := exists_classReps K
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  let F : ℂ → ℂ := fun z ↦ ∑ c, (χ c : ℂ) *
    mellinKernelEntireCompletion hD (idealLattice K (I c)) z
  have hFd : Differentiable ℂ F := Differentiable.fun_sum fun c _ ↦
    (differentiable_mellinKernelEntireCompletion hD _).const_mul _
  have hFo : OrderLE F 1 :=
    OrderLE.sum fun c _ ↦ (orderLE_mellinKernelEntireCompletion hD _).const_mul _
  let p : Polynomial ℂ := Polynomial.X * (Polynomial.X - Polynomial.C 1)
  have hp : p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)
  have hpe (z : ℂ) : p.eval z = z * (z - 1) := by simp [p]
  have hG : (fun z ↦ p.eval z * heckeClassXi χ z) = F := by
    have hGd : Differentiable ℂ fun z ↦ p.eval z * heckeClassXi χ z :=
      (Polynomial.differentiable p).mul (differentiable_heckeClassXi hχ)
    refine eq_of_forall_eventuallyEq_nhdsNE hGd hFd fun x ↦ ?_
    have hne (w : ℂ) : ∀ᶠ s in 𝓝[≠] x, s ≠ w := by
      by_cases h : x = w
      · subst w
        exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
    have hS : Meromorphic fun z ↦ ∑ c, (χ c : ℂ) * completedPartialZeta (I c) z := by
      fun_prop
    have hξ : heckeClassXi χ =ᶠ[𝓝[≠] x]
        fun z ↦ ∑ c, (χ c : ℂ) * completedPartialZeta (I c) z := by
      rw [heckeClassXi_eq_toMeromorphicNFOn_sum χ hI]
      exact hS.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ x)
    filter_upwards [hξ, hne 0, hne 1] with z hz hz0 hz1
    rw [hpe, hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mellinKernelEntireCompletion_eq_mul_Λ hD _ hz0 hz1,
      completedPartialZeta_eq_mellinKernelFEPair_Λ hD (I c) hz0 hz1]
    ring
  rw [← orderLE_polynomial_mul_iff hp zero_le_one, hG]
  exact hFo

/-! ### Zeros in the critical strip -/

/-- `ξ_χ` has no zeros on `Re s ≥ 1`. -/
theorem heckeClassXi_ne_zero_of_one_le_re (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    heckeClassXi χ s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  rw [heckeClassXi_eq_of_re_pos hs0]
  exact mul_ne_zero (classGammaFactor_ne_zero_of_re_pos K hs0)
    (heckeLFunctionC_ne_zero_of_one_le_re hχ hs)

/-- `ξ_χ` has no zeros on `Re s ≤ 0`, by the functional equation. -/
theorem heckeClassXi_ne_zero_of_re_nonpos (hχ : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0) :
    heckeClassXi χ s ≠ 0 := by
  have h := heckeClassXi_one_sub hχ (1 - s)
  rw [sub_sub_cancel] at h
  rw [h]
  exact mul_ne_zero (heckeClassRootNumber_ne_zero χ)
    (heckeClassXi_ne_zero_of_one_le_re (inv_ne_one_of_ne_one hχ) (by simp [sub_re]; linarith))

/-- **The zeros of `ξ_χ` lie in the open critical strip.** -/
theorem re_mem_Ioo_of_heckeClassXi_eq_zero (hχ : χ ≠ 1) {ρ : ℂ} (hρ : heckeClassXi χ ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    exact heckeClassXi_ne_zero_of_re_nonpos hχ (not_lt.mp h) hρ
  · by_contra h
    exact heckeClassXi_ne_zero_of_one_le_re hχ (not_lt.mp h) hρ

/-! ### The trivial zero at `0` -/

theorem classGammaFactor_eq_mul (K : Type*) [Field K] [NumberField K] :
    classGammaFactor K =
      (fun z : ℂ ↦ ((|discr K| : ℤ) : ℂ) ^ (z / 2)) * (dedekindZetaData K).gammaFactor := by
  funext z
  rw [Pi.mul_apply, dedekindZetaData_gammaFactor, classGammaFactor, mul_assoc]

theorem meromorphicOrderAt_classGammaFactor_zero (K : Type*) [Field K] [NumberField K] :
    meromorphicOrderAt (classGammaFactor K) 0 =
      (-((nrRealPlaces K : ℤ) + nrComplexPlaces K) : ℤ) := by
  rw [classGammaFactor_eq_mul, meromorphicOrderAt_mul_of_ne_zero (analyticAt_discr_cpow K 0)
    (discr_cpow_ne_zero K _), meromorphicOrderAt_dedekindZetaData_gammaFactor_zero]

/-- **The order of `L(s, χ)` at `0` is `r₁ + r₂`**: the gamma factors have a pole of total order
`r₁ + r₂` at `0`, and `ξ_χ(0) ≠ 0`. -/
theorem untop₀_meromorphicOrderAt_heckeLFunctionC_zero (hχ : χ ≠ 1) :
    ((meromorphicOrderAt (heckeLFunctionC χ) 0).untop₀ : ℝ) =
      nrRealPlaces K + nrComplexPlaces K := by
  have hξ0 : meromorphicOrderAt (heckeClassXi χ) 0 = 0 :=
    (analyticAt_heckeClassXi hχ 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (heckeClassXi_ne_zero_of_re_nonpos hχ (by simp))
  rw [heckeClassXi_def, meromorphicOrderAt_toMeromorphicNFOn
    (meromorphic_classGammaFactor_mul χ).meromorphicOn (mem_univ 0),
    fun_meromorphicOrderAt_mul (meromorphic_classGammaFactor K 0)
      (meromorphic_heckeLFunctionC χ 0), meromorphicOrderAt_classGammaFactor_zero] at hξ0
  generalize meromorphicOrderAt (heckeLFunctionC χ) 0 = m at hξ0 ⊢
  induction m using WithTop.recTopCoe with
  | top => simp at hξ0
  | coe m =>
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hξ0
    have hm : m = nrRealPlaces K + nrComplexPlaces K := by omega
    simp [hm]

/-! ### Transfer of GRH -/

/-- **GRH transfer**: under `HeckeGRH χ`, every zero of `ξ_χ` lies on `Re s = 1/2`. The
hypothesis `χ ≠ 1` is needed: for `χ = 1` the normal form `ξ_1` takes the value `0` at the
poles `0` and `1` of `Λ_K`. -/
theorem re_eq_half_of_heckeClassXi_eq_zero (hχ : χ ≠ 1) (hGRH : HeckeGRH χ) {ρ : ℂ}
    (hρ : heckeClassXi χ ρ = 0) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_heckeClassXi_eq_zero hχ hρ
  have hLan := analyticAt_heckeLFunctionC_of_modulus_one hχ
  have hL : heckeLFunctionC χ ρ = 0 := by
    rw [heckeClassXi_eq_of_re_pos h0] at hρ
    exact (mul_eq_zero.mp hρ).resolve_left (classGammaFactor_ne_zero_of_re_pos K h0)
  refine (heckeGRH_def χ).mp hGRH ρ ⟨⟨h0, h1⟩, mem_univ _⟩ ?_
  rw [MeromorphicOn.divisor_apply (meromorphicNFOn_heckeLFunctionC χ).meromorphicOn
    (mem_univ ρ)]
  have ht : Tendsto (heckeLFunctionC χ) (𝓝[≠] ρ) (𝓝 0) := by
    rw [← hL]
    exact (hLan ρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (meromorphic_heckeLFunctionC χ ρ)).mp ht
  have h2 : meromorphicOrderAt (heckeLFunctionC χ) 2 ≠ ⊤ := by
    rw [(hLan 2).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (heckeLFunctionC_ne_zero_of_one_le_re hχ (by norm_num))]
    exact WithTop.zero_ne_top
  have htop := (meromorphic_heckeLFunctionC χ).meromorphicOn
    |>.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
      (mem_univ ρ) h2
  generalize meromorphicOrderAt (heckeLFunctionC χ) ρ = m at hpos htop ⊢
  induction m using WithTop.recTopCoe with
  | top => exact absurd rfl htop
  | coe m =>
    rw [WithTop.untop₀_coe]
    exact_mod_cast hpos

/-! ### The logarithmic derivative -/

/-- **The logarithmic derivative of `ξ_χ`** on `Re s > 0` away from the zeros of `L(s, χ)`. -/
theorem logDeriv_heckeClassXi_eq {s : ℂ} (hs : 0 < s.re) (hL : heckeLFunctionC χ s ≠ 0) :
    logDeriv (heckeClassXi χ) s = Real.log |discr K| / 2 +
      nrRealPlaces K * logDeriv Gammaℝ s + nrComplexPlaces K * logDeriv Gammaℂ s +
        logDeriv (heckeLFunctionC χ) s := by
  have hNF := meromorphicNFOn_heckeLFunctionC χ (mem_univ s)
  have hLan : AnalyticAt ℂ (heckeLFunctionC χ) s :=
    hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp (hNF.meromorphicOrderAt_eq_zero_iff.mpr hL).ge
  set D : ℂ := ((|discr K| : ℤ) : ℂ) with hD_def
  have hD : D ≠ 0 := by
    rw [hD_def]
    exact_mod_cast abs_ne_zero.mpr (discr_ne_zero K)
  have hR := Gammaℝ_ne_zero_of_re_pos hs
  have hC := Gammaℂ_ne_zero_of_re_pos hs
  have hdR := (analyticAt_Gammaℝ_of_ne_zero hR).differentiableAt
  have hdC := (analyticAt_Gammaℂ_of_ne_zero hC).differentiableAt
  have hdA : DifferentiableAt ℂ (fun w : ℂ ↦ D ^ (w / 2)) s :=
    (analyticAt_discr_cpow K s).differentiableAt
  have hA : D ^ (s / 2) ≠ 0 := discr_cpow_ne_zero K _
  have hpow : logDeriv (fun z : ℂ ↦ D ^ (z / 2)) s = log D / 2 := by
    have h := logDeriv_comp (f := fun z : ℂ ↦ D ^ z) (g := fun z : ℂ ↦ z / 2)
      (differentiableAt_id.const_cpow (.inl hD)) (by fun_prop) (x := s)
    simpa [Function.comp_def, logDeriv_const_cpow hD, div_eq_mul_inv] using h
  have hlog : log D = (Real.log |(discr K : ℝ)| : ℂ) := by
    rw [ofReal_log (abs_nonneg _), hD_def, ← Int.cast_abs, ofReal_intCast]
  rw [(logDeriv_congr_nhds (heckeClassXi_eventuallyEq_of_analyticAt hs hLan)).eq_of_nhds]
  simp only [classGammaFactor]
  rw [logDeriv_fun_mul (f := fun z ↦ D ^ (z / 2) * Gammaℝ z ^ nrRealPlaces K *
      Gammaℂ z ^ nrComplexPlaces K) (g := heckeLFunctionC χ) s
      (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hR)) (pow_ne_zero _ hC)) hL
      ((hdA.mul (hdR.pow _)).mul (hdC.pow _)) hLan.differentiableAt,
    logDeriv_fun_mul (f := fun z ↦ D ^ (z / 2) * Gammaℝ z ^ nrRealPlaces K)
      (g := fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s (mul_ne_zero hA (pow_ne_zero _ hR))
      (pow_ne_zero _ hC) (hdA.mul (hdR.pow _)) (hdC.pow _),
    logDeriv_fun_mul (f := fun z ↦ D ^ (z / 2)) (g := fun z ↦ Gammaℝ z ^ nrRealPlaces K) s
      hA (pow_ne_zero _ hR) hdA (hdR.pow _),
    logDeriv_fun_pow hdR, logDeriv_fun_pow hdC, hpow, hlog]

end Zeros

end TauTrack.S75
