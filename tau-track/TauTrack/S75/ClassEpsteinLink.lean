module

public import TauTrack.S42.ClassZeta
public import TauTrack.S75.RayExplicit
public import TauTrack.S75.HeckeClassZeros
import Mathlib.Tactic

/-!
# S42's class group `L`-functions in Weil's explicit formula (S75, link B2)

S42 (25 Nov 2026, `S42/ClassZeta.lean`) continues the `L`-function of a class group character
`χ` of an imaginary quadratic field by Epstein zeta functions:
`L(s, χ) = Σ_c χ(c) ζ(s, c)` with `ζ(s, c) = N(J)^s/w · Z_J(s)` for `J` an integral ideal in `c⁻¹`
(`S42.classL`). Account `docs/ZETA-TATE-CONSOLIDATION.md` §7.9 proves Weil's explicit formula for
TauCeti's Hecke `L`-function `heckeLFunctionC χ`, continued through TauCeti's partial zeta
functions of every number field. This file joins the two.

* `classL_eq_heckeLFunctionC`: **S42's Epstein continuation is TauCeti's Hecke `L`-function**
  off `s = 1`, for `χ ≠ 1`. Both are the Dirichlet series `Σ χ(𝔞)N𝔞^{−s}` on `Re s > 1`, and both
  are analytic on the connected set `ℂ ∖ {1}`.
* `heckeClassXi_eq_zero_iff_classL`, `analyticOrderNatAt_heckeClassXi_eq_classL`: the zeros of
  `ξ_χ` are the zeros of S42's `L(s, χ)` in the critical strip, with the same multiplicities.
* `heckeClassExplicitFormula_classL`: **Weil's explicit formula over the zeros of S42's
  `L(s, χ)`** in the strip, with the archimedean term of `ζ_K` and the prime side
  `Σ_{N𝔞 = n} χ(𝔞)Λ(𝔞)`.

The two completions (consolidation item A3). S42 completes `L(s, χ)` class by class through
Epstein zeta functions, `ξ(s, χ) = Σ_c χ(c)(√|d_K| / 2)^s π^{−s} Γ(s) ζ(s, c)`
(`S42.completedClassL`), with `ξ(1 − s, χ) = ξ(s, χ)` from the planar rotation of each ideal
lattice. Account §7.9 completes it through TauCeti's partial zeta functions,
`ξ_χ = |d_K|^{s/2} Γ_ℂ(s) L(s, χ)`, with Hecke's `ξ_χ(1 − s) = W(χ) ξ_{χ⁻¹}(s)`,
`W(χ) = χ([𝔡_K])`.

* `classGammaFactor_eq_two_mul`, `heckeClassXi_eq_two_mul_completedClassL`: **`ξ_χ = 2 ξ(·, χ)`**
  off `s = 0, 1`, for `χ ≠ 1` (identity theorem on `ℂ ∖ {0, 1}` from `Re s > 1`).
* `heckeClassXi_one_sub_eq`: S42's equation for `ξ_χ`, `ξ_χ(1 − s) = ξ_χ(s)` at every `s`.
* `heckeClassRootNumber_mul_heckeClassXi_inv`: **the two functional equations are one**,
  `W(χ) ξ_{χ⁻¹} = ξ_χ`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter Set NumberField TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields
open scoped Topology ComplexConjugate nonZeroDivisors

namespace ClassEpstein

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
  [Fintype (RayClassGroup (Modulus.one K))]
  (rep : RayClassGroup (Modulus.one K) → (Ideal (𝓞 K))⁰)
  {χ : RayClassCharacter (Modulus.one K)}

omit [IsTotallyComplex K] [Fintype (RayClassGroup (Modulus.one K))] in
/-- `L(·, χ)` is entire for `χ ≠ 1` (from the ray completion of account §7.10). -/
theorem analyticAt_heckeLFunctionC (hχ : χ ≠ 1) (s : ℂ) :
    AnalyticAt ℂ (heckeLFunctionC χ) s :=
  (isRayCompletion_heckeClassXi hχ).analyticAt_L s

/-- **S42's Epstein continuation of `L(s, χ)` is TauCeti's Hecke `L`-function**, off `s = 1`. -/
theorem classL_eq_heckeLFunctionC (h2 : Module.finrank ℚ K = 2)
    (hrep : ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹)
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ≠ 1) : S42.classL rep χ s = heckeLFunctionC χ s := by
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  have hf : AnalyticOnNhd ℂ (S42.classL rep χ) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (S42.differentiableAt_classL rep h2 χ hz).differentiableWithinAt) isOpen_compl_singleton
  have hg : AnalyticOnNhd ℂ (heckeLFunctionC χ) {1}ᶜ := fun z _ ↦
    analyticAt_heckeLFunctionC hχ z
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hU (z₀ := 2) (by norm_num) ?_ hs
  filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact (S42.classL_eq_LSeries rep h2 hrep χ hz).trans
    ((isRayCompletion_heckeClassXi hχ).eqOn_LSeries hz).symm

omit [IsTotallyComplex K] [Fintype (RayClassGroup (Modulus.one K))] in
/-- On `Re s > 0`, `ξ_χ(s) = G_K(s) L(s, χ)`. -/
theorem heckeClassXi_eq_mul {s : ℂ} (hs : 0 < s.re) :
    heckeClassXi χ s = classGammaFactor K s * heckeLFunctionC χ s :=
  heckeClassXi_eq_of_re_pos hs

theorem ne_one_of_re_lt_one {ρ : ℂ} (h : ρ.re < 1) : ρ ≠ 1 := by
  rintro rfl
  norm_num at h

theorem ne_one_of_re_lt_one' {ρ : ℂ} (h : 1 < ρ.re) : ρ ≠ 1 := by
  rintro rfl
  norm_num at h

/-- **The zeros of `ξ_χ` are the zeros of S42's `L(s, χ)` in the critical strip.** -/
theorem heckeClassXi_eq_zero_iff_classL (h2 : Module.finrank ℚ K = 2)
    (hrep : ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹)
    (hχ : χ ≠ 1) {ρ : ℂ} :
    heckeClassXi χ ρ = 0 ↔ (0 < ρ.re ∧ ρ.re < 1) ∧ S42.classL rep χ ρ = 0 := by
  constructor
  · intro h
    have hstrip := re_mem_Ioo_of_heckeClassXi_eq_zero hχ h
    refine ⟨hstrip, ?_⟩
    rw [classL_eq_heckeLFunctionC rep h2 hrep hχ (ne_one_of_re_lt_one hstrip.2)]
    rw [heckeClassXi_eq_mul hstrip.1] at h
    exact (mul_eq_zero.mp h).resolve_left (classGammaFactor_ne_zero_of_re_pos K hstrip.1)
  · rintro ⟨hstrip, h⟩
    rw [heckeClassXi_eq_mul hstrip.1,
      ← classL_eq_heckeLFunctionC rep h2 hrep hχ (ne_one_of_re_lt_one hstrip.2), h, mul_zero]

/-- **The same multiplicities**: at every `ρ ≠ 1` with `Re ρ > 0`, the order of `ξ_χ` is the order
of S42's `L(s, χ)`. -/
theorem analyticOrderNatAt_heckeClassXi_eq_classL (h2 : Module.finrank ℚ K = 2)
    (hrep : ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹)
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt (heckeClassXi χ) ρ = analyticOrderNatAt (S42.classL rep χ) ρ := by
  have hL : heckeLFunctionC χ =ᶠ[𝓝 ρ] S42.classL rep χ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hρ1] with z hz
    exact (classL_eq_heckeLFunctionC rep h2 hrep hχ hz).symm
  have hG := analyticAt_classGammaFactor_of_re_pos K hρ
  have hLa := analyticAt_heckeLFunctionC hχ ρ
  have h := analyticOrderAt_congr (heckeClassXi_eventuallyEq_of_analyticAt hρ hLa)
  rw [show (fun z ↦ classGammaFactor K z * heckeLFunctionC χ z) =
      classGammaFactor K * heckeLFunctionC χ from rfl, analyticOrderAt_mul hG hLa,
    hG.analyticOrderAt_eq_zero.mpr (classGammaFactor_ne_zero_of_re_pos K hρ), zero_add,
    analyticOrderAt_congr hL] at h
  unfold analyticOrderNatAt
  rw [h]

/-- **Weil's explicit formula over the zeros of S42's `L(s, χ)`**: for `χ ≠ 1` a class group
character of an imaginary quadratic field and every `u ∈ C²_c`, the sum over the zeros of the
Epstein continuation `Σ_c χ(c) ζ(s, c)` in the critical strip is the archimedean term of `ζ_K`
minus the prime side `Σ_{N𝔞 = n} χ(𝔞)Λ(𝔞)`. -/
theorem heckeClassExplicitFormula_classL (h2 : Module.finrank ℚ K = 2)
    (hrep : ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹)
    (hχ : χ ≠ 1) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∑' ρ : {ρ : ℂ // (0 < ρ.re ∧ ρ.re < 1) ∧ S42.classL rep χ ρ = 0},
        (analyticOrderNatAt (S42.classL rep χ) ρ.1 : ℂ) * bilatFourier u ρ.1 =
      dedekindArchSide K u - primeSide (heckeClassPrimitive χ).rieszCoeff
        (fun n ↦ conj ((heckeClassPrimitive χ).rieszCoeff n)) u := by
  let e := Equiv.subtypeEquivRight fun ρ : ℂ ↦
    (heckeClassXi_eq_zero_iff_classL rep h2 hrep hχ (ρ := ρ)).symm
  have h := heckeClassExplicitFormula hχ u hu hus
  simp only [zero_add] at h
  calc ∑' ρ : {ρ : ℂ // (0 < ρ.re ∧ ρ.re < 1) ∧ S42.classL rep χ ρ = 0},
        (analyticOrderNatAt (S42.classL rep χ) ρ.1 : ℂ) * bilatFourier u ρ.1
      = ∑' ρ : {ρ : ℂ // (0 < ρ.re ∧ ρ.re < 1) ∧ S42.classL rep χ ρ = 0},
          (analyticOrderNatAt (heckeClassXi χ) (e ρ).1 : ℂ) * bilatFourier u (e ρ).1 :=
        tsum_congr fun ρ ↦ by
          show _ = (analyticOrderNatAt (heckeClassXi χ) ρ.1 : ℂ) * bilatFourier u ρ.1
          rw [analyticOrderNatAt_heckeClassXi_eq_classL rep h2 hrep hχ ρ.2.1.1
            (ne_one_of_re_lt_one ρ.2.1.2)]
    _ = zeroSide (heckeClassXi χ) u :=
        e.tsum_eq fun ρ ↦ (analyticOrderNatAt (heckeClassXi χ) ρ.1 : ℂ) * bilatFourier u ρ.1
    _ = _ := h

/-! ### The two completions and the two functional equations -/

open scoped Real
open NumberField.mixedEmbedding

omit [IsTotallyComplex K] [Fintype (RayClassGroup (Modulus.one K))] in
/-- `|d_K|^{s/2} = √|d_K|^s`. -/
theorem discr_cpow_half (s : ℂ) :
    ((|discr K| : ℤ) : ℂ) ^ (s / 2) = ((√|(discr K : ℝ)| : ℝ) : ℂ) ^ s := by
  have hd : (0 : ℝ) ≤ |(discr K : ℝ)| := abs_nonneg _
  rw [show ((|discr K| : ℤ) : ℂ) = ((|(discr K : ℝ)| : ℝ) : ℂ) by
    rw [← Int.cast_abs, ofReal_intCast], Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg hd]
  congr 1
  push_cast
  ring

omit [Fintype (RayClassGroup (Modulus.one K))] in
/-- **S75's completion factor `|d_K|^{s/2} Γ_ℂ(s)` is twice S42's `(√|d_K| / 2)^s π^{−s} Γ(s)`.** -/
theorem classGammaFactor_eq_two_mul (h2 : Module.finrank ℚ K = 2) (s : ℂ) :
    classGammaFactor K s =
      2 * (((√|(discr K : ℝ)| / 2 : ℝ) : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s) := by
  have hd : (0 : ℝ) ≤ √|(discr K : ℝ)| := Real.sqrt_nonneg _
  have h2π : (2 * π : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (π : ℂ) ^ (-s) := by
    simpa using ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2) (π : ℂ) (-s)
  have harg : (2 : ℂ).arg ≠ π := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_pos.ne
  have hhalf : ((√|(discr K : ℝ)| / 2 : ℝ) : ℂ) ^ s =
      ((√|(discr K : ℝ)| : ℝ) : ℂ) ^ s * (2 : ℂ) ^ (-s) := by
    rw [div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow hd, cpow_neg, ofReal_inv, ofReal_ofNat,
      inv_cpow _ _ harg]
  rw [classGammaFactor, IsTotallyComplex.nrRealPlaces_eq_zero, S41.nrComplexPlaces_eq_one h2,
    pow_zero, mul_one, pow_one, Gammaℂ_def, discr_cpow_half, h2π, hhalf]
  ring

omit [IsTotallyComplex K] [Fintype (RayClassGroup (Modulus.one K))] in
open scoped Classical in
/-- S42's completed partial zeta function is holomorphic off `s = 0, 1`. -/
theorem differentiableAt_completedPartialZeta (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (S42.completedPartialZeta J) s := by
  have hk : s ≠ ((S41.halfRank K : ℝ) : ℂ) := by
    rw [S42.halfRank_eq_one h2]
    exact_mod_cast hs1
  unfold S42.completedPartialZeta
  exact ((differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr
    (ZLattice.covolume_pos _ _).ne'))).div_const _).mul
    ((S41.epsteinFEPair _).differentiableAt_Λ (Or.inl hs0) (Or.inl hk))

theorem re_pos_of_one_lt_re {s : ℂ} (h : 1 < s.re) : 0 < s.re := by linarith

theorem ne_neg_natCast_of_re_pos {s : ℂ} (h : 0 < s.re) (m : ℕ) : s ≠ -m := by
  rintro rfl
  simp at h
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem eventually_one_lt_re : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)

/-- **S75's `ξ_χ` is twice S42's completed `L(s, χ)`**, off `s = 0, 1`: Hecke's completion through
TauCeti's partial zeta functions and S42's through Epstein zeta functions are one function. -/
theorem heckeClassXi_eq_two_mul_completedClassL (h2 : Module.finrank ℚ K = 2)
    (hrep : ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹)
    (hχ : χ ≠ 1) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    heckeClassXi χ s = 2 * S42.completedClassL rep χ s := by
  have hU : IsPreconnected ({0, 1}ᶜ : Set ℂ) :=
    ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hUo : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  have hf : AnalyticOnNhd ℂ (heckeClassXi χ) {0, 1}ᶜ := fun z _ ↦ analyticAt_heckeClassXi hχ z
  have hg : AnalyticOnNhd ℂ (fun z ↦ 2 * S42.completedClassL rep χ z) {0, 1}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    unfold S42.completedClassL
    exact ((differentiableAt_const _).mul (DifferentiableAt.fun_sum fun c _ ↦
      (differentiableAt_const _).mul
        (differentiableAt_completedPartialZeta h2 (rep c) hz.1 hz.2))).differentiableWithinAt
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hU (z₀ := 2) (by norm_num) ?_
    (by simp [hs0, hs1])
  filter_upwards [eventually_one_lt_re] with z hz
  have hz0 := re_pos_of_one_lt_re hz
  rw [heckeClassXi_eq_mul hz0, classGammaFactor_eq_two_mul h2,
    ← classL_eq_heckeLFunctionC rep h2 hrep hχ (ne_one_of_re_lt_one' hz), S42.completedClassL,
    S42.classL, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [S42.completedPartialZeta_eq h2 (rep c) (ne_neg_natCast_of_re_pos hz0)]
  ring

/-- **S42's functional equation for S75's `ξ_χ`**: over an imaginary quadratic field,
`ξ_χ(1 − s) = ξ_χ(s)` for every `s` and every class group character `χ ≠ 1`. -/
theorem heckeClassXi_one_sub_eq (h2 : Module.finrank ℚ K = 2) (hχ : χ ≠ 1) (s : ℂ) :
    heckeClassXi χ (1 - s) = heckeClassXi χ s := by
  obtain ⟨rep, hrep⟩ := S42.exists_classRep (K := K)
  have hf : AnalyticOnNhd ℂ (fun z ↦ heckeClassXi χ (1 - z)) univ := fun z _ ↦
    (analyticAt_heckeClassXi hχ (1 - z)).comp (analyticAt_const.sub analyticAt_id)
  have hg : AnalyticOnNhd ℂ (heckeClassXi χ) univ := fun z _ ↦ analyticAt_heckeClassXi hχ z
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (z₀ := 2) (mem_univ _) ?_
    (mem_univ s)
  filter_upwards [eventually_one_lt_re] with z hz
  have hz0 := re_pos_of_one_lt_re hz
  have hz1 : z ≠ 1 := ne_one_of_re_lt_one' hz
  have hz0' : z ≠ 0 := fun h ↦ by simp [h] at hz0
  rw [heckeClassXi_eq_two_mul_completedClassL rep h2 hrep hχ (sub_ne_zero.mpr hz1.symm)
      (by simpa using hz0'),
    S42.completedClassL_one_sub rep h2 χ (ne_neg_natCast_of_re_pos hz0) hz1,
    ← heckeClassXi_eq_two_mul_completedClassL rep h2 hrep hχ hz0' hz1]

/-- **The two functional equations compared**: over an imaginary quadratic field,
`W(χ) ξ_{χ⁻¹}(s) = ξ_χ(s)` with `W(χ) = χ([𝔡_K])`. S75's Hecke functional equation
(`heckeClassXi_one_sub`) and S42's Epstein one (`completedClassL_one_sub`) are one equation. -/
theorem heckeClassRootNumber_mul_heckeClassXi_inv (h2 : Module.finrank ℚ K = 2) (hχ : χ ≠ 1)
    (s : ℂ) : heckeClassRootNumber χ * heckeClassXi χ⁻¹ s = heckeClassXi χ s := by
  rw [← heckeClassXi_one_sub hχ s, heckeClassXi_one_sub_eq h2 hχ s]

end ClassEpstein

end TauTrack.S75
