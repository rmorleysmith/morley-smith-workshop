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

end ClassEpstein

end TauTrack.S75
