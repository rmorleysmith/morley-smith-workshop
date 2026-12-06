module

public import TauTrack.S75.ArchCompareHecke
public import TauTrack.S75.HeckeClassZeros
public import TauTrack.S75.HeckeClassRiesz
public import TauTrack.S75.RieszWeilDirichlet
public import TauCeti.Analysis.Calculus.LogDeriv.Symmetry
import Mathlib.Tactic

/-!
# Weil's explicit formula for an ideal class character, in PaperLib's shape (S75)

Let `χ ≠ 1` be a character of the class group of a number field `K` (a ray class character of
modulus one). Its completion `ξ_χ(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} L(s, χ)`
(`heckeClassXi`) is entire of order one, with the functional equation
`ξ_χ(1 − s) = χ([𝔡_K]) ξ_{χ⁻¹}(s)` and `ξ_{χ⁻¹}(s̄) = conj ξ_χ(s)`, and its zeros lie in the open
strip (`S75/HeckeClassXi.lean`, `S75/HeckeClassZeros.lean`). TauCeti's Riesz remainder of `χ`
then has the main term `heckeRieszMain K κ c (r₁ + r₂)` (`S75/HeckeClassRiesz.lean`).

This file joins the pieces.

* `logDeriv_heckeClassXi_zero`: `ξ_χ′/ξ_χ(0) = −conj ξ_χ′/ξ_χ(1)`, from the functional equation
  and conjugation; the root number cancels.
* `heckeClassFinitePart`: the constant of the Riesz main term in closed form,
  `c = −κ̄ + n(γ + log 2π) − log |d_K|`, with `κ = L′/L(1, χ)` and `n = [K : ℚ]`
  (`logDeriv_heckeClassXi_zero_eq`).
* `hecke_rieszWeil`: route B′ for `χ`.
* `HeckeClassExplicitFormula`, `heckeClassExplicitFormula`: **Weil's explicit formula in
  PaperLib's shape for every ideal class character `χ ≠ 1`**: zeros of `ξ_χ`, no polar term, the
  archimedean term of `ζ_K`, and the prime side `Σ_{N𝔞 = n} χ(𝔞)Λ(𝔞)` against `u(log n)` with its
  conjugate against `u(−log n)`.
* `hecke_weil_positivity_paperLib`: under GRH for `χ` (a hypothesis), `W_χ(u ⋆ ũ) ≥ 0`.

Classical: Hecke (1918, 1920) for the continuation and functional equation of `L(s, χ)` for
an ideal class character; Weil (1952) for the explicit formula; Lang, *Algebraic Number Theory*,
ch. XIII and XVII.
-/

@[expose] public section

namespace TauTrack.S75

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
open TauCeti.GlobalNumberFields
open scoped ComplexConjugate ComplexOrder

variable {K : Type*} [Field K] [NumberField K] {χ : RayClassCharacter (Modulus.one K)}

/-- An ideal class character as a primitive ray class character of conductor one. -/
def heckeClassPrimitive (χ : RayClassCharacter (Modulus.one K)) : PrimitiveRayClassCharacter K :=
  ⟨Modulus.one K, χ, RayClassCharacter.isPrimitive_of_modulus_one χ⟩

theorem heckeClassPrimitive_ne_one (hχ : χ ≠ 1) : heckeClassPrimitive χ ≠ 1 := fun h ↦
  hχ ((heckeClassPrimitive χ).character_eq_one_iff.mpr h)

/-- **The functional equation of `ξ_χ′/ξ_χ` across the critical line**:
`ξ_χ′/ξ_χ(1 − z̄) = −conj (ξ_χ′/ξ_χ(z))`. -/
theorem logDeriv_heckeClassXi_one_sub_conj (hχ : χ ≠ 1) (z : ℂ) :
    logDeriv (heckeClassXi χ) (1 - conj z) = -conj (logDeriv (heckeClassXi χ) z) :=
  logDeriv_sub_conj_nhds_of_ne_zero (Filter.Eventually.of_forall fun w ↦ by
    dsimp only
    rw [heckeClassXi_one_sub hχ, heckeClassXi_inv_conj]) (heckeClassRootNumber_ne_zero χ)

/-- `ξ_χ′/ξ_χ(0) = −conj (ξ_χ′/ξ_χ(1))`. -/
theorem logDeriv_heckeClassXi_zero (hχ : χ ≠ 1) :
    logDeriv (heckeClassXi χ) 0 = -conj (logDeriv (heckeClassXi χ) 1) := by
  simpa using logDeriv_heckeClassXi_one_sub_conj hχ 1

/-- The constant of the Riesz main term of `χ`, in closed form:
`c = −conj (L′/L(1, χ)) + n(γ + log 2π) − log |d_K|`, `n = [K : ℚ]`. -/
noncomputable def heckeClassFinitePart (χ : RayClassCharacter (Modulus.one K)) : ℂ :=
  -conj (logDeriv (heckeLFunctionC χ) 1) + ((Module.finrank ℚ K : ℝ) *
    (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - Real.log |(discr K : ℝ)| : ℝ)

/-- `ξ_χ′/ξ_χ` at `1`: `½ log |d_K| + r₁ Γ_ℝ′/Γ_ℝ(1) + r₂ Γ_ℂ′/Γ_ℂ(1) + L′/L(1, χ)`. -/
theorem logDeriv_heckeClassXi_one (hχ : χ ≠ 1) :
    logDeriv (heckeClassXi χ) 1 = (Real.log |(discr K : ℝ)| : ℂ) / 2 +
      nrRealPlaces K * logDeriv Gammaℝ 1 + nrComplexPlaces K * logDeriv Gammaℂ 1 +
        logDeriv (heckeLFunctionC χ) 1 := by
  have h := logDeriv_heckeClassXi_eq (χ := χ) (s := 1) (by norm_num)
    (heckeLFunctionC_ne_zero_of_one_le_re hχ (by norm_num))
  rw [h]

/-- **`ξ_χ′/ξ_χ` at `0`**: `½ log |d_K| + r₁ Γ_ℝ′/Γ_ℝ(2) + r₂ Γ_ℂ′/Γ_ℂ(1) + c`, where `c` is
`heckeClassFinitePart χ`. The gamma factors at `0` are taken at `2` and `1`, after their poles
cancel the zero of `L(·, χ)` of order `r₁ + r₂`. -/
theorem logDeriv_heckeClassXi_zero_eq (hχ : χ ≠ 1) :
    logDeriv (heckeClassXi χ) 0 = (Real.log |(discr K : ℝ)| : ℂ) / 2 +
      nrRealPlaces K * logDeriv Gammaℝ 2 + nrComplexPlaces K * logDeriv Gammaℂ 1 +
        heckeClassFinitePart χ := by
  set c : ℂ := logDeriv (heckeClassXi χ) 0 - ((Real.log |(discr K : ℝ)| : ℂ) / 2 +
    nrRealPlaces K * logDeriv Gammaℝ 2 + nrComplexPlaces K * logDeriv Gammaℂ 1) with hc_def
  have hc := finitePart_eq_of_logDeriv_zero_eq_neg_conj K (logDeriv (heckeLFunctionC χ) 1) c
    (logDeriv (heckeClassXi χ) 0) (logDeriv (heckeClassXi χ) 1) (logDeriv_heckeClassXi_zero hχ)
    (logDeriv_heckeClassXi_one hχ) (by rw [hc_def]; ring)
  rw [heckeClassFinitePart, ← hc, hc_def]
  ring

/-- TauCeti's first Riesz explicit formula for `χ`, solved for the zero series of `ξ_χ`. -/
theorem rieszZeroSeries_heckeClassXi (hχ : χ ≠ 1) {y : ℝ} (hy : 1 ≤ y) :
    rieszZeroSeries (heckeClassXi χ) y = rieszSum (heckeClassPrimitive χ).rieszCoeff y +
      heckeRieszMain K (logDeriv (heckeLFunctionC χ) 1) (heckeClassFinitePart χ)
        ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) y := by
  have hψ := heckeClassPrimitive_ne_one hχ
  have hR := rieszRemainder_eq_heckeRieszZeroSide_of (heckeClassPrimitive χ) hψ rfl
    (differentiable_heckeClassXi hχ) (heckeClassXi_orderLE_one hχ)
    (fun z hz ↦ (re_mem_Ioo_of_heckeClassXi_eq_zero hχ hz).2.le)
    (heckeClassXi_ne_zero_of_re_nonpos hχ (by simp))
    (heckeClassXi_ne_zero_of_one_le_re hχ (by simp))
    (fun s hs ↦ by
      rw [logDeriv_heckeClassXi_eq (by linarith)
        (heckeLFunctionC_ne_zero_of_one_le_re hχ hs.le)]
      rfl)
    (logDeriv_heckeClassXi_one hχ) (logDeriv_heckeClassXi_zero_eq hχ) hy
  have hS := (heckeClassPrimitive χ).rieszRemainder_of_ne_one hψ y
  have hL : heckeLFunctionC (heckeClassPrimitive χ).character = heckeLFunctionC χ := rfl
  rw [hL] at hS
  rw [hS] at hR
  rw [heckeRieszMain]
  push_cast at hR ⊢
  linear_combination -hR

/-- The Riesz main term is continuous on `[1, ∞)`. -/
theorem continuousOn_heckeRieszMain (κ c : ℂ) (m : ℝ) :
    ContinuousOn (heckeRieszMain K κ c m) (Ici 1) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  exact ((continuous_const.mul continuous_ofReal).continuousOn.sub
    (continuousOn_dedekindZetaRieszGammaCorrection K)).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))

/-- **Route B′ for an ideal class character `χ ≠ 1`**: the zero side of `ξ_χ` is minus the prime
side `Σ_{N𝔞 = n} χ(𝔞)Λ(𝔞)`, paired with its conjugate, minus the conj-even archimedean term. -/
theorem hecke_rieszWeil (hχ : χ ≠ 1) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    zeroSide (heckeClassXi χ) u =
      -primeSide (heckeClassPrimitive χ).rieszCoeff
        (fun n ↦ conj ((heckeClassPrimitive χ).rieszCoeff n)) u -
      rieszArchConj (heckeRieszMain K (logDeriv (heckeLFunctionC χ) 1) (heckeClassFinitePart χ)
        ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ)) u :=
  zeroSide_eq_of_riesz_conj (heckeClassXi_orderLE_one hχ) (differentiable_heckeClassXi hχ)
    (by norm_num) (fun _ hρ ↦ re_mem_Ioo_of_heckeClassXi_eq_zero hχ hρ)
    (analyticOrderNatAt_heckeClassXi_one_sub_conj hχ) _ (continuousOn_heckeRieszMain _ _ _)
    (fun _ hy ↦ rieszZeroSeries_heckeClassXi hχ hy) hu hus

/-- **Weil's explicit formula for an ideal class character in PaperLib's shape**: zeros of the
entire completion `ξ_χ`, no polar term, the archimedean term of `ζ_K` (same gamma factor), and the
prime side `Σ_{N𝔞 = n} χ(𝔞)Λ(𝔞)` with its conjugate. -/
def HeckeClassExplicitFormula (χ : RayClassCharacter (Modulus.one K)) : Prop :=
  ExplicitFormulaFor (heckeClassXi χ) (fun _ ↦ 0) (dedekindArchSide K)
    (heckeClassPrimitive χ).rieszCoeff (fun n ↦ conj ((heckeClassPrimitive χ).rieszCoeff n))

/-- **Weil's explicit formula holds for every ideal class character `χ ≠ 1`**: route B′
(`hecke_rieszWeil`) with the archimedean forms matched
(`dedekindArchSide_eq_neg_rieszArchConj_heckeRieszMain`). -/
theorem heckeClassExplicitFormula (hχ : χ ≠ 1) : HeckeClassExplicitFormula χ := by
  unfold HeckeClassExplicitFormula ExplicitFormulaFor
  intro u hu hus
  rw [hecke_rieszWeil hχ hu hus,
    dedekindArchSide_eq_neg_rieszArchConj_heckeRieszMain K (logDeriv (heckeLFunctionC χ) 1)
      (heckeClassFinitePart χ) rfl hu hus]
  ring

/-- **Weil positivity for an ideal class character in PaperLib's shape, under GRH for `χ`**
(a hypothesis): `(1/2π) ∫ û(1/2 + ir) K_K(r) dr − Σ n^{−1/2}(Λ_χ(n) u(log n) +
conj Λ_χ(n) u(−log n)) ≥ 0` for `u ⋆ ũ`. -/
theorem hecke_weil_positivity_paperLib (hχ : χ ≠ 1) (hGRH : HeckeGRH χ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    0 ≤ dedekindArchSide K (weilConv u (weilAdjoint u)) -
      primeSide (heckeClassPrimitive χ).rieszCoeff
        (fun n ↦ conj ((heckeClassPrimitive χ).rieszCoeff n)) (weilConv u (weilAdjoint u)) := by
  have h := heckeClassExplicitFormula hχ _ (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)
  simp only [zero_add] at h
  rw [← h]
  exact zeroSide_weilConv_nonneg (fun _ hρ ↦ re_eq_half_of_heckeClassXi_eq_zero hχ hGRH hρ)
    hu.continuous hus

end TauTrack.S75
