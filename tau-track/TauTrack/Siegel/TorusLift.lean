module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic

/-!
# Periodic functions on `ℝ^d` as functions on the torus

Mathlib's Fourier theory in several variables is stated for functions on
`UnitAddTorus d = (ℝ/ℤ)^d`. This file passes from a function `G` on `ℝ^d` that is periodic under
`ℤ^d` to a function on the torus.

* `torusMk`: the covering map `ℝ^d → (ℝ/ℤ)^d`; it is a quotient map (`isQuotientMap_torusMk`).
* `torusLift G`: the function on the torus, with `torusLift G (torusMk x) = G x`
  (`torusLift_torusMk`), continuous when `G` is (`continuous_torusLift`).
* `mFourierCoeff_torusLift`: its Fourier coefficients are integrals over the unit box,
  `∫ e^{−2πi ⟨m, x⟩} G(x) dx`.
* `hasSum_mFourier_of_summable`: if the coefficients are summable then
  `G(x) = ∑_m c_m e^{2πi ⟨m, x⟩}`.
-/

@[expose] public section

open scoped Real
open Complex

namespace TauTrack

variable {d : Type*} [Fintype d]

set_option linter.unusedSectionVars false

/-- The covering map `ℝ^d → (ℝ/ℤ)^d`. -/
def torusMk (x : d → ℝ) : UnitAddTorus d := fun i => (x i : AddCircle (1 : ℝ))

theorem torusMk_eq_piMap :
    (torusMk : (d → ℝ) → UnitAddTorus d) =
      Pi.map fun _ : d => ((↑) : ℝ → AddCircle (1 : ℝ)) := rfl

theorem continuous_torusMk : Continuous (torusMk : (d → ℝ) → UnitAddTorus d) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

theorem surjective_torusMk : Function.Surjective (torusMk : (d → ℝ) → UnitAddTorus d) := by
  rw [torusMk_eq_piMap]
  exact Function.Surjective.piMap fun _ => QuotientAddGroup.mk_surjective

theorem isOpenMap_torusMk : IsOpenMap (torusMk : (d → ℝ) → UnitAddTorus d) := by
  rw [torusMk_eq_piMap]
  exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem isQuotientMap_torusMk :
    Topology.IsQuotientMap (torusMk : (d → ℝ) → UnitAddTorus d) :=
  isOpenMap_torusMk.isQuotientMap continuous_torusMk surjective_torusMk

/-- Two points with the same image on the torus differ by an integer vector. -/
theorem exists_int_of_torusMk_eq {x y : d → ℝ} (h : torusMk x = torusMk y) :
    ∃ m : d → ℤ, y = x + fun i => (m i : ℝ) := by
  have hi : ∀ i, ∃ m : ℤ, (m : ℝ) = y i - x i := by
    intro i
    have h1 : ((y i - x i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact (congrFun h i).symm
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
    exact ⟨m, by simpa using hm⟩
  choose m hm using hi
  refine ⟨m, funext fun i => ?_⟩
  rw [Pi.add_apply, hm i]
  ring

/-- The function on the torus defined by a function on `ℝ^d`. It is only meaningful when `G` is
periodic. -/
noncomputable def torusLift (G : (d → ℝ) → ℂ) (t : UnitAddTorus d) : ℂ :=
  G (Function.surjInv surjective_torusMk t)

theorem torusLift_torusMk {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (x : d → ℝ) :
    torusLift G (torusMk x) = G x := by
  have h := Function.surjInv_eq surjective_torusMk (torusMk x)
  obtain ⟨m, hm⟩ := exists_int_of_torusMk_eq h
  exact (hG _ m).symm.trans (congrArg G hm.symm)

theorem continuous_torusLift {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (hc : Continuous G) :
    Continuous (torusLift G) := by
  rw [isQuotientMap_torusMk.continuous_iff]
  have h : torusLift G ∘ torusMk = G := funext fun x => torusLift_torusMk hG x
  rw [h]
  exact hc

/-- The character `e^{2πi ⟨m, x⟩}` on the torus, at the image of `x`. -/
theorem mFourier_torusMk (m : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier m (torusMk x) = Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * x i) := by
  rw [Finset.mul_sum, Complex.exp_sum]
  change ∏ i, fourier (m i) ((x i : ℝ) : AddCircle (1 : ℝ)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- **The Fourier coefficients of a periodic function are integrals over the unit box.** -/
theorem mFourierCoeff_torusLift {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (m : d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift G) m =
      ∫ x in {x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
        Complex.exp (-(2 * π * I * ∑ i, (m i : ℂ) * x i)) * G x := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral (torusLift G) m 0]
  simp only [Pi.zero_apply, zero_add]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change UnitAddTorus.mFourier (-m) (torusMk x) • torusLift G (torusMk x) = _
  rw [mFourier_torusMk, torusLift_torusMk hG, smul_eq_mul]
  congr 2
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- **If the Fourier coefficients of a continuous periodic function are summable, its Fourier
series converges to it at every point.** -/
theorem hasSum_mFourier_of_summable {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (hc : Continuous G)
    (hs : Summable (UnitAddTorus.mFourierCoeff (torusLift G))) (x : d → ℝ) :
    HasSum (fun m : d → ℤ => UnitAddTorus.mFourierCoeff (torusLift G) m *
      Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * x i)) (G x) := by
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := ⟨torusLift G, continuous_torusLift hG hc⟩) hs (torusMk x)
  simp only [ContinuousMap.coe_mk, smul_eq_mul, mFourier_torusMk, torusLift_torusMk hG] at h
  exact h

end TauTrack
