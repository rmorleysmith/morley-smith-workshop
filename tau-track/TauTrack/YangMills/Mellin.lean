import TauTrack.YangMills.Partition
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Two-dimensional `SU(2)` Yang–Mills: the Mellin transform in the area (S77, 7 Dec 2026)

A toy model, continuing `Partition`. The heat sum `F_g(t) = ∑_{n ≥ 1} n^{2−2g} e^{−t n²}` of
`SU(2)` Yang–Mills on a surface of genus `g` (with `Z_g(t) = e^t F_g(t)`, area parameter `t`)
is a Dirichlet series in the variable `n²`, so its Mellin transform in `t` is a zeta value:

* `mellin_heatSum`: **`∫₀^∞ t^{s−1} F_g(t) dt = Γ(s) ζ(2s + 2g − 2)`** for complex `s` with
  `Re s > 0` and `Re s > (3 − 2g)/2`.

Both conditions are needed, and both concern the small-`t` end (at large `t`,
`F_g(t) ~ e^{−t}`). The second makes `∑ n^{2−2g−2 Re s}` converge. The first matters for
`g ≥ 2`: there `F_g(t) → ζ(2g − 2) ≠ 0` as `t → 0⁺` (`Partition`), so `t^{s−1} F_g(t)` is
integrable at `0` only for `Re s > 0`; without it Mathlib's `mellin` (a Bochner integral) is `0`.
For `g = 0, 1` the second condition (`Re s > 3/2`, `Re s > 1/2`) implies the first. The shifted
`Z_g = e^t F_g` has no Mellin transform (it tends to `1` as `t → ∞`), which is why the transform
is taken of `F_g`.

Method: Mathlib's `hasSum_mellin` (the Mellin transform of `∑ aᵢ e^{−pᵢ t}` is
`Γ(s) ∑ aᵢ pᵢ^{−s}`, by interchanging sum and integral), as in the corpus's
`TauTrack.S73.LatticeEpstein.mellin_heatMoment`, here with `pᵢ = (i + 1)²`, and then
`zeta_eq_tsum_one_div_nat_add_one_cpow`.

Classical: Riemann (1859) for `Γ(s) ζ(2s) = ∫ t^{s−1} ∑ e^{−n² t} dt`-type identities
[memory]; for 2D Yang–Mills, the zeta-function form of `Z_g` is in Witten (1991) [memory].
-/

open Complex Filter
open scoped Real

namespace TauTrack.YangMills

theorem hasSum_ofReal_heatTerm (g : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ((dimWeight g (n + 1) : ℝ) : ℂ) *
      ((Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * t) : ℝ) : ℂ)) (heatSum g t : ℂ) := by
  have h := Complex.hasSum_ofReal.mpr (summable_heatTerm g ht).hasSum
  refine h.congr_fun fun n => ?_
  simp only [heatTerm, Complex.ofReal_mul]
  congr 3
  ring

theorem summable_norm_dimWeight_div {g : ℕ} {σ : ℝ} (hσ : (3 - 2 * g : ℝ) / 2 < σ) :
    Summable fun n : ℕ =>
      ‖((dimWeight g (n + 1) : ℝ) : ℂ)‖ / ((((n + 1 : ℕ) : ℝ) ^ 2) ^ σ) := by
  have hp : (((2 - 2 * (g : ℤ) : ℤ) : ℝ) - 2 * σ) < -1 := by
    push_cast
    linarith
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  refine h.congr fun n => ?_
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (dimWeight_nonneg _ _), dimWeight,
    ← Real.rpow_intCast, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
  norm_num

/-- **The Mellin transform of the heat sum**: `∫₀^∞ t^{s−1} F_g(t) dt = Γ(s) ζ(2s + 2g − 2)`
for `Re s > 0` and `Re s > (3 − 2g)/2`. -/
theorem mellin_heatSum {g : ℕ} {s : ℂ} (hs0 : 0 < s.re) (hs : (3 - 2 * g : ℝ) / 2 < s.re) :
    mellin (fun t => (heatSum g t : ℂ)) s = Gamma s * riemannZeta (2 * s + 2 * g - 2) := by
  have hz : 1 < (2 * s + 2 * g - 2).re := by
    simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im]
    linarith
  have hsum := hasSum_mellin (a := fun n : ℕ => ((dimWeight g (n + 1) : ℝ) : ℂ))
    (p := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2) (F := fun t => (heatSum g t : ℂ))
    (fun n => Or.inr (by positivity)) hs0 (fun t ht => hasSum_ofReal_heatTerm g ht)
    (summable_norm_dimWeight_div hs)
  rw [← hsum.tsum_eq, zeta_eq_tsum_one_div_nat_add_one_cpow hz, ← tsum_mul_left]
  congr 1
  funext n
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hx0 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsq : ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ s = (((n + 1 : ℕ) : ℝ) : ℂ) ^ (s + s) := by
    rw [sq, Complex.ofReal_mul, Complex.ofReal_mul_cpow hx.le, ← cpow_add _ _ hx0]
  have hw : ((dimWeight g (n + 1) : ℝ) : ℂ) =
      (((n + 1 : ℕ) : ℝ) : ℂ) ^ (((2 - 2 * (g : ℤ) : ℤ)) : ℂ) := by
    rw [dimWeight, Complex.ofReal_zpow, cpow_intCast]
  rw [hsq, hw, mul_div_assoc, ← cpow_sub _ _ hx0, one_div, ← cpow_neg]
  have hc : (((n + 1 : ℕ) : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
  rw [hc]
  congr 2
  push_cast
  ring

end TauTrack.YangMills
