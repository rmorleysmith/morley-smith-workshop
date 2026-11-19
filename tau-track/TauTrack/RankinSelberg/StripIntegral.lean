module

public import TauTrack.RankinSelberg.Parseval
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic

/-!
# The horizontal integral of `|f|²`

For a level-one modular form `f = ∑ aₙ qⁿ` of weight `k ≥ 0` and `y > 0`,

`∫₀¹ |f(x + iy)|² dx = ∑ |aₙ|² e^{−4πny}`   (`integral_norm_sq_horizontal`),

by Parseval (`Parseval.lean`) applied to the Fourier series `f(x + iy) = ∑ (aₙ e^{−2πny}) e^{2πinx}`,
which converges absolutely because `aₙ = O(nᵏ)` (Mathlib's `ModularFormClass.qExpansion_isBigO`).

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, step 5).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Asymptotics
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

namespace TauTrack.RankinSelberg

variable {k : ℤ}

/-- The point `x + iy` of `ℍ`. -/
def pt (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ := ⟨x + y * I, by simpa using hy⟩

theorem coe_pt (x : ℝ) {y : ℝ} (hy : 0 < y) : (pt x hy : ℂ) = x + y * I := rfl

/-- The Fourier coefficients of `x ↦ f(x + iy)`. -/
noncomputable def horizCoeff (f : ℍ → ℂ) (y : ℝ) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n * (Real.exp (-2 * π * n * y) : ℂ)

theorem summable_norm_horizCoeff (hk : 0 ≤ k) (f : ModularForm 𝒮ℒ k) {y : ℝ} (hy : 0 < y) :
    Summable fun n ↦ ‖horizCoeff f y n‖ := by
  set r : ℝ := Real.exp (-2 * π * y)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    have := Real.pi_pos
    nlinarith
  have hO := ModularFormClass.qExpansion_isBigO hk f
  rw [Subgroup.strictWidthInfty_SL2Z] at hO
  have hg : Summable fun n : ℕ ↦ ‖(n : ℝ) ^ k.toNat * r ^ n‖ :=
    summable_norm_iff.mpr (summable_pow_mul_geometric_of_norm_lt_one k.toNat hr)
  refine summable_of_isBigO_nat hg ?_
  have h1 : (fun n : ℕ ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ k.toNat := by
    refine hO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
    rw [one_mul, ← zpow_natCast, Int.toNat_of_nonneg hk]
  have h2 : (fun n : ℕ ↦ (Real.exp (-2 * π * n * y) : ℂ)) =O[atTop] fun n : ℕ ↦ r ^ n := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Complex.norm_real, ← Real.exp_nat_mul]
    apply le_of_eq
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    ring_nf
  exact (h1.mul h2).norm_left.norm_right

/-- **`f(x + iy) = ∑ (aₙ e^{−2πny}) e^{2πinx}`.** -/
theorem hasSum_horizontal (f : ModularForm 𝒮ℒ k) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n ↦ horizCoeff f y n * fourierChar n x) (f (pt x hy)) := by
  have h := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL (pt x hy)
  convert h using 2 with n
  rw [horizCoeff, fourierChar, Function.Periodic.qParam, coe_pt, ← Complex.exp_nat_mul,
    Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The horizontal integral**: `∫₀¹ |f(x + iy)|² dx = ∑ |aₙ|² e^{−4πny}`. -/
theorem integral_norm_sq_horizontal (hk : 0 ≤ k) (f : ModularForm 𝒮ℒ k) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioc (0 : ℝ) 1, ‖f (pt x hy)‖ ^ 2 =
      ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-4 * π * n * y) := by
  have hf : ∀ x : ℝ, f (pt x hy) = ∑' n, horizCoeff f y n * fourierChar n x := fun x ↦
    (hasSum_horizontal f x hy).tsum_eq.symm
  simp_rw [hf]
  rw [integral_norm_sq_tsum_fourier (summable_norm_horizCoeff hk f hy)]
  refine tsum_congr fun n ↦ ?_
  rw [horizCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

end TauTrack.RankinSelberg
