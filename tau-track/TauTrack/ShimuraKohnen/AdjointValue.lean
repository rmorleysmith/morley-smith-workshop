module

public import TauTrack.ShimuraKohnen.AdjointRay
public import TauTrack.Haberland.PeterssonPlane
public import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Stage (d3), part two: the value of the unfolded integral, and Kohnen–Zagier from (H)

Round 12, item 1 (d3) and the reduction to (H).

**The shear.** `shearY a (t, y) = (yt + a, y)` on `ℝ × (0, ∞)` (`upperPlane`), Jacobian `y`
(`det_shearYDeriv`, TauCeti's `LinearMap.det_finTwoProd`); **`integral_shearY`**,
`integrableOn_shearY_iff` (Mathlib's change of variables), `toC_preimage_univ` (with
`Haberland.setIntegral_upperHalfPlane`, `ℍ` with `dx dy/y²`).

**Birch.** `shear_integrandD`: `y ρ_c(yt − c/4, y) = 4⁹e^{−2πv}e^{−4πvt²} y⁸(t + i)⁹ ·
χ₋₄(c) f(y(t + i) − c/4)`; `sum_chiNeg4`, **`gaussSum_chiNeg4`** (`g(χ₋₄) = 2i`),
`twistF_eq_birchOne` (`F = −(i/2)H_χ`), `birchOne_chiNeg4`, **`sum_chiM4_deltaE6`**:
`Σ_{c mod 4} χ₋₄(c) f(w − c/4) = −2i F(w)`.

**Stage (d3).** **`integral_unfoldD_deltaE6`**: `∫_ℍ unfoldD = −2i·4⁹e^{−2πv} √(π/(4πv)) Φ(i)`
(shear, Fubini on `ℝ × (0, ∞)`, `integral_gaussian`, `AdjointRay.rayF_eq`);
`sqrt_mul_integral_unfoldD`.

**Stage (d), as a theorem about `adjMu`.** **`adjFourier_deltaE6`**: for `v > 0`,
`∫₀¹ (Φ*ΔE₆)₀(u + iv) e(−u) du = b e^{−2πv}`, `b = 2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)`.

**(H) gives (D).** **`coeff_four_of_adjoint`**: if `(Φ*ΔE₆)₀ = G.hMu0`, then `c_G(4) = b`
(`LiftFourier.integral_Ico_hMu0_mul` at `m = 1`). **`kohnenZagierMinusFour_of_holomorphic`**:
`KohnenZagierMinusFour` follows from (H) alone: `(Φ*ΔE₆)_μ = G.hMu_μ` for some `G ∈ S⁺_{19/2}`.
(H) is true (Kohnen–Zagier §II), does not contain the conclusion, and has no witness yet: it is
what is open. Item 2 (`PoincareFour`) is the plan to remove it.

No other named inputs. No novelty is claimed.

**Links reached.** Kohnen–Zagier's coefficient `c(4)` of the adjoint at `D = −4` equals
`2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)`, through Birch's identity (`g(χ₋₄) = 2i`), the Gaussian, and the
central value as a ray integral; the constant agrees with
`scripts/numerics/shk_adjoint_constant.py` (round 11).

Sources: Kohnen–Zagier, *Invent. Math.* 64 (1981), §II; Birch, *J. London Math. Soc.* 44 (1969)
(twists and Gauss sums) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen

open TauCeti TauCeti.Multiquadratic CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.Haberland (toC toC_apply planeIntegrand setIntegral_upperHalfPlane
  integrableOn_upperHalfPlane_iff)

/-! ## The shear `(t, y) ↦ (yt + a, y)` of `ℝ × (0, ∞)` -/

section Shear

/-- The upper half-plane as `ℝ × (0, ∞)`. -/
abbrev upperPlane : Set (ℝ × ℝ) := univ ×ˢ Ioi 0

theorem measurableSet_upperPlane : MeasurableSet upperPlane :=
  MeasurableSet.univ.prod measurableSet_Ioi

/-- The shear `(t, y) ↦ (yt + a, y)`; it carries the ray through `t + i` to the line `Im = y`. -/
def shearY (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2 * p.1 + a, p.2)

/-- Its derivative `(dt, dy) ↦ (y dt + t dy, dy)`. -/
noncomputable def shearYDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_shearY (a : ℝ) (p : ℝ × ℝ) : HasFDerivAt (shearY a) (shearYDeriv p) p :=
  ((hasFDerivAt_snd.mul hasFDerivAt_fst).add_const a).prodMk hasFDerivAt_snd

/-- The Jacobian of the shear is `y`. -/
theorem det_shearYDeriv (p : ℝ × ℝ) : (shearYDeriv p).det = p.2 := by
  rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
  simp [shearYDeriv]

theorem shearY_image (a : ℝ) : shearY a '' upperPlane = upperPlane := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_prod, mem_univ, mem_Ioi, true_and, shearY, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨t, y', hy', -, rfl⟩
    exact hy'
  · intro hy
    refine ⟨(x - a) / y, y, hy, ?_, rfl⟩
    field_simp
    ring

theorem injOn_shearY (a : ℝ) : InjOn (shearY a) upperPlane := by
  rintro ⟨t, y⟩ hp ⟨t', y'⟩ _ h
  simp only [shearY, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hy : 0 < y := hp.2
  have h2 : y * t = y * t' := by linarith
  rw [mul_left_cancel₀ hy.ne' h2]

/-- **Change of variables along the shear**: `∫ g = ∫ y · g(yt + a, y) dt dy` on `ℝ × (0, ∞)`. -/
theorem integral_shearY (a : ℝ) (g : ℝ × ℝ → ℂ) :
    ∫ p in upperPlane, g p = ∫ p in upperPlane, (p.2 : ℂ) * g (shearY a p) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upperPlane
    (fun p _ ↦ (hasFDerivAt_shearY a p).hasFDerivWithinAt) (injOn_shearY a) g
  rw [shearY_image] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_upperPlane fun p hp ↦ ?_
  rw [det_shearYDeriv, abs_of_pos (show 0 < p.2 from hp.2), Complex.real_smul]

theorem integrableOn_shearY_iff (a : ℝ) (g : ℝ × ℝ → ℂ) :
    IntegrableOn g upperPlane ↔
      IntegrableOn (fun p ↦ (p.2 : ℂ) * g (shearY a p)) upperPlane := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_upperPlane (fun p _ ↦ (hasFDerivAt_shearY a p).hasFDerivWithinAt)
    (injOn_shearY a) g
  rw [shearY_image] at h
  rw [h]
  refine integrableOn_congr_fun (fun p hp ↦ ?_) measurableSet_upperPlane
  rw [det_shearYDeriv, abs_of_pos (show 0 < p.2 from hp.2), Complex.real_smul]

/-- `ℍ` in the coordinates `(x, y)`. -/
theorem toC_preimage_univ : toC ⁻¹' (UpperHalfPlane.coe '' univ) = upperPlane := by
  ext ⟨x, y⟩
  simp only [mem_preimage, image_univ, mem_range, mem_prod, mem_univ, mem_Ioi, true_and]
  constructor
  · rintro ⟨z, hz⟩
    have h := z.im_pos
    rw [← UpperHalfPlane.coe_im, hz, toC_apply] at h
    simpa using h
  · intro hy
    have hy' : 0 < (toC (x, y)).im := by simpa [toC_apply] using hy
    exact ⟨⟨toC (x, y), hy'⟩, rfl⟩

end Shear

/-! ## The four sheared terms and Birch's identity -/

section Birch

theorem wM4_sixteen (c : ℤ) : wM4 0 0 4 c = chiM4 c := by
  simp [wM4]

theorem qz_sixteen (t y : ℝ) (hy : 0 < y) (c : ℤ) :
    qz (y * t - c / 4) y 0 4 c = 4 * ((t : ℂ) + I) / y := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [qz]
  push_cast
  field_simp
  ring

theorem sgExp_sixteen (v t y : ℝ) (hy : 0 < y) (c : ℤ) :
    sgExp 0 (v / 4) (y * t - c / 4) y 0 0 4 c =
      ((-(2 * π * v) + -(4 * π * v) * t ^ 2 : ℝ) : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [sgExp]
  push_cast
  field_simp
  ring

theorem toC_shearY (t y : ℝ) (c : ℤ) :
    toC (shearY (-((c : ℝ) / 4)) (t, y)) = (y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4 := by
  rw [toC_apply]
  simp only [shearY]
  push_cast
  ring

theorem coe_sub_quarter (t y : ℝ) (c : ℤ) :
    (y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4 = ((y * t - c / 4 : ℝ) : ℂ) + y * I := by
  push_cast
  ring

/-- **The sheared term** for the class `[0, 4, c]`:
`y · ρ(yt − c/4, y) = 4⁹ e^{−2πv} e^{−4πvt²} y⁸ (t + i)⁹ · χ₋₄(c) f(y(t + i) − c/4)`. -/
theorem shear_integrandD (f : ℍ → ℂ) (v : ℝ) {t y : ℝ} (hy : 0 < y) (c : ℤ) :
    (y : ℂ) * planeIntegrand (integrandD 9 v f (sixteenForm c))
      (shearY (-((c : ℝ) / 4)) (t, y)) =
      (4 ^ 9 * (Real.exp (-(2 * π * v)) : ℂ) * (Real.exp (-(4 * π * v) * t ^ 2) : ℂ) *
        ((y : ℂ) ^ 8 * ((t : ℂ) + I) ^ 9)) *
      ((chiM4 c : ℂ) * f (ofComplex ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4))) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hwim : 0 < ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4).im := by
    rw [coe_sub_quarter]
    simpa using hy
  have hre : (ofComplex ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4)).re = y * t - c / 4 := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4).re = _
    rw [coe_sub_quarter]
    simp
  have him : (ofComplex ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4)).im = y := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 4).im = _
    rw [coe_sub_quarter]
    simp
  rw [planeIntegrand, toC_shearY, integrandD, termD,
    show (sixteenForm c).a = 0 from rfl, show (sixteenForm c).b = 4 from rfl,
    show (sixteenForm c).c = c from rfl, wM4_sixteen, hre, him, qz_sixteen t y hy c,
    sgExp_sixteen v t y hy c, ← ofReal_exp, Real.exp_add]
  simp only [shearY]
  push_cast
  field_simp

theorem chiNeg4_neg_one : chiNeg4 (-1) = -1 := by
  rw [chiNeg4, chiD_neg_one]
  norm_num

/-- `Σ_{a mod 4} χ₋₄(a) h(a) = h(1) − h(−1)`. -/
theorem sum_chiNeg4 (h : ZMod (-4 : ℤ).natAbs → ℂ) :
    ∑ a, chiNeg4 a * h a = h 1 - h (-1) := by
  have h0 : chiNeg4 0 = 0 := by simpa using chiNeg4_even (j := 0) rfl
  have h2 : chiNeg4 2 = 0 := by simpa using chiNeg4_even (j := 2) rfl
  have h3 : (3 : ZMod (-4 : ℤ).natAbs) = -1 := by decide
  have hu : (Finset.univ : Finset (ZMod (-4 : ℤ).natAbs)) = {0, 1, 2, 3} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0, h2, map_one, h3, chiNeg4_neg_one]
  ring

/-- **The Gauss sum of `χ₋₄`**: `g(χ₋₄) = e(1/4) − e(3/4) = 2i`. -/
theorem gaussSum_chiNeg4 : _root_.gaussSum chiNeg4 ZMod.stdAddChar = 2 * I := by
  rw [_root_.gaussSum, sum_chiNeg4, AddChar.map_neg_eq_inv]
  have h1 : ZMod.stdAddChar (1 : ZMod (-4 : ℤ).natAbs) = I := by
    have h := ZMod.stdAddChar_coe (N := (-4 : ℤ).natAbs) 1
    rw [Int.cast_one, Int.cast_one, natAbs_neg_four_cast] at h
    rw [h, show 2 * (π : ℂ) * I * 1 / 4 = π / 2 * I by ring]
    exact exp_pi_div_two_mul_I
  rw [h1, inv_I]
  ring

/-- `F = ΔE₆ ⊗ χ₋₄ = −(i/2) H_χ`, `H_χ(τ) = f(τ + 1/4) − f(τ + 3/4)` the Birch sum. -/
theorem twistF_eq_birchOne (τ : ℍ) : twistF τ = -(I / 2) * birchOne chiNeg4 deltaE6 τ := by
  rw [twistOne_apply (ψ := chiNeg4) (isPrimitive_fundamentalDiscriminantCharCast
    isFundamentalDiscr_neg_four) (fundamentalDiscriminantCharCast_isQuadratic
    isFundamentalDiscr_neg_four) deltaE6 τ, gaussSum_chiNeg4, chiNeg4_neg_one,
    natAbs_neg_four_cast]
  ring

theorem birchOne_chiNeg4 (f : ℍ → ℂ) (τ : ℍ) :
    birchOne chiNeg4 f τ = f ((1 / 4 : ℝ) +ᵥ τ) - f ((3 / 4 : ℝ) +ᵥ τ) := by
  rw [birchOne, sum_chiNeg4 (fun a ↦ f (((a.val : ℝ) / ((-4 : ℤ).natAbs : ℝ)) +ᵥ τ))]
  have h1 : (1 : ZMod (-4 : ℤ).natAbs).val = 1 := by decide
  have h3 : (-1 : ZMod (-4 : ℤ).natAbs).val = 3 := by decide
  have h4 : (((-4 : ℤ).natAbs : ℕ) : ℝ) = 4 := by norm_num
  simp only [h1, h3, h4, Nat.cast_one, Nat.cast_ofNat]

/-- Level one: `f(w − a) = f(w + 1 − a)`. -/
theorem deltaE6_ofComplex_sub {w : ℂ} (hw : 0 < w.im) (a : ℝ) :
    deltaE6 (ofComplex (w - a)) = deltaE6 ((1 - a) +ᵥ (⟨w, hw⟩ : ℍ)) := by
  have hw' : 0 < (w - a).im := by simpa using hw
  rw [ofComplex_apply_of_im_pos hw', ← SlashInvariantForm.vAdd_apply_of_mem_strictPeriods
    deltaE6 ⟨w - a, hw'⟩ one_mem_strictPeriods_SL]
  refine congrArg _ (UpperHalfPlane.ext ?_)
  rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]
  change ((1 : ℝ) : ℂ) + (w - a) = ((1 - a : ℝ) : ℂ) + w
  push_cast
  ring

/-- **Birch's identity on the four classes**:
`Σ_{c mod 4} χ₋₄(c) f(w − c/4) = −2i F(w)` for `F = f ⊗ χ₋₄`, `f = ΔE₆`. -/
theorem sum_chiM4_deltaE6 {w : ℂ} (hw : 0 < w.im) :
    ∑ c : Fin 4, (chiM4 ((c : ℕ) : ℤ) : ℂ) * deltaE6 (ofComplex (w - (((c : ℕ) : ℤ) : ℂ) / 4)) =
      -(2 * I) * twistFC w := by
  rw [Fin.sum_univ_four]
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have e0 : chiM4 0 = 0 := by decide
  have e1 : chiM4 1 = 1 := by decide
  have e2 : chiM4 2 = 0 := by decide
  have e3 : chiM4 3 = -1 := by decide
  simp only [v0, v1, v2, v3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, e0, e1, e2, e3,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, zero_add, add_zero,
    neg_one_mul, Int.cast_ofNat]
  rw [show w - 1 / 4 = w - ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
    show w - 3 / 4 = w - ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
    deltaE6_ofComplex_sub hw, deltaE6_ofComplex_sub hw, twistFC, ofComplex_apply_of_im_pos hw,
    twistF_eq_birchOne, birchOne_chiNeg4]
  norm_num
  linear_combination (deltaE6 ((3 / 4 : ℝ) +ᵥ (⟨w, hw⟩ : ℍ)) -
    deltaE6 ((1 / 4 : ℝ) +ᵥ (⟨w, hw⟩ : ℍ))) * I_sq

end Birch

/-! ## Stage (d3): the unfolded integral is a Gaussian times the ray integral -/

section Value

/-- The Gaussian weight times the ray integrand: `e^{−4πvt²} · y⁸ (t + i)⁹ F(y(t + i))`. -/
noncomputable def gaussRay (v : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-(4 * π * v) * p.1 ^ 2) : ℂ) *
    ((p.2 : ℂ) ^ 8 * ((p.1 : ℂ) + I) ^ 9 * twistFC (p.2 * ((p.1 : ℂ) + I)))

/-- The four sheared terms add up, by Birch's identity, to `−2i · 4⁹ e^{−2πv}` times
`gaussRay`. -/
theorem sum_shear_eq (v : ℝ) {t y : ℝ} (hy : 0 < y) :
    ∑ c : Fin 4, (y : ℂ) * planeIntegrand (integrandD 9 v deltaE6 (sixteenForm (c : ℕ)))
      (shearY (-((((c : ℕ) : ℤ) : ℝ) / 4)) (t, y)) =
    (4 ^ 9 * (Real.exp (-(2 * π * v)) : ℂ) * -(2 * I)) * gaussRay v (t, y) := by
  rw [Finset.sum_congr rfl fun (c : Fin 4) _ ↦
      shear_integrandD deltaE6 v (t := t) hy ((c : ℕ) : ℤ),
    ← Finset.mul_sum, sum_chiM4_deltaE6 (w := (y : ℂ) * ((t : ℂ) + I)) (by simpa using hy),
    gaussRay]
  ring

/-- **Stage (d3)**: `∫_ℍ Σ_c ρ_c dμ = −2i · 4⁹ e^{−2πv} · √(π/(4πv)) · Φ(i)` (shear, Fubini, the
Gaussian integral, and `Φ ≡ Φ(i)` on `ℍ`). -/
theorem integral_unfoldD_deltaE6 {v : ℝ} (hv : 0 < v) :
    ∫ z, unfoldD 9 v deltaE6 z =
      (4 ^ 9 * (Real.exp (-(2 * π * v)) : ℂ) * -(2 * I)) *
        ((Real.sqrt (π / (4 * π * v)) : ℂ) * (I ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 *
          ModularForm.L eighteen_pos twistF 9))) := by
  have hk : (((2 * 8 + 2 : ℕ) : ℤ)) = 2 * ((9 : ℕ) : ℤ) := by norm_num
  have hk0 : (0 : ℤ) ≤ ((2 * 8 + 2 : ℕ) : ℤ) := by positivity
  set K : ℂ := 4 ^ 9 * (Real.exp (-(2 * π * v)) : ℂ) * -(2 * I) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    have : (Real.exp (-(2 * π * v)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) this) (by simp)
  have hP : ∀ c : Fin 4, IntegrableOn
      (planeIntegrand (integrandD 9 v deltaE6 (sixteenForm (c : ℕ)))) upperPlane := by
    intro c
    have h := (integrable_integrandD hk hk0 deltaE6 hv c).integrableOn (s := univ)
    rw [integrableOn_upperHalfPlane_iff _ MeasurableSet.univ, toC_preimage_univ] at h
    exact h
  have hS : ∀ c : Fin 4, IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) *
      planeIntegrand (integrandD 9 v deltaE6 (sixteenForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 4)) p)) upperPlane :=
    fun c ↦ (integrableOn_shearY_iff _ _).1 (hP c)
  have h1 : ∫ z, unfoldD 9 v deltaE6 z = ∑ c : Fin 4, ∫ p in upperPlane, (p.2 : ℂ) *
      planeIntegrand (integrandD 9 v deltaE6 (sixteenForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 4)) p) := by
    rw [← setIntegral_univ, setIntegral_upperHalfPlane _ MeasurableSet.univ, toC_preimage_univ]
    have hfun : planeIntegrand (unfoldD 9 v deltaE6) = fun p ↦
        ∑ c : Fin 4, planeIntegrand (integrandD 9 v deltaE6 (sixteenForm (c : ℕ))) p := by
      funext p
      simp only [planeIntegrand, unfoldD, Finset.mul_sum]
    rw [hfun, integral_finsetSum _ fun c _ ↦ hP c]
    exact Finset.sum_congr rfl fun c _ ↦ integral_shearY _ _
  have hsum : IntegrableOn (fun p : ℝ × ℝ ↦ ∑ c : Fin 4, (p.2 : ℂ) *
      planeIntegrand (integrandD 9 v deltaE6 (sixteenForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 4)) p)) upperPlane :=
    integrable_finsetSum _ fun c _ ↦ hS c
  have heq : ∀ p ∈ upperPlane, (∑ c : Fin 4, (p.2 : ℂ) *
      planeIntegrand (integrandD 9 v deltaE6 (sixteenForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 4)) p)) = K * gaussRay v p := by
    rintro ⟨t, y⟩ hp
    exact sum_shear_eq v hp.2
  have hG : IntegrableOn (gaussRay v) upperPlane := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hsum K⁻¹) (fun p hp ↦ ?_)
      measurableSet_upperPlane
    rw [heq p hp, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  rw [h1, ← integral_finsetSum _ fun c _ ↦ hS c,
    setIntegral_congr_fun measurableSet_upperPlane heq, integral_const_mul]
  congr 1
  have hμ : (volume : Measure (ℝ × ℝ)).restrict upperPlane =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG' : Integrable (gaussRay v) ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    rw [← hμ]
    exact hG
  have hin : ∀ t : ℝ, ∫ y in Ioi (0 : ℝ), gaussRay v (t, y) =
      (Real.exp (-(4 * π * v) * t ^ 2) : ℂ) * (I ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 *
        ModularForm.L eighteen_pos twistF 9)) := by
    intro t
    simp only [gaussRay]
    rw [integral_const_mul]
    change _ * rayF ((t : ℂ) + I) = _
    rw [rayF_eq (by simp)]
  rw [show ∫ p in upperPlane, gaussRay v p =
      ∫ p, gaussRay v p ∂((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) by rw [← hμ],
    integral_prod _ hG']
  simp_rw [hin]
  rw [integral_mul_const, integral_complex_ofReal, integral_gaussian]

/-- **The constant `b`**: `√v · ∫_ℍ Σ_c ρ_c dμ = 2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9) · e^{−2πv}`. -/
theorem sqrt_mul_integral_unfoldD {v : ℝ} (hv : 0 < v) :
    (Real.sqrt v : ℂ) * ∫ z, unfoldD 9 v deltaE6 z =
      2 ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
        ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 * Real.exp (-(2 * π * v)) := by
  rw [integral_unfoldD_deltaE6 hv]
  have hsq : Real.sqrt v * Real.sqrt (π / (4 * π * v)) = 1 / 2 := by
    rw [← Real.sqrt_mul hv.le, show v * (π / (4 * π * v)) = (1 / 2) ^ 2 by
      field_simp
      ring, Real.sqrt_sq (by norm_num)]
  have hsqC : (Real.sqrt v : ℂ) * (Real.sqrt (π / (4 * π * v)) : ℂ) = 1 / 2 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hsq
    push_cast at h
    exact h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI9 : I ^ 9 = I := by
    rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, pow_succ, pow_mul, I_sq]
    norm_num
  rw [hI9]
  linear_combination (I ^ 2 * (4 ^ 9 * (Real.exp (-(2 * π * v)) : ℂ) * (-2) *
      ((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 * ModularForm.L eighteen_pos twistF 9)) * hsqC +
    ((4 ^ 9 * (Real.exp (-(2 * π * v)) : ℂ) * (-2) * ((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 *
      ModularForm.L eighteen_pos twistF 9) / 2) * I_sq

/-- **Stage (d), the theorem about `adjMu`**: for `v > 0`,
`∫₀¹ Φ*(ΔE₆)₀(u + iv) e(−u) du = b e^{−2πv}`, `b = 2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)`. -/
theorem adjFourier_deltaE6 {v : ℝ} (hv : 0 < v) :
    ∫ u in Set.Ico (0 : ℝ) 1, adjMu 9 0 deltaE6 (ptUV u hv) * cexp (-(2 * π * I * u)) =
      2 ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
        ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 * Real.exp (-(2 * π * v)) := by
  rw [adjFourier_eq (lam := 9) (by positivity) deltaE6 hv,
    integral_fdo_sixteen_eq (lam := 9) (by norm_num) (by positivity) deltaE6 hv,
    sqrt_mul_integral_unfoldD hv]

/-- **(H) gives (D)**: if `Φ*(ΔE₆)` is the pair of components of `G ∈ S⁺_{19/2}`, then
`c_G(4) = 2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)` (`m = 1` in `integral_Ico_hMu0_mul` at `v = 1`). -/
theorem coeff_four_of_adjoint (G : PlusCuspForm (((9 : ℕ) : ℤ) + 1))
    (hG0 : ∀ τ : ℍ, adjMu 9 0 deltaE6 τ = G.hMu0 τ) :
    G.coeff 4 = 2 ^ 9 * (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 *
      ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 := by
  have hv : (0 : ℝ) < 1 := one_pos
  have h1 := adjFourier_deltaE6 hv
  have h2 := integral_Ico_hMu0_mul G hv 1
  simp_rw [hG0, coe_ptUV] at h1
  push_cast at h2
  simp only [mul_one, one_mul, ofReal_one, ofReal_exp, ofReal_neg, ofReal_mul,
    ofReal_ofNat] at h1 h2
  rw [h1] at h2
  exact (mul_right_cancel₀ (Complex.exp_ne_zero _) h2).symm

/-- **Kohnen–Zagier at `D = −4` from (H) alone**: if the adjoint `Φ*(ΔE₆)` is the pair of
components of a plus cusp form `G ∈ S⁺_{19/2}`, then `KohnenZagierMinusFour` holds. -/
theorem kohnenZagierMinusFour_of_holomorphic (G : PlusCuspForm (((9 : ℕ) : ℤ) + 1))
    (hG0 : ∀ τ : ℍ, adjMu 9 0 deltaE6 τ = G.hMu0 τ)
    (hG1 : ∀ τ : ℍ, adjMu 9 1 deltaE6 τ = G.hMu1 τ) :
    KohnenZagierMinusFour :=
  kohnenZagierMinusFour_of_adjoint G hG0 hG1 (coeff_four_of_adjoint G hG0)

end Value

end TauTrack.ShimuraKohnen
