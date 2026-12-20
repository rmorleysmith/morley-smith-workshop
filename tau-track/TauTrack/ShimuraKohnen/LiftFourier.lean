module

public import TauTrack.ShimuraKohnen.LiftDominate
public import TauTrack.ShimuraKohnen.VIntegral
public import TauTrack.S62.StripParseval
public import TauTrack.RankinSelberg.StripLIntegral

/-!
# The `u`-integral and the strip integral of each term (round 8: CS-4, steps 4 and 5)

After the unfolding (`LiftDominate.shkLift_eq_strip'`), `Φ(z) = y ∫_{strip} G_z dμ` with
`G_z = Σ_{n ≥ 1} F_z(·; 0, n)`. Here `G_z` is split further into the `(n, j)`-family of its
Jacobi-theta terms, which is dominated and integrated term by term.

**The `j`-expansion.** `tjF` (the `j`-th term of the twisted theta series in `s`),
`twTerm_zero_n_eq_tsum_tjF`, `iteratedDeriv_tjF`
(`∂_s^λ T_j|₀ = 2iχ₋₄(n) e(jxn) e(j²τ) D_λ(v)`), `norm_tjF_le`, `hasSum_iteratedDeriv_tjF`,
`norm_iteratedDeriv_tjF_le`.

**The `(n, j)`-family.** `tT` (`F_z(τ; n, j) = h₀ \overline{∂_s^λ T_j|₀} v^{λ+½}` on `ℕ+ × ℤ`),
`hasSum_tT_j`, the majorant `majT` with `norm_tT_le` and `hasSum_majT`
(`Σ majT = |h₀| v^{λ+½} B(v) q/(1 − q)`), **`hasSum_tT`** (`Σ_{n,j} F_z = G_z`),
`exists_majorant_le`, **`tsum_lintegral_tT_ne_top`** (`Σ_{n,j} ∫_{strip} |F_z| < ∞`, through the
absorption bound `K v² e^{−πv/4}` of `LiftDominate`; no bound on the coefficients `c(4m)` is
needed), `measurable_dKer`, `tT_eq`, `measurable_tT`.

**The `u`-integral (step 4).** `hMu0_eq_qser` (`h₀ = Σ c(4m) qᵐ`), `qsummable_coeff_four`,
**`integral_Ico_qser_mul`** (`∫₀¹ g(x + iv) e(−mx) dx = b(m) e^{−2πmv}`, term-by-term integration
and orthogonality `S62.integral_Ico_exp_int`), `integral_Ico_hMu0_mul`, **`integral_Ico_tT`**
(the `u`-integral picks out `c(4j²)`).

**The strip integral.** `integral_strip_iterated` (Fubini on the strip, the argument of
`S69/StripPair`), `planeIntegrand_pt`, `integrableOn_tT`, and **`integral_strip_tT`**:
`∫_{strip} F_z(·; n, j) dμ = c(4j²) \overline{2iχ₋₄(n) e(jxn)} \overline{V_λ(y, yn/2, j)}`,
with `V_λ` the `v`-integral of `VIntegral.vKer`.

The sum over `(n, j)` and the match with Shimura's lift are in `LiftCusp.lean`.

No named inputs. No novelty is claimed.

Classical: the unfolding of Rankin (1939) and Selberg (1940); the theta lift of Shintani
(*Nagoya Math. J.* 58 (1975)) and Niwa (*Nagoya Math. J.* 56 (1975)), in Kohnen's plus-space form
(*Math. Ann.* 271 (1985)); orthogonality of `e(nx)` on `[0, 1)` `[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The `j`-terms of the `(0, n)`-kernel -/

/-- The `j`-th term of `T⁰_{(0,n)}(τ, z; s)` (`LiftUnfold.twTerm_zero_n_tsum`). -/
noncomputable def tjF (τ : ℂ) (z : ℍ) (n j : ℤ) (s : ℂ) : ℂ :=
  2 * I * chiM4 n * cexp (-(π * (z.im * n / 2 + I * s / (π * z.im)) ^ 2 / τ.im) +
    (2 * π * I * j * (2 * (z.re * n / 2 + s / (π * z.im))) + π * I * j ^ 2 * (2 * τ)))

theorem twTerm_zero_n_eq_tsum_tjF {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    twTerm 0 τ z s (0, n) = ∑' j : ℤ, tjF τ z n j s :=
  twTerm_zero_n_tsum hτ z s n

theorem differentiable_tjF (τ : ℂ) (z : ℍ) (n j : ℤ) : Differentiable ℂ (tjF τ z n j) := by
  unfold tjF; fun_prop

/-- **The `s^λ`-coefficient of the `j`-th term**:
`∂_s^λ T_j|₀ = 2iχ₋₄(n) e(jxn) e(j²τ) D_λ(y, yn/2, j; v)` (`VIntegral.dKer`). -/
theorem iteratedDeriv_tjF (τ : ℂ) (z : ℍ) (lam : ℕ) (n j : ℤ) :
    iteratedDeriv lam (tjF τ z n j) 0 = 2 * I * chiM4 n * cexp (2 * π * I * j * (z.re * n)) *
      cexp (2 * π * I * j ^ 2 * τ) * dKer lam z.im (z.im * n / 2) j τ.im := by
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfun : tjF τ z n j = fun s ↦ (2 * I * chiM4 n * cexp (2 * π * I * j * (z.re * n)) *
      cexp (2 * π * I * j ^ 2 * τ)) * cexp (-(π * (((z.im * n / 2 : ℝ) : ℂ) +
        I * s / (π * z.im)) ^ 2 / τ.im) + 4 * I * ((j : ℝ) : ℂ) * s / z.im) := by
    funext s
    unfold tjF
    rw [mul_assoc (2 * I * (chiM4 n : ℂ) * _), mul_assoc (2 * I * (chiM4 n : ℂ)),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  unfold dKer
  rw [hfun, iteratedDeriv_const_mul_field]

theorem norm_two_I_chiM4_le (n : ℤ) : ‖2 * I * ((chiM4 n : ℤ) : ℂ)‖ ≤ 2 := by
  rw [norm_mul, norm_mul, norm_I, Complex.norm_intCast]
  have := abs_chiM4_le n
  norm_num
  exact_mod_cast this

/-- `|e^{πi j²(2τ) + 2πi j (2w)}| ≤ e^{4πρ²/v} e^{−πj²v}` when `|Im w| ≤ ρ` (the termwise form of
`LiftUnfold.norm_thetaMu0_le`). -/
theorem norm_jacobiTheta₂_term_two_le {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ} {ρ : ℝ} (hw : |w.im| ≤ ρ)
    (j : ℤ) : ‖jacobiTheta₂_term j (2 * w) (2 * τ)‖ ≤
      Real.exp (4 * π * ρ ^ 2 / τ.im) * Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)) := by
  rw [norm_jacobiTheta₂_term, ← Real.exp_add, Real.exp_le_exp]
  have him : (2 * w).im = 2 * w.im := by simp
  have him2 : (2 * τ).im = 2 * τ.im := by simp
  rw [him, him2]
  have hj : -((j : ℝ) * w.im) ≤ |(j : ℝ)| * ρ := by
    have := neg_abs_le ((j : ℝ) * w.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (j : ℝ)]
  have hamgm : 4 * π * |(j : ℝ)| * ρ ≤ π * (j : ℝ) ^ 2 * τ.im + 4 * π * ρ ^ 2 / τ.im := by
    have h1 := div_nonneg (sq_nonneg (|(j : ℝ)| * τ.im - 2 * ρ)) hτ.le
    have e : (|(j : ℝ)| * τ.im - 2 * ρ) ^ 2 / τ.im =
        (j : ℝ) ^ 2 * τ.im + 4 * ρ ^ 2 / τ.im - 4 * |(j : ℝ)| * ρ := by
      have hj2 : |(j : ℝ)| ^ 2 = (j : ℝ) ^ 2 := sq_abs _
      field_simp
      linear_combination τ.im ^ 2 * hj2
    rw [e] at h1
    have h3 := mul_nonneg Real.pi_pos.le h1
    have e2 : π * ((j : ℝ) ^ 2 * τ.im + 4 * ρ ^ 2 / τ.im - 4 * |(j : ℝ)| * ρ) =
        π * (j : ℝ) ^ 2 * τ.im + 4 * π * ρ ^ 2 / τ.im - 4 * π * |(j : ℝ)| * ρ := by ring
    linarith
  have hpj : 0 ≤ π := Real.pi_pos.le
  have hj' := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ 4 * π)
  linarith

theorem tjF_eq (τ : ℂ) (z : ℍ) (n j : ℤ) (s : ℂ) :
    tjF τ z n j s = 2 * I * chiM4 n *
      (cexp (-(π * (z.im * n / 2 + I * s / (π * z.im)) ^ 2 / τ.im)) *
        jacobiTheta₂_term j (2 * (z.re * n / 2 + s / (π * z.im))) (2 * τ)) := by
  unfold tjF jacobiTheta₂_term
  rw [← Complex.exp_add]

/-- The real part of the Gaussian exponent: with `X = yn/2 − Im s/(πy)`, `Y = Re s/(πy)`,
`Re(−π(yn/2 + is/(πy))²/v) = −π(X² − Y²)/v`. -/
theorem re_gauss_exponent (y v : ℝ) (hy : y ≠ 0) (n : ℤ) (s : ℂ) :
    (-(π * ((y : ℂ) * n / 2 + I * s / (π * y)) ^ 2 / v)).re =
      -(π * ((y * n / 2 - s.im / (π * y)) ^ 2 - (s.re / (π * y)) ^ 2) / v) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  set X : ℝ := y * n / 2 - s.im / (π * y) with hX
  set Y : ℝ := s.re / (π * y) with hY
  have hw : ((y : ℂ) * n / 2 + I * s / (π * y)) = (X : ℂ) + (Y : ℂ) * I := by
    have hs' : s = (s.re : ℂ) + (s.im : ℂ) * I := (re_add_im s).symm
    rw [hs']
    simp only [hX, hY]
    push_cast
    linear_combination ((s.im : ℂ) / (π * y)) * I_sq
  rw [hw]
  have e : -(π * ((X : ℂ) + (Y : ℂ) * I) ^ 2 / v) =
      ((-(π * (X ^ 2 - Y ^ 2) / v) : ℝ) : ℂ) + ((-(2 * π * X * Y / v) : ℝ) : ℂ) * I := by
    push_cast
    linear_combination (-(π * (Y : ℂ) ^ 2 / v)) * I_sq
  rw [e]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
    add_zero]

theorem im_xi (x y : ℝ) (n : ℤ) (s : ℂ) :
    ((x : ℂ) * n / 2 + s / (π * y)).im = s.im / (π * y) := by
  have e1 : ((x : ℂ) * n / 2 + s / (π * y)) =
      ((x * n / 2 : ℝ) : ℂ) + s * (((π * y)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, add_im, ofReal_im, Complex.mul_im, ofReal_re, ofReal_im, div_eq_mul_inv]
  ring

/-- **The `j`-terms on a disc `‖s‖ ≤ S`**:
`|T_j(s)| ≤ 2 e^{πρ²/v} e^{4πρ²/v} e^{−πj²v}` with `ρ = S/(πy)`. -/
theorem norm_tjF_le {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (n j : ℤ) {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) :
    ‖tjF τ z n j s‖ ≤ 2 * Real.exp (π * (S / (π * z.im)) ^ 2 / τ.im) *
      (Real.exp (4 * π * (S / (π * z.im)) ^ 2 / τ.im) *
        Real.exp (-(π * (j : ℝ) ^ 2 * τ.im))) := by
  have hy := z.im_pos
  have hpy : 0 < π * z.im := by positivity
  rw [tjF_eq, norm_mul, norm_mul (cexp _), Complex.norm_exp, re_gauss_exponent _ _ hy.ne']
  have hθ := norm_jacobiTheta₂_term_two_le hτ (w := (z.re : ℂ) * n / 2 + s / (π * z.im))
    (ρ := S / (π * z.im)) (by
      rw [im_xi, abs_div, abs_of_pos hpy]
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm s).trans hs) hpy.le) j
  have hre : Real.exp (-(π * ((z.im * n / 2 - s.im / (π * z.im)) ^ 2 -
      (s.re / (π * z.im)) ^ 2) / τ.im)) ≤ Real.exp (π * (S / (π * z.im)) ^ 2 / τ.im) := by
    rw [Real.exp_le_exp]
    have h1 : (s.re / (π * z.im)) ^ 2 ≤ (S / (π * z.im)) ^ 2 := by
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm s).trans hs) 2
    have h2 := sq_nonneg (z.im * n / 2 - s.im / (π * z.im))
    rw [neg_le_iff_add_nonneg', ← add_div]
    refine div_nonneg ?_ hτ.le
    nlinarith [Real.pi_pos]
  calc ‖2 * I * ((chiM4 n : ℤ) : ℂ)‖ * (Real.exp (-(π * ((z.im * n / 2 - s.im / (π * z.im)) ^ 2 -
        (s.re / (π * z.im)) ^ 2) / τ.im)) *
        ‖jacobiTheta₂_term j (2 * ((z.re : ℂ) * n / 2 + s / (π * z.im))) (2 * τ)‖)
      ≤ 2 * (Real.exp (π * (S / (π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * (S / (π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)))) := by
        gcongr
        exact norm_two_I_chiM4_le n
    _ = _ := by ring

/-- **Termwise `s^λ`-coefficients of the `(0, n)`-kernel**:
`∂_s^λ T⁰_{(0,n)}|₀ = Σ_j ∂_s^λ T_j|₀` (`hasSum_iteratedDeriv_of_bound`). -/
theorem hasSum_iteratedDeriv_tjF {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (n : ℤ) :
    HasSum (fun j : ℤ ↦ iteratedDeriv lam (tjF τ z n j) 0) (twKerTerm lam 0 τ z (0, n)) := by
  have h := hasSum_iteratedDeriv_of_bound (F := fun j s ↦ tjF τ z n j s)
    (fun j ↦ differentiable_tjF τ z n j) (fun S ↦ ⟨fun j ↦ 2 *
      Real.exp (π * (S / (π * z.im)) ^ 2 / τ.im) *
      (Real.exp (4 * π * (S / (π * z.im)) ^ 2 / τ.im) * Real.exp (-(π * (j : ℝ) ^ 2 * τ.im))),
      ((summable_exp_sq_int hτ).mul_left _).mul_left _,
      fun j s hs ↦ norm_tjF_le hτ z n j hs⟩) lam 0
  unfold twKerTerm
  have hfun : (fun s ↦ twTerm 0 τ z s (0, n)) = fun s ↦ ∑' j, tjF τ z n j s :=
    funext fun s ↦ twTerm_zero_n_eq_tsum_tjF hτ z s n
  rw [hfun]
  exact h

/-- **The `j`-terms at `s = 0`, bounded** (Cauchy's estimate on `|s| = πy²/16`, termwise
`LiftUnfold.norm_twKerTerm_zero_n_le`):
`|∂_s^λ T_j|₀| ≤ λ! (16/(πy²))^λ · 2 e^{−πy²n²/(8v)} e^{πy²/(64v)} e^{−πj²v}`. -/
theorem norm_iteratedDeriv_tjF_le {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) {n : ℤ}
    (hn : 1 ≤ n) (j : ℤ) :
    ‖iteratedDeriv lam (tjF τ z n j) 0‖ ≤ lam.factorial *
      (2 * Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (8 * τ.im))) *
        (Real.exp (π * z.im ^ 2 / (64 * τ.im)) * Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)))) /
      (π * z.im ^ 2 / 16) ^ lam := by
  have hy := z.im_pos
  have hpi := Real.pi_pos
  have hR : 0 < π * z.im ^ 2 / 16 := by positivity
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le lam hR
    (differentiable_tjF τ z n j).diffContOnCl fun s hs ↦ ?_
  have hsR : ‖s‖ = π * z.im ^ 2 / 16 := mem_sphere_zero_iff_norm.mp hs
  have ha : |s.re| ≤ π * z.im ^ 2 / 16 := hsR ▸ Complex.abs_re_le_norm s
  have hb : |s.im| ≤ π * z.im ^ 2 / 16 := hsR ▸ Complex.abs_im_le_norm s
  rw [tjF_eq, norm_mul, norm_mul (cexp _), Complex.norm_exp, re_gauss_exponent _ _ hy.ne']
  set X : ℝ := z.im * n / 2 - s.im / (π * z.im) with hX
  set Y : ℝ := s.re / (π * z.im) with hY
  have hXY : z.im ^ 2 * (n : ℝ) ^ 2 / 8 ≤ X ^ 2 - Y ^ 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb' : |s.im / (π * z.im)| ≤ z.im / 16 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < π * z.im), div_le_iff₀ (by positivity)]
      nlinarith
    have ha' : |s.re / (π * z.im)| ≤ z.im / 16 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < π * z.im), div_le_iff₀ (by positivity)]
      nlinarith
    have hX1 : 7 * z.im * n / 16 ≤ X := by
      have h1 := le_abs_self (s.im / (π * z.im))
      have hyn : z.im ≤ z.im * n := by nlinarith
      simp only [hX]
      linarith
    have hY1 : Y ^ 2 ≤ (z.im / 16) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha' 2
    have hX2 : (7 * z.im * n / 16) ^ 2 ≤ X ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX1 2
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hy2 : (z.im / 16) ^ 2 ≤ z.im ^ 2 * (n : ℝ) ^ 2 / 256 := by
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg z.im)
      nlinarith
    have e : (7 * z.im * n / 16) ^ 2 = 49 * (z.im ^ 2 * (n : ℝ) ^ 2) / 256 := by ring
    have hpos : 0 ≤ z.im ^ 2 * (n : ℝ) ^ 2 := by positivity
    linarith
  have hθ := norm_jacobiTheta₂_term_two_le hτ (w := (z.re : ℂ) * n / 2 + s / (π * z.im))
    (ρ := z.im / 16) (by
      rw [im_xi, abs_div, abs_of_pos (by positivity : 0 < π * z.im), div_le_iff₀ (by positivity)]
      nlinarith) j
  have hexp : Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) ≤
      Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (8 * τ.im))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hτ]
    have h8 := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 8 * π * τ.im)
    have e1 : 8 * π * τ.im * (z.im ^ 2 * (n : ℝ) ^ 2 / 8) = π * z.im ^ 2 * (n : ℝ) ^ 2 * τ.im := by
      ring
    have e2 : 8 * π * τ.im * (X ^ 2 - Y ^ 2) = π * (X ^ 2 - Y ^ 2) * (8 * τ.im) := by ring
    linarith
  have e4 : 4 * π * (z.im / 16) ^ 2 / τ.im = π * z.im ^ 2 / (64 * τ.im) := by
    field_simp; ring
  rw [e4] at hθ
  calc ‖2 * I * ((chiM4 n : ℤ) : ℂ)‖ * (Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) *
        ‖jacobiTheta₂_term j (2 * ((z.re : ℂ) * n / 2 + s / (π * z.im))) (2 * τ)‖)
      ≤ 2 * (Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (8 * τ.im))) *
          (Real.exp (π * z.im ^ 2 / (64 * τ.im)) * Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)))) := by
        gcongr
        exact norm_two_I_chiM4_le n
    _ = _ := by ring

/-! ## The `(n, j)`-family on the strip -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- **The `(n, j)`-term of `G_z`**: `F_z(τ; n, j) = h₀(τ) \overline{∂_s^λ T_j|₀} v^{k−½}`. -/
noncomputable def tT (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℂ :=
  H.hMu0 τ * conj (iteratedDeriv lam (tjF τ z ((p.1 : ℕ) : ℤ) p.2) 0) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem hasSum_tT_j (z τ : ℍ) (n : ℕ+) :
    HasSum (fun j : ℤ ↦ tT H z (n, j) τ) (termDensity H z τ (0, ((n : ℕ) : ℤ))) := by
  rw [termDensity_zero_n]
  have h := ((Complex.hasSum_conj'.mpr (hasSum_iteratedDeriv_tjF (τ := (τ : ℂ)) τ.im_pos z lam
    ((n : ℕ) : ℤ))).mul_left (H.hMu0 τ)).mul_right (((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
  unfold tT
  exact h

/-- The majorant of the `(n, j)`-term: `|h₀| v^{k−½} λ! (16/(πy²))^λ 2 e^{πy²/(64v)} e^{−πj²v} qⁿ`,
`q = e^{−πy²/(8v)}`. -/
noncomputable def majT (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℝ :=
  ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
    (lam.factorial * (2 * Real.exp (π * z.im ^ 2 / (64 * τ.im)) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * τ.im))) / (π * z.im ^ 2 / 16) ^ lam) *
    Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (p.1 : ℕ)

theorem majT_nonneg (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : 0 ≤ majT H z p τ := by
  have := z.im_pos
  have := τ.im_pos
  unfold majT
  positivity

theorem norm_tT_le (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ‖tT H z p τ‖ ≤ majT H z p τ := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have hV : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  unfold tT majT
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hV]
  have hK := norm_iteratedDeriv_tjF_le τ.im_pos z lam (n := ((p.1 : ℕ) : ℤ))
    (by exact_mod_cast p.1.pos) p.2
  simp only [UpperHalfPlane.coe_im] at hK
  have hq : Real.exp (-(π * z.im ^ 2 * (((p.1 : ℕ) : ℤ) : ℝ) ^ 2 / (8 * τ.im))) ≤
      Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (p.1 : ℕ) := by
    have := exp_neg_mul_sq_le_pow (b := π * z.im ^ 2 / (8 * τ.im)) (by positivity) p.1
    convert this using 3
    push_cast
    ring
  set A := Real.exp (-(π * z.im ^ 2 * (((p.1 : ℕ) : ℤ) : ℝ) ^ 2 / (8 * τ.im)))
  set B := lam.factorial * (2 * Real.exp (π * z.im ^ 2 / (64 * τ.im)) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * τ.im))) / (π * z.im ^ 2 / 16) ^ lam with hB
  have hB0 : 0 ≤ B := by positivity
  have hK' : ‖iteratedDeriv lam (tjF (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ ≤
      B * Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (p.1 : ℕ) := by
    refine hK.trans ?_
    calc lam.factorial * (2 * A * (Real.exp (π * z.im ^ 2 / (64 * τ.im)) *
          Real.exp (-(π * (p.2 : ℝ) ^ 2 * τ.im)))) / (π * z.im ^ 2 / 16) ^ lam = B * A := by
          rw [hB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hB0
  calc ‖H.hMu0 τ‖ * ‖iteratedDeriv lam (tjF (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      = ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
          ‖iteratedDeriv lam (tjF (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ := by ring
    _ ≤ ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
          (B * Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (p.1 : ℕ)) :=
        mul_le_mul_of_nonneg_left hK' (by positivity)
    _ = _ := by ring

/-- `Σ_{n, j} majT = |h₀| v^{k−½} B(v) q (1 − q)⁻¹` (the majorant of
`LiftDominate.norm_unfoldG_le`). -/
theorem hasSum_majT (z τ : ℍ) :
    HasSum (fun p ↦ majT H z p τ) (‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) * kerB lam z τ.im *
      (Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) *
        (1 - Real.exp (-(π * z.im ^ 2 / (8 * τ.im))))⁻¹)) := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have hq1 := exp_neg_lt_one (x := π * z.im ^ 2 / (8 * τ.im)) (by positivity)
  have hP := hasSum_pow_pnat (Real.exp_pos (-(π * z.im ^ 2 / (8 * τ.im)))).le hq1
  have hJ := (summable_exp_sq_int hv).hasSum
  have hS : Summable fun p : ℕ+ × ℤ ↦ Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (p.1 : ℕ) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * τ.im)) :=
    Summable.mul_of_nonneg (f := fun n : ℕ+ ↦ Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (n : ℕ))
      (g := fun j : ℤ ↦ Real.exp (-(π * (j : ℝ) ^ 2 * τ.im))) hP.summable hJ.summable
      (fun n ↦ pow_nonneg (Real.exp_pos _).le _) fun j ↦ (Real.exp_pos _).le
  have hprod := HasSum.mul (f := fun n : ℕ+ ↦ Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (n : ℕ))
    (g := fun j : ℤ ↦ Real.exp (-(π * (j : ℝ) ^ 2 * τ.im))) hP hJ hS
  have h2 := hprod.mul_left (‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
    (lam.factorial * (2 * Real.exp (π * z.im ^ 2 / (64 * τ.im))) / (π * z.im ^ 2 / 16) ^ lam))
  have hfun : (fun p ↦ majT H z p τ) = fun p : ℕ+ × ℤ ↦ ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
      (lam.factorial * (2 * Real.exp (π * z.im ^ 2 / (64 * τ.im))) / (π * z.im ^ 2 / 16) ^ lam) *
      (Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (p.1 : ℕ) *
        Real.exp (-(π * (p.2 : ℝ) ^ 2 * τ.im))) := by
    funext p
    unfold majT
    ring
  rw [hfun]
  convert h2 using 1
  unfold kerB
  ring

theorem hasSum_tT (z τ : ℍ) : HasSum (fun p ↦ tT H z p τ) (unfoldG H z τ) := by
  have hs : Summable fun p ↦ tT H z p τ :=
    Summable.of_norm_bounded (hasSum_majT H z τ).summable fun p ↦ norm_tT_le H z p τ
  have h := hs.tsum_prod' fun n ↦ (hasSum_tT_j H z τ n).summable
  convert hs.hasSum using 1
  rw [h]
  exact tsum_congr fun n ↦ (hasSum_tT_j H z τ n).tsum_eq.symm

/-! ## The strip integral of the majorant -/

/-- **The majorant, absorbed**: `|h₀| v^{k−½} B(v) q (1 − q)⁻¹ ≤ K v² e^{−πv/4}` on all of `ℍ`
(the estimate of `LiftDominate.exists_norm_unfoldG_le`, for the majorant of the `(n, j)`-family). -/
theorem exists_majorant_le (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∃ K, 0 ≤ K ∧ ∀ τ : ℍ, ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) * kerB lam z τ.im *
      (Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) *
        (1 - Real.exp (-(π * z.im ^ 2 / (8 * τ.im))))⁻¹) ≤
      K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im))) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_hMu0_le H hk
  have hy := z.im_pos
  have hc : 0 < 7 * π * z.im ^ 2 / 64 := by positivity
  set K₀ := A * (lam.factorial * 2 * (3 + 2 / π) * (1 + 8 / (π * z.im ^ 2)) /
    (π * z.im ^ 2 / 16) ^ lam) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set M := 2 * lam + 4 with hM
  refine ⟨K₀ * ((M + 2).factorial / min (π / 4) (7 * π * z.im ^ 2 / 64) ^ (M + 2)),
    by have := lt_min (by positivity : 0 < π / 4) hc; positivity, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set w := v + v⁻¹ with hw
  have hw1 : 1 ≤ w := one_le_add_inv hv
  have hvw : v ≤ w := by have := inv_pos.mpr hv; linarith
  have hiw : v⁻¹ ≤ w := by linarith
  set q := Real.exp (-(π * z.im ^ 2 / (8 * v))) with hqdef
  have hx : 0 < π * z.im ^ 2 / (8 * v) := by positivity
  have hq1 : q < 1 := exp_neg_lt_one hx
  set Θ := ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * v)) with hΘdef
  have hΘ0 : 0 ≤ Θ := tsum_nonneg fun j ↦ (Real.exp_pos _).le
  -- the four factor bounds
  have hh := hA τ
  have hV : v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ (lam + 1) := by
    calc v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ ((lam : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow hv.le hvw (by positivity)
      _ ≤ w ^ (((lam + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
      _ = w ^ (lam + 1) := Real.rpow_natCast _ _
  have hΘ : Θ ≤ (3 + 2 / π) * w := by
    have h := tsum_exp_sq_int_le hv
    have e : 2 / (π * v) = 2 / π * v⁻¹ := by field_simp
    have h2 : 2 / π * v⁻¹ ≤ 2 / π * w := mul_le_mul_of_nonneg_left hiw (by positivity)
    nlinarith
  have hq : (1 - q)⁻¹ ≤ (1 + 8 / (π * z.im ^ 2)) * w := by
    have h := inv_one_sub_exp_neg_le hx
    have e : 1 / (π * z.im ^ 2 / (8 * v)) = 8 / (π * z.im ^ 2) * v := by field_simp
    have h2 : 8 / (π * z.im ^ 2) * v ≤ 8 / (π * z.im ^ 2) * w :=
      mul_le_mul_of_nonneg_left hvw (by positivity)
    rw [e] at h
    nlinarith
  have hexp : Real.exp (π * z.im ^ 2 / (64 * v)) * q = Real.exp (-(7 * π * z.im ^ 2 / 64 / v)) := by
    rw [hqdef, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hq0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hL1 : ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) :=
    mul_le_mul hh hV (Real.rpow_nonneg hv.le _) (by positivity)
  have hL2 : ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 2 / π) * w) :=
    mul_le_mul hL1 hΘ hΘ0 (by positivity)
  have hL3 : ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 2 / π) * w) *
        ((1 + 8 / (π * z.im ^ 2)) * w) :=
    mul_le_mul hL2 hq hq0 (by positivity)
  have hE0 : 0 ≤ lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
      Real.exp (-(7 * π * z.im ^ 2 / 64 / v)) := by positivity
  calc ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * kerB lam z v * (q * (1 - q)⁻¹)
      = ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
            (Real.exp (π * z.im ^ 2 / (64 * v)) * q)) := by
        unfold kerB; ring
    _ = ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
            Real.exp (-(7 * π * z.im ^ 2 / 64 / v))) := by rw [hexp]
    _ ≤ (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 2 / π) * w) *
          ((1 + 8 / (π * z.im ^ 2)) * w) *
          (lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
            Real.exp (-(7 * π * z.im ^ 2 / 64 / v))) :=
        mul_le_mul_of_nonneg_right hL3 hE0
    _ = K₀ * (w ^ M * Real.exp (-(π * v / 2)) * Real.exp (-(7 * π * z.im ^ 2 / 64 / v))) := by
        rw [hK₀, hM]; ring
    _ ≤ K₀ * ((M + 2).factorial / min (π / 4) (7 * π * z.im ^ 2 / 64) ^ (M + 2) *
          (v ^ 2 * Real.exp (-(π / 4 * v)))) :=
        mul_le_mul_of_nonneg_left (absorb_le hv hc M) hK₀0
    _ = _ := by ring

open TauTrack.RankinSelberg in
theorem measurable_majT (z : ℍ) (p : ℕ+ × ℤ) : Measurable (majT H z p) := by
  have h1 : Measurable fun τ : ℍ ↦ H.hMu0 τ := (continuous_hMu0 H).measurable
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  unfold majT
  fun_prop

/-- **The `(n, j)`-family is absolutely integrable on the strip**:
`Σ_{n, j} ∫_{strip} |F_z(·; n, j)| dμ < ∞`. -/
theorem tsum_lintegral_tT_ne_top (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∑' p, ∫⁻ τ in TauTrack.RankinSelberg.strip, ‖tT H z p τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_majorant_le H hk z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4)) ?_
  calc ∑' p, ∫⁻ τ in TauTrack.RankinSelberg.strip, ‖tT H z p τ‖ₑ
      ≤ ∑' p, ∫⁻ τ in TauTrack.RankinSelberg.strip, ENNReal.ofReal (majT H z p τ) :=
        tsum_le_tsum fun p ↦ lintegral_mono fun τ ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_tT_le H z p τ)
    _ = ∫⁻ τ in TauTrack.RankinSelberg.strip, ∑' p, ENNReal.ofReal (majT H z p τ) :=
        (lintegral_tsum fun p ↦ (measurable_majT H z p).ennreal_ofReal.aemeasurable).symm
    _ = ∫⁻ τ in TauTrack.RankinSelberg.strip, ENNReal.ofReal (∑' p, majT H z p τ) := by
        refine lintegral_congr fun τ ↦ ?_
        exact (ENNReal.ofReal_tsum_of_nonneg (majT_nonneg H z · τ)
          (hasSum_majT H z τ).summable).symm
    _ ≤ ∫⁻ τ in TauTrack.RankinSelberg.strip,
          ENNReal.ofReal (K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im)))) :=
        lintegral_mono fun τ ↦ ENNReal.ofReal_le_ofReal ((hasSum_majT H z τ).tsum_eq ▸ hK τ)

/-! ## Measurability of the `(n, j)`-terms -/

/-- The iterated derivatives of a family of entire functions, measurable in the parameter, are
measurable in the parameter (limits of difference quotients). -/
theorem measurable_iteratedDeriv_family {α : Type*} [MeasurableSpace α] {F : α → ℂ → ℂ}
    (hF : ∀ a, Differentiable ℂ (F a)) (hm : ∀ w, Measurable fun a ↦ F a w) (k : ℕ) (w : ℂ) :
    Measurable fun a ↦ iteratedDeriv k (F a) w := by
  induction k generalizing w with
  | zero => simpa using hm w
  | succ k ih =>
    refine measurable_of_tendsto_metrizable
      (f := fun (m : ℕ) a ↦ (1 / ((m : ℂ) + 1))⁻¹ •
        (iteratedDeriv k (F a) (w + 1 / ((m : ℂ) + 1)) - iteratedDeriv k (F a) w))
      (fun m ↦ ((ih _).sub (ih _)).const_smul ((1 / ((m : ℂ) + 1))⁻¹))
      (tendsto_pi_nhds.mpr fun a ↦ ?_)
    rw [iteratedDeriv_succ]
    have h := ((differentiable_iteratedDeriv_of_differentiable (hF a) k) w).hasDerivAt
    have hseq : Tendsto (fun m : ℕ ↦ 1 / ((m : ℂ) + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun m ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
      exact_mod_cast Nat.succ_ne_zero m
    exact h.tendsto_slope_zero.comp hseq

theorem measurable_dKer (lam : ℕ) (y w₀ j : ℝ) : Measurable (dKer lam y w₀ j) :=
  measurable_iteratedDeriv_family
    (F := fun (v : ℝ) s ↦ cexp (-(π * (w₀ + I * s / (π * y)) ^ 2 / v) + 4 * I * j * s / y))
    (fun v ↦ by fun_prop) (fun s ↦ by fun_prop) lam 0

theorem tT_eq (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : tT H z p τ = H.hMu0 τ *
    conj (2 * I * chiM4 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
      cexp (2 * π * I * p.2 ^ 2 * τ) * dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2 τ.im) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  unfold tT
  rw [iteratedDeriv_tjF]
  rfl

theorem measurable_tT (z : ℍ) (p : ℕ+ × ℤ) : Measurable (tT H z p) := by
  have h1 : Measurable fun τ : ℍ ↦ H.hMu0 τ := (continuous_hMu0 H).measurable
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  have h3 : Measurable fun τ : ℍ ↦ (τ : ℂ) := UpperHalfPlane.continuous_coe.measurable
  have h4 : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have h5 : Measurable fun τ : ℍ ↦
      dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2 τ.im := (measurable_dKer _ _ _ _).comp h2
  have e : tT H z p = fun τ : ℍ ↦ H.hMu0 τ *
      conj (2 * I * chiM4 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * p.2 ^ 2 * τ) * dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2 τ.im) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := funext (tT_eq H z p)
  rw [e]
  fun_prop

/-! ## The `u`-integral: orthogonality picks `c(4j²)` -/

theorem hMu0_eq_qser (τ : ℂ) : H.hMu0 τ = qser (fun m ↦ H.coeff (4 * m)) τ := by
  unfold PlusCuspForm.hMu0 qser
  symm
  have hinj : Function.Injective (fun m : ℤ ↦ 4 * m) := fun a b h ↦ by
    simpa using h
  have hsupp : Function.support (fun N : ℤ ↦ resPart H.coeff 0 N *
      cexp (2 * π * I * (N * (τ / 4)))) ⊆ Set.range (fun m : ℤ ↦ 4 * m) := by
    intro N hN
    simp only [Function.mem_support, resPart] at hN
    split_ifs at hN with h
    · exact ⟨N / 4, by simp only; omega⟩
    · exact absurd (zero_mul _) hN
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m ↦ ?_
  simp only [resPart, show (4 * m) % 4 = 0 by omega, ↓reduceIte]
  congr 2
  push_cast
  ring

theorem qsummable_coeff_four (H : PlusCuspForm ((lam : ℤ) + 1)) :
    QSummable fun m ↦ H.coeff (4 * m) := by
  intro y hy
  have hinj : Function.Injective (fun m : ℤ ↦ 4 * m) := fun a b h ↦ by
    simpa using h
  refine ((H.qsummable (y / 4) (by positivity)).comp_injective hinj).congr fun m ↦ ?_
  simp only [Function.comp]
  congr 2
  push_cast
  ring

theorem coeff_four_nonpos (H : PlusCuspForm ((lam : ℤ) + 1)) :
    ∀ m ≤ 0, H.coeff (4 * m) = 0 := fun m hm ↦ H.coeff_nonpos _ (by omega)

/-- **The `q`-coefficients by orthogonality**: `∫₀¹ g(x + iv) e(−mx) dx = b(m) e^{−2πmv}` for
`g = Σ b(n) qⁿ` (`∫₀¹ e(kx) dx = δ_{k0}`, `S62.integral_Ico_exp_int`). -/
theorem integral_Ico_qser_mul {b : ℤ → ℂ} (hb : QSummable b) {v : ℝ}
    (hv : 0 < v) (m : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, qser b ((x : ℂ) + v * I) * cexp (-(2 * π * I * m * x)) =
      b m * Real.exp (-(2 * π * m * v)) := by
  set f : ℤ → ℝ → ℂ := fun N x ↦ (b N * Real.exp (-(2 * π * N * v))) *
    cexp (2 * π * I * ((N - m : ℤ) : ℂ) * x) with hf
  have hpt : ∀ x : ℝ, qser b ((x : ℂ) + v * I) * cexp (-(2 * π * I * m * x)) = ∑' N, f N x := by
    intro x
    unfold qser
    rw [← tsum_mul_right]
    refine tsum_congr fun N ↦ ?_
    simp only [hf]
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, mul_assoc (b N), ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination (2 * π * (N : ℂ) * v) * I_sq
  have hnorm : ∀ N x, ‖f N x‖ = ‖b N‖ * Real.exp (-(2 * π * N * v)) := by
    intro N x
    simp only [hf]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
    simp
  have hmeas : ∀ N, AEStronglyMeasurable (f N) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    fun N ↦ (by simp only [hf]; fun_prop : Continuous (f N)).aestronglyMeasurable
  have hsum : Summable fun N : ℤ ↦ ‖b N‖ * Real.exp (-(2 * π * N * v)) := hb v hv
  have hfin : ∑' N, ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖f N x‖ₑ ≠ ⊤ := by
    have e : ∀ N, ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖f N x‖ₑ =
        ENNReal.ofReal (‖b N‖ * Real.exp (-(2 * π * N * v))) := by
      intro N
      simp_rw [← ofReal_norm, hnorm]
      simp [Real.volume_Ico]
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ hpt x), integral_tsum hmeas hfin]
  have hval : ∀ N, ∫ x in Set.Ico (0 : ℝ) 1, f N x =
      if N = m then b m * Real.exp (-(2 * π * m * v)) else 0 := by
    intro N
    simp only [hf]
    rw [integral_const_mul, TauTrack.Siegel.integral_Ico_exp_int]
    by_cases h : N = m
    · subst h; simp
    · simp [h, sub_eq_zero]
  simp_rw [hval]
  exact tsum_ite_eq m _

theorem integral_Ico_hMu0_mul {v : ℝ} (hv : 0 < v) (m : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, H.hMu0 ((x : ℂ) + v * I) * cexp (-(2 * π * I * m * x)) =
      H.coeff (4 * m) * Real.exp (-(2 * π * m * v)) := by
  simp_rw [hMu0_eq_qser]
  exact integral_Ico_qser_mul (qsummable_coeff_four H) hv m

theorem conj_cexp_sq_mul (j : ℤ) (x v : ℝ) :
    conj (cexp (2 * π * I * (j : ℂ) ^ 2 * ((x : ℂ) + v * I))) =
      cexp (-(2 * π * I * ((j ^ 2 : ℤ) : ℂ) * x)) *
        ((Real.exp (-(2 * π * (j : ℝ) ^ 2 * v)) : ℝ) : ℂ) := by
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_pow, map_intCast,
    map_ofNat]
  push_cast
  linear_combination (2 * π * (j : ℂ) ^ 2 * v) * I_sq

open TauTrack.RankinSelberg in
/-- **The `u`-integral of the `(n, j)`-term**:
`∫₀¹ F_z(x + iv; n, j) dx = c(4j²) \overline{2iχ₋₄(n) e(jxn) D_λ(v)} e^{−4πj²v} v^{k−½}`. -/
theorem integral_Ico_tT (z : ℍ) (p : ℕ+ × ℤ) {v : ℝ} (hv : 0 < v) :
    ∫ x in Set.Ico (0 : ℝ) 1, tT H z p (pt x hv) = H.coeff (4 * p.2 ^ 2) *
      conj (2 * I * chiM4 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2 v) *
      ((Real.exp (-(4 * π * (p.2 : ℝ) ^ 2 * v)) * v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  set A := 2 * I * (chiM4 ((p.1 : ℕ) : ℤ) : ℂ) *
    cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
    dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2 v with hA
  have hpt : ∀ x : ℝ, tT H z p (pt x hv) =
      (H.hMu0 ((x : ℂ) + v * I) * cexp (-(2 * π * I * ((p.2 ^ 2 : ℤ) : ℂ) * x))) *
      (conj A * ((Real.exp (-(2 * π * (p.2 : ℝ) ^ 2 * v)) * v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro x
    rw [tT_eq, im_pt, coe_pt]
    have e : 2 * I * (chiM4 ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * (p.2 : ℂ) ^ 2 * ((x : ℂ) + v * I)) *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2 v =
        A * cexp (2 * π * I * (p.2 : ℂ) ^ 2 * ((x : ℂ) + v * I)) := by
      rw [hA]; ring
    rw [e, map_mul, conj_cexp_sq_mul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ hpt x), integral_mul_const,
    integral_Ico_hMu0_mul H hv]
  have hE : Real.exp (-(2 * π * ((p.2 ^ 2 : ℤ) : ℝ) * v)) *
      Real.exp (-(2 * π * (p.2 : ℝ) ^ 2 * v)) = Real.exp (-(4 * π * (p.2 : ℝ) ^ 2 * v)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [← hE]
  push_cast
  ring

/-! ## The strip integral of each `(n, j)`-term -/

open TauTrack.RankinSelberg TauTrack.Haberland in
/-- **Fubini on the strip**: `∫_{strip} F dμ = ∫_{v > 0} ∫_{[0, 1)} F(x + iv) dx dv/v²` (the
argument of `S69/StripPair.integral_strip_eq_iterated`, for any integrable `F`). -/
theorem integral_strip_iterated (F : ℍ → ℂ) (hint : IntegrableOn F strip) :
    ∫ τ in strip, F τ =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ico (0 : ℝ) 1, planeIntegrand F (x, y) := by
  rw [setIntegral_upperHalfPlane _ measurableSet_strip, toC_preimage_strip]
  rw [integrableOn_upperHalfPlane_iff _ measurableSet_strip, toC_preimage_strip] at hint
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact hint

open TauTrack.RankinSelberg TauTrack.Haberland in
theorem planeIntegrand_pt (F : ℍ → ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    planeIntegrand F (x, y) = ((y ^ 2 : ℝ) : ℂ)⁻¹ * F (pt x hy) := by
  rw [planeIntegrand, ofComplex_toC (p := (x, y)) hy]
  push_cast
  rfl

open TauTrack.RankinSelberg in
theorem integrableOn_tT (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) :
    IntegrableOn (tT H z p) strip :=
  ⟨(measurable_tT H z p).aestronglyMeasurable,
    lt_of_le_of_lt (le_tsum (fun p ↦ ∫⁻ τ in strip, ‖tT H z p τ‖ₑ) p)
      (lt_top_iff_ne_top.mpr (tsum_lintegral_tT_ne_top H hk z))⟩

open TauTrack.RankinSelberg TauTrack.Haberland in
/-- **The strip integral of the `(n, j)`-term**:
`∫_{strip} F_z(·; n, j) dμ = c(4j²) \overline{2iχ₋₄(n) e(jxn)} \overline{V_λ(y, yn/2, j)}`. -/
theorem integral_strip_tT (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) :
    ∫ τ in strip, tT H z p τ = H.coeff (4 * p.2 ^ 2) *
      conj (2 * I * chiM4 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ)))) *
      conj (vKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2) := by
  rw [integral_strip_iterated _ (integrableOn_tT H hk z p)]
  have hin : ∀ y ∈ Set.Ioi (0 : ℝ), ∫ x in Set.Ico (0 : ℝ) 1, planeIntegrand (tT H z p) (x, y) =
      H.coeff (4 * p.2 ^ 2) *
        conj (2 * I * chiM4 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ)))) *
        conj (((y ^ ((lam : ℝ) - 3 / 2) * Real.exp (-(4 * π * (p.2 : ℝ) ^ 2 * y)) : ℝ) : ℂ) *
          dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / 2) p.2 y) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
      integral_const_mul, integral_Ico_tT H z p hy']
    have hr : y ^ ((lam : ℝ) + 1 / 2) = y ^ ((lam : ℝ) - 3 / 2) * y ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hy']
      norm_num
      ring_nf
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy'.ne'
    rw [hr]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul, integral_conj]
  rfl

end TauTrack.ShimuraKohnen
