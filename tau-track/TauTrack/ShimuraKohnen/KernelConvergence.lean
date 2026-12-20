module

public import TauTrack.ShimuraKohnen.ThetaKernel

/-!
# Absolute convergence of the theta kernel (stage 2, pointwise)

For `z = x + iy ∈ ℍ` write `L₁ = Re Q(z,1)/y`, `L₂ = Im Q(z,1)/y = 2ax + b` and `L₃ = Q_z`
(`hypR`, the real form of `ThetaKernel.hyp`). Then

* **`majorant_eq`**: `Δ(Q) + 2Q_z² = L₁² + L₂² + L₃²`, the Siegel majorant at `z`, a sum of three
  squares of linear forms in `(a, b, c)`;
* **`majorant_lower`**: `a² + b² + c² ≤ K(z)·(Δ(Q) + 2Q_z²)` with an explicit `K(z)` (`majK`),
  by solving for `(a, b, c)`: `2ya = L₃ − L₁`, `b = L₂ − 2ax`, `c = yL₃ − a|z|² − bx`;
* **`summable_kernelTerm`**: for bounded class weights `W` and any profile with Gaussian decay
  `‖G(Δ, Q_z)‖ ≤ M e^{−β(Δ + 2Q_z²)}`, the kernel `Σ_Q W(Q)\overline{Q(z,1)}^λ y^{−2λ}G(Δ, Q_z)`
  converges absolutely (polynomial growth is absorbed by `xⁿ/n! ≤ eˣ`; the lattice sum is a product
  of three Jacobi theta series, Mathlib's `summable_jacobiTheta₂_term_iff`);
* **`summable_niwaKernel`**: in particular for Niwa's profile
  `G_τ(Δ, r) = e(uΔ/4) e^{−πv(Δ + 2r²)/2}` (`niwaG`), at every `τ = u + iv` and `z ∈ ℍ`.

Together with `ThetaKernel.kernel_smul` this gives a well-defined kernel, modular of weight `2λ`
in `z`. Local uniformity in `(τ, z)` (for continuity and the integral over `Γ₀(4)\ℍ`) follows the
same bound with `K(z)` and `β = πv/2` bounded on compacta; that, the `τ`-transformation and the
unfolding are the open steps (construction sheet in `ThetaKernel.lean`).

Classical: Siegel's majorant (Siegel 1951); Niwa (1975), Kohnen (1980) `[memory]`.
-/

@[expose] public section

open Complex UpperHalfPlane TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups ComplexConjugate Nat

namespace TauTrack.ShimuraKohnen

/-- `Q_z = (a|z|² + b Re z + c)/Im z`, as a real number. -/
noncomputable def hypR (Q : BQF) (z : ℍ) : ℝ :=
  ((Q.a : ℝ) * (z.re ^ 2 + z.im ^ 2) + Q.b * z.re + Q.c) / z.im

theorem hyp_eq_hypR (Q : BQF) (z : ℍ) : hyp Q z = (hypR Q z : ℂ) := by
  have hh : hermC Q z = (((Q.a : ℝ) * (z.re ^ 2 + z.im ^ 2) + Q.b * z.re + Q.c : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re]
      simp [hermC, Complex.mul_re, Complex.mul_im]
      ring
    · rw [ofReal_im]
      simp [hermC, Complex.mul_re, Complex.mul_im]
      ring
  rw [hyp, hh, imC_eq, hypR]
  push_cast
  rfl

/-- `|Q(z, 1)|² = y²(Q_z² + Δ)`. -/
theorem normSq_evalC (Q : BQF) (z : ℍ) :
    normSq (evalC Q z) = z.im ^ 2 * (hypR Q z ^ 2 + Q.discrim) := by
  have h := evalC_mul_conj Q z
  rw [mul_conj, hyp_eq_hypR, imC_eq] at h
  exact_mod_cast h

/-- The constant of `majorant_lower`. -/
noncomputable def majK (z : ℍ) : ℝ :=
  1 / (2 * z.im ^ 2) + (2 + 8 * z.re ^ 2 * (1 / (2 * z.im ^ 2))) +
    3 * (z.im ^ 2 + (z.re ^ 2 + z.im ^ 2) ^ 2 * (1 / (2 * z.im ^ 2)) +
      z.re ^ 2 * (2 + 8 * z.re ^ 2 * (1 / (2 * z.im ^ 2))))

theorem majK_pos (z : ℍ) : 0 < majK z := by
  have := z.im_pos
  unfold majK
  positivity

/-- **The majorant is the sum of three squares**: `Δ + 2Q_z² = L₁² + L₂² + Q_z²`. -/
theorem majorant_eq (Q : BQF) (z : ℍ) :
    (Q.discrim : ℝ) + 2 * hypR Q z ^ 2 =
      (((Q.a : ℝ) * (z.re ^ 2 - z.im ^ 2) + Q.b * z.re + Q.c) / z.im) ^ 2 +
        (2 * Q.a * z.re + Q.b) ^ 2 + hypR Q z ^ 2 := by
  have hy := z.im_pos.ne'
  rw [hypR, BinaryQuadraticForm.discrim_def, discrim]
  push_cast
  field_simp
  ring

/-- **The majorant dominates the coefficients**: `a² + b² + c² ≤ K(z)(Δ + 2Q_z²)`. -/
theorem majorant_lower (Q : BQF) (z : ℍ) :
    (Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2 ≤
      majK z * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) := by
  have hy := z.im_pos
  set x := z.re
  set y := z.im
  set a : ℝ := ((Q.a : ℤ) : ℝ)
  set b : ℝ := ((Q.b : ℤ) : ℝ)
  set c : ℝ := ((Q.c : ℤ) : ℝ)
  set L1 := (a * (x ^ 2 - y ^ 2) + b * x + c) / y
  set L2 := 2 * a * x + b
  set L3 := hypR Q z
  set S := (Q.discrim : ℝ) + 2 * L3 ^ 2
  have hS : S = L1 ^ 2 + L2 ^ 2 + L3 ^ 2 := majorant_eq Q z
  have ha : 2 * y * a = L3 - L1 := by
    simp only [L3, L1, hypR]
    field_simp
    ring
  have hc : c = y * L3 - a * (x ^ 2 + y ^ 2) - b * x := by
    simp only [L3, hypR]
    field_simp
    ring
  have hP : 1 / (2 * y ^ 2) * S = S / (2 * y ^ 2) := by ring
  have h1 : a ^ 2 ≤ S * (1 / (2 * y ^ 2)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have hsq : (2 * y * a) ^ 2 = (L3 - L1) ^ 2 := by rw [ha]
    nlinarith [hsq, hS, sq_nonneg (L3 + L1), sq_nonneg L2]
  have h2 : b ^ 2 ≤ S * (2 + 8 * x ^ 2 * (1 / (2 * y ^ 2))) := by
    have hb : b = L2 - 2 * a * x := by simp only [L2]; ring
    have hx : x ^ 2 * a ^ 2 ≤ x ^ 2 * (S * (1 / (2 * y ^ 2))) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
    rw [hb]
    nlinarith [sq_nonneg (L2 + 2 * a * x), sq_nonneg L1, sq_nonneg L3]
  have h3 : c ^ 2 ≤ 3 * (y ^ 2 * S + (x ^ 2 + y ^ 2) ^ 2 * (S * (1 / (2 * y ^ 2))) +
      x ^ 2 * (S * (2 + 8 * x ^ 2 * (1 / (2 * y ^ 2))))) := by
    have e1 : (y * L3) ^ 2 ≤ y ^ 2 * S := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg L1, sq_nonneg L2]) (sq_nonneg y)
    have e2 : (a * (x ^ 2 + y ^ 2)) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 2 * (S * (1 / (2 * y ^ 2))) := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have e3 : (b * x) ^ 2 ≤ x ^ 2 * (S * (2 + 8 * x ^ 2 * (1 / (2 * y ^ 2)))) := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    rw [hc]
    nlinarith [sq_nonneg (y * L3 + a * (x ^ 2 + y ^ 2)), sq_nonneg (y * L3 + b * x),
      sq_nonneg (a * (x ^ 2 + y ^ 2) - b * x)]
  have hK : majK z * S = S * (1 / (2 * y ^ 2)) + S * (2 + 8 * x ^ 2 * (1 / (2 * y ^ 2))) +
      3 * (y ^ 2 * S + (x ^ 2 + y ^ 2) ^ 2 * (S * (1 / (2 * y ^ 2))) +
        x ^ 2 * (S * (2 + 8 * x ^ 2 * (1 / (2 * y ^ 2))))) := by
    simp only [majK, x, y]
    ring
  linarith

theorem majorant_nonneg (Q : BQF) (z : ℍ) : 0 ≤ (Q.discrim : ℝ) + 2 * hypR Q z ^ 2 := by
  rw [majorant_eq]
  positivity

/-! ## Summability -/

/-- `Σ_{(a,b,c) ∈ ℤ³} e^{−δ(a² + b² + c²)} < ∞`. -/
theorem summable_gauss3 {δ : ℝ} (hδ : 0 < δ) :
    Summable fun Q : BQF ↦ Real.exp (-δ * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)) := by
  have h1 : Summable fun n : ℤ ↦ Real.exp (-δ * (n : ℝ) ^ 2) := by
    have hτ : 0 < (Complex.I * ((δ / Real.pi : ℝ) : ℂ)).im := by
      simp only [mul_im, Complex.I_re, ofReal_im, mul_zero, Complex.I_im, ofReal_re, one_mul,
        zero_add]
      positivity
    have := ((summable_jacobiTheta₂_term_iff 0 _).mpr hτ).norm
    refine this.congr fun n ↦ ?_
    rw [norm_jacobiTheta₂_term]
    simp only [mul_im, Complex.I_re, ofReal_im, mul_zero, Complex.I_im, ofReal_re, one_mul,
      zero_add, zero_im]
    congr 1
    field_simp
    ring
  have h0 : ∀ n : ℤ, 0 ≤ Real.exp (-δ * (n : ℝ) ^ 2) := fun _ ↦ (Real.exp_pos _).le
  have h3 := h1.mul_of_nonneg (h1.mul_of_nonneg h1 h0 h0) h0
    (fun x ↦ mul_nonneg (h0 _) (h0 _))
  refine (equivProd.summable_iff (f := fun t : ℤ × ℤ × ℤ ↦
    Real.exp (-δ * (t.1 : ℝ) ^ 2) * (Real.exp (-δ * (t.2.1 : ℝ) ^ 2) *
      Real.exp (-δ * (t.2.2 : ℝ) ^ 2)))).mpr h3 |>.congr fun Q ↦ ?_
  simp only [Function.comp_apply, equivProd_apply, ← Real.exp_add]
  congr 1
  ring

/-- **Absolute convergence of the kernel** for a bounded class weight and a profile with Gaussian
decay in the majorant. -/
theorem summable_kernelTerm (lam : ℕ) (G : ℤ → ℂ → ℂ) (W : BQF → ℂ) {B : ℝ}
    (hW : ∀ Q, ‖W Q‖ ≤ B) (z : ℍ) {β M : ℝ} (hβ : 0 < β)
    (hG : ∀ Q : BQF, ‖G Q.discrim (hyp Q z)‖ ≤ M * Real.exp (-β * (Q.discrim + 2 * hypR Q z ^ 2))) :
    Summable fun Q ↦ kernelTerm lam G W Q z := by
  have hy := z.im_pos
  have hK := majK_pos z
  set α : ℝ := β / (2 * z.im ^ 2)
  have hα : 0 < α := by positivity
  set C : ℝ := B * M * (lam ! / α ^ lam * Real.exp α) / z.im ^ (2 * lam)
  refine (summable_gauss3 (δ := β / (2 * majK z)) (by positivity)).mul_left C |>.of_norm_bounded
    fun Q ↦ ?_
  set S := (Q.discrim : ℝ) + 2 * hypR Q z ^ 2
  have hS0 : 0 ≤ S := majorant_nonneg Q z
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW Q)
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hG Q)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  -- the polynomial factor
  have hE : ‖evalC Q z‖ ^ lam ≤ (1 + z.im ^ 2 * S) ^ lam := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h2 : ‖evalC Q z‖ ^ 2 ≤ z.im ^ 2 * S := by
      rw [← normSq_eq_norm_sq, normSq_evalC]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (hypR Q z)]) (sq_nonneg _)
    nlinarith [sq_nonneg (‖evalC Q z‖ - 1)]
  have hX : (1 + z.im ^ 2 * S) ^ lam ≤ lam ! / α ^ lam * Real.exp (α + β * S / 2) := by
    have hx0 : 0 ≤ α * (1 + z.im ^ 2 * S) := by positivity
    have := Real.pow_div_factorial_le_exp _ hx0 lam
    have e : α * (1 + z.im ^ 2 * S) = α + β * S / 2 := by
      simp only [α]
      field_simp
    rw [mul_pow, e, div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [this, mul_comm ((1 + z.im ^ 2 * S) ^ lam) (α ^ lam),
      mul_comm (Real.exp (α + β * S / 2)) (lam ! : ℝ)]
  have hgauss : Real.exp (α + β * S / 2) * Real.exp (-β * S) ≤
      Real.exp α * Real.exp (-(β / (2 * majK z)) *
        ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hl := majorant_lower Q z
    have : (β / (2 * majK z)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2) ≤ β * S / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [kernelTerm, norm_mul, norm_div, norm_mul, norm_pow, RCLike.norm_conj, norm_pow,
    imC_eq, UpperHalfPlane.coe_im, norm_real, Real.norm_of_nonneg hy.le]
  calc ‖W Q‖ * ‖evalC Q z‖ ^ lam / z.im ^ (2 * lam) * ‖G Q.discrim (hyp Q z)‖
      ≤ B * (1 + z.im ^ 2 * S) ^ lam / z.im ^ (2 * lam) * (M * Real.exp (-β * S)) := by
        gcongr
        · exact hW Q
        · exact hG Q
    _ ≤ B * (lam ! / α ^ lam * Real.exp (α + β * S / 2)) / z.im ^ (2 * lam) *
          (M * Real.exp (-β * S)) := by gcongr
    _ = B * M * (lam ! / α ^ lam) / z.im ^ (2 * lam) *
          (Real.exp (α + β * S / 2) * Real.exp (-β * S)) := by ring
    _ ≤ B * M * (lam ! / α ^ lam) / z.im ^ (2 * lam) * (Real.exp α *
          Real.exp (-(β / (2 * majK z)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
        gcongr
    _ = C * Real.exp (-(β / (2 * majK z)) *
          ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)) := by
        simp only [C]
        ring

/-- Niwa's profile `G_τ(Δ, r) = e(uΔ/4)·e^{−πv(Δ + 2r²)/2}`, `τ = u + iv`. -/
noncomputable def niwaG (τ : ℍ) (Δ : ℤ) (r : ℂ) : ℂ :=
  cexp (Real.pi * Complex.I * τ.re * Δ / 2) * cexp (-(Real.pi * τ.im * (Δ + 2 * r ^ 2) / 2))

theorem norm_niwaG (τ z : ℍ) (Q : BQF) :
    ‖niwaG τ Q.discrim (hyp Q z)‖ =
      Real.exp (-(Real.pi * τ.im / 2) * (Q.discrim + 2 * hypR Q z ^ 2)) := by
  rw [niwaG, norm_mul, Complex.norm_exp, Complex.norm_exp, hyp_eq_hypR, ← Real.exp_add]
  congr 1
  simp only [neg_re, div_re, mul_re, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, zero_mul, mul_one, intCast_re, intCast_im, add_re, pow_two, re_ofNat, im_ofNat,
    mul_im, add_im, zero_add, sub_self, zero_div]
  rw [show normSq (2 : ℂ) = 4 by norm_num [Complex.normSq_apply]]
  ring

/-- **The Niwa kernel converges absolutely** at every `τ, z ∈ ℍ`, for a bounded class weight. -/
theorem summable_niwaKernel (lam : ℕ) (τ : ℍ) (W : BQF → ℂ) {B : ℝ} (hW : ∀ Q, ‖W Q‖ ≤ B)
    (z : ℍ) : Summable fun Q ↦ kernelTerm lam (niwaG τ) W Q z :=
  summable_kernelTerm lam _ W hW z (β := Real.pi * τ.im / 2) (M := 1)
    (by have := τ.im_pos; positivity) fun Q ↦ by rw [norm_niwaG, one_mul]

end TauTrack.ShimuraKohnen
