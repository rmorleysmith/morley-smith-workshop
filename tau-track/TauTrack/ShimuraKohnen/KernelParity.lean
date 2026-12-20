module

public import TauTrack.ShimuraKohnen.KernelConvergence

/-!
# The parity of the kernel, the twisted profile and its `T`-law (round 3, stage 1)

**Parity.** `Q ↦ −Q` is a bijection of the forms with `Δ(−Q) = Δ(Q)`, `(−Q)(z, 1) = −Q(z, 1)` and
`(−Q)_z = −Q_z` (`evalC_neg`, `hyp_neg`). So if the class weight satisfies `W(−Q) = εW(Q)` and the
profile is even in `Q_z`, the kernel `Θ = Σ_Q W(Q) \overline{Q(z,1)}^λ y^{−2λ} G(Δ, Q_z)` satisfies
`Θ = ε(−1)^λ Θ` (**`kernel_neg`**), and it vanishes when `ε(−1)^λ = −1`
(**`kernel_eq_zero_of_neg`**). In particular

* **`kernel_niwa_one_eq_zero`**: for even `k` the **untwisted** Niwa kernel (`W = 1`,
  `λ = k − 1` odd) is identically `0`. It realises no class `t`: for the plus space of weight
  `k − ½` with `k` even (the coefficients on `N ≡ 0, 3 mod 4`) the kernel must carry an odd weight,
  Kohnen's genus character `χ_D` of a fundamental `D < 0`, which then realises `t = |D|`. This is
  Kohnen's condition `(−1)^λ D > 0` (*Math. Ann.* 271 (1985)), and it is also forced by the Weil
  representation: the untwisted lattice theta of `A₁ ⊕ U` has type `ρ` (exponents `Δ/4 ≡ μ²/4`),
  the plus space for even `k` has the dual type `ρ*` (exponents `−μ²/4`), and a twist by `D < 0`
  exchanges them.

**The twisted profile** (`twistG t τ`, for `t = |D|`): the Siegel Gaussian of the rescaled lattice
`Q/√t`, conjugated so that `Θ` is the one entering `Φ(z) = ∫ Σ_μ h_μ Θ_μ v^k dμ`:
`G_τ(Δ, r) = e(−uΔ/(4t)) · exp(−πv(Δ + 2r²)/(2t))`. It is even in `r`, it has the Gaussian
decay of `summable_kernelTerm` (`summable_twistKernel`), and

* **`kernel_twistG_add_one`**: `Θ_{τ+1} = ζ Θ_τ` when every form in the support of `W` has
  `e(−Δ/(4t)) = ζ`;
* **`twistW`**: the component `μ` of a weight `W` for `D = −t`: the forms with `t ∣ Δ` and
  `D' = −Δ/t ≡ μ (mod 4)`, `μ ∈ {0, 1}` (so `D'` is a discriminant, `Δ = D·D'`).
  It is `SL₂(ℤ)`-invariant with `W` (`twistW_smul`), so `kernel_smul` applies;
* **`kernel_twistW_add_one`**: the components satisfy `Θ_{μ, τ+1} = i^μ Θ_{μ, τ}`, the law
  `ρ(T) = conj ρ*(T)` of the conjugate of the plus space;
* **`kernel_twistW_add_nat`**: `Θ_{μ, 4τ + j} = i^{μj} Θ_{μ, 4τ}`, the mirror of
  `PlusCuspForm.qser_coeff_add_quarter` (the plus-space condition): the scalar kernel
  `Θ_0(4τ) + Θ_1(4τ)` has only the `u`-frequencies `D' ≡ 0, 1 (mod 4)`.

Numerical calibration (`scripts/numerics/shk_theta_lift.py`, floats bounded only): the untwisted
kernel vanishes for odd `λ`; for even `λ` its components satisfy the `ρ_{A₁}` laws; with the genus
character of `D = −3, −4` and the profile above, the components satisfy exactly the laws
`hMu0_S`, `hMu1_S`, `hMu0_T`, `hMu1_T` of `(h₀, h₁)` (`Siegel/PlusSpaceConverse.lean`), conjugated,
with no extra constant; and the lift of `h` realises the class `t = |D|`.

Classical: Kohnen, *Math. Ann.* 271 (1985); Borcherds, *Invent. Math.* 132 (1998), Thm 4.1;
Bruinier–Ono, *Adv. Math.* 246 (2013), Prop. 3.2 (twisted Siegel thetas) `[memory]`.
No novelty is claimed.
-/

@[expose] public section

open Complex UpperHalfPlane TauCeti TauCeti.BinaryQuadraticForm
open scoped ComplexConjugate MatrixGroups

namespace TauTrack.ShimuraKohnen

/-! ## Negation of forms -/

theorem evalC_neg (Q : BQF) (z : ℂ) : evalC (-Q) z = -evalC Q z := by
  simp only [evalC, neg_a, neg_b, neg_c, Int.cast_neg]
  ring

theorem hermC_neg (Q : BQF) (z : ℂ) : hermC (-Q) z = -hermC Q z := by
  simp only [hermC, neg_a, neg_b, neg_c, Int.cast_neg]
  ring

theorem hyp_neg (Q : BQF) (z : ℂ) : hyp (-Q) z = -hyp Q z := by
  rw [hyp, hyp, hermC_neg, neg_div]

theorem discrim_neg_form (Q : BQF) : (-Q).discrim = Q.discrim := by
  rw [discrim_def, discrim_def, neg_a, neg_b, neg_c, discrim_neg]

/-- **Negation of forms** on one term of the kernel. -/
theorem kernelTerm_neg (lam : ℕ) {G : ℤ → ℂ → ℂ} {W : BQF → ℂ} {ε : ℂ}
    (hW : ∀ Q, W (-Q) = ε * W Q) (hG : ∀ Δ r, G Δ (-r) = G Δ r) (Q : BQF) (z : ℍ) :
    kernelTerm lam G W (-Q) z = ε * (-1) ^ lam * kernelTerm lam G W Q z := by
  rw [kernelTerm, kernelTerm, hW, evalC_neg, map_neg, discrim_neg_form, hyp_neg, hG, neg_pow]
  ring

/-- **The parity of the kernel**: `Θ = ε(−1)^λ Θ` for `W(−Q) = εW(Q)` and an even profile. -/
theorem kernel_neg (lam : ℕ) {G : ℤ → ℂ → ℂ} {W : BQF → ℂ} {ε : ℂ}
    (hW : ∀ Q, W (-Q) = ε * W Q) (hG : ∀ Δ r, G Δ (-r) = G Δ r) (z : ℍ) :
    kernel lam G W z = ε * (-1) ^ lam * kernel lam G W z := by
  calc kernel lam G W z = ∑' Q, kernelTerm lam G W (-Q) z :=
        ((Equiv.neg BQF).tsum_eq (fun Q ↦ kernelTerm lam G W Q z)).symm
    _ = _ := by
        rw [kernel, ← tsum_mul_left]
        exact tsum_congr fun Q ↦ kernelTerm_neg lam hW hG Q z

/-- **The kernel vanishes** when `ε(−1)^λ = −1`. -/
theorem kernel_eq_zero_of_neg (lam : ℕ) {G : ℤ → ℂ → ℂ} {W : BQF → ℂ} {ε : ℂ}
    (hW : ∀ Q, W (-Q) = ε * W Q) (hG : ∀ Δ r, G Δ (-r) = G Δ r) (hε : ε * (-1) ^ lam = -1)
    (z : ℍ) : kernel lam G W z = 0 := by
  have h := kernel_neg lam hW hG z
  rw [hε] at h
  linear_combination h / 2

theorem niwaG_neg (τ : ℍ) (Δ : ℤ) (r : ℂ) : niwaG τ Δ (-r) = niwaG τ Δ r := by
  rw [niwaG, niwaG, neg_sq]

/-- **The untwisted Niwa kernel vanishes for even `k`** (`λ = k − 1` odd). -/
theorem kernel_niwa_one_eq_zero {k : ℕ} (hk : Even k) (hk1 : 1 ≤ k) (τ z : ℍ) :
    kernel (k - 1) (niwaG τ) (fun _ ↦ 1) z = 0 := by
  refine kernel_eq_zero_of_neg (k - 1) (ε := 1) (fun _ ↦ by ring) (niwaG_neg τ) ?_ z
  obtain ⟨m, rfl⟩ := hk
  have hm : 1 ≤ m := by omega
  rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]
  norm_num

/-! ## The twisted profile -/

/-- The profile of the `D`-th kernel, `t = |D|`:
`G_τ(Δ, r) = e(−uΔ/(4t)) · exp(−πv(Δ + 2r²)/(2t))`, `τ = u + iv`. -/
noncomputable def twistG (t : ℝ) (τ : ℂ) (Δ : ℤ) (r : ℂ) : ℂ :=
  cexp (-(Real.pi * Complex.I * τ.re * Δ / (2 * t))) *
    cexp (-(Real.pi * τ.im * (Δ + 2 * r ^ 2) / (2 * t)))

theorem twistG_neg (t : ℝ) (τ : ℂ) (Δ : ℤ) (r : ℂ) : twistG t τ Δ (-r) = twistG t τ Δ r := by
  rw [twistG, twistG, neg_sq]

theorem norm_twistG (t : ℝ) (τ : ℂ) (z : ℍ) (Q : BQF) :
    ‖twistG t τ Q.discrim (hyp Q z)‖ =
      Real.exp (-(Real.pi * τ.im / (2 * t)) * (Q.discrim + 2 * hypR Q z ^ 2)) := by
  rw [twistG, norm_mul, Complex.norm_exp, Complex.norm_exp, hyp_eq_hypR, ← Real.exp_add]
  congr 1
  have e1 : -(Real.pi * Complex.I * τ.re * (Q.discrim : ℂ) / (2 * t)) =
      ((-(Real.pi * τ.re * Q.discrim / (2 * t)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : -(Real.pi * τ.im * ((Q.discrim : ℂ) + 2 * (hypR Q z : ℂ) ^ 2) / (2 * t)) =
      ((-(Real.pi * τ.im * (Q.discrim + 2 * hypR Q z ^ 2) / (2 * t)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1, e2, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]
  ring

/-- The twisted kernel converges absolutely (`summable_kernelTerm`). -/
theorem summable_twistKernel (lam : ℕ) {t : ℝ} (ht : 0 < t) {τ : ℂ} (hτ : 0 < τ.im)
    (W : BQF → ℂ) {B : ℝ} (hW : ∀ Q, ‖W Q‖ ≤ B) (z : ℍ) :
    Summable fun Q ↦ kernelTerm lam (twistG t τ) W Q z :=
  summable_kernelTerm lam _ W hW z (β := Real.pi * τ.im / (2 * t)) (M := 1) (by positivity)
    fun Q ↦ by rw [norm_twistG, one_mul]

theorem twistG_add_one (t : ℝ) (τ : ℂ) (Δ : ℤ) (r : ℂ) :
    twistG t (τ + 1) Δ r = cexp (-(Real.pi * Complex.I * Δ / (2 * t))) * twistG t τ Δ r := by
  simp only [twistG, add_re, one_re, add_im, one_im, add_zero, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The `T`-law** of the twisted kernel: `Θ_{τ+1} = ζ Θ_τ` when `e(−Δ/(4t)) = ζ` on the
support of `W`. No convergence is needed. -/
theorem kernel_twistG_add_one (lam : ℕ) (t : ℝ) (τ : ℂ) {W : BQF → ℂ} {ζ : ℂ}
    (hW : ∀ Q, W Q ≠ 0 → cexp (-(Real.pi * Complex.I * Q.discrim / (2 * t))) = ζ) (z : ℍ) :
    kernel lam (twistG t (τ + 1)) W z = ζ * kernel lam (twistG t τ) W z := by
  rw [kernel, kernel, ← tsum_mul_left]
  refine tsum_congr fun Q ↦ ?_
  by_cases hQ : W Q = 0
  · simp [kernelTerm, hQ]
  rw [kernelTerm, kernelTerm, twistG_add_one, hW Q hQ]
  ring

/-! ## The components of a twisted weight -/

/-- The component `μ ∈ {0, 1}` of a weight for `D = −t`: the forms with `t ∣ Δ` and
`D' = −Δ/t ≡ μ (mod 4)`, so that `Δ = D·D'` with `D'` a discriminant. -/
def twistW (t : ℕ) (W : BQF → ℂ) (μ : ℤ) (Q : BQF) : ℂ :=
  if (t : ℤ) ∣ Q.discrim ∧ (-(Q.discrim / t)) % 4 = μ then W Q else 0

theorem twistW_smul (t : ℕ) {W : BQF → ℂ} (hW : ∀ (γ : SL(2, ℤ)) Q, W (γ • Q) = W Q) (μ : ℤ)
    (γ : SL(2, ℤ)) (Q : BQF) : twistW t W μ (γ • Q) = twistW t W μ Q := by
  simp only [twistW, discrim_smul, hW]

theorem norm_twistW_le (t : ℕ) (W : BQF → ℂ) (μ : ℤ) (Q : BQF) : ‖twistW t W μ Q‖ ≤ ‖W Q‖ := by
  unfold twistW
  split_ifs <;> simp

/-- On the support of the component `μ ∈ {0, 1}`, `e(−Δ/(4t)) = i^μ`. -/
theorem exp_twist_phase {t : ℕ} (ht : 0 < t) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) {W : BQF → ℂ}
    {Q : BQF} (hQ : twistW t W μ Q ≠ 0) :
    cexp (-(Real.pi * Complex.I * Q.discrim / (2 * (t : ℝ)))) = Complex.I ^ μ.toNat := by
  unfold twistW at hQ
  split_ifs at hQ with h
  · obtain ⟨⟨D', hD'⟩, hμ'⟩ := h
    have htz : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hD', Int.mul_ediv_cancel_left _ htz] at hμ'
    -- `D' = −μ + 4m`
    obtain ⟨m, hm⟩ : ∃ m : ℤ, D' = -(μ + 4 * m) := ⟨-D' / 4, by omega⟩
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have harg : -(Real.pi * Complex.I * (Q.discrim : ℂ) / (2 * ((t : ℝ) : ℂ))) =
        (μ : ℂ) * (Real.pi / 2 * Complex.I) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hD', hm]
      push_cast
      field_simp
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rcases hμ with rfl | rfl
    · simp
    · simp [Complex.exp_pi_div_two_mul_I]
  · exact absurd rfl hQ

/-- **The `T`-law of the components**: `Θ_{μ, τ+1} = i^μ Θ_{μ, τ}`. -/
theorem kernel_twistW_add_one (lam : ℕ) {t : ℕ} (ht : 0 < t) (W : BQF → ℂ) {μ : ℤ}
    (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) :
    kernel lam (twistG t (τ + 1)) (twistW t W μ) z =
      Complex.I ^ μ.toNat * kernel lam (twistG t τ) (twistW t W μ) z :=
  kernel_twistG_add_one lam t τ (fun _ hQ ↦ exp_twist_phase ht hμ hQ) z

/-- **Quarter shifts** (the plus-space condition): `Θ_{μ, 4τ + j} = i^{μj} Θ_{μ, 4τ}`, so the
scalar kernel `Θ_0(4τ) + Θ_1(4τ)` has `u`-frequencies `D' ≡ 0, 1 (mod 4)` only. -/
theorem kernel_twistW_add_nat (lam : ℕ) {t : ℕ} (ht : 0 < t) (W : BQF → ℂ) {μ : ℤ}
    (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (j : ℕ) :
    kernel lam (twistG t (τ + j)) (twistW t W μ) z =
      Complex.I ^ (μ.toNat * j) * kernel lam (twistG t τ) (twistW t W μ) z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, kernel_twistW_add_one lam ht W hμ, ih, ← mul_assoc,
      ← pow_add, Nat.mul_succ, add_comm (μ.toNat * j)]

end TauTrack.ShimuraKohnen
