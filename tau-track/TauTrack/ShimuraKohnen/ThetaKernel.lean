module

public import TauTrack.ShimuraKohnen.ShimuraPlus
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

/-!
# The Shintani–Niwa theta kernel: the lattice of binary forms and modularity in `z` (stage 1)

The Shimura lift is a theta lift for the lattice of integral binary quadratic forms
`Q = [a, b, c]`, with the quadratic form `Δ(Q)/4 = (b² − 4ac)/4` of signature `(2, 1)` (on the even
sublattice `b ∈ 2ℤ` this is `A₁ ⊕ U`, with dual quotient `ℤ/2`). `SL₂(ℤ)` acts by
`γ • Q = Q ∘ γ⁻¹` (TauCeti's `BinaryQuadraticForm`, `discrim_smul`). For `z ∈ ℍ` the lattice
splits into a positive plane and a negative line; in coordinates,

* `Q(z, 1) = az² + bz + c` (`evalC`) is the complex coordinate on the positive plane, and
* `Q_z = (a|z|² + b Re z + c)/Im z` (`hyp`, via the Hermitian form `hermC`) the negative line,

with **`evalC_mul_conj`**: `|Q(z, 1)|² = (Im z)²·(Q_z² + Δ)`, i.e. `Δ = |Q(z,1)|²/y² − Q_z²` is the
splitting `q = q₊ + q₋` at `z`. The covariance laws, for `γ = [[p, q], [r, s]]` and `j = rz + s`:

* **`evalC_smul`**: `(γ • Q)(γz, 1) · j² = Q(z, 1)`;
* **`hermC_smul`**, **`imC_smul`**: the Hermitian form and `Im z` both scale by `|j|⁻²`, so
* **`hyp_smul`**: `(γ • Q)_{γz} = Q_z`: the negative line moves with `z`.

The kernel. For `λ ∈ ℕ`, a profile `G : ℤ → ℂ → ℂ` and a class weight `W` on forms,

`Θ(z) = Σ_Q W(Q) · \overline{Q(z, 1)}^λ · y^{−2λ} · G(Δ(Q), Q_z)`      (`kernel`).

* **`kernel_smul`**: if `W(γ • Q) = W(Q)` then `Θ(γz) = (rz + s)^{2λ} Θ(z)` for every `γ ∈ SL₂(ℤ)`,
  for **every** profile `G`, with no convergence hypothesis (the identity is a reindexing of the
  sum by `Q ↦ γ • Q`). The Niwa kernel is the profile
  `G_τ(Δ, r) = v^{1/2} e(uΔ/4) exp(−πv(Δ + 2r²)/2)` (`τ = u + iv`), so `Θ` is modular of weight
  `2λ` in `z` for every `τ`; with `W` a genus character (`TauCeti.BinaryQuadraticForm.genusChar`,
  invariant by `genusChar_smul`) it is Kohnen's `D`-th kernel.
* **`thetaLift_smul`**: the lift `Φ(z) = ∫_F H(τ) Θ_τ(z) dμ(τ)` over **any** set `F` and measure
  is modular of weight `2λ` in `z`. So the weight-`2k − 2` modularity of the Shimura lift is free
  once the lift is written as such an integral; what remains is that its Fourier coefficients are
  `A_t(n)` (unfolding), which needs the `τ`-side.

## Construction sheet (stages 1–3, what is missing)

1. `τ`-side of the kernel. Objects: the Siegel theta function of the `(2, 1)` lattice with the
   harmonic polynomial `\overline{Q(z,1)}^λ` on the positive plane. Interaction: Poisson summation
   over `ℤ³` for a Gaussian times a polynomial (Mathlib has `fourierIntegral_gaussian_pi` and
   Poisson summation on `ℝ`; the corpus has definite lattice thetas). Needed: `v^{1/2}Θ` is
   modular of weight `k − ½` for `Γ₀(4)`, in the plus space (the Weil representation of `A₁`,
   `Braiding/RankOnePlus.lean`). Cheaper variant (Borcherds, Thm 5.2): Poisson in one coordinate of
   `U` only rewrites `Θ` as a sum over `(c, d) ∈ ℤ²` of `A₁`-thetas, which is modular in `τ` by
   reindexing; then the full Poisson identity is a single one-variable step.
2. Convergence: `Δ + 2Q_z² = |Q(z,1)|²/y² + Q_z²` (`evalC_mul_conj`) is the Siegel majorant,
   positive definite in `(a, b, c)`; Gaussian decay gives absolute convergence locally uniformly
   in `(τ, z)`, and with `|h(τ)|v^{(k−½)/2}` bounded (`normSlashSq`, stage 2) the integral over
   `Γ₀(4)\ℍ` converges.
3. Unfolding: in the Borcherds form the `τ`-integral unfolds over `Γ∞\Γ₀(4)` to the strip
   (`RankinSelberg/Unfolding.lean`, `CosetSum.lean` at level one; level `4` needed), giving the
   Fourier coefficients. To check numerically first: which class `t` the untwisted kernel
   (`W = 1`) realises (the `A₁`-theta pairs with `c(b²)`, so `t = 4` is expected), and the genus
   characters for the others; then `shimuraLift_eq` identifies the coefficients with `c(t)λ(n)`.

Classical: Shintani, *Nagoya Math. J.* 58 (1975); Niwa, *Nagoya Math. J.* 56 (1975); Kohnen,
*Math. Ann.* 248 (1980), 271 (1985); Borcherds, *Invent. Math.* 132 (1998), §§4–5, 14 `[memory]`.
No novelty is claimed. The forms and the action are TauCeti's.
-/

@[expose] public section

open Complex UpperHalfPlane MeasureTheory TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.ShimuraKohnen

/-- Integral binary quadratic forms `[a, b, c]`. -/
abbrev BQF := BinaryQuadraticForm ℤ

/-- `Q(z, 1) = az² + bz + c`. -/
def evalC (Q : BQF) (z : ℂ) : ℂ := (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)

/-- The Hermitian form `a|z|² + b Re z + c = a z z̄ + b(z + z̄)/2 + c`. -/
noncomputable def hermC (Q : BQF) (z : ℂ) : ℂ :=
  (Q.a : ℂ) * z * conj z + (Q.b : ℂ) * (z + conj z) / 2 + (Q.c : ℂ)

/-- `Im z = (z − z̄)/2i`, as a complex number. -/
noncomputable def imC (z : ℂ) : ℂ := (z - conj z) / (2 * Complex.I)

/-- `Q_z = (a|z|² + b Re z + c)/Im z`. -/
noncomputable def hyp (Q : BQF) (z : ℂ) : ℂ := hermC Q z / imC z

theorem imC_eq (z : ℂ) : imC z = (z.im : ℂ) := by
  rw [imC, sub_conj]
  push_cast
  field_simp

theorem imC_ne_zero (z : ℍ) : imC (z : ℂ) ≠ 0 := by
  rw [imC_eq]
  exact_mod_cast z.im_pos.ne'

theorem conj_evalC (Q : BQF) (z : ℂ) : conj (evalC Q z) = evalC Q (conj z) := by
  simp [evalC]

/-- **The splitting at `z`**: `Q(z, 1)·\overline{Q(z, 1)} = (Im z)²·(Q_z² + Δ)`. -/
theorem evalC_mul_conj (Q : BQF) (z : ℍ) :
    evalC Q z * conj (evalC Q z) = imC z ^ 2 * (hyp Q z ^ 2 + (Q.discrim : ℂ)) := by
  have h0 := imC_ne_zero z
  rw [conj_evalC, hyp, div_pow, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 h0)]
  simp only [evalC, hermC, imC, BinaryQuadraticForm.discrim_def, discrim]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## The Möbius action -/

section Moebius

variable (γ : SL(2, ℤ)) (z : ℍ)

/-- The automorphy factor `rz + s`. -/
def jF : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)

theorem det_γ : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.fin_two_mul_sub_mul_eq_one
  exact_mod_cast this

theorem jF_ne_zero : jF γ z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [jF, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, coe_im,
    coe_re, zero_im, add_re, mul_re, sub_zero, zero_re] at him hre
  have hr : (γ 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exact absurd h z.im_pos.ne'
  rw [hr, zero_mul, zero_add] at hre
  have hr' : γ 1 0 = 0 := by exact_mod_cast hr
  have hs' : γ 1 1 = 0 := by exact_mod_cast hre
  have := γ.fin_two_mul_sub_mul_eq_one
  rw [hr', hs'] at this
  simp at this

theorem coe_smul_eq : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / jF γ z := by
  rw [coe_specialLinearGroup_apply]
  simp [jF]

theorem coe_smul_mul_jF : ((γ • z : ℍ) : ℂ) * jF γ z = (γ 0 0 : ℂ) * z + (γ 0 1 : ℂ) := by
  rw [coe_smul_eq, div_mul_cancel₀ _ (jF_ne_zero γ z)]

theorem conj_smul_mul_jF :
    conj ((γ • z : ℍ) : ℂ) * conj (jF γ z) = (γ 0 0 : ℂ) * conj (z : ℂ) + (γ 0 1 : ℂ) := by
  rw [← map_mul, coe_smul_mul_jF]
  simp

theorem conj_jF : conj (jF γ z) = (γ 1 0 : ℂ) * conj (z : ℂ) + (γ 1 1 : ℂ) := by
  simp [jF]

/-- **`(γ • Q)(γz, 1)·(rz + s)² = Q(z, 1)`.** -/
theorem evalC_smul (Q : BQF) : evalC (γ • Q) (γ • z : ℍ) * jF γ z ^ 2 = evalC Q z := by
  have hw := coe_smul_mul_jF γ z
  have e : evalC (γ • Q) (γ • z : ℍ) * jF γ z ^ 2 =
      ((γ • Q).a : ℂ) * (((γ • z : ℍ) : ℂ) * jF γ z) ^ 2 +
        ((γ • Q).b : ℂ) * (((γ • z : ℍ) : ℂ) * jF γ z) * jF γ z + ((γ • Q).c : ℂ) * jF γ z ^ 2 := by
    rw [evalC]; ring
  rw [e, hw, jF]
  simp only [smul_a, smul_b, smul_c, evalC]
  push_cast
  linear_combination ((γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 + 1) *
    ((Q.a : ℂ) * (z : ℂ) ^ 2 + Q.b * z + Q.c) * det_γ γ

/-- The Hermitian form scales by `|rz + s|⁻²`. -/
theorem hermC_smul (Q : BQF) :
    hermC (γ • Q) (γ • z : ℍ) * (jF γ z * conj (jF γ z)) = hermC Q z := by
  have hw := coe_smul_mul_jF γ z
  have hw' := conj_smul_mul_jF γ z
  have e : hermC (γ • Q) (γ • z : ℍ) * (jF γ z * conj (jF γ z)) =
      ((γ • Q).a : ℂ) * (((γ • z : ℍ) : ℂ) * jF γ z) * (conj ((γ • z : ℍ) : ℂ) * conj (jF γ z)) +
        ((γ • Q).b : ℂ) * ((((γ • z : ℍ) : ℂ) * jF γ z) * conj (jF γ z) +
          (conj ((γ • z : ℍ) : ℂ) * conj (jF γ z)) * jF γ z) / 2 +
        ((γ • Q).c : ℂ) * (jF γ z * conj (jF γ z)) := by
    rw [hermC]; ring
  rw [e, hw, hw', conj_jF, jF]
  simp only [smul_a, smul_b, smul_c, hermC]
  push_cast
  linear_combination ((γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 + 1) *
    ((Q.a : ℂ) * z * conj (z : ℂ) + Q.b * (z + conj (z : ℂ)) / 2 + Q.c) * det_γ γ

/-- `Im(γz) = Im z/|rz + s|²`. -/
theorem imC_smul : imC (γ • z : ℍ) * (jF γ z * conj (jF γ z)) = imC z := by
  have hw := coe_smul_mul_jF γ z
  have hw' := conj_smul_mul_jF γ z
  have e : imC (γ • z : ℍ) * (jF γ z * conj (jF γ z)) =
      ((((γ • z : ℍ) : ℂ) * jF γ z) * conj (jF γ z) -
        (conj ((γ • z : ℍ) : ℂ) * conj (jF γ z)) * jF γ z) / (2 * Complex.I) := by
    rw [imC]; ring
  rw [e, hw, hw', conj_jF, jF, imC]
  congr 1
  linear_combination ((z : ℂ) - conj (z : ℂ)) * det_γ γ

theorem jF_mul_conj_ne_zero : jF γ z * conj (jF γ z) ≠ 0 :=
  mul_ne_zero (jF_ne_zero γ z) ((map_ne_zero _).mpr (jF_ne_zero γ z))

/-- **The negative line moves with `z`**: `(γ • Q)_{γz} = Q_z`. -/
theorem hyp_smul (Q : BQF) : hyp (γ • Q) (γ • z : ℍ) = hyp Q z := by
  have hm := jF_mul_conj_ne_zero γ z
  rw [hyp, hyp, ← hermC_smul γ z Q, ← imC_smul γ z, mul_div_mul_right _ _ hm]

end Moebius

/-! ## The kernel and its modularity in `z` -/

/-- A term of the kernel: `W(Q) \overline{Q(z,1)}^λ y^{−2λ} G(Δ(Q), Q_z)`. -/
noncomputable def kernelTerm (lam : ℕ) (G : ℤ → ℂ → ℂ) (W : BQF → ℂ) (Q : BQF) (z : ℍ) : ℂ :=
  W Q * conj (evalC Q z) ^ lam / imC z ^ (2 * lam) * G Q.discrim (hyp Q z)

/-- The theta kernel `Σ_Q W(Q) \overline{Q(z,1)}^λ y^{−2λ} G(Δ(Q), Q_z)`. -/
noncomputable def kernel (lam : ℕ) (G : ℤ → ℂ → ℂ) (W : BQF → ℂ) (z : ℍ) : ℂ :=
  ∑' Q : BQF, kernelTerm lam G W Q z

theorem kernelTerm_smul (lam : ℕ) (G : ℤ → ℂ → ℂ) {W : BQF → ℂ}
    (hW : ∀ (γ : SL(2, ℤ)) (Q : BQF), W (γ • Q) = W Q) (γ : SL(2, ℤ)) (z : ℍ) (Q : BQF) :
    kernelTerm lam G W (γ • Q) (γ • z) = jF γ z ^ (2 * lam) * kernelTerm lam G W Q z := by
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hi := imC_ne_zero z
  have he : conj (evalC (γ • Q) (γ • z : ℍ)) = conj (evalC Q z) / conj (jF γ z) ^ 2 := by
    rw [← evalC_smul γ z Q, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hjc)]
  have hi' : imC (γ • z : ℍ) = imC z / (jF γ z * conj (jF γ z)) := by
    rw [← imC_smul γ z, mul_div_cancel_right₀ _ (jF_mul_conj_ne_zero γ z)]
  have hB : conj (jF γ z) ^ (2 * lam) ≠ 0 := pow_ne_zero _ hjc
  have hJ : jF γ z ^ (2 * lam) ≠ 0 := pow_ne_zero _ hj
  have hY : imC z ^ (2 * lam) ≠ 0 := pow_ne_zero _ hi
  rw [kernelTerm, kernelTerm, hW, discrim_smul, hyp_smul, he, hi', div_pow, div_pow, mul_pow,
    ← pow_mul, mul_comm 2 lam]
  rw [mul_comm 2 lam] at hB hJ hY
  field_simp

/-- **Modularity in `z`**: for a class weight `W` invariant under `SL₂(ℤ)` and any profile `G`,
`Θ(γz) = (rz + s)^{2λ}Θ(z)`. -/
theorem kernel_smul (lam : ℕ) (G : ℤ → ℂ → ℂ) {W : BQF → ℂ}
    (hW : ∀ (γ : SL(2, ℤ)) (Q : BQF), W (γ • Q) = W Q) (γ : SL(2, ℤ)) (z : ℍ) :
    kernel lam G W (γ • z) = jF γ z ^ (2 * lam) * kernel lam G W z := by
  rw [kernel, kernel, ← tsum_mul_left, ← (MulAction.toPerm γ : Equiv.Perm BQF).tsum_eq]
  exact tsum_congr fun Q ↦ kernelTerm_smul lam G hW γ z Q

/-- The lift `Φ(z) = ∫_F H(τ) Θ_τ(z) dμ(τ)`, for a family of profiles `G τ`. -/
noncomputable def thetaLift (lam : ℕ) (G : ℍ → ℤ → ℂ → ℂ) (W : BQF → ℂ) (H : ℍ → ℂ)
    (μ : Measure ℍ) (F : Set ℍ) (z : ℍ) : ℂ :=
  ∫ τ in F, H τ * kernel lam (G τ) W z ∂μ

/-- **The lift is modular of weight `2λ` in `z`**, over any set `F` and measure `μ`. -/
theorem thetaLift_smul (lam : ℕ) (G : ℍ → ℤ → ℂ → ℂ) {W : BQF → ℂ}
    (hW : ∀ (γ : SL(2, ℤ)) (Q : BQF), W (γ • Q) = W Q) (H : ℍ → ℂ) (μ : Measure ℍ) (F : Set ℍ)
    (γ : SL(2, ℤ)) (z : ℍ) :
    thetaLift lam G W H μ F (γ • z) = jF γ z ^ (2 * lam) * thetaLift lam G W H μ F z := by
  simp only [thetaLift, kernel_smul lam _ hW γ z, mul_left_comm (H _)]
  exact integral_const_mul _ _

/-- The constant weight is invariant. -/
theorem one_invariant (γ : SL(2, ℤ)) (Q : BQF) : (fun _ : BQF ↦ (1 : ℂ)) (γ • Q) = 1 := rfl

end TauTrack.ShimuraKohnen
