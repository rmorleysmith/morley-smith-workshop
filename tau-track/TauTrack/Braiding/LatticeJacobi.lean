module

public import TauTrack.Braiding.RankOneCondense
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.E8
public import TauTrack.Siegel.ThetaCoupled
public import TauTrack.Siegel.JacobiIndexOne
import all TauCeti.Algebra.DirectSum.Internal
import all TauCeti.Algebra.Module.ZLattice.Determinant
import all TauCeti.Algebra.Module.ZLattice.Dual
import all TauCeti.Algebra.Module.ZLattice.Integral
import all TauCeti.Algebra.Module.ZLattice.Shell
import all TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.Geometry.Manifold.ExtChartAt
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup
import all TauTrack.Braiding.LatticeTheta
import all TauTrack.Braiding.Metaplectic
import all TauTrack.Braiding.RankOneCondense
import all TauTrack.S54.Gauss32
import all TauTrack.S73.LatticeShells
import all TauTrack.Siegel.JacobiForm
import all TauTrack.Siegel.JacobiIndexOne
import all TauTrack.Siegel.MaassLift
import all TauTrack.Siegel.PlusSpaceLevelFour
import all TauTrack.Siegel.ThetaCoupled

/-!
# Jacobi theta functions of lattice index (S76)

Let `L` be a full lattice in a Euclidean space `E` of dimension `n`. The elliptic variable of a
Jacobi form of lattice index `L` lies in `E ⊗ ℂ`, encoded here as `E × E` (`z = z₁ + i z₂`), with
the complex-bilinear pairing `⟨x, z⟩ = ⟪x, z₁⟫ + i⟪x, z₂⟫` (`cinner`), complex scalars (`csmul`)
and the quadratic form `q(z) = ⟨z, z⟩/2` (`cq`). The theta function of a translate is
`θ_{v+L}(τ, z) = ∑_{ℓ ∈ L} exp(πi‖v + ℓ‖²τ + 2πi⟨v + ℓ, z⟩)` (`jtheta`).

* `jtheta_S_smul`: **Poisson summation with an elliptic variable**,
  `θ_{v+L}(−1/τ, z/τ) = (covol L)⁻¹ (−iτ)^{n/2} e(q(z)/τ) ∑_{m ∈ L^∨} e(−⟪v, m⟫) θ-term_m(τ, z)`.
  The proof writes `z = τw − a` with `a, w ∈ E`, so that the summand at `−1/τ` is a translate of
  the modulated Gaussian `exp(πiσ‖y‖² + 2πi⟪w, y⟫)`, a Schwartz function, and applies TauCeti's
  Poisson formula (`SchwartzMap.tsum_eq_tsum_dual_fourier_neg`) with Mathlib's Fourier transform
  of that Gaussian (`fourier_gaussian_innerProductSpace'`).

At `z = 0` this is TauCeti's `ZLattice.thetaCoset_S_smul` (`jtheta_zero`).

* `jtheta_elliptic`: `θ_{γ+L}(τ, z + τℓ + n) = e(−‖ℓ‖²τ/2 − ⟨ℓ, z⟩) θ_{γ+L}(τ, z)` for
  `ℓ, n ∈ L`, `γ ∈ L^∨`, `L` integral.
* `jthetaVec_s`, `jthetaVec_t`: for even `L` the vector `(θ_{γ+L}(τ, z))_{γ ∈ L^∨/L}` transforms by
  the metaplectic Weil representation of the discriminant module (TauCeti's `weilRep`), with the
  factor `e(q(z)/τ)` under `S`; the `SL₂` form is `jthetaVec_S_smul_cpow`.
* `jacobiPair_S`, `jacobiPair_T`, `mslash_jacobiPair_zero`: **the pairing**
  `φ(τ, z) = ∑_γ θ_{γ+L}(τ, z) F_γ(τ)` with a vector-valued form `F` of weight `b/2` and the dual
  type has the laws of a Jacobi form of weight `(n + b)/2` and lattice index `L`; at `z = 0` it is
  a modular form for the trivial representation.
* `jtheta_csmul_real`: on the line `z = w·v` (`v ∈ E`, `w ∈ ℂ`) the theta function is the
  corpus's `Siegel.jacobiThetaL L τ w v`; `differentiableAt_jacobiThetaL` (joint holomorphy) and
  `hasSum_jacobiThetaL_line` (the `(n, r)` expansion with `r² ≤ 4nm`, for even `L`, `v ∈ L`,
  `‖v‖² = 2m`) are proved for it.
* `jtheta_S_smul_of_isUnimodular`, `e8Theta_S`, `e8Theta_zero`: for `E₈` (TauCeti's real model)
  `θ_{E₈}(τ, z)` has weight 4 and index `E₈`, and `θ_{E₈}(τ, 0) = E₄(τ)`.
* `e8LineJacobi`: for `α ∈ E₈` with `‖α‖² = 2m`, the line `θ_{E₈}(τ, wα)` is a corpus
  `Siegel.JacobiForm 4 m` (all five fields; `exists_root_e8` gives `m = 1`). For a root,
  `lineCoef_e8_root`: the number of `u ∈ E₈` with `‖u‖² = 2n`, `⟪u, α⟫ = r` depends only on
  `4n − r²` (the corpus's `Siegel.jc_indexOneC`).

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), §1 and §5 for index `1` lattices;
Borcherds, *Automorphic forms with singularities on Grassmannians* (1998), §4, and
Gritsenko, *Reflective modular forms and applications* (2018) for lattice index `[memory]`.
No novelty is claimed.
-/

@[expose] public section

open Complex Module
open scoped Real RealInnerProductSpace UpperHalfPlane FourierTransform SchwartzMap

namespace TauTrack.Braiding.LatticeJacobi

open TauTrack.Braiding.WeilOwn

section Complexified

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The complex-bilinear pairing** `⟨x, z⟩ = ⟪x, z₁⟫ + i⟪x, z₂⟫` of `x ∈ E` with
`z = z₁ + i z₂ ∈ E ⊗ ℂ`. -/
noncomputable def cinner (x : E) (z : E × E) : ℂ := (⟪x, z.1⟫ : ℂ) + (⟪x, z.2⟫ : ℂ) * I

/-- Complex scalars on `E ⊗ ℂ = E × E`:
`c(z₁ + iz₂) = (re c z₁ − im c z₂) + i(im c z₁ + re c z₂)`. -/
def csmul (c : ℂ) (z : E × E) : E × E := (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2)

/-- **The quadratic form** `q(z) = ⟨z, z⟩/2` on `E ⊗ ℂ`. -/
noncomputable def cq (z : E × E) : ℂ := (cinner z.1 z + I * cinner z.2 z) / 2

theorem cinner_add_left (x y : E) (z : E × E) : cinner (x + y) z = cinner x z + cinner y z := by
  simp only [cinner, inner_add_left]
  push_cast
  ring

theorem cinner_add_right (x : E) (z w : E × E) : cinner x (z + w) = cinner x z + cinner x w := by
  simp only [cinner, Prod.fst_add, Prod.snd_add, inner_add_right]
  push_cast
  ring

theorem cinner_neg_left (x : E) (z : E × E) : cinner (-x) z = -cinner x z := by
  simp only [cinner, inner_neg_left]
  push_cast
  ring

theorem cinner_zero_right (x : E) : cinner x (0 : E × E) = 0 := by simp [cinner]

/-- A real vector `μ ∈ E ⊂ E ⊗ ℂ` pairs by the inner product. -/
theorem cinner_real (x μ : E) : cinner x (μ, 0) = ⟪x, μ⟫ := by simp [cinner]

theorem cinner_csmul (c : ℂ) (x : E) (z : E × E) : cinner x (csmul c z) = c * cinner x z := by
  simp only [cinner, csmul, inner_sub_right, inner_add_right, real_inner_smul_right]
  conv_rhs => rw [← re_add_im c]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **`z = τw − a`**: every `z ∈ E ⊗ ℂ` is `τ w − a` with `a, w ∈ E` when `im τ ≠ 0`, namely
`w = z₂/im τ`, `a = re τ · w − z₁`. -/
theorem eq_tau_mul_sub {τ : ℂ} (hτ : τ.im ≠ 0) (z : E × E) :
    ∃ a w : E, z = (τ.re • w - a, τ.im • w) := by
  refine ⟨τ.re • (τ.im⁻¹ • z.2) - z.1, τ.im⁻¹ • z.2, ?_⟩
  ext
  · simp
  · simp [smul_smul, mul_inv_cancel₀ hτ]

theorem cinner_tau_mul_sub (τ : ℂ) (x a w : E) :
    cinner x (τ.re • w - a, τ.im • w) = τ * ⟪x, w⟫ - ⟪x, a⟫ := by
  simp only [cinner, inner_sub_right, real_inner_smul_right]
  conv_rhs => rw [← re_add_im τ]
  push_cast
  ring

theorem cq_tau_mul_sub (τ : ℂ) (a w : E) :
    cq (τ.re • w - a, τ.im • w) = (τ ^ 2 * ‖w‖ ^ 2 - 2 * τ * ⟪w, a⟫ + ‖a‖ ^ 2) / 2 := by
  simp only [cq, cinner_tau_mul_sub, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm a w]
  obtain ⟨r, t⟩ := τ
  rw [Complex.mk_eq_add_mul_I]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    zero_add, add_zero, sub_self]
  push_cast
  ring_nf

theorem csmul_csmul (c d : ℂ) (z : E × E) : csmul c (csmul d z) = csmul (c * d) z := by
  ext <;> simp only [csmul, mul_re, mul_im, smul_sub, smul_add, smul_smul, sub_smul, add_smul] <;>
    abel

/-- `q(wα) = w² ‖α‖²/2` on the complex line through a real vector `α`. -/
theorem cq_csmul_real (w : ℂ) (α : E) : cq (csmul w (α, 0)) = w ^ 2 * (‖α‖ ^ 2 / 2 : ℝ) := by
  have h1 : (csmul w (α, 0)).1 = w.re • α := by simp [csmul]
  have h2 : (csmul w (α, 0)).2 = w.im • α := by simp [csmul]
  rw [cq, h1, h2, cinner_csmul, cinner_csmul, cinner_real, cinner_real, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases w with ⟨r, t⟩
  rw [Complex.mk_eq_add_mul_I]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    zero_add, add_zero, sub_self]
  push_cast
  ring_nf

/-- `wα + τ(lα) + nα = (w + lτ + n)α` on the complex line through `α`. -/
theorem csmul_real_add_tau_mul (w τ : ℂ) (α : E) (l n : ℤ) :
    csmul w (α, 0) + csmul τ (l • α, 0) + (n • α, 0) = csmul (w + l * τ + n) (α, 0) := by
  ext <;> simp only [csmul, Prod.fst_add, Prod.snd_add, add_re, add_im, mul_re, mul_im,
    intCast_re, intCast_im, smul_zero, sub_zero, add_zero, zero_mul,
    add_smul, ← Int.cast_smul_eq_zsmul ℝ] <;> module

end Complexified

section Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)

/-- The term `exp(πi‖x‖²τ + 2πi⟨x, z⟩)` of a Jacobi theta series. -/
noncomputable def jterm (x : E) (z : E × E) (τ : ℂ) : ℂ :=
  cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ + 2 * π * I * cinner x z)

/-- **The Jacobi theta function of a translate**:
`θ_{v+L}(τ, z) = ∑_{ℓ ∈ L} exp(πi‖v + ℓ‖²τ + 2πi⟨v + ℓ, z⟩)`. -/
noncomputable def jtheta (v : E) (z : E × E) (τ : ℍ) : ℂ := ∑' ℓ : L, jterm (v + ℓ) z τ

theorem jterm_zero (x : E) (τ : ℂ) : jterm x 0 τ = cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ) := by
  simp [jterm, cinner_zero_right]

/-- At `z = 0` the Jacobi theta function is TauCeti's theta series of the translate. -/
theorem jtheta_zero (v : E) (τ : ℍ) : jtheta L v 0 τ = ZLattice.thetaCoset L v τ := by
  simp only [jtheta, jterm_zero, ZLattice.thetaCoset_apply]

theorem norm_jterm (x : E) (z : E × E) (τ : ℂ) :
    ‖jterm x z τ‖ = Real.exp (-(π * ‖x‖ ^ 2 * τ.im) - 2 * π * ⟪x, z.2⟫) := by
  rw [jterm, Complex.norm_exp]
  congr 1
  simp [cinner]
  rw [← ofReal_pow, ofReal_im, ofReal_re]
  ring

/-- The Gaussian bound `|θ-term| ≤ e^{2π‖z₂‖²/y} exp(−(πy/2)‖x‖²)` for `y = im τ > 0`. -/
theorem norm_jterm_le (x : E) (z : E × E) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖jterm x z τ‖ ≤
      Real.exp (2 * π * ‖z.2‖ ^ 2 / τ.im) * Real.exp (-(π * τ.im / 2) * ‖x‖ ^ 2) := by
  rw [norm_jterm, ← Real.exp_add, Real.exp_le_exp]
  have hcs : -(‖x‖ * ‖z.2‖) ≤ ⟪x, z.2⟫ := (abs_le.mp (abs_real_inner_le_norm x z.2)).1
  have hsq : 0 ≤ (τ.im * ‖x‖ - 2 * ‖z.2‖) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ hτ.ne', le_div_iff₀ hτ]
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hsq, mul_le_mul_of_nonneg_left hcs
    (mul_nonneg Real.pi_pos.le hτ.le)]

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem summable_norm_jterm (v : E) (z : E × E) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun ℓ : L ↦ ‖jterm (v + ℓ) z τ‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ℓ ↦ norm_jterm_le _ z hτ)
    ((ZLattice.summable_exp_neg_mul_norm_add_sq L (c := π * τ.im / 2) (by
      have := Real.pi_pos; positivity) v).mul_left _)

theorem summable_jterm (v : E) (z : E × E) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun ℓ : L ↦ jterm (v + ℓ) z τ :=
  (summable_norm_jterm L v z hτ).of_norm

end Theta

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem hasTemperateGrowth_modulation (w : E) :
    (fun y : E ↦ cexp (((2 * π * ⟪w, y⟫ : ℝ) : ℂ) * I)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_exp_mul_I.comp ((2 * π) • innerSL ℝ w).hasTemperateGrowth

/-- **The modulated Gaussian** `y ↦ exp(−b‖y‖² + 2πi⟪w, y⟫)`, a Schwartz function. -/
noncomputable def modGauss {b : ℂ} (hb : 0 < b.re) (w : E) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y : E ↦ cexp (((2 * π * ⟪w, y⟫ : ℝ) : ℂ) * I))
    (SchwartzMap.gaussian hb)

omit [FiniteDimensional ℝ E] in
theorem modGauss_apply {b : ℂ} (hb : 0 < b.re) (w y : E) :
    modGauss hb w y = cexp (-b * (‖y‖ ^ 2 : ℝ) + 2 * π * I * ⟪w, y⟫) := by
  rw [modGauss, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulation w),
    SchwartzMap.gaussian_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem fourier_modGauss {b : ℂ} (hb : 0 < b.re) (w m : E) :
    𝓕 (modGauss hb w : E → ℂ) m =
      (π / b) ^ (finrank ℝ E / 2 : ℂ) * cexp (-π ^ 2 * ‖w - m‖ ^ 2 / b) := by
  have h : (modGauss hb w : E → ℂ) = fun y ↦ cexp (-b * ‖y‖ ^ 2 + 2 * π * I * ⟪w, y⟫) := by
    funext y
    rw [modGauss_apply]
    push_cast
    rfl
  rw [h, fourier_gaussian_innerProductSpace' hb w m]

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

open Metaplectic in
/-- **The inversion law with an elliptic variable**: with `n = dim E`,
`θ_{v+L}(−1/τ, z/τ) = (covol L)⁻¹ (−iτ)^{n/2} e(q(z)/τ) ∑_{m ∈ L^∨} e(−⟪v, m⟫) θ-term_m(τ, z)`. -/
theorem jtheta_S_smul (v : E) (z : E × E) (τ : ℍ) :
    jtheta L v (csmul (τ : ℂ)⁻¹ z) (ModularGroup.S • τ) =
      (ZLattice.covolume L : ℂ)⁻¹ * (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) *
        cexp (2 * π * I * (cq z / τ)) *
        ∑' m : ZLattice.dual L, cexp (-(2 * π * I * ⟪v, (m : E)⟫)) * jterm (m : E) z τ := by
  obtain ⟨a, w, rfl⟩ := eq_tau_mul_sub (E := E) (τ := (τ : ℂ)) τ.im_pos.ne' z
  generalize hσ : ModularGroup.S • τ = σ
  have hστ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by rw [← hσ, coe_S_smul]
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hb : 0 < (-(π * I * (σ : ℂ))).re := by simpa using mul_pos Real.pi_pos σ.im_pos
  -- the summand at `σ = −1/τ` is a translate of the modulated Gaussian
  have hterm (x : E) : jterm x (csmul (τ : ℂ)⁻¹ ((τ : ℂ).re • w - a, (τ : ℂ).im • w)) σ =
      cexp (π * I * (‖a‖ ^ 2 : ℝ) / τ - 2 * π * I * ⟪w, a⟫) * modGauss hb w (x + a) := by
    rw [jterm, modGauss_apply, ← Complex.exp_add, cinner_csmul, cinner_tau_mul_sub,
      norm_add_sq_real, inner_add_right, real_inner_comm x w, hστ]
    congr 1
    push_cast
    field_simp
    ring
  -- the Fourier transform of the modulated Gaussian
  have hF (m : E) : 𝓕 (modGauss hb w : E → ℂ) (-m) =
      (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) * cexp (π * I * (‖w + m‖ ^ 2 : ℝ) * τ) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiv : (π : ℂ) / -(π * I * σ) = -I * τ := by
      rw [hστ, div_eq_iff (by simp [hπ, hτ0, I_ne_zero])]
      field_simp
      ring_nf
      rw [I_sq]
      ring
    rw [fourier_modGauss, hdiv, sub_neg_eq_add]
    congr 2
    rw [hστ]
    field_simp
    ring_nf
    rw [I_sq]
    push_cast
    ring
  have hm (m : ZLattice.dual L) :
      cexp (π * I * (‖a‖ ^ 2 : ℝ) / τ - 2 * π * I * ⟪w, a⟫) *
        (𝓕 (modGauss hb w : E → ℂ) (-m) * cexp (-(2 * π * I * ⟪v + a, (m : E)⟫))) =
      (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) *
        cexp (2 * π * I * (cq ((τ : ℂ).re • w - a, (τ : ℂ).im • w) / τ)) *
        (cexp (-(2 * π * I * ⟪v, (m : E)⟫)) *
          jterm (m : E) ((τ : ℂ).re • w - a, (τ : ℂ).im • w) τ) := by
    rw [hF, jterm, cq_tau_mul_sub, cinner_tau_mul_sub, norm_add_sq_real, inner_add_left,
      real_inner_comm (m : E) w, real_inner_comm (m : E) a,
      show ∀ C P X Y : ℂ, C * (P * X * Y) = P * (C * X * Y) from fun _ _ _ _ ↦ by ring,
      show ∀ P Q X Y : ℂ, P * Q * (X * Y) = P * (Q * X * Y) from fun _ _ _ _ ↦ by ring]
    simp only [← Complex.exp_add]
    refine congrArg (fun t : ℂ ↦ (-I * (τ : ℂ)) ^ ((finrank ℝ E : ℂ) / 2) * cexp t) ?_
    push_cast
    field_simp
    ring
  calc jtheta L v (csmul (τ : ℂ)⁻¹ ((τ : ℂ).re • w - a, (τ : ℂ).im • w)) σ =
        ∑' ℓ : L, cexp (π * I * (‖a‖ ^ 2 : ℝ) / τ - 2 * π * I * ⟪w, a⟫) *
          modGauss hb w ((v + a) + ℓ) := by
        refine tsum_congr fun ℓ ↦ ?_
        rw [hterm, add_right_comm]
    _ = cexp (π * I * (‖a‖ ^ 2 : ℝ) / τ - 2 * π * I * ⟪w, a⟫) *
          ((ZLattice.covolume L : ℂ)⁻¹ * ∑' m : ZLattice.dual L,
            𝓕 (modGauss hb w : E → ℂ) (-m) * cexp (-(2 * π * I * ⟪v + a, (m : E)⟫))) := by
        rw [tsum_mul_left, SchwartzMap.tsum_eq_tsum_dual_fourier_neg]
    _ = (ZLattice.covolume L : ℂ)⁻¹ * ∑' m : ZLattice.dual L,
          cexp (π * I * (‖a‖ ^ 2 : ℝ) / τ - 2 * π * I * ⟪w, a⟫) *
            (𝓕 (modGauss hb w : E → ℂ) (-m) * cexp (-(2 * π * I * ⟪v + a, (m : E)⟫))) := by
        rw [tsum_mul_left]
        ring
    _ = (ZLattice.covolume L : ℂ)⁻¹ * ∑' m : ZLattice.dual L,
          (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) *
            cexp (2 * π * I * (cq ((τ : ℂ).re • w - a, (τ : ℂ).im • w) / τ)) *
            (cexp (-(2 * π * I * ⟪v, (m : E)⟫)) *
              jterm (m : E) ((τ : ℂ).re • w - a, (τ : ℂ).im • w) τ) := by
        rw [tsum_congr hm]
    _ = _ := by
        rw [tsum_mul_left]
        ring

end Inversion

section Vector

open ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E}

omit [FiniteDimensional ℝ E] in
/-- Translating `v` by a vector of `L` does not change `θ_{v+L}(τ, z)`. -/
theorem jtheta_add_mem (v : E) {μ : E} (hμ : μ ∈ L) (z : E × E) (τ : ℍ) :
    jtheta L (v + μ) z τ = jtheta L v z τ := by
  simp only [jtheta, add_assoc]
  exact (Equiv.addLeft (⟨μ, hμ⟩ : L)).tsum_eq fun ℓ : L ↦ jterm (v + ℓ) z τ

omit [FiniteDimensional ℝ E] in
theorem jtheta_eq_of_sub_mem {v u : E} (h : v - u ∈ L) (z : E × E) (τ : ℍ) :
    jtheta L v z τ = jtheta L u z τ := by
  rw [← jtheta_add_mem u h, add_sub_cancel]

variable (L) in
/-- **The Jacobi theta function of a class** `γ ∈ L^∨/L`: `θ_γ(τ, z) = θ_{x+L}(τ, z)` for any
representative `x`. -/
noncomputable def jthetaClass (γ : DiscriminantGroup L) (z : E × E) (τ : ℍ) : ℂ :=
  Quotient.liftOn' γ (fun x : dual L ↦ jtheta L (x : E) z τ) fun x y h ↦
    jtheta_eq_of_sub_mem ((discriminantGroup_mk_eq_mk_iff x y).mp (Quotient.sound' h)) z τ

omit [FiniteDimensional ℝ E] in
@[simp] theorem jthetaClass_mk (x : dual L) (z : E × E) (τ : ℍ) :
    jthetaClass L (Submodule.Quotient.mk x) z τ = jtheta L (x : E) z τ := rfl

omit [FiniteDimensional ℝ E] in
/-- At `z = 0`, the class theta functions are TauCeti's coset theta series. -/
theorem jthetaClass_zero (γ : DiscriminantGroup L) (τ : ℍ) :
    jthetaClass L γ 0 τ = thetaCosetClass L γ τ := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => rw [jthetaClass_mk, thetaCosetClass_mk, jtheta_zero]

omit [FiniteDimensional ℝ E] in
/-- The terms of `θ` over the fiber of `L^∨ → L^∨/L` above `y` sum to `θ_y(τ, z)`. -/
theorem tsum_jterm_fiber (hL : IsIntegral L) (y : DiscriminantGroup L) (z : E × E) (τ : ℍ) :
    ∑' b : (Submodule.Quotient.mk ⁻¹' {y} : Set (dual L)), jterm ((b : dual L) : E) z τ =
      jthetaClass L y z τ := by
  have hML : L ≤ dual L := isIntegral_iff_le_dual.mp hL
  let f := (L.submoduleOf (dual L)).mkQ.toAddMonoidHom
  have hker (x : dual L) : x ∈ L.submoduleOf (dual L) ↔ x ∈ f.ker := by simp [f]
  have hset : f ⁻¹' {f (Quotient.out y)} = Submodule.Quotient.mk ⁻¹' {y} := by ext; simp [f]
  let e : L ≃ (Submodule.Quotient.mk ⁻¹' {y} : Set (dual L)) :=
    ((Submodule.submoduleOfEquivOfLe hML).toEquiv.symm.trans (Equiv.subtypeEquivRight hker)).trans
      ((f.fiberEquivKer (Quotient.out y)).symm.trans (Set.equivOfEq hset))
  have he (v : L) : ((e v : dual L) : E) = ((Quotient.out y : dual L) : E) + v := by
    have hv : (((Submodule.submoduleOfEquivOfLe hML).symm v : dual L) : E) = v := rfl
    simp [e, AddMonoidHom.fiberEquivKer_symm_apply, hv]
  conv_rhs => rw [← Quotient.out_eq' y]
  show _ = jtheta L _ z τ
  rw [jtheta, ← e.tsum_eq]
  exact tsum_congr fun v ↦ by rw [he]

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The coset splitting with an elliptic variable**: for integral `L`,
`∑_{m ∈ L^∨} e(b(γ, m)) θ-term_m(τ, z) = ∑_{δ ∈ L^∨/L} e(b(γ, δ)) θ_δ(τ, z)`. -/
theorem tsum_pairingChar_mul_jterm (hL : IsIntegral L) [Fintype (DiscriminantGroup L)]
    (γ : DiscriminantGroup L) (z : E × E) (τ : ℍ) :
    ∑' m : dual L, hL.discriminantPairingChar γ (Submodule.Quotient.mk m) * jterm (m : E) z τ =
      ∑ δ : DiscriminantGroup L, hL.discriminantPairingChar γ δ * jthetaClass L δ z τ := by
  let f : dual L → DiscriminantGroup L := Submodule.Quotient.mk
  let F := fun m : dual L ↦
    hL.discriminantPairingChar γ (Submodule.Quotient.mk m) * jterm (m : E) z τ
  have hsum : Summable F := by
    refine Summable.of_norm ?_
    simpa only [F, norm_mul, IsIntegral.norm_discriminantPairingChar, one_mul, zero_add] using
      summable_norm_jterm (dual L) 0 z τ.im_pos
  have hfiber (δ : DiscriminantGroup L) :
      ∑' m : (f ⁻¹' {δ} : Set (dual L)), F m =
        hL.discriminantPairingChar γ δ * jthetaClass L δ z τ := by
    have hchar (m : (f ⁻¹' {δ} : Set (dual L))) :
        hL.discriminantPairingChar γ (Submodule.Quotient.mk (m : dual L)) =
          hL.discriminantPairingChar γ δ :=
      congrArg (hL.discriminantPairingChar γ) m.property
    simp_rw [F, hchar]
    rw [tsum_mul_left, tsum_jterm_fiber hL]
  have h := hsum.hasSum.tsum_fiberwise f
  rw [funext hfiber] at h
  simpa only [tsum_fintype] using h.tsum_eq.symm

end Vector

section Elliptic

open ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A shift of `z` by an integral real vector `n` does not change a θ-term at `x`. -/
theorem jterm_add_int (x : E) (w : E × E) {n : E} {k : ℤ} (hk : ⟪x, n⟫ = k) (τ : ℂ) :
    jterm x (w + (n, 0)) τ = jterm x w τ := by
  rw [jterm, jterm, cinner_add_right, cinner_real, hk, mul_add, ← add_assoc,
    show (2 * π * I * (((k : ℝ)) : ℂ)) = k * (2 * π * I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A shift of `z` by `τ l` moves a θ-term from `x` to `x + l`. -/
theorem jterm_add_tau_mul (x l : E) (z : E × E) (τ : ℂ) :
    jterm x (z + csmul τ (l, 0)) τ =
      cexp (-(π * I * (‖l‖ ^ 2 : ℝ) * τ + 2 * π * I * cinner l z)) * jterm (x + l) z τ := by
  rw [jterm, jterm, cinner_add_right, cinner_csmul, cinner_real, cinner_add_left,
    norm_add_sq_real, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {L : Submodule ℤ E}

/-- **The elliptic law**: for integral `L`, `γ ∈ L^∨` and `l, n ∈ L`,
`θ_{γ+L}(τ, z + lτ + n) = e(−q(l)τ − ⟨l, z⟩) θ_{γ+L}(τ, z)`. -/
theorem jtheta_elliptic (hL : IsIntegral L) {γ : E} (hγ : γ ∈ dual L) {l n : E} (hl : l ∈ L)
    (hn : n ∈ L) (z : E × E) (τ : ℍ) :
    jtheta L γ (z + csmul τ (l, 0) + (n, 0)) τ =
      cexp (-(π * I * (‖l‖ ^ 2 : ℝ) * τ + 2 * π * I * cinner l z)) * jtheta L γ z τ := by
  have hML : L ≤ dual L := isIntegral_iff_le_dual.mp hL
  conv_rhs => rw [jtheta, ← (Equiv.addRight (⟨l, hl⟩ : L)).tsum_eq]
  rw [jtheta, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  obtain ⟨k, hk⟩ := mem_dual.mp (add_mem hγ (hML ℓ.2)) n hn
  rw [jterm_add_int _ _ hk, jterm_add_tau_mul, Equiv.coe_addRight, Submodule.coe_add, add_assoc]

/-- The elliptic law of the class theta functions. -/
theorem jthetaClass_elliptic (hL : IsIntegral L) (γ : DiscriminantGroup L) {l n : E} (hl : l ∈ L)
    (hn : n ∈ L) (z : E × E) (τ : ℍ) :
    jthetaClass L γ (z + csmul τ (l, 0) + (n, 0)) τ =
      cexp (-(π * I * (‖l‖ ^ 2 : ℝ) * τ + 2 * π * I * cinner l z)) * jthetaClass L γ z τ := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => rw [jthetaClass_mk, jthetaClass_mk, jtheta_elliptic hL x.2 hl hn]

end Elliptic

section LatticeVector

open ZLattice TauCeti FiniteQuadraticModule Metaplectic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The Jacobi theta vector** `Θ_L(τ, z) = (θ_a(τ, z))_{a ∈ A_L}` of an even lattice, indexed by
the finite quadratic module `latticeModule hL` of `L`. -/
noncomputable def jthetaVec (hL : IsEven L) (z : E × E) (τ : ℍ) : latticeModule hL → ℂ :=
  fun a ↦ jthetaClass L ((latticeEquiv hL).symm a) z τ

/-- At `z = 0`, the Jacobi theta vector is the theta vector of `L` (`Braiding.thetaVec`). -/
theorem jthetaVec_zero (hL : IsEven L) (τ : ℍ) : jthetaVec hL 0 τ = thetaVec hL τ := by
  funext a
  rw [jthetaVec, jthetaClass_zero]
  rfl

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- `θ_{γ+L}(τ + 1, z) = e(q(γ)) θ_{γ+L}(τ, z)` for even `L` and `γ ∈ L^∨`. -/
theorem jtheta_one_vadd (hL : IsEven L) {γ : E} (hγ : γ ∈ dual L) (z : E × E) (τ : ℍ) :
    jtheta L γ z ((1 : ℝ) +ᵥ τ) = cexp (π * I * (‖γ‖ ^ 2 : ℝ)) * jtheta L γ z τ := by
  rw [jtheta, jtheta, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  rw [jterm, jterm, ← hL.cexp_pi_mul_I_mul_norm_add_sq hγ ℓ.2, ← Complex.exp_add,
    UpperHalfPlane.coe_vadd]
  congr 1
  push_cast
  ring

/-- **The `T`-law of the Jacobi theta vector is the Weil `T`**: `Θ(τ + 1, z) = T Θ(τ, z)`. -/
theorem jthetaVec_one_vadd (hL : IsEven L) (z : E × E) (τ : ℍ) :
    jthetaVec hL z ((1 : ℝ) +ᵥ τ) = weilT (latticeModule hL) (jthetaVec hL z τ) := by
  funext a
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hL).symm a)
  have hq : expCircle ((latticeModule hL).quadratic a) = cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ)) := by
    rw [← hL.discriminantQuadraticChar_mk x, discriminantQuadraticChar_eq, hx,
      AddEquiv.apply_symm_apply]
  rw [weilT_apply, hq, jthetaVec, jthetaVec, ← hx, jthetaClass_mk, jthetaClass_mk,
    jtheta_one_vadd hL x.2]

/-- **The elliptic law of the Jacobi theta vector**: for `l, n ∈ L`,
`Θ(τ, z + lτ + n) = e(−q(l)τ − ⟨l, z⟩) Θ(τ, z)`. -/
theorem jthetaVec_elliptic (hL : IsEven L) {l n : E} (hl : l ∈ L) (hn : n ∈ L) (z : E × E)
    (τ : ℍ) :
    jthetaVec hL (z + csmul τ (l, 0) + (n, 0)) τ =
      cexp (-(π * I * (‖l‖ ^ 2 : ℝ) * τ + 2 * π * I * cinner l z)) • jthetaVec hL z τ := by
  funext a
  rw [Pi.smul_apply, smul_eq_mul, jthetaVec, jthetaVec,
    jthetaClass_elliptic hL.isIntegral _ hl hn]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The `S`-law of the Jacobi theta vector is the Weil `S`**: with `n = dim E`,
`Θ(−1/τ, z/τ) = (−iτ)^{n/2} e(q(z)/τ) · S Θ(τ, z)`. -/
theorem jthetaVec_S_smul_cpow (hL : IsEven L) [Fintype (DiscriminantGroup L)] (z : E × E)
    (τ : ℍ) :
    jthetaVec hL (csmul (τ : ℂ)⁻¹ z) (ModularGroup.S • τ) =
      ((-I * τ) ^ ((finrank ℝ E : ℂ) / 2) * cexp (2 * π * I * (cq z / τ))) •
        weilS (latticeModule hL) (jthetaVec hL z τ) := by
  classical
  have : Fintype (latticeModule hL) := Fintype.ofEquiv _ (latticeEquiv hL).toEquiv
  funext a
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hL).symm a)
  have hchar (m : dual L) : cexp (-(2 * π * I * ⟪(x : E), (m : E)⟫)) =
      hL.isIntegral.discriminantPairingChar (Submodule.Quotient.mk (-x))
        (Submodule.Quotient.mk m) := by
    rw [IsIntegral.discriminantPairingChar_mk_mk, Submodule.coe_neg, inner_neg_left]
    push_cast
    ring_nf
  have hsum : ∑ δ : DiscriminantGroup L,
      hL.isIntegral.discriminantPairingChar (Submodule.Quotient.mk (-x)) δ * jthetaClass L δ z τ =
      ∑ y : latticeModule hL, expCircle (-(latticeModule hL).toFiniteBilinearModule.pairing a y) *
        jthetaVec hL z τ y := by
    refine Fintype.sum_equiv (latticeEquiv hL).toEquiv _ _ fun δ ↦ ?_
    simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
    rw [jthetaVec, AddEquiv.symm_apply_apply, discriminantPairingChar_eq,
      Submodule.Quotient.mk_neg, map_neg, hx, AddEquiv.apply_symm_apply,
      FiniteBilinearModule.pairing_neg_left]
  rw [jthetaVec, ← hx, jthetaClass_mk, jtheta_S_smul]
  simp_rw [hchar]
  rw [tsum_pairingChar_mul_jterm, hsum, hL.isIntegral.covolume_eq_sqrt_card_discriminantGroup,
    Pi.smul_apply, weilS_def, LinearMap.smul_apply, Pi.smul_apply, weilFourier_apply_eq_sum,
    smul_eq_mul, smul_eq_mul, natCard_latticeModule]
  ring

/-- **The Jacobi theta vector under `s`**: `Θ(−1/τ, z/τ) = (√τ)^n e(q(z)/τ) ρ_L(s) Θ(τ, z)`, with
`ρ_L(s) = e(−n/8) S`. -/
theorem jthetaVec_S_smul_mp (hL : IsEven L) [Fintype (DiscriminantGroup L)] (z : E × E)
    (τ : ℍ) :
    jthetaVec hL (csmul (τ : ℂ)⁻¹ z) (ModularGroup.S • τ) =
      (halfPow τ ^ finrank ℝ E * cexp (2 * π * I * (cq z / τ))) •
        weilSMp (latticeModule hL) (jthetaVec hL z τ) := by
  rw [jthetaVec_S_smul_cpow, neg_I_mul_cpow, weilSMp, phase_latticeModule, LinearMap.smul_apply,
    smul_smul, ← Complex.exp_neg]
  congr 1
  rw [show -(2 * π * I * (((finrank ℝ E : ℝ) : ℂ) / 8)) =
    2 * π * I * (-((finrank ℝ E : ℝ) : ℂ) / 8) by ring]
  ring

/-- `Θ(−1/τ, z/τ) = (√τ)^n e(q(z)/τ) ρ_L(s) Θ(τ, z)` with the Weil representation of `Mp₂(ℤ)`. -/
theorem jthetaVec_s (hL : IsEven L) [Fintype (DiscriminantGroup L)] (z : E × E) (τ : ℍ) :
    jthetaVec hL (csmul (τ : ℂ)⁻¹ z) (ModularGroup.S • τ) =
      (halfPow τ ^ finrank ℝ E * cexp (2 * π * I * (cq z / τ))) •
        (weilRep (latticeModule hL) (isNondegenerate_latticeModule hL) s :
          Module.End ℂ (latticeModule hL → ℂ)) (jthetaVec hL z τ) := by
  rw [weilRep_s]
  exact jthetaVec_S_smul_mp hL z τ

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Θ(τ + 1, z) = ρ_L(t) Θ(τ, z)` with the Weil representation of `Mp₂(ℤ)`. -/
theorem jthetaVec_t (hL : IsEven L) (z : E × E) (τ : ℍ) :
    jthetaVec hL z (ModularGroup.T • τ) =
      (weilRep (latticeModule hL) (isNondegenerate_latticeModule hL) t :
        Module.End ℂ (latticeModule hL → ℂ)) (jthetaVec hL z τ) := by
  rw [weilRep_t, UpperHalfPlane.modular_T_smul]
  exact jthetaVec_one_vadd hL z τ

end LatticeVector

section Pairing

open ZLattice TauCeti FiniteQuadraticModule Metaplectic RankOneCondense RankOnePlus
  HalfIntegralBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsEven L)
  [Fintype (latticeModule hL)]

/-- **The pairing** `φ(τ, z) = ∑_a θ_a(τ, z) F_a(τ)` of the Jacobi theta vector with a vector
`F` for the dual Weil representation (the representation of `A_L(−1)`). -/
noncomputable def jacobiPair (F : ℍ → (negMod (latticeModule hL) → ℂ)) (z : E × E) (τ : ℍ) :
    ℂ :=
  ∑ a : latticeModule hL, jthetaVec hL z τ a * F τ a

omit [Fintype (latticeModule hL)] in
theorem isNondegenerate_negMod_latticeModule :
    (negMod (latticeModule hL)).IsNondegenerate :=
  isNondegenerate_negMod (isNondegenerate_latticeModule hL)

variable {hL} {F : ℍ → (negMod (latticeModule hL) → ℂ)} {b : ℕ}

/-- **The elliptic law of the pairing**: `φ(τ, z + lτ + n) = e(−q(l)τ − ⟨l, z⟩) φ(τ, z)`. -/
theorem jacobiPair_elliptic {l n : E} (hl : l ∈ L) (hn : n ∈ L) (z : E × E) (τ : ℍ) :
    jacobiPair hL F (z + csmul τ (l, 0) + (n, 0)) τ =
      cexp (-(π * I * (‖l‖ ^ 2 : ℝ) * τ + 2 * π * I * cinner l z)) * jacobiPair hL F z τ := by
  rw [jacobiPair, jacobiPair, jthetaVec_elliptic hL hl hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The `T`-law of the pairing** for `F` invariant under `t` in any weight. -/
theorem jacobiPair_T
    (hF : mslash b (weilRep (negMod (latticeModule hL))
      (isNondegenerate_negMod_latticeModule hL)) t F = F) (z : E × E) (τ : ℍ) :
    jacobiPair hL F z (ModularGroup.T • τ) = jacobiPair hL F z τ := by
  have hv := rep_apply_eq_of_mslash hF τ
  rw [mAut_t, one_smul, toSL_t] at hv
  rw [jacobiPair, jacobiPair, jthetaVec_t, ← hv, diagPair_weilRep]

variable [MeasurableSpace E] [BorelSpace E] [Fintype (DiscriminantGroup L)]

/-- **The `S`-law of the pairing**: if `F` is invariant under `s` in weight `b/2` for the dual Weil
representation, then `φ(−1/τ, z/τ) = (√τ)^{n+b} e(q(z)/τ) φ(τ, z)`, since `Θ` moves by
`(√τ)^n e(q(z)/τ) ρ_L(s)`, `F` by `(√τ)^b ρ_L^*(s)`, and the diagonal pairing of `ρ_L(s)` with
`ρ_L^*(s)` is invariant (`diagPair_weilRep`). -/
theorem jacobiPair_S
    (hF : mslash b (weilRep (negMod (latticeModule hL))
      (isNondegenerate_negMod_latticeModule hL)) s F = F) (z : E × E) (τ : ℍ) :
    jacobiPair hL F (csmul (τ : ℂ)⁻¹ z) (ModularGroup.S • τ) =
      halfPow τ ^ (finrank ℝ E + b) * cexp (2 * π * I * (cq z / τ)) * jacobiPair hL F z τ := by
  have hh : halfPow τ ≠ 0 := halfPow_ne_zero τ.im_pos
  have hv := rep_apply_eq_of_mslash hF τ
  rw [mAut_s, toSL_s] at hv
  have hv' : F (ModularGroup.S • τ) = halfPow τ ^ b •
      (weilRep (negMod (latticeModule hL)) (isNondegenerate_negMod_latticeModule hL) s :
        Module.End ℂ (negMod (latticeModule hL) → ℂ)) (F τ) := by
    rw [hv, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hh), one_smul]
  rw [jacobiPair, jacobiPair, jthetaVec_s, hv',
    ← diagPair_weilRep (isNondegenerate_latticeModule hL) s (jthetaVec hL z τ) (F τ),
    Finset.mul_sum, pow_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **`φ(τ, 0)` is a modular form of weight `(n + b)/2`** for `Mp₂(ℤ)` with trivial
representation, when `F` is invariant in weight `b/2`: the pairing of the theta-null vector
(`thetaVec_mslash`) with `F` (`mslash_pair`). -/
theorem mslash_jacobiPair_zero
    (hF : ∀ g, mslash b (weilRep (negMod (latticeModule hL))
      (isNondegenerate_negMod_latticeModule hL)) g F = F) (g : Mp2Z) :
    mslash (finrank ℝ E + b) (1 : Mp2Z →* (Module.End ℂ ℂ)ˣ) g
        (fun τ : ℍ ↦ jacobiPair hL F 0 τ) = fun τ : ℍ ↦ jacobiPair hL F 0 τ := by
  have h := mslash_pair (isNondegenerate_latticeModule hL) (a := finrank ℝ E) (b := b)
    (f := thetaVec hL) (h := F) g (thetaVec_mslash hL g) (hF g)
  simpa only [jacobiPair, jthetaVec_zero] using h

end Pairing

section Coupled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The link to the coupled theta of the Siegel work**: on the complex line through `v ∈ E`,
`θ_L(τ, wv) = ϑ_L(τ; w, v)`, the corpus's `Siegel.jacobiThetaL` (`ThetaCoupled.lean`), whose
elliptic laws are proved there and whose sums over norm shells are the Fourier–Jacobi
coefficients of `Θ⁽²⁾_L` (`ThetaJacobi.lean`). -/
theorem jtheta_csmul_real (L : Submodule ℤ E) (v : E) (w : ℂ) (τ : ℍ) :
    jtheta L 0 (csmul w (v, 0)) τ = Siegel.jacobiThetaL L τ w v := by
  rw [jtheta, Siegel.jacobiThetaL]
  refine tsum_congr fun u ↦ ?_
  rw [jterm, zero_add, cinner_csmul, cinner_real]
  congr 1
  push_cast
  ring

end Coupled

section LineHolomorphy

/-- **A Gaussian bound with a polynomial weight**: `(1 + t²) e^{−ct² + dt} ≤ K e^{−(c/2)t²}` with
`K = (1 + 4/c) e^{d²/c}`. -/
theorem one_add_sq_mul_exp_le {c : ℝ} (hc : 0 < c) (d t : ℝ) :
    (1 + t ^ 2) * Real.exp (-c * t ^ 2 + d * t) ≤
      (1 + 4 / c) * Real.exp (d ^ 2 / c) * Real.exp (-(c / 2) * t ^ 2) := by
  have he : 1 ≤ Real.exp (c / 4 * t ^ 2) := Real.one_le_exp (by positivity)
  have ht : t ^ 2 ≤ 4 / c * Real.exp (c / 4 * t ^ 2) := by
    have := Real.add_one_le_exp (c / 4 * t ^ 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have h1 : 1 + t ^ 2 ≤ (1 + 4 / c) * Real.exp (c / 4 * t ^ 2) := by
    have : 0 ≤ 4 / c := by positivity
    nlinarith
  have h2 : d * t ≤ c / 4 * t ^ 2 + d ^ 2 / c := by
    have h0 : 0 ≤ (c * t / 2 - d) ^ 2 / c := by positivity
    have e : (c * t / 2 - d) ^ 2 / c = c / 4 * t ^ 2 + d ^ 2 / c - d * t := by
      field_simp
      ring
    linarith
  calc (1 + t ^ 2) * Real.exp (-c * t ^ 2 + d * t)
      ≤ (1 + 4 / c) * Real.exp (c / 4 * t ^ 2) * Real.exp (-c * t ^ 2 + d * t) := by gcongr
    _ = (1 + 4 / c) * Real.exp (c / 4 * t ^ 2 + (-c * t ^ 2 + d * t)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (1 + 4 / c) * Real.exp (d ^ 2 / c + -(c / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `ℂ`-linear map `p ↦ πi(‖u‖² p₁ + 2⟪u, v⟫ p₂)` on `ℂ × ℂ`, the exponent of a term of
`ϑ_L(τ; w, v)`. -/
noncomputable def lineExpMap (u v : E) : ℂ × ℂ →L[ℂ] ℂ :=
  (π * I * ((‖u‖ ^ 2 : ℝ) : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (2 * π * I * ((⟪u, v⟫ : ℝ) : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ

theorem lineExpMap_apply (u v : E) (p : ℂ × ℂ) :
    lineExpMap u v p = π * I * (‖u‖ ^ 2 * p.1 + 2 * ⟪u, v⟫ * p.2) := by
  simp only [lineExpMap]
  simp
  ring

theorem norm_lineExpMap_le (u v : E) : ‖lineExpMap u v‖ ≤ π * (1 + 2 * ‖v‖) * (1 + ‖u‖ ^ 2) := by
  have hπ := Real.pi_pos
  have h1 : ‖(π * I * ((‖u‖ ^ 2 : ℝ) : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ π * ‖u‖ ^ 2 := by
    refine (norm_smul_le (π * I * ((‖u‖ ^ 2 : ℝ) : ℂ))
      (ContinuousLinearMap.fst ℂ ℂ ℂ)).trans ?_
    have hn : ‖(π * I * ((‖u‖ ^ 2 : ℝ) : ℂ))‖ = π * ‖u‖ ^ 2 := by
      simp [abs_of_pos hπ]
    rw [hn]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
  have h2 : ‖(2 * π * I * ((⟪u, v⟫ : ℝ) : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤
      2 * π * (‖u‖ * ‖v‖) := by
    refine (norm_smul_le (2 * π * I * ((⟪u, v⟫ : ℝ) : ℂ))
      (ContinuousLinearMap.snd ℂ ℂ ℂ)).trans ?_
    have hn : ‖(2 * π * I * ((⟪u, v⟫ : ℝ) : ℂ))‖ = 2 * π * |⟪u, v⟫| := by
      simp [abs_of_pos hπ]
    rw [hn]
    calc 2 * π * |⟪u, v⟫| * ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 2 * π * |⟪u, v⟫| * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le _ _ _) (by positivity)
      _ ≤ 2 * π * (‖u‖ * ‖v‖) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (by positivity)
  have h3 : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [norm_nonneg u, norm_nonneg v, mul_le_mul_of_nonneg_left h3
    (mul_nonneg hπ.le (norm_nonneg v))]

theorem norm_cexp_lineExpMap_le (u v : E) {p : ℂ × ℂ} {T S : ℝ} (hT : T ≤ p.1.im)
    (hS : |p.2.im| ≤ S) :
    ‖cexp (lineExpMap u v p)‖ ≤ Real.exp (-(π * T) * ‖u‖ ^ 2 + 2 * π * S * ‖v‖ * ‖u‖) := by
  rw [Complex.norm_exp, lineExpMap_apply, Real.exp_le_exp]
  have hre : (π * I * (‖u‖ ^ 2 * p.1 + 2 * ⟪u, v⟫ * p.2)).re =
      -(π * ‖u‖ ^ 2 * p.1.im) - 2 * π * ⟪u, v⟫ * p.2.im := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im, re_ofNat,
      im_ofNat]
    rw [← ofReal_pow, ofReal_re, ofReal_im]
    ring
  rw [hre]
  have hπ := Real.pi_pos
  have hcs : |⟪u, v⟫ * p.2.im| ≤ ‖u‖ * ‖v‖ * S := by
    rw [abs_mul]
    exact mul_le_mul (abs_real_inner_le_norm u v) hS (abs_nonneg _) (by positivity)
  have h1 : -(π * ‖u‖ ^ 2 * p.1.im) ≤ -(π * T) * ‖u‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hT (mul_nonneg hπ.le (sq_nonneg ‖u‖))]
  have h2 : -(2 * π * ⟪u, v⟫ * p.2.im) ≤ 2 * π * S * ‖v‖ * ‖u‖ := by
    have := (abs_le.mp hcs).1
    nlinarith
  linarith

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

/-- The terms of `ϑ_L(τ; w, v)` are summable for `Im τ > 0`. -/
theorem summable_cexp_lineExpMap (v : E) {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    Summable fun u : L ↦ cexp (lineExpMap (u : E) v p) := by
  have hc : 0 < π * p.1.im := mul_pos Real.pi_pos hp
  refine Summable.of_norm_bounded (g := fun u : L ↦ (1 + 4 / (π * p.1.im)) *
    Real.exp ((2 * π * |p.2.im| * ‖v‖) ^ 2 / (π * p.1.im)) *
      Real.exp (-(π * p.1.im / 2) * ‖(u : E)‖ ^ 2)) ?_ fun u ↦ ?_
  · exact ((ZLattice.summable_exp_neg_mul_norm_add_sq L (c := π * p.1.im / 2) (by positivity)
      0).mul_left ((1 + 4 / (π * p.1.im)) *
        Real.exp ((2 * π * |p.2.im| * ‖v‖) ^ 2 / (π * p.1.im)))).congr fun u ↦ by simp
  · refine le_trans ?_ (one_add_sq_mul_exp_le hc (2 * π * |p.2.im| * ‖v‖) ‖(u : E)‖)
    refine (norm_cexp_lineExpMap_le (u : E) v le_rfl le_rfl).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [sq_nonneg ‖(u : E)‖])

/-- **`ϑ_L(τ; w, v)` is holomorphic in `(τ, w)`** on `ℍ × ℂ`, for every discrete `L` and `v ∈ E`
(the pattern of Mathlib's `hasFDerivAt_jacobiTheta₂`). -/
theorem differentiableAt_jacobiThetaL (v : E) {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ Siegel.jacobiThetaL L q.1 q.2 v) p := by
  obtain ⟨T, hT, hτ'⟩ := exists_between hp
  obtain ⟨S, hz⟩ := exists_gt |p.2.im|
  let V := {x : ℂ | T < x.im} ×ˢ {y : ℂ | |y.im| < S}
  have hVo : IsOpen V := by
    refine (continuous_im.isOpen_preimage _ isOpen_Ioi).prod ?_
    exact (_root_.continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio
  have hVmem : p ∈ V := ⟨hτ', hz⟩
  have hVp : IsPreconnected V := by
    refine (convex_halfSpace_im_gt T).isPreconnected.prod (Convex.isPreconnected ?_)
    simpa only [abs_lt] using! (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hz.le
  let c : ℝ := π * T
  have hc : 0 < c := mul_pos Real.pi_pos hT
  let d : ℝ := 2 * π * S * ‖v‖
  let f : L → ℂ × ℂ → ℂ := fun u q ↦ cexp (lineExpMap (u : E) v q)
  let f' : L → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ := fun u q ↦
    cexp (lineExpMap (u : E) v q) • lineExpMap (u : E) v
  have hf (u : L) : ∀ q ∈ V, HasFDerivAt (f u) (f' u q) q :=
    fun q _ ↦ (lineExpMap (u : E) v).hasFDerivAt.cexp
  let bound : L → ℝ := fun u ↦ π * (1 + 2 * ‖v‖) *
    ((1 + 4 / c) * Real.exp (d ^ 2 / c) * Real.exp (-(c / 2) * ‖(u : E)‖ ^ 2))
  have hnorm (u : L) (q : ℂ × ℂ) (hq : q ∈ V) :
      ‖cexp (lineExpMap (u : E) v q)‖ * (1 + ‖(u : E)‖ ^ 2) ≤
        (1 + 4 / c) * Real.exp (d ^ 2 / c) * Real.exp (-(c / 2) * ‖(u : E)‖ ^ 2) := by
    refine le_trans ?_ (one_add_sq_mul_exp_le hc d ‖(u : E)‖)
    rw [mul_comm]
    gcongr
    refine (norm_cexp_lineExpMap_le (u : E) v (le_of_lt hq.1) (le_of_lt hq.2)).trans ?_
    rw [show 2 * π * S * ‖v‖ * ‖(u : E)‖ = d * ‖(u : E)‖ from rfl]
  have hu : ∀ (u : L), ∀ q ∈ V, ‖f' u q‖ ≤ bound u := by
    intro u q hq
    refine (norm_smul_le (cexp (lineExpMap (u : E) v q)) (lineExpMap (u : E) v)).trans ?_
    calc ‖cexp (lineExpMap (u : E) v q)‖ * ‖lineExpMap (u : E) v‖
        ≤ ‖cexp (lineExpMap (u : E) v q)‖ * (π * (1 + 2 * ‖v‖) * (1 + ‖(u : E)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (norm_lineExpMap_le _ _) (norm_nonneg _)
      _ = π * (1 + 2 * ‖v‖) * (‖cexp (lineExpMap (u : E) v q)‖ * (1 + ‖(u : E)‖ ^ 2)) := by
          ring
      _ ≤ bound u := mul_le_mul_of_nonneg_left (hnorm u q hq) (by positivity)
  have hu_sum : Summable bound := by
    refine ((ZLattice.summable_exp_neg_mul_norm_add_sq L (c := c / 2) (by positivity)
      0).mul_left ((1 + 4 / c) * Real.exp (d ^ 2 / c))).mul_left (π * (1 + 2 * ‖v‖)) |>.congr ?_
    intro u
    simp [bound]
  have hf_sum : Summable fun u : L ↦ f u p := summable_cexp_lineExpMap L v hp
  have h := hasFDerivAt_tsum_of_isPreconnected hu_sum hVo hVp hf hu hVmem hf_sum hVmem
  convert h.differentiableAt using 1
  funext q
  simp only [Siegel.jacobiThetaL, f, lineExpMap_apply]

end LineHolomorphy

section LineExpansion

open ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- The index `(n, r) = (‖u‖² / 2, ⟪u, α⟫)` of `u ∈ L`, rounded down (exact for even `L` and
`α ∈ L`, `lineIndex_spec`). -/
noncomputable def lineIndex (α : E) (u : L) : ℤ × ℤ :=
  (⌊‖(u : E)‖ ^ 2 / 2⌋, ⌊⟪(u : E), α⟫⌋)

/-- The **Fourier coefficient** `c(n, r) = #{u ∈ L : ‖u‖² = 2n, ⟪u, α⟫ = r}` of the line
`ϑ_L(τ; w, α)`. -/
noncomputable def lineCoef (α : E) (n r : ℤ) : ℕ :=
  Nat.card (lineIndex L α ⁻¹' {(n, r)})

variable {L}

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- For even `L` and `α ∈ L` the index is exact: `‖u‖² = 2n` and `⟪u, α⟫ = r` (polarisation). -/
theorem lineIndex_spec (hL : IsEven L) {α : E} (hα : α ∈ L) (u : L) :
    ‖(u : E)‖ ^ 2 = 2 * (lineIndex L α u).1 ∧ ⟪(u : E), α⟫ = (lineIndex L α u).2 := by
  obtain ⟨a, ha⟩ := hL _ u.2
  obtain ⟨b, hb⟩ := hL _ (L.add_mem u.2 hα)
  obtain ⟨c, hc⟩ := hL _ hα
  have hi : ⟪(u : E), α⟫ = ((b - a - c : ℤ) : ℝ) := by
    have := norm_add_sq_real (u : E) α
    push_cast
    linarith
  refine ⟨?_, ?_⟩
  · simp only [lineIndex, ha, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Int.floor_intCast]
  · simp only [lineIndex, hi, Int.floor_intCast]

theorem finite_lineIndex_fiber (hL : IsEven L) {α : E} (hα : α ∈ L) (nr : ℤ × ℤ) :
    (lineIndex L α ⁻¹' {nr}).Finite := by
  refine ((finite_shell L (2 * nr.1)).preimage Subtype.val_injective.injOn).subset ?_
  intro u hu
  refine ⟨u.2, ?_⟩
  rw [(lineIndex_spec hL hα u).1, show lineIndex L α u = nr from hu]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem exists_of_lineCoef_ne_zero (hL : IsEven L) {α : E} (hα : α ∈ L) {n r : ℤ}
    (h : lineCoef L α n r ≠ 0) : ∃ u : L, ‖(u : E)‖ ^ 2 = 2 * n ∧ ⟪(u : E), α⟫ = r := by
  have : Nonempty (lineIndex L α ⁻¹' {(n, r)}) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h Nat.card_of_isEmpty
  obtain ⟨u, hu⟩ := this
  have hs := lineIndex_spec hL hα u
  rw [show lineIndex L α u = (n, r) from hu] at hs
  exact ⟨u, hs⟩

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **The index bound** `r² ≤ 4nm` (Cauchy–Schwarz), for `‖α‖² = 2m`. -/
theorem sq_le_of_lineCoef_ne_zero (hL : IsEven L) {α : E} (hα : α ∈ L) {m : ℤ}
    (hm : ‖α‖ ^ 2 = 2 * m) {n r : ℤ} (h : lineCoef L α n r ≠ 0) : r ^ 2 ≤ 4 * n * m := by
  obtain ⟨u, h1, h2⟩ := exists_of_lineCoef_ne_zero hL hα h
  have hcs := abs_real_inner_le_norm (u : E) α
  rw [h2] at hcs
  have hsq : ((r : ℝ)) ^ 2 ≤ ‖(u : E)‖ ^ 2 * ‖α‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [h1, hm] at hsq
  have : ((r ^ 2 : ℤ) : ℝ) ≤ ((4 * n * m : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **The `(n, r)` Fourier expansion of the line** `ϑ_L(τ; w, α) = Σ c(n, r) qⁿ ζʳ`, for even `L`
and `α ∈ L`. -/
theorem hasSum_jacobiThetaL_line (hL : IsEven L) {α : E} (hα : α ∈ L) {τ : ℂ} (hτ : 0 < τ.im)
    (w : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ (lineCoef L α nr.1 nr.2 : ℂ) *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * w))) (Siegel.jacobiThetaL L τ w α) := by
  have hsum := summable_cexp_lineExpMap L α (p := (τ, w)) hτ
  have he : ∑' u : L, cexp (lineExpMap (u : E) α (τ, w)) = Siegel.jacobiThetaL L τ w α := by
    simp only [Siegel.jacobiThetaL, lineExpMap_apply]
  have hs := hsum.hasSum_iff.mpr he
  have key (nr : ℤ × ℤ) :
      ∑' u : lineIndex L α ⁻¹' {nr}, cexp (lineExpMap ((u : L) : E) α (τ, w)) =
        (lineCoef L α nr.1 nr.2 : ℂ) * cexp (2 * π * I * (nr.1 * τ + nr.2 * w)) := by
    have hc (u : lineIndex L α ⁻¹' {nr}) : cexp (lineExpMap ((u : L) : E) α (τ, w)) =
        cexp (2 * π * I * (nr.1 * τ + nr.2 * w)) := by
      obtain ⟨h1, h2⟩ := lineIndex_spec hL hα (u : L)
      rw [show lineIndex L α u = nr from u.2] at h1 h2
      have h1' : ((‖((u : L) : E)‖ : ℂ)) ^ 2 = 2 * nr.1 := by exact_mod_cast h1
      rw [lineExpMap_apply]
      dsimp only
      rw [h1', h2]
      push_cast
      congr 1
      ring
    rw [tsum_congr hc]
    have := (finite_lineIndex_fiber hL hα nr).fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, lineCoef,
      Nat.card_eq_fintype_card]
  convert hs.tsum_fiberwise (lineIndex L α) using 1
  funext nr
  exact (key nr).symm

end LineExpansion

section Unimodular

open ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The `S`-law of a unimodular lattice**: with `n = dim E`,
`θ_L(−1/τ, z/τ) = (−iτ)^{n/2} e(q(z)/τ) θ_L(τ, z)`. -/
theorem jtheta_S_smul_of_isUnimodular (hU : IsUnimodular L) (z : E × E) (τ : ℍ) :
    jtheta L 0 (csmul (τ : ℂ)⁻¹ z) (ModularGroup.S • τ) =
      (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) * cexp (2 * π * I * (cq z / τ)) * jtheta L 0 z τ := by
  borelize E
  have h : ∑' m : dual L, cexp (-(2 * π * I * ⟪(0 : E), (m : E)⟫)) * jterm (m : E) z τ =
      jtheta L 0 z τ := by
    simp only [inner_zero_left, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
      jtheta, zero_add]
    exact (Equiv.subtypeEquivRight fun x ↦ by rw [hU.dual_eq] :
      ↥(dual L) ≃ ↥L).tsum_eq fun ℓ : L ↦ jterm (ℓ : E) z τ
  rw [jtheta_S_smul, hU.covolume_eq_one, h, ofReal_one, inv_one, one_mul]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- `θ_L(τ + 1, z) = θ_L(τ, z)` for even `L`. -/
theorem jtheta_T_of_isEven (hL : IsEven L) (z : E × E) (τ : ℍ) :
    jtheta L 0 z (ModularGroup.T • τ) = jtheta L 0 z τ := by
  rw [UpperHalfPlane.modular_T_smul, jtheta_one_vadd hL (zero_mem _), norm_zero]
  simp

end Unimodular

section E8

open ZLattice TauCeti.IntegralLattice

/-- The Euclidean space of the E₈ lattice: the real model of TauCeti's `typeE₈RootLattice`. -/
abbrev E8Space := typeE₈RootLattice.RealModelSpace isPosDef_typeE₈RootLattice

/-- **The E₈ lattice** in `E8Space`, the real model of the Cartan-matrix lattice. -/
noncomputable abbrev e8 : Submodule ℤ E8Space :=
  typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice

theorem isEven_e8 : IsEven e8 :=
  (typeE₈RootLattice.isEven_realModel_iff _).mpr isEven_typeE₈RootLattice

theorem isUnimodular_e8 : IsUnimodular e8 :=
  (typeE₈RootLattice.isUnimodular_realModel_iff _).mpr isUnimodular_typeE₈RootLattice

theorem finrank_e8Space : finrank ℝ E8Space = 8 := by
  simp [RealModelSpace.finrank_eq, finrank_carrier]

/-- **The Jacobi theta function of E₈**: `θ_{E₈}(τ, z) = ∑_{ℓ ∈ E₈} e(q(ℓ)τ + ⟨ℓ, z⟩)`, with
`z ∈ E₈ ⊗ ℂ`. -/
noncomputable def e8Theta (z : E8Space × E8Space) (τ : ℍ) : ℂ := jtheta e8 0 z τ

/-- At `z = 0`, `θ_{E₈}(τ, 0) = E₄(τ)` (TauCeti's `thetaSeries_realModel_typeE₈RootLattice`). -/
theorem e8Theta_zero (τ : ℍ) : e8Theta 0 τ = ModularForm.E₄ τ := by
  rw [e8Theta, jtheta_zero, thetaCoset_zero, thetaSeries_realModel_typeE₈RootLattice]

/-- **`θ_{E₈}` under `S`, weight `4` and index `E₈`**: `θ(−1/τ, z/τ) = τ⁴ e(q(z)/τ) θ(τ, z)`. -/
theorem e8Theta_S (z : E8Space × E8Space) (τ : ℍ) :
    e8Theta (csmul (τ : ℂ)⁻¹ z) (ModularGroup.S • τ) =
      (τ : ℂ) ^ 4 * cexp (2 * π * I * (cq z / τ)) * e8Theta z τ := by
  rw [e8Theta, e8Theta, jtheta_S_smul_of_isUnimodular isUnimodular_e8, finrank_e8Space,
    show ((8 : ℕ) : ℂ) / 2 = ((4 : ℕ) : ℂ) by norm_num, cpow_natCast, mul_pow,
    show (-I : ℂ) ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, I_sq]; norm_num,
    one_mul]

/-- **`θ_{E₈}` under `T`**: `θ(τ + 1, z) = θ(τ, z)`. -/
theorem e8Theta_T (z : E8Space × E8Space) (τ : ℍ) :
    e8Theta z (ModularGroup.T • τ) = e8Theta z τ :=
  jtheta_T_of_isEven isEven_e8 z τ

/-- **The elliptic law of `θ_{E₈}`**: for `l, n ∈ E₈`,
`θ(τ, z + lτ + n) = e(−q(l)τ − ⟨l, z⟩) θ(τ, z)`. -/
theorem e8Theta_elliptic {l n : E8Space} (hl : l ∈ e8) (hn : n ∈ e8)
    (z : E8Space × E8Space) (τ : ℍ) :
    e8Theta (z + csmul τ (l, 0) + (n, 0)) τ =
      cexp (-(π * I * (‖l‖ ^ 2 : ℝ) * τ + 2 * π * I * cinner l z)) * e8Theta z τ :=
  jtheta_elliptic isEven_e8.isIntegral (zero_mem _) hl hn z τ

/-- **E₈ has vectors of norm `2`** (its roots): `r_{E₈}(2) = 240 σ₃(1) = 240`
(TauCeti's `ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_eight`). -/
theorem exists_root_e8 : ∃ α ∈ e8, ‖α‖ ^ 2 = 2 := by
  have h := isEven_e8.representationNumber_two_mul_of_finrank_eq_eight isUnimodular_e8
    finrank_e8Space (m := 1) one_ne_zero
  have hne : (shell e8 (2 * ((1 : ℕ) : ℝ))).ncard ≠ 0 := by
    rw [← ZLattice.representationNumber, h]
    simp
  obtain ⟨α, hα, hn⟩ := Set.nonempty_of_ncard_ne_zero hne
  exact ⟨α, hα, by simpa using hn⟩

/-- **The restriction of `θ_{E₈}` to the complex line `ℂα`**, as a function of `(τ, w) ∈ ℂ × ℂ`
(zero off the upper half-plane): `φ_α(τ, w) = θ_{E₈}(τ, wα)`. -/
noncomputable def e8Line (α : E8Space) (τ w : ℂ) : ℂ :=
  if hτ : 0 < τ.im then e8Theta (csmul w (α, 0)) ⟨τ, hτ⟩ else 0

theorem e8Line_of_im_pos (α : E8Space) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    e8Line α τ w = e8Theta (csmul w (α, 0)) ⟨τ, hτ⟩ := by
  simp [e8Line, hτ]

/-- On the upper half-plane, `φ_α(τ, w) = ϑ_{E₈}(τ; w, α)` (`Siegel.jacobiThetaL`). -/
theorem e8Line_eq_jacobiThetaL (α : E8Space) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    e8Line α τ w = Siegel.jacobiThetaL e8 τ w α := by
  rw [e8Line_of_im_pos α hτ, e8Theta, jtheta_csmul_real]

open Metaplectic RankOnePlus in
/-- **The `S`-law on the line through a vector of norm `2m`**: weight `4`, index `m`,
`φ_α(−1/τ, w/τ) = τ⁴ e(m w²/τ) φ_α(τ, w)`. -/
theorem e8Line_S (α : E8Space) {m : ℤ} (hm : ‖α‖ ^ 2 = 2 * m) {τ : ℂ} (hτ : 0 < τ.im)
    (w : ℂ) :
    e8Line α (-1 / τ) (w / τ) = τ ^ (4 : ℤ) * cexp (2 * π * I * m * (w ^ 2 / τ)) *
      e8Line α τ w := by
  set τ' : ℍ := ⟨τ, hτ⟩
  have hS : (-1 / τ) = ((ModularGroup.S • τ' : ℍ) : ℂ) := by
    rw [coe_S_smul]
    ring
  have e : (τ' : ℂ) = τ := rfl
  rw [hS, e8Line_of_im_pos α (ModularGroup.S • τ').im_pos, e8Line_of_im_pos α hτ,
    show w / τ = (τ' : ℂ)⁻¹ * w by rw [div_eq_inv_mul], ← csmul_csmul,
    e8Theta_S, cq_csmul_real, hm, e, zpow_ofNat,
    show 2 * π * I * (w ^ 2 * (((2 * m / 2 : ℝ)) : ℂ) / τ) = 2 * π * I * m * (w ^ 2 / τ) by
      push_cast; ring]

open Metaplectic RankOnePlus in
/-- **The `T`-law on the line**: `φ_α(τ + 1, w) = φ_α(τ, w)`. -/
theorem e8Line_T (α : E8Space) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    e8Line α (τ + 1) w = e8Line α τ w := by
  set τ' : ℍ := ⟨τ, hτ⟩
  have hT : τ + 1 = ((ModularGroup.T • τ' : ℍ) : ℂ) := by rw [coe_T_smul]
  rw [hT, e8Line_of_im_pos α (ModularGroup.T • τ').im_pos, e8Line_of_im_pos α hτ]
  exact e8Theta_T _ τ'

/-- **The elliptic law on the line through `α ∈ E₈` of norm `2m`**:
`φ_α(τ, w + lτ + n) = e(−m(l²τ + 2lw)) φ_α(τ, w)` for `l, n ∈ ℤ`. -/
theorem e8Line_elliptic {α : E8Space} (hα : α ∈ e8) {m : ℤ} (hm : ‖α‖ ^ 2 = 2 * m) (l n : ℤ)
    (τ w : ℂ) :
    e8Line α τ (w + l * τ + n) =
      cexp (-(2 * π * I * m * ((l : ℂ) ^ 2 * τ + 2 * l * w))) * e8Line α τ w := by
  by_cases hτ : 0 < τ.im
  · rw [e8Line_of_im_pos α hτ, e8Line_of_im_pos α hτ, ← csmul_real_add_tau_mul]
    refine (e8Theta_elliptic (zsmul_mem hα l) (zsmul_mem hα n) (csmul w (α, 0)) ⟨τ, hτ⟩).trans ?_
    rw [cinner_csmul, cinner_real, ← Int.cast_smul_eq_zsmul ℝ, _root_.norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq, hm]
    refine congrArg (fun t ↦ cexp t * _) ?_
    push_cast
    ring
  · simp [e8Line, hτ]

open TauTrack.Siegel in
/-- **The full Jacobi law of weight `4` and index `m` on the line through `α`**: for every
`(p q; r s) ∈ SL(2, ℤ)`,
`φ_α((pτ + q)/(rτ + s), w/(rτ + s)) = (rτ + s)⁴ e(m r w²/(rτ + s)) φ_α(τ, w)`
(the corpus's `modular_of_S_T`). -/
theorem e8Line_modular (α : E8Space) {m : ℤ} (hm : ‖α‖ ^ 2 = 2 * m) :
    ∀ p q r s : ℤ, p * s - q * r = 1 → ∀ τ : ℂ, 0 < τ.im → ∀ w : ℂ,
      e8Line α ((p * τ + q) / (r * τ + s)) (w / (r * τ + s)) =
        ((r : ℂ) * τ + s) ^ (4 : ℤ) * cexp (2 * π * I * m * (r * w ^ 2 / (r * τ + s))) *
          e8Line α τ w :=
  modular_of_S_T (fun _ hτ w ↦ e8Line_S α hm hτ w) (fun _ hτ w ↦ e8Line_T α hτ w)

/-- **The `E₈` root line is a Jacobi form** of weight 4 and index `m = ‖α‖²/2` in the corpus sense
(`Siegel.JacobiForm`): holomorphic, `SL₂(ℤ)`-modular, elliptic, with an `(n, r)` expansion
supported on `r² ≤ 4nm`. Classically, for a root (`m = 1`) this is `E_{4,1}` (Eichler–Zagier)
`[memory]`. -/
noncomputable def e8LineJacobi {α : E8Space} (hα : α ∈ e8) {m : ℤ} (hm : ‖α‖ ^ 2 = 2 * m) :
    Siegel.JacobiForm 4 m where
  toFun := e8Line α
  holo p hp := by
    refine (differentiableAt_jacobiThetaL e8 α hp).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_im.comp continuous_fst).isOpen_preimage (Set.Ioi (0 : ℝ))
      isOpen_Ioi).mem_nhds hp] with q hq
    exact e8Line_eq_jacobiThetaL α (show 0 < q.1.im from hq) q.2
  modular := e8Line_modular α hm
  elliptic := e8Line_elliptic hα hm
  expansion := ⟨fun n r ↦ lineCoef e8 α n r,
    fun n r h ↦ sq_le_of_lineCoef_ne_zero isEven_e8 hα hm (by simpa using h),
    fun τ hτ w ↦ by
      rw [e8Line_eq_jacobiThetaL α hτ]
      exact hasSum_jacobiThetaL_line isEven_e8 hα hτ w⟩

/-- **For a root the counts depend only on `4n − r²`**: `#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}` is
`c₀(4n − r²)` with `c₀ = Siegel.indexOneC c`, by the corpus's index-one theory
(`Siegel.jc_indexOneC`, from the elliptic law and the uniqueness of coefficients) applied to
`e8LineJacobi`. -/
theorem lineCoef_e8_root {α : E8Space} (hα : α ∈ e8) (h2 : ‖α‖ ^ 2 = 2) (n r : ℤ) :
    Siegel.jc (Siegel.indexOneC fun n r ↦ (lineCoef e8 α n r : ℂ)) n r = lineCoef e8 α n r :=
  Siegel.jc_indexOneC (e8LineJacobi hα (m := 1) (by rw [h2]; norm_num))
    (fun τ hτ w ↦ by
      show HasSum _ (e8Line α τ w)
      rw [e8Line_eq_jacobiThetaL α hτ]
      exact hasSum_jacobiThetaL_line isEven_e8 hα hτ w) n r

end E8

end TauTrack.Braiding.LatticeJacobi
