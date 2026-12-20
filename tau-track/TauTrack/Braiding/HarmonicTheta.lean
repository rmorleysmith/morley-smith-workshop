module

public import TauTrack.Braiding.Metaplectic
public import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
public import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.SqrtTwoCubic
import all TauCeti.NumberTheory.Modular.Generators

/-!
# Harmonic theta series in every rank (S76 §1j)

A *harmonic theta series* weights the terms of a coset theta series by a harmonic polynomial:
`θ_{γ+L,P}(τ) = ∑_{ℓ ∈ L} P(γ + ℓ) e^{πiτ‖γ+ℓ‖²}`. For `P` harmonic and homogeneous of degree
`k`, the theta vector of an even lattice of rank `n` weighted by `P` is a vector-valued modular
form of weight `n/2 + k` for `Mp₂(ℤ)`, with the same Weil representation as the unweighted one
(`TauTrack.Braiding.Metaplectic`); for `k > 0` the origin has weight `P(0) = 0`. On `ℤ³` they
measure how lattice points sit on the spheres `‖x‖² = n`: the degree-`4` cubic harmonic gives the
first anisotropy mode of the cube.

The harmonic polynomials used are powers `λ(x)^k` of complex linear forms
`λ(x) = ⟪x, u⟫ + i ⟪x, v⟫` with `u + iv` isotropic (`⟪u, u⟫ = ⟪v, v⟫`, `⟪u, v⟫ = 0`), and their
linear combinations, which span the harmonic homogeneous polynomials (classical); the theorems
here are stated for such combinations.

* **Hecke's identity for isotropic powers** (`fourier_powGauss`): in every dimension `d`,
  `𝓕(λ^k e^{−b‖x‖²})(ξ) = (−πi λ(ξ)/b)^k · 𝓕(e^{−b‖x‖²})(ξ)`. The proof is one line of
  calculus iterated: along `u + iv` the derivative of `λ` is `λ(u) + iλ(v) = 0`, so
  `(∂_u + i∂_v)(λ^k G) = −2b λ^{k+1} G`, and `∂_u + i∂_v` is multiplication by `2πi λ(ξ)` on the
  Fourier side. TauCeti has degree one in every dimension
  (`TauCeti.fourier_inner_mul_cexp_neg_mul_norm_sq`) and every degree on `ℂ`
  (`TauCeti.fourier_pow_mul_cexp_neg_mul_norm_sq`, by the conjugate Wirtinger derivative); an
  isotropic power is the planar monomial `z^k` placed in any dimension.
* **Inversion** (`thetaCosetH_S_smul`): `θ_{γ+L,λ^k}(−1/τ) = (covol L)⁻¹ (−iτ)^{n/2} (−τ)^k
  ∑_{m ∈ L^∨} e(⟪γ, m⟫) λ(m)^k e^{πiτ‖m‖²}`.
* **The harmonic theta vector** (`thetaVecH`): for an even lattice, the classes `a ∈ L^∨ ⧸ L`
  give `Θ_{L,λ^k}(τ) = (θ_{a,λ^k}(τ))_a`. Its `T`-law is the Weil `T` (`thetaVecH_one_vadd`), and
  its `S`-law is `Θ(−1/τ) = (−iτ)^{n/2} τ^k S Θ(τ)` with the Weil `S` (`thetaVecH_S_smul`): the
  sign `(−1)^k` of the inversion cancels against `θ_{−a,λ^k} = (−1)^k θ_{a,λ^k}`.
* **`Mp₂(ℤ)` in weight `n/2 + k`** (`thetaVecH_mslash`, `sum_thetaVecH_mslash`): `Θ_{L,λ^k}` and
  every combination of isotropic powers of one degree `k` are invariant under the metaplectic
  slash action of weight `(n + 2k)/2` with the Weil representation `ρ_L`, in every rank `n`.
* **The cube** (`cubeThetaVecP4_mslash`, `cubeThetaVecP4_zero_int`): for `√2 ℤ³` and the cubic
  harmonic `P₄ = x₁⁴ + x₂⁴ + x₃⁴ − (3/5)‖x‖⁴ = (1/10) ∑_{a<b} ((x_a + ix_b)⁴ + (x_a − ix_b)⁴)`,
  the `P₄`-weighted theta vector is a vector-valued modular form of weight `11/2` for `Mp₂(ℤ)`
  with the Weil representation of three semions, and its `0`-component is
  `4 ∑_{k ∈ ℤ³} P₄(k) q^{‖k‖²}`.
-/

@[expose] public section

open Complex MeasureTheory Module
open scoped FourierTransform LineDeriv Real RealInnerProductSpace SchwartzMap UpperHalfPlane

namespace TauTrack.Braiding.HarmonicTheta

open TauTrack.Braiding.WeilOwn

/-! ### Hecke's identity for isotropic powers -/

section Hecke

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The complex linear form `λ(x) = ⟪x, u⟫ + i ⟪x, v⟫`. -/
noncomputable def cform (u v : V) : V →L[ℝ] ℂ :=
  ofRealCLM.comp (innerSL ℝ u) + I • ofRealCLM.comp (innerSL ℝ v)

theorem cform_apply (u v x : V) : cform u v x = (⟪x, u⟫ : ℂ) + I * ⟪x, v⟫ := by
  simp [cform, real_inner_comm]

theorem cform_neg (u v x : V) : cform u v (-x) = -cform u v x := map_neg _ _

/-- `u + iv` is isotropic: `⟪u, u⟫ = ⟪v, v⟫` and `⟪u, v⟫ = 0`. -/
def IsIsotropic (u v : V) : Prop := ⟪u, u⟫ = ⟪v, v⟫ ∧ ⟪u, v⟫ = 0

theorem IsIsotropic.cform_add {u v : V} (h : IsIsotropic u v) :
    cform u v u + I * cform u v v = 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [cform_apply, cform_apply, real_inner_comm u v, h2, h1]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem hasTemperateGrowth_cform_pow (u v : V) (k : ℕ) :
    (fun x ↦ cform u v x ^ k).HasTemperateGrowth :=
  (cform u v).hasTemperateGrowth.pow k

variable {b : ℂ} (hb : 0 < b.re)

/-- `λ(x)^k e^{−b‖x‖²}` as a Schwartz function. -/
noncomputable def powGauss (u v : V) (k : ℕ) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x ↦ cform u v x ^ k) (SchwartzMap.gaussian hb)

theorem powGauss_apply (u v : V) (k : ℕ) (x : V) :
    powGauss hb u v k x = cform u v x ^ k * cexp (-b * ‖x‖ ^ 2) := by
  rw [powGauss, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cform_pow u v k),
    SchwartzMap.gaussian_apply, smul_eq_mul]

theorem powGauss_zero (u v : V) : powGauss hb u v 0 = SchwartzMap.gaussian hb := by
  ext x
  rw [powGauss_apply, pow_zero, one_mul, SchwartzMap.gaussian_apply]

theorem fderiv_powGauss (u v : V) (k : ℕ) (x w : V) :
    fderiv ℝ (powGauss hb u v k : V → ℂ) x w =
      cform u v x ^ k * (-2 * b * ⟪x, w⟫ * cexp (-b * ‖x‖ ^ 2)) +
        cexp (-b * ‖x‖ ^ 2) * (k * cform u v x ^ (k - 1) * cform u v w) := by
  have hfun : (powGauss hb u v k : V → ℂ) =
      (fun y ↦ cform u v y ^ k) * fun y ↦ cexp (-b * ‖y‖ ^ 2) :=
    funext (powGauss_apply hb u v k)
  have h1 : HasFDerivAt (fun y ↦ cform u v y ^ k) ((k • cform u v x ^ (k - 1)) • cform u v) x :=
    (cform u v).hasFDerivAt.pow k
  have h2 : DifferentiableAt ℝ (fun y : V ↦ cexp (-b * ‖y‖ ^ 2)) x := by
    have := (SchwartzMap.gaussian (V := V) hb).differentiableAt (x := x)
    rwa [SchwartzMap.coe_gaussian] at this
  rw [hfun, fderiv_mul h1.differentiableAt h2, h1.fderiv, add_apply, smul_apply, smul_apply,
    smul_apply, TauCeti.fderiv_cexp_neg_mul_norm_sq, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]

/-- **The isotropic derivative**: `(∂_u + i ∂_v)(λ^k G) = −2b λ^{k+1} G`, because the derivative
of `λ` along `u + iv` is `λ(u) + iλ(v) = 0`. -/
theorem lineDeriv_powGauss {u v : V} (h : IsIsotropic u v) (k : ℕ) :
    ∂_{u} (powGauss hb u v k) + I • ∂_{v} (powGauss hb u v k) =
      (-2 * b) • powGauss hb u v (k + 1) := by
  ext x
  simp only [add_apply, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_powGauss,
    powGauss_apply, smul_eq_mul]
  have hx : (⟪x, u⟫ : ℂ) + I * ⟪x, v⟫ = cform u v x := (cform_apply u v x).symm
  linear_combination (k * cform u v x ^ (k - 1) * cexp (-b * ‖x‖ ^ 2)) * h.cform_add +
    (cform u v x ^ k * (-2 * b) * cexp (-b * ‖x‖ ^ 2)) * hx

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- One step of Hecke's identity: `𝓕(λ^{k+1} G)(ξ) = (−πi λ(ξ)/b) 𝓕(λ^k G)(ξ)`. -/
theorem fourier_powGauss_succ {u v : V} (h : IsIsotropic u v) (k : ℕ) (ξ : V) :
    𝓕 (powGauss hb u v (k + 1) : V → ℂ) ξ =
      -(π * I) * cform u v ξ / b * 𝓕 (powGauss hb u v k : V → ℂ) ξ := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hF := congrArg (fun f : 𝓢(V, ℂ) ↦ 𝓕 f ξ) (lineDeriv_powGauss hb h k)
  simp only [FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply, smul_apply,
    SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul, SchwartzMap.fourier_coe] at hF
  have h2b : -2 * b ≠ 0 := mul_ne_zero (by norm_num) hb0
  apply mul_left_cancel₀ h2b
  rw [← hF, cform_apply]
  field_simp

/-- **Hecke's identity for isotropic powers**, in every dimension:
`𝓕(λ^k e^{−b‖x‖²})(ξ) = (−πi λ(ξ)/b)^k 𝓕(e^{−b‖x‖²})(ξ)`. -/
theorem fourier_powGauss {u v : V} (h : IsIsotropic u v) (k : ℕ) (ξ : V) :
    𝓕 (powGauss hb u v k : V → ℂ) ξ =
      (-(π * I) * cform u v ξ / b) ^ k * 𝓕 (SchwartzMap.gaussian hb : V → ℂ) ξ := by
  induction k with
  | zero => rw [powGauss_zero, pow_zero, one_mul]
  | succ k ih => rw [fourier_powGauss_succ hb h, ih, pow_succ]; ring

end Hecke

/-! ### Harmonic coset theta series and their inversion -/

section Theta

open ZLattice
open TauTrack.Braiding.Metaplectic (coe_S_smul arg_neg_I_mul_ne_pi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E)

/-- **The harmonic coset theta series** `θ_{γ+L,λ^k}(τ) = ∑_{ℓ ∈ L} λ(γ+ℓ)^k e^{πiτ‖γ+ℓ‖²}`. -/
noncomputable def thetaCosetH (u v : E) (k : ℕ) (γ : E) (τ : ℍ) : ℂ :=
  ∑' ℓ : L, cform u v (γ + ℓ) ^ k * cexp (π * I * (‖γ + (ℓ : E)‖ ^ 2 : ℝ) * τ)

omit [FiniteDimensional ℝ E] in
theorem thetaCosetH_pow_zero (u v γ : E) : thetaCosetH L u v 0 γ = thetaCoset L γ := by
  funext τ
  simp [thetaCosetH, thetaCoset_apply]

variable [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
theorem summable_thetaCosetH_term (u v : E) (k : ℕ) (γ : E) (τ : ℍ) :
    Summable fun ℓ : L ↦ cform u v (γ + ℓ) ^ k * cexp (π * I * (‖γ + (ℓ : E)‖ ^ 2 : ℝ) * τ) := by
  have hb : 0 < (-(π * I * (τ : ℂ))).re := by simpa using mul_pos Real.pi_pos τ.im_pos
  refine (ZLattice.summable_norm_poisson_left L (powGauss hb u v k) γ).of_norm.congr fun ℓ ↦ ?_
  rw [powGauss_apply]
  congr 2
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **Inversion of harmonic theta series in every rank**: with `n = dim E`,
`θ_{γ+L,λ^k}(−1/τ) = (covol L)⁻¹ (−iτ)^{n/2} (−τ)^k ∑_{m ∈ L^∨} e(⟪γ, m⟫) λ(m)^k e^{πiτ‖m‖²}`. -/
theorem thetaCosetH_S_smul {u v : E} (h : IsIsotropic u v) (k : ℕ) (γ : E) (τ : ℍ) :
    thetaCosetH L u v k γ (ModularGroup.S • τ) = (covolume L : ℂ)⁻¹ *
      ((-I * τ) ^ ((finrank ℝ E : ℂ) / 2) * (-(τ : ℂ)) ^ k) *
      ∑' m : dual L, cexp (2 * π * I * ⟪γ, (m : E)⟫) *
        (cform u v m ^ k * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ)) := by
  generalize hσ : ModularGroup.S • τ = σ
  have hστ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by rw [← hσ, coe_S_smul]
  have hb : 0 < (-(π * I * (σ : ℂ))).re := by simpa using mul_pos Real.pi_pos σ.im_pos
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hg0 : (SchwartzMap.gaussian hb : E → ℂ) =
      fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * σ) := by
    ext x
    rw [SchwartzMap.gaussian_apply]
    push_cast
    ring_nf
  have hg (x : E) :
      powGauss hb u v k x = cform u v x ^ k * cexp (π * I * (‖x‖ ^ 2 : ℝ) * σ) := by
    rw [powGauss_apply]
    push_cast
    ring_nf
  have hG (m : E) : 𝓕 (SchwartzMap.gaussian hb : E → ℂ) m =
      (-I * τ) ^ ((finrank ℝ E : ℂ) / 2) * cexp (π * I * (‖m‖ ^ 2 : ℝ) * τ) := by
    have hdiv : (σ : ℂ) / I = (-I * τ)⁻¹ := by
      rw [hστ, div_I, mul_inv, inv_neg, inv_I]
      ring
    have hinv : -1 / (σ : ℂ) = τ := by rw [hστ]; field_simp
    rw [hg0, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul σ.im_pos, hdiv,
      inv_cpow _ _ (arg_neg_I_mul_ne_pi τ), neg_div, cpow_neg, inv_inv, hinv]
  have hc (m : E) : -(π * I) * cform u v m / -(π * I * (σ : ℂ)) = -(τ : ℂ) * cform u v m := by
    rw [hστ]
    field_simp
  calc thetaCosetH L u v k γ σ = ∑' ℓ : L, powGauss hb u v k (γ + ℓ) := by
        rw [thetaCosetH]
        exact tsum_congr fun ℓ ↦ (hg _).symm
    _ = (covolume L : ℂ)⁻¹ * ∑' m : dual L, 𝓕 (powGauss hb u v k : E → ℂ) m *
          cexp (2 * π * I * ⟪γ, (m : E)⟫) := by
        rw [SchwartzMap.tsum_eq_tsum_dual_fourier]
    _ = _ := by
        conv_rhs => rw [mul_assoc, ← tsum_mul_left]
        congr 1
        refine tsum_congr fun m ↦ ?_
        rw [fourier_powGauss hb h, hG, hc, mul_pow]
        ring

end Theta

/-! ### Classes of the discriminant group and the harmonic theta vector -/

section Vector

open TauCeti ZLattice
open TauTrack.Braiding.Metaplectic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E}

theorem thetaCosetH_add_mem (u v : E) (k : ℕ) (γ : E) {ℓ₀ : E} (h : ℓ₀ ∈ L) :
    thetaCosetH L u v k (γ + ℓ₀) = thetaCosetH L u v k γ := by
  funext τ
  rw [thetaCosetH, thetaCosetH]
  conv_rhs => rw [← (Equiv.addLeft (⟨ℓ₀, h⟩ : L)).tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  simp only [Equiv.coe_addLeft, Submodule.coe_add, add_assoc]

theorem thetaCosetH_eq_of_sub_mem (u v : E) (k : ℕ) {γ δ : E} (h : γ - δ ∈ L) :
    thetaCosetH L u v k γ = thetaCosetH L u v k δ := by
  rw [← thetaCosetH_add_mem u v k δ h, add_sub_cancel]

/-- `θ_{−γ+L,λ^k} = (−1)^k θ_{γ+L,λ^k}`: `λ` is odd. -/
theorem thetaCosetH_neg (u v : E) (k : ℕ) (γ : E) (τ : ℍ) :
    thetaCosetH L u v k (-γ) τ = (-1) ^ k * thetaCosetH L u v k γ τ := by
  rw [thetaCosetH, thetaCosetH, ← (Equiv.neg L).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  simp only [Equiv.neg_apply, Submodule.coe_neg]
  rw [show -γ + -(ℓ : E) = -(γ + ℓ) by abel, cform_neg, norm_neg, neg_pow]
  ring

omit [InnerProductSpace ℝ E] in
/-- The fibres of `L' → L' ⧸ M` are translates of `M`. -/
theorem tsum_fiber_eq {L' M : Submodule ℤ E} (hML : M ≤ L') (g : E → ℂ)
    (y : L' ⧸ M.submoduleOf L') :
    ∑' b : (Submodule.Quotient.mk ⁻¹' {y} : Set L'), g ((b : L') : E) =
      ∑' w : M, g (((Quotient.out y : L') : E) + w) := by
  let f := (M.submoduleOf L').mkQ.toAddMonoidHom
  have hker (x : L') : x ∈ M.submoduleOf L' ↔ x ∈ f.ker := by simp [f]
  have hset : f ⁻¹' {f (Quotient.out y)} = Submodule.Quotient.mk ⁻¹' {y} := by ext; simp [f]
  let e : M ≃ (Submodule.Quotient.mk ⁻¹' {y} : Set L') :=
    ((Submodule.submoduleOfEquivOfLe hML).toEquiv.symm.trans (Equiv.subtypeEquivRight hker)).trans
      ((f.fiberEquivKer (Quotient.out y)).symm.trans (Set.equivOfEq hset))
  have he (w : M) : ((e w : L') : E) = ((Quotient.out y : L') : E) + w := by
    have hv : (((Submodule.submoduleOfEquivOfLe hML).symm w : L') : E) = w := rfl
    simp [e, AddMonoidHom.fiberEquivKer_symm_apply, hv]
  rw [← e.tsum_eq]
  exact tsum_congr fun w => by rw [he]

variable [FiniteDimensional ℝ E]

variable (L) in
/-- The harmonic theta series `θ_{δ,λ^k}` of a class `δ ∈ L^∨ ⧸ L`. -/
noncomputable def thetaClassH (u v : E) (k : ℕ) (δ : DiscriminantGroup L) : ℍ → ℂ :=
  Quotient.liftOn' δ (fun x : dual L => thetaCosetH L u v k (x : E)) fun x y h =>
    thetaCosetH_eq_of_sub_mem u v k ((discriminantGroup_mk_eq_mk_iff x y).mp (Quotient.sound' h))

omit [FiniteDimensional ℝ E] in
@[simp]
theorem thetaClassH_mk (u v : E) (k : ℕ) (x : dual L) :
    thetaClassH L u v k (Submodule.Quotient.mk x) = thetaCosetH L u v k (x : E) :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem thetaClassH_neg (u v : E) (k : ℕ) (δ : DiscriminantGroup L) (τ : ℍ) :
    thetaClassH L u v k (-δ) τ = (-1) ^ k * thetaClassH L u v k δ τ := by
  induction δ using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_neg, thetaClassH_mk, thetaClassH_mk, Submodule.coe_neg,
      thetaCosetH_neg]

omit [FiniteDimensional ℝ E] in
/-- **The `T`-law**: for an even lattice and `γ ∈ L^∨`, `θ_{γ+L,λ^k}(τ + 1) = e(‖γ‖²/2) θ(τ)`. -/
theorem thetaCosetH_one_vadd (hL : IsEven L) {γ : E} (hγ : γ ∈ dual L) (u v : E) (k : ℕ)
    (τ : ℍ) : thetaCosetH L u v k γ ((1 : ℝ) +ᵥ τ) =
      cexp (π * I * (‖γ‖ ^ 2 : ℝ)) * thetaCosetH L u v k γ τ := by
  rw [thetaCosetH, thetaCosetH, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  obtain ⟨m, hm⟩ := hL.exists_norm_add_sq_sub_norm_sq_eq hγ ℓ.property
  have hn : ‖γ + (ℓ : E)‖ ^ 2 = ‖γ‖ ^ 2 + 2 * m := by linarith
  have h2 : π * I * ((‖γ‖ ^ 2 + 2 * m : ℝ) : ℂ) * ((1 : ℂ) + τ) =
      π * I * ((‖γ‖ ^ 2 : ℝ) : ℂ) + π * I * ((‖γ‖ ^ 2 + 2 * m : ℝ) : ℂ) * τ +
        m * (2 * π * I) := by
    push_cast
    ring
  rw [hn, UpperHalfPlane.coe_vadd, ofReal_one, h2, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ring

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem thetaClassH_one_vadd (hL : IsEven L) (u v : E) (k : ℕ) (δ : DiscriminantGroup L)
    (τ : ℍ) : thetaClassH L u v k δ ((1 : ℝ) +ᵥ τ) =
      hL.discriminantQuadraticChar δ * thetaClassH L u v k δ τ := by
  induction δ using Submodule.Quotient.induction_on with
  | H x =>
    rw [thetaClassH_mk, thetaCosetH_one_vadd hL x.property, hL.discriminantQuadraticChar_mk]

theorem summable_cform_pow_thetaTerm (u v : E) (k : ℕ) (τ : ℍ) :
    Summable fun m : dual L ↦ ‖cform u v m ^ k * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ)‖ := by
  have hb : 0 < (-(π * I * (τ : ℂ))).re := by simpa using mul_pos Real.pi_pos τ.im_pos
  refine (ZLattice.summable_norm_poisson_left (dual L) (powGauss hb u v k) 0).congr fun m ↦ ?_
  rw [zero_add, powGauss_apply]
  congr 3
  push_cast
  ring

/-- Splitting the weighted dual sum into classes:
`∑_{m ∈ L^∨} e(⟪γ, m⟫) λ(m)^k e^{πiτ‖m‖²} = ∑_δ e(b(γ, δ)) θ_{δ,λ^k}(τ)`. -/
theorem tsum_pairing_mul_thetaTermH (hL : IsIntegral L) [Fintype (DiscriminantGroup L)]
    (u v : E) (k : ℕ) (γ : dual L) (τ : ℍ) :
    (∑' m : dual L, cexp (2 * π * I * (⟪(γ : E), (m : E)⟫ : ℝ)) *
      (cform u v m ^ k * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ))) =
    ∑ δ : DiscriminantGroup L,
      hL.discriminantPairingChar (Submodule.Quotient.mk γ) δ * thetaClassH L u v k δ τ := by
  let f : dual L → DiscriminantGroup L := Submodule.Quotient.mk
  let F := fun m : dual L ↦ hL.discriminantPairingChar (Submodule.Quotient.mk γ) (f m) *
    (cform u v m ^ k * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ))
  have hF (m : dual L) : cexp (2 * π * I * (⟪(γ : E), (m : E)⟫ : ℝ)) *
      (cform u v m ^ k * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ)) = F m := by
    simp only [F, f, IsIntegral.discriminantPairingChar_mk_mk]
  have hsum : Summable F := by
    refine Summable.of_norm ((summable_cform_pow_thetaTerm u v k τ).congr fun m ↦ ?_)
    simp only [F, norm_mul, hL.norm_discriminantPairingChar, one_mul]
  have hfiber (δ : DiscriminantGroup L) :
      ∑' m : (f ⁻¹' {δ} : Set (dual L)), F m =
        hL.discriminantPairingChar (Submodule.Quotient.mk γ) δ * thetaClassH L u v k δ τ := by
    have hchar (m : (f ⁻¹' {δ} : Set (dual L))) :
        hL.discriminantPairingChar (Submodule.Quotient.mk γ) (f m) =
          hL.discriminantPairingChar (Submodule.Quotient.mk γ) δ :=
      congrArg (hL.discriminantPairingChar _) m.property
    simp_rw [F, hchar]
    rw [tsum_mul_left]
    congr 1
    rw [tsum_fiber_eq (isIntegral_iff_le_dual.mp hL)
      (fun x ↦ cform u v x ^ k * cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) δ]
    conv_rhs => rw [← Submodule.Quotient.mk_out δ]
    rfl
  have h := hsum.hasSum.tsum_fiberwise f
  rw [funext hfiber] at h
  rw [tsum_congr hF]
  simpa only [tsum_fintype] using h.tsum_eq.symm

/-- **The harmonic theta vector** `Θ_{L,λ^k}(τ) = (θ_{a,λ^k}(τ))_{a ∈ A_L}`. -/
noncomputable def thetaVecH (hL : IsEven L) (u v : E) (k : ℕ) (τ : ℍ) : latticeModule hL → ℂ :=
  fun a ↦ thetaClassH L u v k ((latticeEquiv hL).symm a) τ

theorem thetaVecH_neg (hL : IsEven L) (u v : E) (k : ℕ) (τ : ℍ) (a : latticeModule hL) :
    thetaVecH hL u v k τ (-a) = (-1) ^ k * thetaVecH hL u v k τ a := by
  rw [thetaVecH, thetaVecH, map_neg, thetaClassH_neg]

/-- **The `T`-law of the harmonic theta vector is the Weil `T`.** -/
theorem thetaVecH_one_vadd (hL : IsEven L) (u v : E) (k : ℕ) (τ : ℍ) :
    thetaVecH hL u v k ((1 : ℝ) +ᵥ τ) = weilT (latticeModule hL) (thetaVecH hL u v k τ) := by
  funext a
  rw [thetaVecH, thetaClassH_one_vadd hL, WeilOwn.weilT_apply,
    discriminantQuadraticChar_eq, AddEquiv.apply_symm_apply]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- **The `S`-law of the harmonic theta vector**: `Θ_{L,λ^k}(−1/τ) = (−iτ)^{n/2} τ^k S Θ_{L,λ^k}(τ)`
with the Weil `S` of `L`, for every `k`. The sign `(−1)^k` of the inversion is cancelled by
`θ_{−a} = (−1)^k θ_a`. -/
theorem thetaVecH_S_smul (hL : IsEven L) [Fintype (DiscriminantGroup L)] {u v : E}
    (h : IsIsotropic u v) (k : ℕ) (τ : ℍ) :
    thetaVecH hL u v k (ModularGroup.S • τ) =
      ((-I * τ) ^ ((finrank ℝ E : ℂ) / 2) * (τ : ℂ) ^ k) •
        weilS (latticeModule hL) (thetaVecH hL u v k τ) := by
  classical
  have : Fintype (latticeModule hL) := Fintype.ofEquiv _ (latticeEquiv hL).toEquiv
  funext a
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hL).symm a)
  have hsum : ∑ δ : DiscriminantGroup L,
      hL.isIntegral.discriminantPairingChar (Submodule.Quotient.mk x) δ *
        thetaClassH L u v k δ τ =
      (-1) ^ k * ∑ b : latticeModule hL,
        expCircle (-(latticeModule hL).toFiniteBilinearModule.pairing a b) *
          thetaVecH hL u v k τ b := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv ((latticeEquiv hL).toEquiv.trans (Equiv.neg _)) _ _ fun δ ↦ ?_
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Equiv.neg_apply]
    rw [thetaVecH_neg, thetaVecH, AddEquiv.symm_apply_apply, discriminantPairingChar_eq, hx,
      AddEquiv.apply_symm_apply, FiniteBilinearModule.pairing_neg_right, neg_neg]
    have hs : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [show ∀ c t : ℂ, c * t = (-1) ^ k * (c * ((-1) ^ k * t)) from fun c t ↦ by
      linear_combination (-(c * t)) * hs]
  rw [thetaVecH, ← hx, thetaClassH_mk, thetaCosetH_S_smul L h,
    tsum_pairing_mul_thetaTermH hL.isIntegral, hsum,
    hL.isIntegral.covolume_eq_sqrt_card_discriminantGroup, Pi.smul_apply,
    WeilOwn.weilS_def, LinearMap.smul_apply, Pi.smul_apply,
    WeilOwn.weilFourier_apply_eq_sum, smul_eq_mul, smul_eq_mul,
    natCard_latticeModule, neg_pow (τ : ℂ)]
  ring_nf
  rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **The harmonic theta vector under `s`**: `Θ_{L,λ^k}(−1/τ) = (√τ)^{n+2k} ρ_L(s) Θ_{L,λ^k}(τ)`,
with the same `ρ_L(s) = e(−n/8) S` as for `k = 0`. -/
theorem thetaVecH_S_smul_mp (hL : IsEven L) [Fintype (DiscriminantGroup L)] {u v : E}
    (h : IsIsotropic u v) (k : ℕ) (τ : ℍ) :
    thetaVecH hL u v k (ModularGroup.S • τ) =
      halfPow τ ^ (finrank ℝ E + 2 * k) • weilSMp (latticeModule hL) (thetaVecH hL u v k τ) := by
  rw [thetaVecH_S_smul hL h, neg_I_mul_cpow, weilSMp, phase_latticeModule, LinearMap.smul_apply,
    smul_smul, ← Complex.exp_neg, pow_add, pow_mul, halfPow_sq]
  congr 1
  rw [show ∀ z : ℂ, 2 * π * I * (-z / 8) = -(2 * π * I * (z / 8)) from fun z ↦ by ring]
  ring

open TauCeti.ModularGroup in
open UpperHalfPlane (modular_T_smul coe_vadd) in
/-- **The harmonic theta vector under `r`**: `Θ_{L,λ^k}(Rτ) = (√(τ + 1))^{n+2k} ρ_L(r) Θ(τ)`. -/
theorem thetaVecH_R_smul (hL : IsEven L) [Fintype (DiscriminantGroup L)] {u v : E}
    (h : IsIsotropic u v) (k : ℕ) (τ : ℍ) :
    thetaVecH hL u v k (R • τ) = halfPow ((τ : ℂ) + 1) ^ (finrank ℝ E + 2 * k) •
      (weilSMp (latticeModule hL) * weilT (latticeModule hL)) (thetaVecH hL u v k τ) := by
  rw [R, mul_smul, thetaVecH_S_smul_mp hL h, modular_T_smul, thetaVecH_one_vadd, coe_vadd,
    mul_apply_eq_comp]
  push_cast
  rw [add_comm]

/-- **Harmonic theta vectors are vector-valued modular forms of weight `n/2 + k` for `Mp₂(ℤ)`**,
with the Weil representation of the discriminant module of `L`, for an even lattice `L` of any
rank `n` and an isotropic power `λ^k`, `λ = ⟪·, u + iv⟫`. -/
theorem thetaVecH_mslash (hL : IsEven L) [Fintype (DiscriminantGroup L)] {u v : E}
    (h : IsIsotropic u v) (k : ℕ) (g : Mp2Z) :
    mslash (finrank ℝ E + 2 * k)
      (weilRep (latticeModule hL) (isNondegenerate_latticeModule hL)) g
      (thetaVecH hL u v k) = thetaVecH hL u v k := by
  set A := latticeModule hL
  set hA := isNondegenerate_latticeModule hL
  refine mslash_eq_self _ _ ?_ ?_ g
  · funext τ
    simp only [slashS, slashGen, LinearMap.coe_mk, AddHom.coe_mk, thetaVecH_S_smul_mp hL h,
      map_smul, smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (halfPow_ne_zero τ.im_pos)), one_smul,
      ← weilRep_s A hA, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]
  · funext τ
    simp only [slashR, slashGen, LinearMap.coe_mk, AddHom.coe_mk, thetaVecH_R_smul hL h,
      map_smul, smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (halfPow_ne_zero (im_add_one_pos τ))), one_smul,
      ← weilRep_r A hA, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]

/-- **Every finite combination of isotropic powers of degree `k`** (by a classical fact, every
harmonic polynomial of degree `k` is one) gives a vector-valued modular form of weight `n/2 + k`
for `Mp₂(ℤ)` with the Weil representation of `L`. -/
theorem sum_thetaVecH_mslash (hL : IsEven L) [Fintype (DiscriminantGroup L)] {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (u v : ι → E) (h : ∀ i ∈ s, IsIsotropic (u i) (v i)) (k : ℕ)
    (g : Mp2Z) :
    mslash (finrank ℝ E + 2 * k)
      (weilRep (latticeModule hL) (isNondegenerate_latticeModule hL)) g
      (∑ i ∈ s, c i • thetaVecH hL (u i) (v i) k) = ∑ i ∈ s, c i • thetaVecH hL (u i) (v i) k := by
  simp only [mslash, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  exact thetaVecH_mslash hL (h i hi) k g

end Vector

/-! ### The cube: `√2 ℤ³` and the cubic harmonic of degree four -/

section Cube

open TauCeti ZLattice Submodule
open TauTrack.Braiding.Metaplectic
open scoped Pointwise

/-- The scalar `√2` is nonzero (for the lattice instances of `√2 ℤ³`). -/
local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

/-- `√2 ℤ³` in Euclidean `ℝ³`: the even lattice whose theta series is `θ(2τ)³ = ∑ r₃(n) qⁿ`. -/
noncomputable abbrev cubeLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  √2 • span ℤ (Set.range (EuclideanSpace.basisFun (Fin 3) ℝ))

theorem isEven_cubeLattice : IsEven cubeLattice :=
  isEven_sqrt_two_smul_span_orthonormalBasis _

noncomputable instance : Fintype (DiscriminantGroup cubeLattice) :=
  have := isEven_cubeLattice.isIntegral.finite_discriminantGroup
  Fintype.ofFinite _

/-- **The cubic harmonic of degree four**, `P₄(x) = x₁⁴ + x₂⁴ + x₃⁴ − (3/5)‖x‖⁴`: the first
harmonic polynomial invariant under the symmetries of the cube. -/
noncomputable def cubeP4 (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i, (x i : ℂ) ^ 4 - 3 / 5 * ((‖x‖ ^ 2 : ℝ) : ℂ) ^ 2

/-- The three coordinate pairs `a < b`. -/
def cubePair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- `u` of the isotropic pair `(e_a, ±e_b)`. -/
noncomputable def cubeU (q : Fin 3 × Bool) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (cubePair q.1).1 1

/-- `v` of the isotropic pair `(e_a, ±e_b)`. -/
noncomputable def cubeV (q : Fin 3 × Bool) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (cubePair q.1).2 (if q.2 then 1 else -1)

theorem isIsotropic_cube (q : Fin 3 × Bool) : IsIsotropic (cubeU q) (cubeV q) := by
  obtain ⟨p, σ⟩ := q
  fin_cases p <;> cases σ <;>
    simp [IsIsotropic, cubeU, cubeV, cubePair, EuclideanSpace.inner_single_right]

theorem cform_cube (q : Fin 3 × Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    cform (cubeU q) (cubeV q) x =
      (x (cubePair q.1).1 : ℂ) + I * ((if q.2 then 1 else -1) * x (cubePair q.1).2) := by
  rw [cform_apply, cubeU, cubeV, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  split_ifs <;> simp

theorem add_I_pow_four_add (a b : ℂ) :
    (a + I * (1 * b)) ^ 4 + (a + I * (-1 * b)) ^ 4 = 2 * (a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) := by
  linear_combination (12 * a ^ 2 * b ^ 2 + 2 * b ^ 4 * (I ^ 2 - 1)) * I_sq

/-- **`P₄` is a combination of isotropic fourth powers**:
`10 P₄ = ∑_{a<b} ((x_a + i x_b)⁴ + (x_a − i x_b)⁴)`. -/
theorem cubeP4_eq_sum (x : EuclideanSpace ℝ (Fin 3)) :
    cubeP4 x = ∑ q : Fin 3 × Bool, (1 / 10 : ℂ) * cform (cubeU q) (cubeV q) x ^ 4 := by
  simp only [cform_cube, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, cubePair,
    ite_true, Bool.false_eq_true, ite_false]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ← mul_add, add_I_pow_four_add, cubeP4, Fin.sum_univ_three]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- **The `P₄`-weighted theta vector of `√2 ℤ³`**. -/
noncomputable def cubeThetaVecP4 : ℍ → latticeModule isEven_cubeLattice → ℂ :=
  ∑ q : Fin 3 × Bool, (1 / 10 : ℂ) • thetaVecH isEven_cubeLattice (cubeU q) (cubeV q) 4

/-- **The `P₄`-weighted theta vector of `√2 ℤ³` is a vector-valued modular form of weight `11/2`
for `Mp₂(ℤ)`**, with the Weil representation of three semions: weight `3/2` from `ℤ³` and `4`
from the harmonic. -/
theorem cubeThetaVecP4_mslash (g : Mp2Z) :
    mslash 11 (weilRep (latticeModule isEven_cubeLattice)
      (isNondegenerate_latticeModule isEven_cubeLattice)) g cubeThetaVecP4 = cubeThetaVecP4 := by
  have h := sum_thetaVecH_mslash isEven_cubeLattice Finset.univ (fun _ ↦ (1 / 10 : ℂ))
    cubeU cubeV (fun q _ ↦ isIsotropic_cube q) 4 g
  rwa [finrank_euclideanSpace_fin] at h

/-- **The `0`-component is the `P₄`-weighted lattice sum**:
`Θ_{P₄}(τ)(0) = ∑_{ℓ ∈ √2 ℤ³} P₄(ℓ) e^{πiτ‖ℓ‖²}`. -/
theorem cubeThetaVecP4_zero (τ : ℍ) :
    cubeThetaVecP4 τ 0 =
      ∑' ℓ : cubeLattice,
        cubeP4 ℓ * cexp (π * I * (‖(ℓ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 : ℝ) * τ) := by
  have h0 (q : Fin 3 × Bool) :
      thetaVecH isEven_cubeLattice (cubeU q) (cubeV q) 4 τ 0 =
        thetaCosetH cubeLattice (cubeU q) (cubeV q) 4 0 τ := by
    rw [thetaVecH, map_zero, ← Submodule.Quotient.mk_zero, thetaClassH_mk, ZeroMemClass.coe_zero]
  simp only [cubeThetaVecP4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, thetaCosetH,
    zero_add]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun q _ ↦ ?_]
  · refine tsum_congr fun ℓ ↦ ?_
    rw [cubeP4_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  · simpa [zero_add] using
      (summable_thetaCosetH_term cubeLattice (cubeU q) (cubeV q) 4 0 τ).mul_left (1 / 10 : ℂ)

/-- The point `√2 k` of `√2 ℤ³`. -/
noncomputable def cubeVec (k : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  √2 • ∑ i, k i • EuclideanSpace.basisFun (Fin 3) ℝ i

theorem cubeVec_apply (k : Fin 3 → ℤ) (j : Fin 3) : cubeVec k j = √2 * k j := by
  simp [cubeVec, Pi.single_apply]

theorem cubeVec_mem (k : Fin 3 → ℤ) : cubeVec k ∈ cubeLattice :=
  smul_mem_pointwise_smul _ _ _ (sum_mem fun i _ ↦ zsmul_mem (subset_span (Set.mem_range_self i)) _)

/-- `ℤ³ ≃ √2 ℤ³`, `k ↦ √2 k`. -/
noncomputable def cubeEquiv : (Fin 3 → ℤ) ≃ cubeLattice :=
  Equiv.ofBijective (fun k ↦ ⟨cubeVec k, cubeVec_mem k⟩) ⟨fun k k' h ↦ funext fun j ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) (Subtype.ext_iff.mp h)
      simpa [cubeVec_apply, Real.sqrt_ne_zero'] using this,
    fun x ↦ by
      obtain ⟨ℓ, hℓ⟩ := x
      obtain ⟨m, hm, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hℓ
      obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hm
      exact ⟨c, rfl⟩⟩

theorem norm_sq_cubeVec (k : Fin 3 → ℤ) : ‖cubeVec k‖ ^ 2 = 2 * ∑ i, (k i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, cubeVec_apply, mul_pow, Real.sq_sqrt zero_le_two]

/-- **The `0`-component on `ℤ³`**: `Θ_{P₄}(τ)(0) = 4 ∑_{k ∈ ℤ³} P₄(k) q^{‖k‖²}`, `q = e^{2πiτ}`.
Grouped by `n = ‖k‖²`, its coefficients are `4 b(n)` with `b(n) = ∑_{‖k‖² = n} P₄(k)`, the first
anisotropy mode of the `T³` heat trace. -/
theorem cubeThetaVecP4_zero_int (τ : ℍ) :
    cubeThetaVecP4 τ 0 = 4 * ∑' k : Fin 3 → ℤ,
      (∑ i, (k i : ℂ) ^ 4 - 3 / 5 * (∑ i, (k i : ℂ) ^ 2) ^ 2) *
        cexp (2 * π * I * ((∑ i, k i ^ 2 : ℤ) : ℂ) * τ) := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [cubeThetaVecP4_zero, ← cubeEquiv.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  change cubeP4 (cubeVec k) * cexp (π * I * (‖cubeVec k‖ ^ 2 : ℝ) * τ) = _
  rw [cubeP4, norm_sq_cubeVec]
  simp only [cubeVec_apply, Fin.sum_univ_three]
  push_cast
  simp only [show ∀ X : ℂ, (π : ℂ) * I * (2 * X) * τ = 2 * π * I * X * τ from fun X ↦ by ring]
  linear_combination (((√2 : ℝ) : ℂ) ^ 2 + 2) * ((k 0 : ℂ) ^ 4 + (k 1 : ℂ) ^ 4 + (k 2 : ℂ) ^ 4) *
    cexp (2 * π * I * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * τ) * hs

end Cube

end TauTrack.Braiding.HarmonicTheta
