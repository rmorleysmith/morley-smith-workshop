module

public import TauTrack.ShimuraKohnen.LiftWitness
public import TauTrack.S75.TwistFricke
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
public import Mathlib.Analysis.MellinTransform
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.Analysis.BoxIntegral.Basic
import all Mathlib.Analysis.MellinTransform
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.L1
import all Mathlib.MeasureTheory.VectorMeasure.Integral
import all Mathlib.NumberTheory.Cyclotomic.Basic
import all Mathlib.NumberTheory.DirichletCharacter.Basic
import all Mathlib.NumberTheory.ModularForms.Basic
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.Probability.Kernel.Disintegration.CDFToKernel
import all Mathlib.RingTheory.PowerSeries.Basic
import all TauCeti.Algebra.Module.Primitive.Basic
import all TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.Fricke.Normalized
import all TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import all TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.Twist.Basic
import all TauTrack.S54.Gauss32
import all TauTrack.S75.TwistFricke
import all TauTrack.ShimuraKohnen.LiftCusp
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.LValue
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint

/-!
# Twists of level-one forms by quadratic characters: Fricke sign, functional equation, central value

For a level-one cusp form `f` of weight `k` and a primitive quadratic character `ψ` mod `r`, the
twist `f ⊗ ψ = Σ ψ(n)aₙqⁿ` is a cusp form on `Γ₁(r²)`, an eigenform of the Fricke involution,
and its central `L`-value is a rapidly convergent series.

* **`levelOne_translate_fricke`**: the Atkin–Li matrix identity at level one: for `L = r²` and
  `r ∣ uv + 1`, `f(u/r + W_L z) = (rz)^k f(v/r + z)`. `birchOne`, `birchOne_fricke`: Birch's
  sum `Σ_u ψ̄(u) f(z + u/r)` under `W_{r²}`.
* **`twistOne`**, `coeff_twistOne`: `f ⊗ ψ ∈ S_k(Γ₁(r²))`, `aₙ(f ⊗ ψ) = ψ(n)aₙ`.
  **`normalizedFricke_twistOne`**: `W_{r²}(f ⊗ ψ) = ψ(−1)·(f ⊗ ψ)` (Tau Ceti's normalisation),
  from `ψ(−u⁻¹) = ψ(−1)ψ(u)`. **`twistOne_functional_equation`**:
  `Λ_{r²}(k − s) = i^k ψ(−1) Λ_{r²}(s)`.
* `Gint n y = ∫₁^∞ tⁿe^{−yt} dt` (`= y^{−n−1}Γ(n + 1, y)`), `axisN`, **`axisN_inv_of_fricke`**,
  **`frickeCompletedL_center_eq_tsum`**: for `k = 2n + 2` and a Fricke eigenform of root number
  `w`, `Λ_N(n + 1) = (1 + w) Σ_j a_j Gint_n(2πj/√N)` (Mellin split at `t = 1`, termwise
  integration); **`L_center_eq`**.
* For a fundamental discriminant `D` and weight `2n + 2` with `(−1)^{n+1} sign D = 1`
  (Kohnen–Zagier's range): **`twistOne_chiD_functional_equation`** (root number `+1`) and
  **`L_twistOne_chiD_center`**:
  `L(f ⊗ χ_D, n + 1) = 2(2π/|D|)^{n+1}/n! · Σ_j χ_D(j) a_j Gint_n(2πj/|D|)`.
* **The witness** `deltaE6 = ΔE₆ = −Φ(h)/4096`: **`differentiable_L_deltaE6_chiNeg4`** (entire),
  **`hasSum_L_deltaE6_chiNeg4`** (`Σ χ₋₄(n)τ₁₈(n)n^{−s}` for `Re s > 10`),
  **`functional_equation_deltaE6_chiNeg4`** (`Λ₁₆(18 − s) = Λ₁₆(s)`) and
  **`L_deltaE6_chiNeg4_nine`**: `L(ΔE₆ ⊗ χ₋₄, 9) = 2(π/2)⁹/8! · Σ_j χ₋₄(j)τ₁₈(j)Gint₈(πj/2)`,
  which `scripts/numerics/shk_kz_constant.py` evaluates as `1.70645614932961651650`, agreeing
  with the round-9 Mellin split to `10^{−31}`.

**Links reached.** The corpus's twist and Fricke helpers (`S75.TwistFricke`) with Tau Ceti's
completed `L`-function of a Fricke eigenform reach, for every level-one form: the Fricke
eigenvalue of a quadratic twist (Atkin–Li), root number `+1` exactly in Kohnen–Zagier's range,
and the central value as the rapidly convergent series used in practice (Cremona, Dokchitser);
at `λ = 9`, `D = −4` the series is the `L(f, D, λ)` of `shk_kohnen_zagier.py`.

Sources: Atkin–Li, *Invent. Math.* 48 (1978); Shimura, *Introduction to the Arithmetic Theory of
Automorphic Functions* (1971), §3.6; Kohnen–Zagier, *Invent. Math.* 64 (1981); Dokchitser,
*Experiment. Math.* 13 (2004) `[memory]`. No named inputs. No novelty is claimed.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.S75.TwistFricke (coe_frickeGL_smul sum_mulChar_eq_sum_units iota iotaEquiv
  two_mul_iota_add_one apply_mul_self_of_isQuadratic)

/-! ## The Atkin–Li matrix identity at level one -/

section Fricke

variable {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ))

/-- **The matrix identity at level one**: if `r ∣ uv + 1`, then
`f(u/r − 1/(r²z)) = (rz)^k f(z + v/r)`, from `γ = (u, −a; r, −v) ∈ SL(2, ℤ)`, `uv + 1 = ra`. -/
theorem levelOne_translate_fricke {r L : ℕ} [NeZero r] [NeZero L] (hL : L = r ^ 2) {u v : ℤ}
    (huv : (r : ℤ) ∣ u * v + 1) (z : ℍ) :
    f (((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) = ((r : ℂ) * z) ^ k * f (((v : ℝ) / r) +ᵥ z) := by
  obtain ⟨a, ha⟩ := huv
  set y : ℍ := ((v : ℝ) / r) +ᵥ z with hy
  let γ : SL(2, ℤ) := ⟨!![u, -a; (r : ℤ), -v], by
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  have hmem : mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hyc : (y : ℂ) = v / r + z := by rw [hy, coe_vadd]; push_cast; ring
  have e : ∀ i j, ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((!![u, -a; (r : ℤ), -v] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := fun i j ↦ by
    rw [mapGL_coe_matrix]
    rfl
  have hden : denom (mapGL ℝ γ) y = r * z := by
    rw [UpperHalfPlane.denom, e, e]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc]
    push_cast
    field_simp
    ring
  have hpt : ((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z) = mapGL ℝ γ • y := by
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_frickeGL_smul, UpperHalfPlane.coe_smul_of_det_pos (by simp),
      UpperHalfPlane.num, UpperHalfPlane.denom, e, e, e, e]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc, hL]
    push_cast
    have haC : ((u : ℂ) * v + 1) = r * a := by exact_mod_cast ha
    field_simp
    linear_combination (-(r : ℂ) * z) * haC
  rw [hpt, SlashInvariantForm.slash_action_eqn'' f hmem, hden, zpow_natCast]

end Fricke

/-! ## The Birch sum of a level-one form -/

section Birch

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- For a quadratic `ψ`: `ψ(−u⁻¹) = ψ(−1) ψ(u)`. -/
theorem apply_iota_one_of_isQuadratic {χ : MulChar (ZMod r) ℂ} (hχ : χ.IsQuadratic)
    (u : (ZMod r)ˣ) : χ (iota 1 u) = χ (-1) * χ u := by
  set x : (ZMod r)ˣ := -u with hx
  have hxv : (x : ZMod r) = -1 * u := by rw [hx, Units.val_neg]; ring
  have hinv : iota 1 u = x⁻¹ := by rw [iota, one_mul, hx, inv_neg]
  have h1 : χ (iota 1 u) * χ x = 1 := by
    rw [hinv, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 := apply_mul_self_of_isQuadratic hχ x
  have h3 : χ (iota 1 u) = χ x := by
    calc χ (iota 1 u) = χ (iota 1 u) * (χ x * χ x) := by rw [h2, mul_one]
      _ = χ x := by rw [← mul_assoc, h1, one_mul]
  rw [h3, hxv, map_mul]

/-- **The Birch sum** `H_ψ(τ) = Σ_{a mod r} ψ(a) f(τ + a/r)` of a function on `ℍ`. -/
noncomputable def birchOne (ψ : DirichletCharacter ℂ r) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∑ a : ZMod r, ψ a * f (((a.val : ℝ) / r) +ᵥ τ)

/-- **`W_{r²}` on the Birch sum of a level-one form**: for a quadratic `ψ` modulo `r`,
`H_ψ(−1/(r²z)) = ψ(−1) (rz)^k H_ψ(z)`. -/
theorem birchOne_fricke {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) {ψ : DirichletCharacter ℂ r}
    (hψ : ψ.IsQuadratic) {L : ℕ} [NeZero L] (hL : L = r ^ 2) (z : ℍ) :
    birchOne ψ f (frickeGL ℝ L • z) = ψ (-1) * ((r : ℂ) * z) ^ k * birchOne ψ f z := by
  unfold birchOne
  rw [sum_mulChar_eq_sum_units ψ (fun a ↦ f (((a.val : ℝ) / r) +ᵥ (frickeGL ℝ L • z))),
    sum_mulChar_eq_sum_units ψ (fun a ↦ f (((a.val : ℝ) / r) +ᵥ z))]
  have key : ∀ u : (ZMod r)ˣ,
      ψ u * f ((((u : ZMod r).val : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) =
        ψ (-1) * ((r : ℂ) * z) ^ k *
          (ψ (iota 1 u) * f ((((iota 1 u : ZMod r).val : ℝ) / r) +ᵥ z)) := by
    intro u
    have hdvd : (r : ℤ) ∣ ((u : ZMod r).val : ℤ) * ((iota 1 u : ZMod r).val : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have h := two_mul_iota_add_one (1 : (ZMod r)ˣ) u
      rwa [Units.val_one, one_mul] at h
    have h := levelOne_translate_fricke f hL hdvd z
    simp only [Int.cast_natCast] at h
    rw [h, apply_iota_one_of_isQuadratic hψ]
    have hsq : ψ (-1) * ψ (-1) = 1 := by
      have := apply_mul_self_of_isQuadratic hψ (-1)
      rwa [Units.val_neg, Units.val_one] at this
    linear_combination (-((r : ℂ) * z) ^ k * ψ u *
      f ((((iota 1 u : ZMod r).val : ℝ) / r) +ᵥ z)) * hsq
  have hsum : ∑ u : (ZMod r)ˣ, ψ (iota 1 u) * f ((((iota 1 u : ZMod r).val : ℝ) / r) +ᵥ z) =
      ∑ u : (ZMod r)ˣ, ψ u * f ((((u : ZMod r).val : ℝ) / r) +ᵥ z) :=
    Fintype.sum_equiv (iotaEquiv 1) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl fun u _ ↦ key u, ← Finset.mul_sum, hsum]

end Birch

/-! ## The twist `f ⊗ ψ` on `Γ₁(r²)` and its Fricke eigenvalue `ψ(−1)` -/

section Twist

variable {r : ℕ} [NeZero r] {k : ℕ}

instance neZero_sq : NeZero (r ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne r)⟩

omit [NeZero r] in
theorem one_mul_dvd_sq : 1 * r ∣ r ^ 2 := ⟨r, by ring⟩

omit [NeZero r] in
theorem mul_self_dvd_sq : r * r ∣ r ^ 2 := ⟨1, by ring⟩

/-- **The twist `f ⊗ ψ = Σ ψ(n) aₙ qⁿ`** of a level-one cusp form, on `Γ₁(r²)` (Tau Ceti's
`CuspForm.twist`, through `cuspFormGamma1OneEquiv`). -/
noncomputable def twistOne (ψ : DirichletCharacter ℂ r) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    CuspForm ((Gamma1 (r ^ 2)).map (mapGL ℝ)) (k : ℤ) :=
  CuspForm.twist (ψ : ZMod r → ℂ) one_mul_dvd_sq mul_self_dvd_sq
    ((cuspFormGamma1OneEquiv (k : ℤ)).symm f)

theorem coeff_twistOne (ψ : DirichletCharacter ℂ r) (f : CuspForm 𝒮ℒ (k : ℤ)) (n : ℕ) :
    (qExpansion 1 (twistOne ψ f)).coeff n = ψ n * (qExpansion 1 f).coeff n := by
  rw [twistOne, CuspForm.qExpansion_twist_coeff]
  rfl

/-- For primitive quadratic `ψ`, the twist is a multiple of the Birch sum:
`f ⊗ ψ = r⁻¹ g(ψ) ψ(−1) H_ψ` (Mathlib's `𝓕ψ = g(ψ) ψ⁻¹(−·)`). -/
theorem twistOne_apply {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (f : CuspForm 𝒮ℒ (k : ℤ)) (τ : ℍ) :
    twistOne ψ f τ = (r : ℂ)⁻¹ * gaussSum ψ ZMod.stdAddChar * ψ (-1) * birchOne ψ f τ := by
  rw [twistOne, CuspForm.twist_apply, birchOne, Finset.mul_sum, Finset.mul_sum,
    CuspForm.coe_cuspFormGamma1OneEquiv_symm_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hprim.fourierTransform_eq_inv_mul_gaussSum, hψ.inv, neg_eq_neg_one_mul, map_mul]
  ring

/-- **`(f ⊗ ψ)(−1/(r²z)) = ψ(−1)(rz)^k (f ⊗ ψ)(z)`.** -/
theorem twistOne_fricke_apply {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive)
    (hψ : ψ.IsQuadratic) (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    twistOne ψ f (frickeGL ℝ (r ^ 2) • z) = ψ (-1) * ((r : ℂ) * z) ^ k * twistOne ψ f z := by
  rw [twistOne_apply hprim hψ, twistOne_apply hprim hψ, birchOne_fricke f hψ rfl]
  ring

/-- **The Fricke eigenvalue of a twist of level one**: `W_{r²}(f ⊗ ψ) = ψ(−1) · (f ⊗ ψ)` for a
primitive quadratic `ψ` modulo `r` (Atkin–Li at `N = 1`). -/
theorem normalizedFricke_twistOne {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive)
    (hψ : ψ.IsQuadratic) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    normalizedFrickeOperatorCusp (k : ℤ) (twistOne ψ f) = ψ (-1) • twistOne ψ f := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ (r ^ 2)).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ (r ^ 2)) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ (r ^ 2)) z = ((r ^ 2 : ℕ) : ℂ) * z := by
    simp [denom]
  have hsq : Real.sqrt ((r ^ 2 : ℕ) : ℝ) = r := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg r)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [Pi.smul_apply, atkinLehnerNormalizer_def, hsq, FunLike.coe_smul, Pi.smul_apply,
    ModularForm.slash_apply, twistOne_fricke_apply hprim hψ, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [zpow_sub₀ hr0, zpow_sub₀ (pow_ne_zero 2 hr0)]
  simp only [zpow_neg, zpow_natCast, zpow_ofNat]
  field_simp
  ring

/-- **The functional equation of `L(f ⊗ ψ, s)`**, root number `i^k ψ(−1)`:
`Λ_{r²}(k − s) = i^k ψ(−1) Λ_{r²}(s)`, `Λ_{r²}(s) = r^s (2π)^{−s} Γ(s) L(f ⊗ ψ, s)`. -/
theorem twistOne_functional_equation {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive)
    (hψ : ψ.IsQuadratic) (f : CuspForm 𝒮ℒ (k : ℤ)) (s : ℂ) :
    CuspForm.frickeCompletedL (twistOne ψ f) ((r ^ 2).toPNat (NeZero.pos _)) ((k : ℂ) - s) =
      I ^ (k : ℤ) * ψ (-1) *
        CuspForm.frickeCompletedL (twistOne ψ f) ((r ^ 2).toPNat (NeZero.pos _)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    (twistOne ψ f) (normalizedFricke_twistOne hprim hψ f) s
  rw [show (((k : ℤ) : ℂ)) = (k : ℂ) by norm_num] at h
  exact h

end Twist

/-! ## The central value of a Fricke eigenform as a rapidly convergent series -/

section Central

open MeasureTheory Set Filter Topology Asymptotics
open scoped Real

theorem sqrt_natCast_pos (N : ℕ) [NeZero N] : 0 < Real.sqrt N :=
  Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)

/-- `x_N = 2π/√N`: on `τ = it/√N` the `j`-th power of `q` is `e^{−j x_N t}`. -/
noncomputable def xN (N : ℕ) : ℝ := 2 * π / Real.sqrt N

theorem xN_pos (N : ℕ) [NeZero N] : 0 < xN N := div_pos (by positivity) (sqrt_natCast_pos N)

theorem tendsto_div_sqrtN_atTop (N : ℕ) [NeZero N] :
    Tendsto (fun t : ℝ ↦ t / Real.sqrt N) atTop atTop :=
  tendsto_id.atTop_div_const (sqrt_natCast_pos N)

theorem tendsto_div_sqrtN_nhdsGT (N : ℕ) [NeZero N] :
    Tendsto (fun t : ℝ ↦ t / Real.sqrt N) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_id.div_const (Real.sqrt N)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht (sqrt_natCast_pos N)

/-- Rescaling `t ↦ t/√N` does not change `O(t^a)`. -/
theorem rpow_div_sqrtN_isBigO (N : ℕ) [NeZero N] (l : Filter ℝ) (hl : ∀ᶠ t in l, 0 < t)
    (a : ℝ) : (fun t : ℝ ↦ (t / Real.sqrt N) ^ a) =O[l] (· ^ a) := by
  refine ((isBigO_refl (· ^ a) l).const_mul_left ((Real.sqrt N) ^ a)⁻¹).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hl] with t ht
  rw [Real.div_rpow ht.le (sqrt_natCast_pos N).le, div_eq_inv_mul]

/-- `G_n(y) = ∫₁^∞ tⁿ e^{−yt} dt`, the incomplete Gamma function `y^{−n−1} Γ(n + 1, y)`. -/
noncomputable def Gint (n : ℕ) (y : ℝ) : ℝ := ∫ t in Ioi (1 : ℝ), t ^ n * Real.exp (-(y * t))

theorem integrableOn_pow_mul_exp (n : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(y * t))) (Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := y)
    (by have := n.cast_nonneg (α := ℝ); linarith) one_pos hy
  refine (h.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

theorem Gint_nonneg (n : ℕ) (y : ℝ) : 0 ≤ Gint n y :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (pow_nonneg (zero_lt_one.trans ht).le n) (Real.exp_pos _).le

/-- `G_n(jx) ≤ e^x G_n(x) e^{−jx}` for `j ≥ 1`: the terms decay geometrically. -/
theorem Gint_mul_le (n : ℕ) {x : ℝ} (hx : 0 < x) {j : ℝ} (hj : 1 ≤ j) :
    Gint n (j * x) ≤ Real.exp x * Gint n x * Real.exp (-(x * j)) := by
  have hR : Real.exp x * Gint n x * Real.exp (-(x * j)) = ∫ t in Ioi (1 : ℝ),
      t ^ n * Real.exp (-(x * t)) * (Real.exp x * Real.exp (-(x * j))) := by
    rw [integral_mul_const, Gint]
    ring
  rw [hR, Gint]
  refine setIntegral_mono_on (integrableOn_pow_mul_exp n (by positivity))
    ((integrableOn_pow_mul_exp n hx).mul_const _) measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : 1 ≤ t := le_of_lt ht
  have hpow : 0 ≤ t ^ n := pow_nonneg (zero_le_one.trans ht1) n
  have hexp :
      Real.exp (-(j * x * t)) ≤ Real.exp (-(x * j)) * (Real.exp x * Real.exp (-(x * t))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (mul_nonneg hx.le (sub_nonneg.2 hj)) (sub_nonneg.2 ht1)]
  calc t ^ n * Real.exp (-(j * x * t))
      ≤ t ^ n * (Real.exp (-(x * j)) * (Real.exp x * Real.exp (-(x * t)))) :=
        mul_le_mul_of_nonneg_left hexp hpow
    _ = t ^ n * Real.exp (-(x * t)) * (Real.exp x * Real.exp (-(x * j))) := by ring

variable {N : ℕ} [NeZero N] {k : ℤ} (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)

/-- `φ_F(t) = F(it/√N)` (`0` for `t ≤ 0`), whose Mellin transform is `Λ_N(s, F)`. -/
noncomputable def axisN (t : ℝ) : ℂ := resToImagAxis (⇑F) (t / Real.sqrt N)

theorem frickeCompletedL_eq_mellin_axisN :
    CuspForm.frickeCompletedL F (N.toPNat (NeZero.pos N)) = mellin (axisN F) := by rfl

theorem axisN_eq_of_pos (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    axisN F t = (ModularForm.weakFEPair hk F).f (t / Real.sqrt N) := by
  have ht' : 0 < t / Real.sqrt N := div_pos ht (sqrt_natCast_pos N)
  rw [axisN, resToImagAxis_of_pos _ ht', ModularForm.weakFEPair_f,
    ofComplex_apply_of_im_pos (by simpa using ht')]

theorem continuousOn_axisN : ContinuousOn (axisN F) (Ioi 0) := by
  have hs : ContinuousOn (fun t : ℝ ↦ t / Real.sqrt N) (Ioi 0) := by fun_prop
  have hF : ContinuousOn (resToImagAxis ⇑F) (Ioi 0) := fun _ ht ↦
    (differentiableAt_resToImagAxis_of_mDiffAt (⇑F) ht
      (ModularFormClass.holo F _)).continuousAt.continuousWithinAt
  exact hF.comp hs fun t ht ↦ div_pos ht (sqrt_natCast_pos N)

theorem axisN_isBigO_atTop (hk : 0 < k) (a : ℝ) : axisN F =O[atTop] (· ^ a) := by
  have hP := (CuspForm.isStrongFEPair hk F).hf_top a
  have h1 := hP.comp_tendsto (tendsto_div_sqrtN_atTop N)
  refine (h1.trans (rpow_div_sqrtN_isBigO N atTop (eventually_gt_atTop 0) a)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, axisN_eq_of_pos F hk ht]

theorem axisN_isBigO_nhdsGT (hk : 0 < k) (a : ℝ) : axisN F =O[𝓝[>] 0] (· ^ a) := by
  have hP := (CuspForm.isStrongFEPair hk F).hf_zero a
  have h1 := hP.comp_tendsto (tendsto_div_sqrtN_nhdsGT N)
  refine (h1.trans (rpow_div_sqrtN_isBigO N _ self_mem_nhdsWithin a)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, axisN_eq_of_pos F hk ht]

/-- The Mellin integral of `φ_F` converges at every `s`. -/
theorem mellinConvergent_axisN (hk : 0 < k) (s : ℂ) : MellinConvergent (axisN F) s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    ((continuousOn_axisN F).locallyIntegrableOn measurableSet_Ioi)
    (axisN_isBigO_atTop F hk _) (by linarith) (axisN_isBigO_nhdsGT F hk _) (by linarith)

omit [NeZero N] in
/-- **Folding `(0, 1]` onto `[1, ∞)`**: if `φ_F(1/t) = w t^{2n+2} φ_F(t)`, then
`∫₀¹ tⁿ φ_F(t) dt = w ∫₁^∞ tⁿ φ_F(t) dt`. -/
theorem integral_Ioc_axisN {n : ℕ} {w : ℂ}
    (hinv : ∀ t : ℝ, 0 < t → axisN F t⁻¹ = w * (t : ℂ) ^ (2 * n + 2) * axisN F t) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ n * axisN F t =
      w * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ n * axisN F t := by
  have himg : (fun x : ℝ ↦ x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [Set.image_inv_eq_inv, Set.inv_Ioi₀ one_pos, inv_one]
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
    fun x hx ↦ (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x⁻¹) (Ioi 1) := fun x _ y _ h ↦ inv_injective h
  rw [integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [hinv u hu0, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  simp only [inv_pow]
  field_simp
  ring

/-- **The completed `L`-function at the centre**: if `φ_F(1/t) = w t^{2n+2} φ_F(t)` (weight
`k = 2n + 2`), then `Λ_N(n + 1, F) = (1 + w) ∫₁^∞ tⁿ φ_F(t) dt`. -/
theorem frickeCompletedL_center (hk : 0 < k) {n : ℕ} {w : ℂ}
    (hinv : ∀ t : ℝ, 0 < t → axisN F t⁻¹ = w * (t : ℂ) ^ (2 * n + 2) * axisN F t) :
    CuspForm.frickeCompletedL F (N.toPNat (NeZero.pos N)) ((n : ℂ) + 1) =
      (1 + w) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ n * axisN F t := by
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      (t : ℂ) ^ ((n : ℂ) + 1 - 1) • axisN F t = (t : ℂ) ^ n * axisN F t := fun t _ ↦ by
    rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * axisN F t) (Ioi 0) :=
    (mellinConvergent_axisN F hk ((n : ℂ) + 1)).congr_fun hcongr measurableSet_Ioi
  rw [frickeCompletedL_eq_mellin_axisN, mellin, setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_axisN F hinv]
  ring

theorem qParam_pow_axisN (t : ℝ) (j : ℕ) :
    Function.Periodic.qParam 1 (I * ((t / Real.sqrt N : ℝ) : ℂ)) ^ j =
      ((Real.exp (-(j * xN N * t)) : ℝ) : ℂ) := by
  have hs : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (sqrt_natCast_pos N).ne'
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, Complex.ofReal_exp, xN]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`φ_F(t) = Σ bⱼ e^{−j x_N t}`** for `t > 0`. -/
theorem hasSum_axisN {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ ↦ (qExpansion 1 F).coeff j * ((Real.exp (-(j * xN N * t)) : ℝ) : ℂ))
      (axisN F t) := by
  have ht' : 0 < t / Real.sqrt N := div_pos ht (sqrt_natCast_pos N)
  have h := ModularForm.hasSum_qExpansion (f := F) one_pos (one_mem_strictPeriods_Gamma1_map N)
    ⟨I * ((t / Real.sqrt N : ℝ) : ℂ), by simpa using ht'⟩
  rw [axisN, resToImagAxis_of_pos _ ht']
  convert h using 1
  funext j
  rw [UpperHalfPlane.coe_mk, qParam_pow_axisN t j]

/-- **A Fricke eigenvalue on the axis**: `W_N F = ε F` gives `φ_F(1/t) = i^k ε t^k φ_F(t)`. -/
theorem axisN_inv_of_fricke {ε : ℂ} (hε : normalizedFrickeOperatorCusp k F = ε • F) {t : ℝ}
    (ht : 0 < t) : axisN F t⁻¹ = I ^ k * ε * (t : ℂ) ^ k * axisN F t := by
  have hc := coe_normalizedFrickeOperatorCusp (N := N) k F
  rw [hε, atkinLehnerNormalizer_def] at hc
  have hN : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_natCast_pos N).ne'
  have h1 : ((Real.sqrt N : ℝ) : ℂ) ^ (k - 2) * ((Real.sqrt N : ℝ) : ℂ) ^ (2 - k) = 1 := by
    rw [← zpow_add₀ hN]
    simp
  have hW : (⇑F ∣[k] frickeGL ℝ N) = (((Real.sqrt N : ℝ) : ℂ) ^ (k - 2) * ε) • ⇑F := by
    funext τ
    have h := congrFun hc τ
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h ⊢
    calc (⇑F ∣[k] frickeGL ℝ N) τ
        = (((Real.sqrt N : ℝ) : ℂ) ^ (k - 2) * ((Real.sqrt N : ℝ) : ℂ) ^ (2 - k)) *
            (⇑F ∣[k] frickeGL ℝ N) τ := by rw [h1, one_mul]
      _ = ((Real.sqrt N : ℝ) : ℂ) ^ (k - 2) * (ε * F τ) := by rw [h]; ring
      _ = ((Real.sqrt N : ℝ) : ℂ) ^ (k - 2) * ε * F τ := by ring
  have h := UpperHalfPlane.resToImagAxis_slash_frickeGL (N := N) (k := k) (⇑F) (t := t)
  rw [hW, resToImagAxis_smul, Pi.smul_apply, smul_eq_mul, one_div] at h
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hNk : ((Real.sqrt N : ℝ) : ℂ) ^ (k - 2) ≠ 0 := zpow_ne_zero _ hN
  simp only [axisN]
  rw [zpow_neg, zpow_neg] at h
  generalize resToImagAxis (⇑F) (t⁻¹ / Real.sqrt N) = B at h ⊢
  generalize resToImagAxis (⇑F) (t / Real.sqrt N) = A at h ⊢
  have hIk : I ^ k ≠ 0 := zpow_ne_zero _ I_ne_zero
  have htk : (t : ℂ) ^ k ≠ 0 := zpow_ne_zero _ htc
  field_simp at h
  linear_combination (-1 : ℂ) * h

/-- The `j`-th term `bⱼ tⁿ e^{−j x_N t}` of `tⁿ φ_F(t)`. -/
noncomputable def axisTerm (n j : ℕ) (t : ℝ) : ℂ :=
  (qExpansion 1 F).coeff j * ((t ^ n * Real.exp (-(j * xN N * t)) : ℝ) : ℂ)

omit [NeZero N] in
theorem qExpansion_coeff_zero_cusp : (qExpansion 1 F).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero F one_pos (one_mem_strictPeriods_Gamma1_map N)

theorem pow_mul_axisN_eq_tsum (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ n * axisN F t = ∑' j, axisTerm F n j t := by
  rw [← ((hasSum_axisN F ht).mul_left ((t : ℂ) ^ n)).tsum_eq]
  congr 1
  funext j
  simp only [axisTerm]
  push_cast
  ring

theorem integrable_axisTerm (n j : ℕ) : Integrable (axisTerm F n j) (volume.restrict (Ioi 1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : axisTerm F n 0 = 0 := by
      funext t
      simp [axisTerm, qExpansion_coeff_zero_cusp]
    rw [h0]
    exact integrable_zero _ _ _
  · exact (integrableOn_pow_mul_exp n (mul_pos (Nat.cast_pos.2 hj) (xN_pos N))).ofReal.const_mul _

omit [NeZero N] in
theorem integral_axisTerm (n j : ℕ) :
    ∫ t in Ioi (1 : ℝ), axisTerm F n j t = (qExpansion 1 F).coeff j * (Gint n (j * xN N) : ℂ) := by
  simp only [axisTerm]
  rw [integral_const_mul, integral_complex_ofReal, Gint]

omit [NeZero N] in
theorem integral_norm_axisTerm (n j : ℕ) :
    ∫ t in Ioi (1 : ℝ), ‖axisTerm F n j t‖ = ‖(qExpansion 1 F).coeff j‖ * Gint n (j * xN N) := by
  rw [Gint, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [axisTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (zero_lt_one.trans ht).le n) (Real.exp_pos _).le)]

/-- Hecke's bound `bⱼ = O(j^{k/2})` (Mathlib's `CuspFormClass.qExpansion_isBigO`) makes
`Σ |bⱼ| e^{−xj}` converge. -/
theorem summable_norm_coeff_mul_exp {n : ℕ} (hk : k = 2 * n + 2) {x : ℝ} (hx : 0 < x) :
    Summable fun j : ℕ ↦ ‖(qExpansion 1 F).coeff j‖ * Real.exp (-x * j) := by
  have hB := CuspFormClass.qExpansion_isBigO F
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1] at hB
  have hk' : ((k : ℝ) / 2) = ((n + 1 : ℕ) : ℝ) := by
    rw [hk]
    push_cast
    ring
  rw [hk'] at hB
  simp only [Real.rpow_natCast] at hB
  refine summable_of_isBigO_nat (Real.summable_pow_mul_exp_neg_nat_mul (n + 1) hx) ?_
  exact hB.norm_left.mul (isBigO_refl _ atTop)

theorem summable_integral_norm_axisTerm {n : ℕ} (hk : k = 2 * n + 2) :
    Summable fun j : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖axisTerm F n j t‖ := by
  simp only [integral_norm_axisTerm]
  have hS := (summable_norm_coeff_mul_exp F hk (xN_pos N)).mul_left
    (Real.exp (xN N) * Gint n (xN N))
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (Gint_nonneg _ _))
    (fun j ↦ ?_) hS
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [qExpansion_coeff_zero_cusp]
  · have h := Gint_mul_le n (xN_pos N) (j := (j : ℝ)) (by exact_mod_cast hj)
    calc ‖(qExpansion 1 F).coeff j‖ * Gint n (j * xN N)
        ≤ ‖(qExpansion 1 F).coeff j‖ *
            (Real.exp (xN N) * Gint n (xN N) * Real.exp (-(xN N * j))) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = Real.exp (xN N) * Gint n (xN N) *
            (‖(qExpansion 1 F).coeff j‖ * Real.exp (-xN N * j)) := by
          rw [neg_mul]
          ring

/-- **Term-by-term integration**: `∫₁^∞ tⁿ φ_F(t) dt = Σⱼ bⱼ G_n(j x_N)`. -/
theorem integral_pow_mul_axisN {n : ℕ} (hk : k = 2 * n + 2) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ n * axisN F t =
      ∑' j : ℕ, (qExpansion 1 F).coeff j * (Gint n (j * xN N) : ℂ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ pow_mul_axisN_eq_tsum F n (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm (integrable_axisTerm F n)
      (summable_integral_norm_axisTerm F hk)]
  simp only [integral_axisTerm]

/-- **The central value as a rapidly convergent series.** For a cusp form `F` of weight
`k = 2n + 2` on `Γ₁(N)` with `φ_F(1/t) = w t^k φ_F(t)`,
`Λ_N(n + 1, F) = (1 + w) Σⱼ bⱼ G_n(2πj/√N)`, the terms being `O(j^{n+1} e^{−2πj/√N})`. -/
theorem frickeCompletedL_center_eq_tsum {n : ℕ} (hk : k = 2 * n + 2) {w : ℂ}
    (hinv : ∀ t : ℝ, 0 < t → axisN F t⁻¹ = w * (t : ℂ) ^ (2 * n + 2) * axisN F t) :
    CuspForm.frickeCompletedL F (N.toPNat (NeZero.pos N)) ((n : ℂ) + 1) =
      (1 + w) * ∑' j : ℕ, (qExpansion 1 F).coeff j * (Gint n (j * xN N) : ℂ) := by
  rw [frickeCompletedL_center F (by omega) hinv, integral_pow_mul_axisN F hk]

/-- **`L(F, n + 1) = (2π)^{n+1} / (N^{(n+1)/2} n!) · Λ_N(n + 1, F)`.** -/
theorem L_center_eq (hk0 : 0 < k) (n : ℕ) :
    ModularForm.L hk0 F ((n : ℂ) + 1) =
      (2 * π) ^ (n + 1) / ((N : ℂ) ^ (((n : ℂ) + 1) / 2) * (n.factorial : ℂ)) *
        CuspForm.frickeCompletedL F (N.toPNat (NeZero.pos N)) ((n : ℂ) + 1) := by
  have hs : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNs : (N : ℂ) ^ (((n : ℂ) + 1) / 2) ≠ 0 :=
    fun h ↦ hN ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hG : Complex.Gamma ((n : ℂ) + 1) = n.factorial := Complex.Gamma_nat_eq_factorial n
  have hc : (2 * π : ℂ) ^ (-((n : ℂ) + 1)) = ((2 * π : ℂ) ^ (n + 1))⁻¹ := by
    rw [Complex.cpow_neg, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  rw [ModularForm.L_apply_of_ne_zero hk0 F hs, CuspForm.frickeCompletedL_eq_cpow_mul_Λ F _ hk0,
    show (((N.toPNat (NeZero.pos N) : ℕ+) : ℕ) : ℂ) = (N : ℂ) from rfl, Gammaℂ_def, hG, hc]
  field_simp

end Central

/-! ## Twists by `χ_D` in Kohnen–Zagier's range: root number `+1` and the central series -/

section Discriminant

open TauCeti.Multiquadratic MeasureTheory Set
open scoped Real
open TauTrack.S75.TwistFricke (chiD)

theorem natCast_sq_cpow_half (r n : ℕ) :
    (((r ^ 2 : ℕ) : ℂ)) ^ (((n : ℂ) + 1) / 2) = (r : ℂ) ^ (n + 1) := by
  have h1 : (((r ^ 2 : ℕ)) : ℂ) = (((r : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((n : ℂ) + 1) / 2 = ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast (r : ℝ) 2,
    ← Real.rpow_mul (Nat.cast_nonneg r),
    show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  push_cast
  ring

theorem xN_sq (r : ℕ) : xN (r ^ 2) = 2 * π / r := by
  rw [xN, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg r)]

variable {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]

omit [NeZero D.natAbs] in
theorem chiD_neg_one : chiD hD (-1) = (D.sign : ℂ) := by
  rw [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one]

theorem I_pow_two_mul_add_two (n : ℕ) : I ^ (((2 * n + 2 : ℕ)) : ℤ) = (-1) ^ (n + 1) := by
  rw [zpow_natCast, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, I_sq]

/-- **Root number `+1` in Kohnen–Zagier's range.** For `f ∈ S_{2n+2}(SL(2, ℤ))` and a fundamental
discriminant `D` with `(−1)^{n+1} sign D = 1`, the twist `f ⊗ χ_D` on `Γ₁(D²)` has
`φ(1/t) = t^{2n+2} φ(t)`, so `Λ_{D²}(2n + 2 − s) = Λ_{D²}(s)`. -/
theorem axisN_twistOne_chiD_inv {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    (hsign : (-1 : ℂ) ^ (n + 1) * D.sign = 1) {t : ℝ} (ht : 0 < t) :
    axisN (twistOne (chiD hD) f) t⁻¹ =
      1 * (t : ℂ) ^ (2 * n + 2) * axisN (twistOne (chiD hD) f) t := by
  have hε := normalizedFricke_twistOne (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) f
  rw [axisN_inv_of_fricke _ hε ht, I_pow_two_mul_add_two, chiD_neg_one, hsign, zpow_natCast]

theorem twistOne_chiD_functional_equation {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    (hsign : (-1 : ℂ) ^ (n + 1) * D.sign = 1) (s : ℂ) :
    CuspForm.frickeCompletedL (twistOne (chiD hD) f) ((D.natAbs ^ 2).toPNat (NeZero.pos _))
        (((2 * n + 2 : ℕ) : ℂ) - s) =
      CuspForm.frickeCompletedL (twistOne (chiD hD) f)
        ((D.natAbs ^ 2).toPNat (NeZero.pos _)) s := by
  rw [twistOne_functional_equation (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) f s, I_pow_two_mul_add_two, chiD_neg_one,
    hsign, one_mul]

/-- **The central value in Kohnen–Zagier's range as a rapidly convergent series**:
`Λ_{D²}(n + 1, f ⊗ χ_D) = 2 Σⱼ χ_D(j) aⱼ G_n(2πj/|D|)`. -/
theorem frickeCompletedL_twistOne_chiD_center {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    (hsign : (-1 : ℂ) ^ (n + 1) * D.sign = 1) :
    CuspForm.frickeCompletedL (twistOne (chiD hD) f) ((D.natAbs ^ 2).toPNat (NeZero.pos _))
        ((n : ℂ) + 1) =
      2 * ∑' j : ℕ, chiD hD j * (qExpansion 1 f).coeff j *
        (Gint n (j * (2 * π / D.natAbs)) : ℂ) := by
  rw [frickeCompletedL_center_eq_tsum (twistOne (chiD hD) f) (by push_cast; ring)
    (fun t ht ↦ axisN_twistOne_chiD_inv hD f hsign ht), xN_sq, one_add_one_eq_two]
  simp only [coeff_twistOne]

/-- **`L(f ⊗ χ_D, n + 1) = 2 (2π/|D|)^{n+1}/n! · Σⱼ χ_D(j) aⱼ G_n(2πj/|D|)`** in Kohnen–Zagier's
range `(−1)^{n+1} D > 0`, with `G_n(y) = ∫₁^∞ tⁿ e^{−yt} dt`. -/
theorem L_twistOne_chiD_center {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    (hsign : (-1 : ℂ) ^ (n + 1) * D.sign = 1) (hk : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ)) :
    ModularForm.L hk (twistOne (chiD hD) f) ((n : ℂ) + 1) =
      2 * (2 * π / D.natAbs) ^ (n + 1) / (n.factorial : ℂ) *
        ∑' j : ℕ, chiD hD j * (qExpansion 1 f).coeff j *
          (Gint n (j * (2 * π / D.natAbs)) : ℂ) := by
  have hr : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [L_center_eq _ hk, frickeCompletedL_twistOne_chiD_center hD f hsign,
    natCast_sq_cpow_half, div_pow]
  generalize (∑' j : ℕ, chiD hD j * (qExpansion 1 f).coeff j *
    (Gint n (j * (2 * π / D.natAbs)) : ℂ)) = S
  field_simp

end Discriminant

/-! ## The witness: `ΔE₆ ⊗ χ₋₄` at `s = 9` -/

section Witness

open TauCeti.Multiquadratic
open scoped Real
open TauTrack.S75.TwistFricke (chiD)

/-- `−4` is a fundamental discriminant (`−4/4 = −1 ≡ 3 mod 4`, squarefree). -/
theorem isFundamentalDiscr_neg_four : Int.IsFundamentalDiscr (-4) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by decide, ?_, by decide⟩)
  rw [show (-4 : ℤ) / 4 = -1 by decide]
  exact isUnit_one.neg.squarefree

instance neZero_natAbs_neg_four : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩

/-- `χ₋₄`, the character of `ℚ(i)`, at level `4`. -/
noncomputable abbrev chiNeg4 : DirichletCharacter ℂ (-4 : ℤ).natAbs :=
  chiD isFundamentalDiscr_neg_four

/-- The normalised eigenform `ΔE₆ = Σ τ₁₈(n) qⁿ = −Φ(h)/4096 ∈ S₁₈` (`LiftWitness.lean`). -/
noncomputable def deltaE6 : CuspForm 𝒮ℒ ((2 * 8 + 2 : ℕ) : ℤ) :=
  (-(4096 : ℂ))⁻¹ • shkCusp hTen even_nine_add_one

theorem coeff_deltaE6 (j : ℕ) : (qExpansion 1 deltaE6).coeff j = dE6 j := by
  rw [deltaE6, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, qExpansion_coeff_shkCusp, liftCoeff_hTen, smul_eq_mul]
  field_simp

theorem coeff_twist_deltaE6 (j : ℕ) :
    (qExpansion 1 (twistOne chiNeg4 deltaE6)).coeff j = chiNeg4 j * dE6 j := by
  rw [coeff_twistOne, coeff_deltaE6]

theorem eighteen_pos : (0 : ℤ) < ((2 * 8 + 2 : ℕ) : ℤ) := by norm_num

theorem sign_neg_four : (-1 : ℂ) ^ (8 + 1) * ((-4 : ℤ).sign : ℂ) = 1 := by
  rw [show (-4 : ℤ).sign = -1 by decide]
  norm_num

/-- **`L(ΔE₆ ⊗ χ₋₄, s)` is entire** (Mathlib's `CuspForm.differentiable_L` for the cusp form
`ΔE₆ ⊗ χ₋₄` on `Γ₁(16)`). -/
theorem differentiable_L_deltaE6_chiNeg4 :
    Differentiable ℂ (ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6)) :=
  CuspForm.differentiable_L _ _

/-- **The Dirichlet series**: for `Re s > 10`, `L(ΔE₆ ⊗ χ₋₄, s) = Σ χ₋₄(n) τ₁₈(n) n^{−s}`. -/
theorem hasSum_L_deltaE6_chiNeg4 {s : ℂ} (hs : 10 < s.re) :
    HasSum (fun j : ℕ ↦ chiNeg4 j * dE6 j / (j : ℂ) ^ s)
      (ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) s) := by
  have h := CuspForm.hasSum_L eighteen_pos (twistOne chiNeg4 deltaE6) (s := s)
    (by push_cast; norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, ofReal_one, one_cpow, one_mul] at h
  simpa only [coeff_twist_deltaE6] using h

/-- **The functional equation, root number `+1`**: `Λ₁₆(18 − s) = Λ₁₆(s)` for
`Λ₁₆(s) = 4^s (2π)^{−s} Γ(s) L(ΔE₆ ⊗ χ₋₄, s)`. -/
theorem functional_equation_deltaE6_chiNeg4 (s : ℂ) :
    CuspForm.frickeCompletedL (twistOne chiNeg4 deltaE6)
        (((-4 : ℤ).natAbs ^ 2).toPNat (NeZero.pos _)) (18 - s) =
      CuspForm.frickeCompletedL (twistOne chiNeg4 deltaE6)
        (((-4 : ℤ).natAbs ^ 2).toPNat (NeZero.pos _)) s := by
  have h := twistOne_chiD_functional_equation isFundamentalDiscr_neg_four deltaE6
    sign_neg_four s
  rwa [show (((2 * 8 + 2 : ℕ) : ℂ)) = 18 by norm_num] at h

/-- **The central value as a rapidly convergent series**:
`L(ΔE₆ ⊗ χ₋₄, 9) = 2 (π/2)⁹/8! · Σₙ χ₋₄(n) τ₁₈(n) G₈(πn/2)`, `G₈(y) = ∫₁^∞ t⁸ e^{−yt} dt`;
equivalently `2 Σ χ₋₄(n) τ₁₈(n) n^{−9} Γ(9, πn/2)/8!`. -/
theorem L_deltaE6_chiNeg4_nine :
    ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 =
      2 * ((π : ℂ) / 2) ^ 9 / (Nat.factorial 8 : ℂ) *
        ∑' j : ℕ, chiNeg4 j * dE6 j * (Gint 8 (j * (π / 2)) : ℂ) := by
  have h := L_twistOne_chiD_center isFundamentalDiscr_neg_four (n := 8) deltaE6 sign_neg_four
    eighteen_pos
  have h4 : (((-4 : ℤ).natAbs : ℕ) : ℝ) = 4 := by norm_num
  have h4c : (((-4 : ℤ).natAbs : ℕ) : ℂ) = 4 := by norm_num
  simp only [coeff_deltaE6, h4, h4c] at h
  rw [show (2 * π / 4 : ℝ) = π / 2 by ring, show (2 * (π : ℂ) / 4) = π / 2 by ring] at h
  rw [show (9 : ℂ) = ((8 : ℕ) : ℂ) + 1 by norm_num, h]

end Witness

end TauTrack.ShimuraKohnen
