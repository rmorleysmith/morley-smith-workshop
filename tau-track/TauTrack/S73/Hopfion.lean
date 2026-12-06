import TauTrack.S73.HopfFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

/-!
# The stereographic Hopfion (S73 §8.5 stage 2, §9.4)

Stereographic projection from `(0, 0, 0, 1)` carries the Hopf field `X(z, w) = (iz, iw)` of the
round `S³` to half of the polynomial field

`w(x) = (1 − |x|²) e₃ + 2 e₃ × x + 2 x₃ x`,

and `u = w/(1 + |x|²)³` is divergence free. This is Kamchatnov's Hopfion (1982). Its streamlines
are the projected Hopf fibres: circles, any two linked once.

The divergence computation is done in a general form. In a real inner product space `E` of
dimension `d`, take a vector `n` and a linear map `J` with `⟨x, Jx⟩ = 0` for every `x`. Put

`w(x) = (1 − |x|²) n + 2 J x + 2⟨n, x⟩ x`,   `u_k = w/(1 + |x|²)^k`.

* `trace_fderiv_poly`: `div w = 2d⟨n, x⟩`.
* `inner_poly_self`: `⟨x, w(x)⟩ = (1 + |x|²)⟨n, x⟩`. Only `⟨x, Jx⟩ = 0` enters here.
* `trace_fderiv_field`: **`div u_k = 2(d − k)⟨n, x⟩/(1 + |x|²)^k`**.
* `isSolenoidalOn_field`: so `u_d` is divergence free in TauCeti's weak sense (`IsSolenoidalOn`),
  and `trace_fderiv_field_eq_zero_iff`: for `n ≠ 0` this exponent is the only one. In `ℝ³` the
  exponent `3` of Kamchatnov's field is the dimension, and `2` fails (the plan's sympy remark).

In coordinates on `ℝ³ = EuclideanSpace ℝ (Fin 3)`:

* `hopfion`, `hopfion_apply`: `u = (2(x₁x₃ − x₂), 2(x₂x₃ + x₁), 1 − x₁² − x₂² + x₃²)/(1 + r²)³`
  (Lean indices `0, 1, 2`).
* `norm_sq_poly`: `|w| = 1 + r²`, so `½w` has unit length in the round metric `4|dx|²/(1 + r²)²`.
* `isSolenoidalOn_hopfion`: `u` is divergence free.
* `stereo`: stereographic projection `σ(z, w) = (Re z, Im z, Re w)/(1 − Im w)` from `ℂ²`.
* `hasDerivAt_stereo_flow`: **the pushforward.** For `v` on the unit sphere, the image under `σ`
  of the Hopf flow line through `v` (`HopfFlow.flow 1 1`) has velocity `½ w` at each time where it
  avoids the pole. So the projected Hopf fibres are integral curves of `½w`, hence streamlines
  of `u = w/(1 + r²)³` up to reparametrisation.

Classical: Kamchatnov, *Topological solitons in magnetohydrodynamics*, Sov. Phys. JETP 55 (1982);
Arnold–Khesin, *Topological methods in hydrodynamics*, §III.1. The general exponent law
`div u_k = 2(d − k)⟨n, x⟩/(1 + |x|²)^k` is written here for the computation. It is the conformal
weight of the projection: the Jacobian of stereographic projection to `ℝ³` is `(2/(1 + r²))³`.
-/

open InnerProductSpace Module
open scoped RealInnerProductSpace

namespace TauTrack.S73.Hopfion

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polynomial field `w(x) = (1 − |x|²) n + 2 J x + 2⟨n, x⟩ x`. -/
def poly (n : E) (J : E →L[ℝ] E) (x : E) : E :=
  (1 - ‖x‖ ^ 2) • n + (2 : ℝ) • J x + (2 * ⟪n, x⟫) • x

/-- The derivative of `w` at `x`: `v ↦ −2⟨x, v⟩ n + 2Jv + 2⟨n, v⟩ x + 2⟨n, x⟩ v`. -/
noncomputable def polyDeriv (n : E) (J : E →L[ℝ] E) (x : E) : E →L[ℝ] E :=
  -((2 : ℝ) • rankOne ℝ n x) + (2 : ℝ) • J + (2 : ℝ) • rankOne ℝ x n +
    (2 * ⟪n, x⟫) • ContinuousLinearMap.id ℝ E

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_poly (n : E) (J : E →L[ℝ] E) (x : E) :
    HasFDerivAt (poly n J) (polyDeriv n J x) x := by
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub (1 : ℝ)
  have h2 := ((innerSL ℝ n).hasFDerivAt (x := x)).const_mul (2 : ℝ)
  have h := ((h1.smul_const n).add (J.hasFDerivAt.const_smul (2 : ℝ))).add
    (h2.smul (hasFDerivAt_id x))
  refine h.congr_fderiv ?_
  ext v
  simp [polyDeriv, rankOne_apply]
  module

theorem trace_polyDeriv (n : E) (J : E →L[ℝ] E) (hJ : LinearMap.trace ℝ E J = 0) (x : E) :
    LinearMap.trace ℝ E (polyDeriv n J x) = 2 * finrank ℝ E * ⟪n, x⟫ := by
  simp only [polyDeriv, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_neg,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, map_add, map_neg, map_smul,
    trace_rankOne, hJ, LinearMap.trace_id, smul_eq_mul]
  rw [real_inner_comm x n]
  ring

/-- **`div w = 2d⟨n, x⟩`.** -/
theorem trace_fderiv_poly (n : E) (J : E →L[ℝ] E) (hJ : LinearMap.trace ℝ E J = 0) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (poly n J) x) = 2 * finrank ℝ E * ⟪n, x⟫ := by
  rw [(hasFDerivAt_poly n J x).fderiv, trace_polyDeriv n J hJ]

/-- A map with `⟨x, Jx⟩ = 0` for every `x` has trace zero. -/
theorem trace_eq_zero_of_inner_self (J : E →L[ℝ] E) (hJ : ∀ x, ⟪x, J x⟫ = 0) :
    LinearMap.trace ℝ E J = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_eq_zero fun i _ => hJ _

omit [FiniteDimensional ℝ E] in
/-- **`⟨x, w(x)⟩ = (1 + |x|²)⟨n, x⟩`.** -/
theorem inner_poly_self (n : E) (J : E →L[ℝ] E) (hJ : ∀ x, ⟪x, J x⟫ = 0) (x : E) :
    ⟪x, poly n J x⟫ = (1 + ‖x‖ ^ 2) * ⟪n, x⟫ := by
  simp only [poly, inner_add_right, inner_smul_right, hJ, real_inner_self_eq_norm_sq]
  rw [real_inner_comm x n]
  ring

/-- The weight `((1 + s)^k)⁻¹` and its derivative `−k/(1 + s)^{k+1}`. -/
theorem hasDerivAt_weight (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s : ℝ => ((1 + s) ^ k)⁻¹) (-(k : ℝ) / (1 + s) ^ (k + 1)) s := by
  have h1 : (1 + s) ≠ 0 := by positivity
  have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ k) (k * (1 + s) ^ (k - 1)) s := by
    convert ((hasDerivAt_id s).const_add (1 : ℝ)).pow k using 1
    · funext y
      simp
    · simp
  refine (h2.inv (pow_ne_zero k h1)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

/-- The family `u_k = w/(1 + |x|²)^k`. -/
noncomputable def field (n : E) (J : E →L[ℝ] E) (k : ℕ) (x : E) : E :=
  ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • poly n J x

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_field (n : E) (J : E →L[ℝ] E) (k : ℕ) (x : E) :
    HasFDerivAt (field n J k)
      (((1 + ‖x‖ ^ 2) ^ k)⁻¹ • polyDeriv n J x +
        (-(k : ℝ) / (1 + ‖x‖ ^ 2) ^ (k + 1)) • rankOne ℝ (poly n J x) ((2 : ℝ) • x)) x := by
  have hg := (hasDerivAt_weight k (sq_nonneg ‖x‖)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine (hg.smul (hasFDerivAt_poly n J x)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, rankOne_apply,
    innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real, Function.comp_apply]
  module

/-- **`div u_k = 2(d − k)⟨n, x⟩/(1 + |x|²)^k`.** -/
theorem trace_fderiv_field (n : E) (J : E →L[ℝ] E) (hJ : ∀ x, ⟪x, J x⟫ = 0) (k : ℕ) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (field n J k) x) =
      2 * ((finrank ℝ E : ℝ) - k) * ⟪n, x⟫ / (1 + ‖x‖ ^ 2) ^ k := by
  rw [(hasFDerivAt_field n J k x).fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, trace_rankOne, trace_polyDeriv n J (trace_eq_zero_of_inner_self J hJ), smul_eq_mul,
    inner_poly_self n J hJ]
  have h1 : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem contDiff_poly (n : E) (J : E →L[ℝ] E) : ContDiff ℝ ⊤ (poly n J) := by
  unfold poly
  refine (((contDiff_const.sub (contDiff_norm_sq ℝ)).smul contDiff_const).add
    (J.contDiff.const_smul (2 : ℝ))).add ?_
  exact (contDiff_const.mul ((innerSL ℝ n).contDiff)).smul contDiff_id

omit [FiniteDimensional ℝ E] in
theorem contDiff_field (n : E) (J : E →L[ℝ] E) (k : ℕ) : ContDiff ℝ ⊤ (field n J k) := by
  unfold field
  refine ContDiff.smul ?_ (contDiff_poly n J)
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).pow k).inv fun x => by positivity

/-- **`u_d` is divergence free**, in TauCeti's weak sense, when `d = dim E`. -/
theorem isSolenoidalOn_field [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E)
    [μ.IsAddHaarMeasure] (n : E) (J : E →L[ℝ] E) (hJ : ∀ x, ⟪x, J x⟫ = 0) :
    TauCeti.IsSolenoidalOn μ ⊤ (field n J (finrank ℝ E)) := by
  refine ((contDiff_field n J _).of_le le_top).contDiffOn.isSolenoidalOn_iff.mpr fun x _ => ?_
  rw [trace_fderiv_field n J hJ]
  simp

/-- **The exponent is forced**: for `n ≠ 0`, `u_k` is divergence free everywhere only for
`k = dim E`. -/
theorem trace_fderiv_field_eq_zero_iff (n : E) (hn : n ≠ 0) (J : E →L[ℝ] E)
    (hJ : ∀ x, ⟪x, J x⟫ = 0) (k : ℕ) :
    (∀ x, LinearMap.trace ℝ E (fderiv ℝ (field n J k) x) = 0) ↔ k = finrank ℝ E := by
  constructor
  · intro h
    have h1 := h n
    rw [trace_fderiv_field n J hJ, real_inner_self_eq_norm_sq] at h1
    have h2 : (1 + ‖n‖ ^ 2) ^ k ≠ 0 := by positivity
    have h3 : ‖n‖ ^ 2 ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left h2] at h1
    have h4 : (finrank ℝ E : ℝ) - k = 0 := by
      rcases mul_eq_zero.1 h1 with h5 | h5
      · rcases mul_eq_zero.1 h5 with h6 | h6
        · norm_num at h6
        · exact h6
      · exact absurd h5 h3
    exact_mod_cast (sub_eq_zero.1 h4).symm
  · rintro rfl x
    rw [trace_fderiv_field n J hJ]
    simp

end General

section Coordinates

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The pole direction `e₃` (Lean index `2`). -/
noncomputable def e₃ : R3 := EuclideanSpace.single 2 1

/-- The quarter turn about the `e₃` axis, `x ↦ e₃ × x = (−x₂, x₁, 0)`. -/
noncomputable def turnLin : R3 →ₗ[ℝ] R3 where
  toFun x := !₂[-x 1, x 0, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The quarter turn as a continuous linear map. -/
noncomputable def turn : R3 →L[ℝ] R3 := LinearMap.toContinuousLinearMap turnLin

theorem turn_apply (x : R3) : turn x = !₂[-x 1, x 0, 0] := rfl

theorem inner_turn_self (x : R3) : ⟪x, turn x⟫ = 0 := by
  simp [turn_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem norm_sq_R3 (x : R3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

theorem inner_e₃ (x : R3) : ⟪e₃, x⟫ = x 2 := by
  simp [e₃, PiLp.inner_apply]

/-- The polynomial field in coordinates:
`w = (2(x₀x₂ − x₁), 2(x₁x₂ + x₀), 1 − x₀² − x₁² + x₂²)`. -/
theorem poly_apply (x : R3) :
    poly e₃ turn x =
      !₂[2 * (x 0 * x 2 - x 1), 2 * (x 1 * x 2 + x 0), 1 - x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2] := by
  rw [poly, norm_sq_R3, inner_e₃, turn_apply]
  ext i
  fin_cases i <;> simp [e₃] <;> ring

/-- **`|w| = 1 + r²`.** With the conformal factor `2/(1 + r²)` of the round metric, `½w` has unit
length: the Hopf field is a unit field. -/
theorem norm_sq_poly (x : R3) : ‖poly e₃ turn x‖ ^ 2 = (1 + ‖x‖ ^ 2) ^ 2 := by
  rw [poly_apply, EuclideanSpace.norm_sq_eq, norm_sq_R3, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  ring

/-- **Kamchatnov's Hopfion** `u = w/(1 + r²)³`. -/
noncomputable def hopfion : R3 → R3 := field e₃ turn 3

theorem hopfion_apply (x : R3) :
    hopfion x = ((1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ 3)⁻¹ •
      !₂[2 * (x 0 * x 2 - x 1), 2 * (x 1 * x 2 + x 0), 1 - x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2] := by
  rw [hopfion, field, poly_apply, norm_sq_R3]

/-- **The Hopfion is divergence free.** -/
theorem isSolenoidalOn_hopfion :
    TauCeti.IsSolenoidalOn MeasureTheory.volume ⊤ hopfion := by
  have h := isSolenoidalOn_field (E := R3) MeasureTheory.volume e₃ turn inner_turn_self
  rwa [finrank_euclideanSpace_fin] at h

/-- With the exponent `2` the divergence is `2x₂/(1 + r²)²`, not zero. -/
theorem trace_fderiv_field_two (x : R3) :
    LinearMap.trace ℝ R3 (fderiv ℝ (field e₃ turn 2) x) = 2 * x 2 / (1 + ‖x‖ ^ 2) ^ 2 := by
  rw [trace_fderiv_field e₃ turn inner_turn_self, finrank_euclideanSpace_fin, inner_e₃]
  norm_num

/-- Stereographic projection from `(0, 0, 0, 1)`: `σ(z, w) = (Re z, Im z, Re w)/(1 − Im w)`. -/
noncomputable def stereo (v : ℂ × ℂ) : R3 :=
  (1 - v.2.im)⁻¹ • !₂[v.1.re, v.1.im, v.2.re]

open HopfFlow in
theorem normSq_flow (t : ℝ) (v : ℂ × ℂ) :
    Complex.normSq (flow 1 1 t v).1 + Complex.normSq (flow 1 1 t v).2 =
      Complex.normSq v.1 + Complex.normSq v.2 := by
  simp only [flow, Complex.ofReal_one, one_mul, Complex.normSq_mul, normSq_exp_mul_I]

/-- The algebra of the pushforward: with `a² + b² + c² + d² = 1`, the derivative of
`(a, b, c)/(1 − d)` along `(ȧ, ḃ, ċ, ḋ) = (−b, a, −d, c)` is `½ w((a, b, c)/(1 − d))`. -/
theorem stereo_deriv_eq (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (hd : 1 - d ≠ 0) :
    (1 - d)⁻¹ • !₂[-b, a, -d] + (c / (1 - d) ^ 2) • !₂[a, b, c] =
      (1 / 2 : ℝ) • poly e₃ turn ((1 - d)⁻¹ • !₂[a, b, c]) := by
  rw [poly_apply]
  ext i
  fin_cases i
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring
  · simp
    field_simp
    linear_combination h

open HopfFlow in
/-- **The pushforward of the Hopf field.** On the unit sphere, the stereographic image of a Hopf
flow line has velocity `½ w` wherever it avoids the pole: `dσ(X) = ½ w ∘ σ`. -/
theorem hasDerivAt_stereo_flow (v : ℂ × ℂ) (hv : Complex.normSq v.1 + Complex.normSq v.2 = 1)
    (t : ℝ) (ht : (flow 1 1 t v).2.im ≠ 1) :
    HasDerivAt (fun s => stereo (flow 1 1 s v))
      ((1 / 2 : ℝ) • poly e₃ turn (stereo (flow 1 1 t v))) t := by
  set p := fun s => flow 1 1 s v with hp_def
  have hp : HasDerivAt p (rot 1 1 (p t)) t := hasDerivAt_flow 1 1 v t
  have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  have ha := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfst
  have hb := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hfst
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsnd
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hsnd
  simp only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.reCLM_apply, Complex.imCLM_apply, rot] at ha hb hc hd
  -- the four real coordinates `a, b, c, d` of `p t`, with `a² + b² + c² + d² = 1`
  set a := (p t).1.re
  set b := (p t).1.im
  set c := (p t).2.re
  set d := (p t).2.im
  have hsph : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    have := normSq_flow t v
    rw [hv, Complex.normSq_apply, Complex.normSq_apply] at this
    simp only [a, b, c, d, p]
    nlinarith [this]
  have hd1 : 1 - d ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have hvec : HasDerivAt (fun s => (![(p s).1.re, (p s).1.im, (p s).2.re] : Fin 3 → ℝ))
      ![-b, a, -d] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [Complex.mul_re, Complex.mul_im] using ha
    · simpa [Complex.mul_re, Complex.mul_im] using hb
    · simpa [Complex.mul_re, Complex.mul_im] using hc
  have hvec' := (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hvec
  have hden : HasDerivAt (fun s => (1 - (p s).2.im)⁻¹) (c / (1 - d) ^ 2) t := by
    have h1 : HasDerivAt (fun s => 1 - (p s).2.im) (-c) t := by
      simpa [Complex.mul_re, Complex.mul_im] using hd.const_sub (1 : ℝ)
    refine (h1.inv hd1).congr_deriv ?_
    ring
  exact (hden.smul hvec').congr_deriv (stereo_deriv_eq a b c d hsph hd1)
