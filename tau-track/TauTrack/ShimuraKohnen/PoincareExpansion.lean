module

public import TauTrack.ShimuraKohnen.PoincareJacobi
public import TauTrack.Siegel.JacobiBound
public import TauTrack.Siegel.JacobiIndexOne
public import TauTrack.Siegel.PlusSpaceCusps
public import TauTrack.ShimuraKohnen.LiftAdjoint
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Round 13, step (p3): the Fourier expansion of `P^J` and the cusp condition

**The torus expansion (generic).** For `F` holomorphic on `ℍ × ℂ` and `1`-periodic in both
variables: the slice `torusSlice F p`, its torus coefficients `fcoef F p m`, the parametric
integral `psiM F m` (analytic by TauCeti's parametric holomorphy, invariant under real
translations, hence constant: `psiM_eq`), so `a_m(p) = Ψ_m(i, 0) e(m·p)` (`fcoef_eq`);
`summable_fcoef` (comparison at the four points `p ∓ (iv/2, iv/2)`), **`hasSum_coefJ`**:
`F(τ, z) = Σ_{n, r} c(n, r) e(nτ + rz)` with `c(n, r) = Ψ_{(n,r)}(i, 0)`.

**The cusp condition.** **`coefJ_pjFun_eq_zero`**: `c(n, r) = 0` for `4n − r² ≤ 0`, from
`JacobiBound.norm_coef_mul_exp_le` at height `v`, `Im z = −rv/2`, and `norm_pjSeries_le_decay`:
`|c(n, r)| ≤ e^{(πv/2)(4n − r²)} β(v) S₈ → 0`.

**The forms.** **`pjJacobi : JacobiForm 10 1`** (`P^J ∈ J^cusp_{10,1}`), **`pjPlus`**, its plus
form `P₄ ∈ S⁺_{19/2}` (`Siegel.toPlusCuspForm`, `indexOneC`), and **`exists_pjPlus_eq_smul_hTen`**:
`P₄ = β h` componentwise (`exists_hMu_eq_smul_hTen`, `S⁺_{19/2} = ℂh`).

No named inputs. No novelty is claimed.

**Links reached.** The Jacobi Poincaré series lands in the corpus's `JacobiForm` and, through
the theta decomposition, in `S⁺_{19/2} = ℂh` (Kohnen's isomorphism `J_{k,1} ≅ S⁺_{k−½}`).

Sources: Eichler–Zagier (1985), §§2, 5 `[memory]`; Kohnen, *Math. Ann.* 271 (1985) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace TauTrack.ShimuraKohnen

/-! ## A doubly periodic holomorphic function on `ℍ × ℂ` has a Fourier expansion -/

section TorusExpansion

variable {F : ℂ → ℂ → ℂ}

/-- The unit box `(0, 1]²` (as in `TauTrack.mFourierCoeff_torusLift`). -/
def unitBox : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

theorem unitBox_eq : unitBox = Set.pi univ fun _ ↦ Ioc (0 : ℝ) 1 := by
  ext x; simp [unitBox]

theorem measurableSet_unitBox : MeasurableSet unitBox := by
  rw [unitBox_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

instance : IsFiniteMeasure (volume.restrict unitBox) := by
  refine isFiniteMeasure_restrict.mpr ?_
  rw [unitBox_eq, Real.volume_pi_Ioc]
  simp

/-- `(τ, z) + (x₀, x₁)`. -/
def shiftR (p : ℂ × ℂ) (x : Fin 2 → ℝ) : ℂ × ℂ := (p.1 + x 0, p.2 + x 1)

theorem shiftR_mem {p : ℂ × ℂ} (hp : p ∈ jDom) (x : Fin 2 → ℝ) : shiftR p x ∈ jDom := by
  simpa [jDom, shiftR] using hp

theorem continuous_shiftR (p : ℂ × ℂ) : Continuous (shiftR p) := by
  unfold shiftR
  fun_prop

/-- The slice `x ↦ F(τ + x₀, z + x₁)` through `p = (τ, z)`. -/
def torusSlice (F : ℂ → ℂ → ℂ) (p : ℂ × ℂ) (x : Fin 2 → ℝ) : ℂ := F (p.1 + x 0) (p.2 + x 1)

/-- The character `e(m₀τ + m₁z)`. -/
noncomputable def chiM (m : Fin 2 → ℤ) (p : ℂ × ℂ) : ℂ :=
  cexp (2 * π * I * ((m 0 : ℂ) * p.1 + (m 1 : ℂ) * p.2))

/-- The Fourier coefficient at `m` of the slice through `p`. -/
noncomputable def fcoef (F : ℂ → ℂ → ℂ) (p : ℂ × ℂ) (m : Fin 2 → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (TauTrack.torusLift (torusSlice F p)) m

/-- The kernel `e(−(m₀τ + m₁z)) F(τ, z)`. -/
noncomputable def kerM (F : ℂ → ℂ → ℂ) (m : Fin 2 → ℤ) (q : ℂ × ℂ) : ℂ :=
  cexp (-(2 * π * I * ((m 0 : ℂ) * q.1 + (m 1 : ℂ) * q.2))) * F q.1 q.2

/-- `Ψ_m(p) = e(−(m₀τ + m₁z)) a_m(p)`; it will be constant. -/
noncomputable def psiM (F : ℂ → ℂ → ℂ) (m : Fin 2 → ℤ) (p : ℂ × ℂ) : ℂ :=
  cexp (-(2 * π * I * ((m 0 : ℂ) * p.1 + (m 1 : ℂ) * p.2))) * fcoef F p m

variable (hper1 : ∀ τ z : ℂ, F (τ + 1) z = F τ z) (hper2 : ∀ τ z : ℂ, F τ (z + 1) = F τ z)
  (hdiff : ∀ p ∈ jDom, DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ F q.1 q.2) p)

include hper1 hper2 in
theorem torusSlice_periodic (p : ℂ × ℂ) (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    torusSlice F p (x + fun i ↦ (m i : ℝ)) = torusSlice F p x := by
  have h1 : Function.Periodic (fun τ ↦ F τ (p.2 + x 1 + m 1)) 1 := fun τ ↦ hper1 τ _
  have h2 : Function.Periodic (fun z ↦ F (p.1 + x 0) z) 1 := fun z ↦ hper2 _ z
  have e1 := h1.int_mul (m 0) (p.1 + x 0)
  have e2 := h2.int_mul (m 1) (p.2 + x 1)
  simp only [mul_one] at e1 e2
  simp only [torusSlice, Pi.add_apply]
  push_cast
  rw [← add_assoc, ← add_assoc, e1, e2]

include hdiff in
theorem continuousOn_F : ContinuousOn (fun q : ℂ × ℂ ↦ F q.1 q.2) jDom :=
  fun q hq ↦ (hdiff q hq).continuousAt.continuousWithinAt

include hdiff in
theorem continuous_torusSlice {p : ℂ × ℂ} (hp : p ∈ jDom) : Continuous (torusSlice F p) :=
  (continuousOn_F hdiff).comp_continuous (continuous_shiftR p) fun x ↦ shiftR_mem hp x

include hdiff in
theorem differentiableAt_kerM (m : Fin 2 → ℤ) {q : ℂ × ℂ} (hq : q ∈ jDom) :
    DifferentiableAt ℂ (kerM F m) q := by
  have he : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ cexp (-(2 * π * I * ((m 0 : ℂ) * q.1 + (m 1 : ℂ) * q.2)))) q :=
    (((differentiableAt_fst.const_mul _).add (differentiableAt_snd.const_mul _)).const_mul
      _).neg.cexp
  exact he.mul (hdiff q hq)

include hper1 hper2 in
theorem fcoef_eq_integral (p : ℂ × ℂ) (m : Fin 2 → ℤ) :
    fcoef F p m = ∫ x in unitBox,
      cexp (-(2 * π * I * ∑ i, (m i : ℂ) * x i)) * torusSlice F p x :=
  TauTrack.mFourierCoeff_torusLift (torusSlice_periodic hper1 hper2 p) m

include hper1 hper2 in
theorem psiM_eq_integral (m : Fin 2 → ℤ) (p : ℂ × ℂ) :
    psiM F m p = ∫ x in unitBox, kerM F m (shiftR p x) := by
  rw [psiM, fcoef_eq_integral hper1 hper2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [kerM, shiftR, torusSlice, Fin.sum_univ_two]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

include hper1 hper2 hdiff in
/-- **`Ψ_m` is holomorphic on `ℍ × ℂ`**, as a parametric integral (TauCeti's
`analyticOnNhd_integral_of_dominated`). -/
theorem analyticOnNhd_psiM (m : Fin 2 → ℤ) : AnalyticOnNhd ℂ (psiM F m) jDom := by
  have hK : ContinuousOn (kerM F m) jDom :=
    fun q hq ↦ (differentiableAt_kerM hdiff m hq).continuousAt.continuousWithinAt
  have hfun : psiM F m = fun q ↦ ∫ x, kerM F m (shiftR q x) ∂(volume.restrict unitBox) :=
    funext fun q ↦ psiM_eq_integral hper1 hper2 m q
  rw [hfun]
  refine TauCeti.analyticOnNhd_integral_of_dominated isOpen_jDom ?_ ?_ ?_
  · intro q hq
    exact (hK.comp_continuous (continuous_shiftR q) fun x ↦ shiftR_mem hq x).aestronglyMeasurable
  · intro q hq
    have hq' : 0 < q.1.im := hq
    set δ := q.1.im / 2
    have hδ : 0 < δ := by positivity
    set t := Metric.closedBall q δ
    have ht : ∀ y ∈ t, y ∈ jDom := by
      intro y hy
      have hy' : ‖y - q‖ ≤ δ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy
      have h1 : ‖y.1 - q.1‖ ≤ δ := (norm_fst_le (y - q)).trans hy'
      have h2 : |y.1.im - q.1.im| ≤ δ := by
        have := Complex.abs_im_le_norm (y.1 - q.1)
        rw [Complex.sub_im] at this
        linarith
      show 0 < y.1.im
      have := abs_le.mp h2
      have hδdef : δ = q.1.im / 2 := rfl
      linarith
    set S := (fun yx : (ℂ × ℂ) × (Fin 2 → ℝ) ↦ shiftR yx.1 yx.2) ''
      (t ×ˢ Set.pi univ fun _ ↦ Icc (0 : ℝ) 1)
    have hS : IsCompact S :=
      ((isCompact_closedBall q δ).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image
        (by unfold shiftR; fun_prop)
    have hSU : S ⊆ jDom := by
      rintro _ ⟨yx, hyx, rfl⟩
      exact shiftR_mem (ht _ hyx.1) _
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hK.mono hSU)
    refine ⟨t, Metric.closedBall_mem_nhds q hδ, fun _ ↦ C, integrable_const C, ?_⟩
    refine ae_restrict_of_forall_mem measurableSet_unitBox fun x hx y hy ↦ hC _ ?_
    refine ⟨(y, x), ⟨hy, fun i _ ↦ ?_⟩, rfl⟩
    exact Ioc_subset_Icc_self (hx i)
  · refine Eventually.of_forall fun x q hq ↦ ?_
    have hs : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ shiftR q x) q := by
      unfold shiftR
      exact (differentiableAt_fst.add_const _).prodMk (differentiableAt_snd.add_const _)
    exact ((differentiableAt_kerM hdiff m (shiftR_mem hq x)).comp q hs).differentiableWithinAt

include hper1 hper2 in
/-- `Ψ_m(τ + s, z) = Ψ_m(τ, z)` for real `s`. -/
theorem psiM_add_real_fst (m : Fin 2 → ℤ) (p : ℂ × ℂ) (s : ℝ) :
    psiM F m (p.1 + s, p.2) = psiM F m p := by
  have hG := torusSlice_periodic hper1 hper2 p
  have e : torusSlice F (p.1 + s, p.2) = fun x ↦ torusSlice F p (x + ![s, 0]) := by
    funext x
    simp only [torusSlice, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1 <;> push_cast <;> ring
  have h := TauTrack.mFourierCoeff_torusLift_add hG ![s, 0] m
  rw [← e] at h
  simp only [psiM, fcoef]
  rw [h, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

include hper1 hper2 in
/-- `Ψ_m(τ, z + s) = Ψ_m(τ, z)` for real `s`. -/
theorem psiM_add_real_snd (m : Fin 2 → ℤ) (p : ℂ × ℂ) (s : ℝ) :
    psiM F m (p.1, p.2 + s) = psiM F m p := by
  have hG := torusSlice_periodic hper1 hper2 p
  have e : torusSlice F (p.1, p.2 + s) = fun x ↦ torusSlice F p (x + ![0, s]) := by
    funext x
    simp only [torusSlice, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1 <;> push_cast <;> ring
  have h := TauTrack.mFourierCoeff_torusLift_add hG ![0, s] m
  rw [← e] at h
  simp only [psiM, fcoef]
  rw [h, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- A holomorphic function on a connected open set, invariant under real translations, is
constant. -/
theorem eq_of_real_invariant {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hd : DifferentiableOn ℂ f U) (hinv : ∀ w ∈ U, ∀ s : ℝ, f (w + s) = f w) {w w' : ℂ}
    (hw : w ∈ U) (hw' : w' ∈ U) : f w = f w' := by
  refine hU.is_const_of_deriv_eq_zero hc hd (fun w hw ↦ ?_) hw hw'
  have hD : HasDerivAt f (deriv f w) w := (hd.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have hD' : HasDerivAt (fun ζ ↦ f (w + ζ)) (deriv f w) ((0 : ℝ) : ℂ) := by
    have hD0 : HasDerivAt f (deriv f w) (w + ((0 : ℝ) : ℂ)) := by simpa using hD
    exact hD0.comp_const_add w ((0 : ℝ) : ℂ)
  have hR := hD'.comp_ofReal
  have hconst : (fun y : ℝ ↦ f (w + y)) = fun _ ↦ f w := funext fun y ↦ hinv w hw y
  rw [hconst] at hR
  exact (hR.unique (hasDerivAt_const _ _)).trans rfl

include hper1 hper2 hdiff in
/-- **`Ψ_m` is constant on `ℍ × ℂ`.** -/
theorem psiM_eq (m : Fin 2 → ℤ) {p : ℂ × ℂ} (hp : p ∈ jDom) :
    psiM F m p = psiM F m (I, 0) := by
  have han := analyticOnNhd_psiM hper1 hper2 hdiff m
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have hUc : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  -- first `z ↦ 0` at fixed `τ`
  have h1 : psiM F m p = psiM F m (p.1, 0) := by
    have hd : DifferentiableOn ℂ (fun z ↦ psiM F m (p.1, z)) univ := fun z _ ↦
      ((han (p.1, z) hp).differentiableAt.comp z
        ((differentiableAt_const p.1).prodMk differentiableAt_id)).differentiableWithinAt
    have := eq_of_real_invariant isOpen_univ isPreconnected_univ hd
      (fun z _ s ↦ psiM_add_real_snd hper1 hper2 m (p.1, z) s) (mem_univ p.2) (mem_univ 0)
    simpa using this
  -- then `τ ↦ i` at `z = 0`
  have h2 : psiM F m (p.1, 0) = psiM F m (I, 0) := by
    have hd : DifferentiableOn ℂ (fun τ ↦ psiM F m (τ, 0)) {w : ℂ | 0 < w.im} := by
      intro τ hτ
      have hτ' : (τ, (0 : ℂ)) ∈ jDom := hτ
      have hpair : DifferentiableAt ℂ (fun x : ℂ ↦ (x, (0 : ℂ))) τ :=
        differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))
      have hc : DifferentiableAt ℂ (psiM F m ∘ fun x : ℂ ↦ (x, (0 : ℂ))) τ :=
        (han _ hτ').differentiableAt.comp τ hpair
      exact hc.differentiableWithinAt
    exact eq_of_real_invariant hU hUc hd (fun τ _ s ↦ psiM_add_real_fst hper1 hper2 m (τ, 0) s)
      hp (by simp)
  rw [h1, h2]

include hper1 hper2 hdiff in
/-- **The Fourier coefficient at `p` is `c_m e(m₀τ + m₁z)`**, `c_m = Ψ_m(i, 0)`. -/
theorem fcoef_eq (m : Fin 2 → ℤ) {p : ℂ × ℂ} (hp : p ∈ jDom) :
    fcoef F p m = psiM F m (I, 0) * chiM m p := by
  rw [← psiM_eq hper1 hper2 hdiff m hp, psiM, chiM, mul_comm, ← mul_assoc, ← Complex.exp_add]
  simp

include hper1 hper2 hdiff in
theorem fcoef_shift (m : Fin 2 → ℤ) {p q : ℂ × ℂ} (hp : p ∈ jDom) (hq : q ∈ jDom) :
    fcoef F p m = fcoef F q m *
      cexp (2 * π * I * ((m 0 : ℂ) * (p.1 - q.1) + (m 1 : ℂ) * (p.2 - q.2))) := by
  rw [fcoef_eq hper1 hper2 hdiff m hp, fcoef_eq hper1 hper2 hdiff m hq, mul_assoc, chiM, chiM,
    ← Complex.exp_add]
  congr 2
  ring

theorem summable_exp_abs_two {a : ℝ} (ha : 0 < a) :
    Summable fun m : Fin 2 → ℤ ↦
      Real.exp (-(a * |((m 0 : ℤ) : ℝ)|)) * Real.exp (-(a * |((m 1 : ℤ) : ℝ)|)) := by
  have h1 := (hasSum_exp_neg_mul_abs ha).summable
  have h2 : Summable fun nr : ℤ × ℤ ↦
      Real.exp (-(a * |(nr.1 : ℝ)|)) * Real.exp (-(a * |(nr.2 : ℝ)|)) :=
    h1.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  exact (finTwoArrowEquiv ℤ).summable_iff.mpr h2

include hper1 hper2 hdiff in
/-- **The Fourier coefficients at a point of `ℍ × ℂ` are summable**: comparing with the four points
`(τ ∓ iv/2, z ∓ iv/2)` gives `|a_m(p)| ≤ B e^{−πv(|m₀| + |m₁|)}`. -/
theorem summable_fcoef {p : ℂ × ℂ} (hp : p ∈ jDom) : Summable (fcoef F p) := by
  have hv : 0 < p.1.im := hp
  set δ := p.1.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hb : ∀ q ∈ jDom, ∃ B : ℝ, ∀ x, ‖torusSlice F q x‖ ≤ B := fun q hq ↦
    TauTrack.exists_bound_of_periodic (torusSlice_periodic hper1 hper2 q)
      (continuous_torusSlice hdiff hq)
  choose! Bf hBf using hb
  let pt : ℝ → ℝ → ℂ × ℂ := fun s s' ↦ (p.1 - s * δ * I, p.2 - s' * δ * I)
  have hpt : ∀ s : ℝ, |s| ≤ 1 → ∀ s' : ℝ, pt s s' ∈ jDom := by
    intro s hs s'
    show 0 < (p.1 - s * δ * I).im
    rw [Complex.sub_im, Complex.mul_I_im, ← Complex.ofReal_mul, Complex.ofReal_re]
    have := (abs_le.mp hs).2
    have h' : s * δ ≤ δ := by nlinarith
    linarith
  set B₄ := |Bf (pt 1 1)| + |Bf (pt 1 (-1))| + |Bf (pt (-1) 1)| + |Bf (pt (-1) (-1))|
  have hB₄ : ∀ s s' : ℝ, (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) → Bf (pt s s') ≤ B₄ := by
    intro s s' hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
      simp only [B₄] <;>
      linarith [le_abs_self (Bf (pt 1 1)), le_abs_self (Bf (pt 1 (-1))),
        le_abs_self (Bf (pt (-1) 1)), le_abs_self (Bf (pt (-1) (-1))), abs_nonneg (Bf (pt 1 1)),
        abs_nonneg (Bf (pt 1 (-1))), abs_nonneg (Bf (pt (-1) 1)), abs_nonneg (Bf (pt (-1) (-1)))]
  refine Summable.of_norm_bounded ((summable_exp_abs_two (by positivity :
    (0 : ℝ) < 2 * π * δ)).mul_left B₄) fun m ↦ ?_
  set s : ℝ := if 0 ≤ m 0 then 1 else -1
  set s' : ℝ := if 0 ≤ m 1 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
  have hs' : s' = 1 ∨ s' = -1 := by simp only [s']; split_ifs <;> simp
  have hms : ((m 0 : ℤ) : ℝ) * s = |((m 0 : ℤ) : ℝ)| := by
    simp only [s]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg (by exact_mod_cast h)]
    · rw [mul_neg_one, abs_of_neg (by exact_mod_cast not_le.mp h)]
  have hms' : ((m 1 : ℤ) : ℝ) * s' = |((m 1 : ℤ) : ℝ)| := by
    simp only [s']
    split_ifs with h
    · rw [mul_one, abs_of_nonneg (by exact_mod_cast h)]
    · rw [mul_neg_one, abs_of_neg (by exact_mod_cast not_le.mp h)]
  have hq : pt s s' ∈ jDom := hpt s (by rcases hs with h | h <;> simp [h]) s'
  rw [fcoef_shift hper1 hper2 hdiff m hp hq, norm_mul, Complex.norm_exp]
  have hre : (2 * π * I * ((m 0 : ℂ) * (p.1 - (pt s s').1) + (m 1 : ℂ) *
      (p.2 - (pt s s').2))).re = -(2 * π * δ * (|((m 0 : ℤ) : ℝ)| + |((m 1 : ℤ) : ℝ)|)) := by
    simp only [pt, sub_sub_cancel]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.add_im]
    rw [← hms, ← hms']
    ring
  rw [hre]
  have hle : ‖fcoef F (pt s s') m‖ ≤ B₄ :=
    (TauTrack.norm_mFourierCoeff_torusLift_le (hBf _ hq) m).trans (hB₄ s s' hs hs')
  calc ‖fcoef F (pt s s') m‖ * Real.exp (-(2 * π * δ * (|((m 0 : ℤ) : ℝ)| + |((m 1 : ℤ) : ℝ)|)))
      ≤ B₄ * Real.exp (-(2 * π * δ * (|((m 0 : ℤ) : ℝ)| + |((m 1 : ℤ) : ℝ)|))) := by gcongr
    _ = B₄ * (Real.exp (-(2 * π * δ * |((m 0 : ℤ) : ℝ)|)) *
        Real.exp (-(2 * π * δ * |((m 1 : ℤ) : ℝ)|))) := by
        rw [← Real.exp_add]; congr 2; ring

include hper1 hper2 hdiff in
/-- **The Fourier expansion on the torus**: `F(τ, z) = Σ_m c_m e(m₀τ + m₁z)`. -/
theorem hasSum_fourier {p : ℂ × ℂ} (hp : p ∈ jDom) :
    HasSum (fun m : Fin 2 → ℤ ↦ psiM F m (I, 0) * chiM m p) (F p.1 p.2) := by
  have h := TauTrack.hasSum_mFourier_of_summable (torusSlice_periodic hper1 hper2 p)
    (continuous_torusSlice hdiff hp) (summable_fcoef hper1 hper2 hdiff hp) 0
  have e1 : torusSlice F p 0 = F p.1 p.2 := by simp [torusSlice]
  rw [e1] at h
  convert h using 1
  funext m
  rw [← fcoef_eq hper1 hper2 hdiff m hp]
  simp [fcoef]

/-- The coefficient `c(n, r) = Ψ_{(n, r)}(i, 0)`. -/
noncomputable def coefJ (F : ℂ → ℂ → ℂ) (n r : ℤ) : ℂ := psiM F ![n, r] (I, 0)

include hper1 hper2 hdiff in
/-- **The two-variable Fourier expansion** `F(τ, z) = Σ_{n, r} c(n, r) e(nτ + rz)`. -/
theorem hasSum_coefJ {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ coefJ F nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (F τ z) := by
  have h := hasSum_fourier hper1 hper2 hdiff (p := (τ, z)) hτ
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  convert h using 1
  funext nr
  simp only [Function.comp_apply, coefJ, chiM, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

end TorusExpansion

section PJExpansion

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

theorem pjFun_add_one (τ z : ℂ) : pjFun (τ + 1) z = pjFun τ z := by
  by_cases hτ : 0 < τ.im
  · have hτ' : 0 < (τ + 1).im := by simpa using hτ
    rw [pjFun_of_pos hτ', pjFun_of_pos hτ, pjSeries_add_one hτ]
  · simp [pjFun, hτ]

theorem pjFun_add_one_right (τ z : ℂ) : pjFun τ (z + 1) = pjFun τ z := by
  by_cases hτ : 0 < τ.im
  · rw [pjFun_of_pos hτ, pjFun_of_pos hτ, pjSeries_add_one_right hτ]
  · simp [pjFun, hτ]

theorem pjFun_diff : ∀ p ∈ jDom, DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ pjFun q.1 q.2) p :=
  fun p hp ↦ pjFun_holo p hp

/-- **The Fourier expansion of `P^J`**: `P^J(τ, z) = Σ_{n, r} c(n, r) e(nτ + rz)`. -/
theorem hasSum_coefJ_pjFun {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ coefJ pjFun nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (pjFun τ z) :=
  hasSum_coefJ pjFun_add_one pjFun_add_one_right pjFun_diff hτ z

/-- The decay bound on every horizontal line `Im τ = v ≥ 1`, after reducing `Re τ` mod `1`. -/
theorem norm_pjFun_le_decay {v : ℝ} (hv : 1 ≤ v) (u x y : ℝ) :
    ‖pjFun (u + v * I) (x + y * I)‖ ≤ Real.exp (2 * π * y ^ 2 / v) * (betaDecay v * sEight) := by
  set k : ℤ := round u
  have hper : Function.Periodic (fun τ ↦ pjFun τ (x + y * I)) 1 := fun τ ↦ pjFun_add_one τ _
  have e : pjFun (u + v * I) (x + y * I) = pjFun ((u - k : ℝ) + v * I) (x + y * I) := by
    have h := hper.sub_int_mul_eq (x := ((u : ℂ) + v * I)) k
    rw [← h]
    congr 1
    push_cast
    ring
  have hτ : 0 < (((u - k : ℝ) : ℂ) + v * I).im := by simp; linarith
  rw [e, pjFun_of_pos hτ]
  have hu : |(((u - k : ℝ) : ℂ) + v * I).re| ≤ 1 := by
    have h := abs_sub_round u
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  have hv' : 1 ≤ (((u - k : ℝ) : ℂ) + v * I).im := by simpa using hv
  have h := norm_pjSeries_le_decay hu hv' (x + y * I)
  simpa using h

/-- **The cusp condition**: `c(n, r) = 0` whenever `4n − r² ≤ 0`. The coefficient bound at
height `v`, at `Im z = −rv/2`, gives `|c(n, r)| ≤ e^{(πv/2)(4n − r²)} β(v) S₈ ≤ β(v) S₈ → 0`. -/
theorem coefJ_pjFun_eq_zero {n r : ℤ} (h : 4 * n - r ^ 2 ≤ 0) : coefJ pjFun n r = 0 := by
  have hcont : ∀ p : ℂ × ℂ, 0 < p.1.im → ContinuousAt (fun p : ℂ × ℂ ↦ pjFun p.1 p.2) p :=
    fun p hp ↦ (pjFun_holo p hp).continuousAt
  have hS8 : 0 ≤ sEight := tsum_nonneg fun _ ↦ by positivity
  have key : ∀ v : ℝ, 1 ≤ v → ‖coefJ pjFun n r‖ ≤ betaDecay v * sEight := by
    intro v hv
    have hv0 : 0 < v := by linarith
    set y : ℝ := -(r * v / 2) with hy
    have hb := norm_coef_mul_exp_le (fun τ hτ z ↦ hasSum_coefJ_pjFun hτ z) hcont hv0 y
      (fun u x ↦ norm_pjFun_le_decay hv u x y) n r
    have hS : 0 ≤ betaDecay v * sEight := mul_nonneg (betaDecay_nonneg hv0) hS8
    have hexp : Real.exp (2 * π * y ^ 2 / v) * Real.exp (2 * π * (n * v + r * y)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have e : 2 * π * y ^ 2 / v + 2 * π * (n * v + r * y) =
          π * v / 2 * ((4 * n - r ^ 2 : ℤ) : ℝ) := by
        rw [hy]
        push_cast
        field_simp
        ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h)
    calc ‖coefJ pjFun n r‖
        = ‖coefJ pjFun n r‖ * Real.exp (-(2 * π * (n * v + r * y))) *
            Real.exp (2 * π * (n * v + r * y)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (2 * π * y ^ 2 / v) * (betaDecay v * sEight) *
            Real.exp (2 * π * (n * v + r * y)) := by gcongr
      _ = (Real.exp (2 * π * y ^ 2 / v) * Real.exp (2 * π * (n * v + r * y))) *
            (betaDecay v * sEight) := by ring
      _ ≤ 1 * (betaDecay v * sEight) := by gcongr
      _ = betaDecay v * sEight := one_mul _
  have ht : Tendsto (fun v ↦ betaDecay v * sEight) atTop (𝓝 0) := by
    simpa using tendsto_betaDecay.mul_const sEight
  have h0 : ‖coefJ pjFun n r‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨1, key⟩)
  exact norm_le_zero_iff.mp h0

/-- **The Jacobi Poincaré series `P^J ∈ J^cusp_{10,1}`** (seed `e(τ)θ(2z, 2τ)`, index `1`,
discriminant `4·1 − 0 = 4`). -/
noncomputable def pjJacobi : JacobiForm 10 1 where
  toFun := pjFun
  holo := pjFun_holo
  modular := fun p q r s h _ hτ z ↦ pjFun_modular p q r s h hτ z
  elliptic := pjFun_elliptic
  expansion := ⟨coefJ pjFun, fun n r hc ↦ by
      by_contra h'
      exact hc (coefJ_pjFun_eq_zero (by linarith)),
    fun _ hτ z ↦ hasSum_coefJ_pjFun hτ z⟩

theorem pjJacobi_toFun : pjJacobi.toFun = pjFun := rfl

theorem indexOneC_pj_nonpos : ∀ N ≤ 0, indexOneC (coefJ pjFun) N = 0 := by
  intro N hN
  unfold indexOneC
  split_ifs with h0 h3
  · exact coefJ_pjFun_eq_zero (by rw [zero_pow two_ne_zero]; omega)
  · exact coefJ_pjFun_eq_zero (by rw [one_pow]; omega)
  · rfl

theorem hasSum_jc_pj {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ jc (indexOneC (coefJ pjFun)) nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (pjJacobi.toFun τ z) := by
  have h := hasSum_coefJ_pjFun hτ z
  rw [pjJacobi_toFun]
  convert h using 1
  funext nr
  rw [jc_indexOneC pjJacobi (fun τ hτ z ↦ hasSum_coefJ_pjFun hτ z)]

/-- **The plus form `P₄ ∈ S⁺_{19/2}` of `P^J`.** -/
noncomputable def pjPlus : PlusCuspForm (((9 : ℕ) : ℤ) + 1) :=
  toPlusCuspForm (m := 5) nine_hkm (by norm_num) indexOneC_pj_nonpos pjJacobi
    fun _ hτ z ↦ hasSum_jc_pj hτ z

theorem pjPlus_coeff : pjPlus.coeff = discPart (indexOneC (coefJ pjFun)) := rfl

/-- **`P₄ = β·h`**: `S⁺_{19/2}` is the line `ℂ·h` (`exists_hMu_eq_smul_hTen`). -/
theorem exists_pjPlus_eq_smul_hTen :
    ∃ c : ℂ, pjPlus.coeff 4 = c * hTen.coeff 4 ∧
      ∀ τ : ℂ, pjPlus.hMu0 τ = c * hTen.hMu0 τ ∧ pjPlus.hMu1 τ = c * hTen.hMu1 τ :=
  exists_hMu_eq_smul_hTen pjPlus

end PJExpansion

end TauTrack.ShimuraKohnen
