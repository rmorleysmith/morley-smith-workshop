module

public import TauTrack.ShimuraKohnen.TwistGeneral

/-!
# Round 15, phase B: the twisted kernel of a Kohnen–Zagier datum

A `KDatum` is a `TwistDatum` whose weights are a genus character in the sense the lift needs:
odd under `Q ↦ −Q` (`neg`, `χ_D(−1) = −1` for `D < 0`), invariant under the action of `T` and
`S` on forms (`formT`, `formS`, for `μ ∈ {0, 1}`), with `Σ_{c mod t} W_μ(0, b, c) = 0`
(`zero_sum`, the sum of a non-trivial character), and with the finite identity of
`TwistGeneral` (`sId`).

For such a datum this file proves the facts about the twisted theta and its Taylor coefficients
that round 4 proved at `D = −4` (`TwistPoisson`, CS-2 and the `z`-side), uniformly:
`twThetaD_neg_s` (odd in `s`), `differentiable_twThetaD` (entire in `s`), the kernel `twKerD`
with **`twKerD_S`**, **`twKerD_T`**, `twKerD_even_eq_zero`, the weight-`(λ + ½)` normalisation
`twKerVD` with **`twKerVD_S`**, the series `iteratedDeriv_twThetaD`, `twKerD_eq_tsum`, the bound
`norm_twKerD_le`, the `z`-laws `twThetaD_smulT`, `twThetaD_smulS`, **`twKerD_smulT`**,
**`twKerD_smulS`** (weight `(0, 2λ)` in `z`), and `what_zero_zero`, `twTermD_zero_zero` (no
`(0, 0)` term in the Borcherds form).

No named inputs. No novelty is claimed.

**Links reached.** Round 4's `twKer_S`, `twKer_T`, `twKer_smulS` are the case `D = −4`
(`TwistMinusFour`); the proofs are those of round 4 with `wM4` replaced by the datum's fields.

Sources: Kohnen, *Math. Ann.* 271 (1985), §1 `[memory]`; Gross–Kohnen–Zagier, *Math. Ann.* 278
(1987), §I.2 (properties of `χ_D` on forms) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real UpperHalfPlane MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel.PlusSpace (cpow_half_mul_one_add_I)

/-- **A Kohnen–Zagier datum**: a twist datum whose weights are odd, invariant under `T` and `S`
on forms, sum to `0` over `c mod t` at `a = 0`, and satisfy the finite identity. -/
structure KDatum extends TwistDatum where
  neg : ∀ μ a b c, W μ (-a) (-b) (-c) = -W μ a b c
  formT : ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a b c, W μ a (2 * a + b) (a + b + c) = W μ a b c
  formS : ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a b c, W μ c (-b) a = W μ a b c
  zero_sum : ∀ μ b, ∑ c : Fin t, W μ 0 b ((c : ℕ) : ℤ) = 0
  sId : toTwistDatum.SIdentity

namespace KDatum

variable (T : KDatum)

/-- **The twisted theta is odd in `s`** (`Q ↦ −Q`). -/
theorem twThetaD_neg_s (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) :
    T.twThetaD μ τ z (-s) = -T.twThetaD μ τ z s := by
  unfold TwistDatum.twThetaD
  rw [← (Equiv.neg BQF).tsum_eq, ← tsum_neg]
  refine tsum_congr fun Q ↦ ?_
  simp only [Equiv.neg_apply, TauCeti.BinaryQuadraticForm.neg_a,
    TauCeti.BinaryQuadraticForm.neg_b, TauCeti.BinaryQuadraticForm.neg_c]
  rw [T.neg, sgExp_neg]
  push_cast
  ring

/-- **`s ↦ T_μ(τ, z; s)` is entire.** -/
theorem differentiable_twThetaD {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) :
    Differentiable ℂ (T.twThetaD μ τ z) := by
  intro s₀
  have hτt := T.im_div_t_pos hτ
  set S := ‖s₀‖ + 1
  have hδ : 0 < π * (τ / T.t).im / (4 * majK z) := by have := majK_pos z; positivity
  have hD : DifferentiableOn ℂ (T.twThetaD μ τ z) (Metric.ball 0 S) := by
    show DifferentiableOn ℂ (fun s ↦ ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
      cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im s Q.a Q.b Q.c)) _
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_gauss3 hδ).mul_left (Real.exp (S ^ 2 / (π * (τ / T.t).im * z.im ^ 2))))
      (fun Q ↦ ((differentiable_const _).mul
        (differentiable_sgExp _ _ _ _ _ _ _).cexp).differentiableOn) Metric.isOpen_ball ?_
    intro Q w hw
    rw [norm_mul]
    have hb := norm_sgTerm_le (w := (τ / T.t, z, w)) hτt z.im_pos
      ⟨le_rfl, le_rfl, le_rfl, (mem_ball_zero_iff.mp hw).le⟩ Q
    exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))
  exact hD.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [S]))

/-- The `λ`-th `s`-derivative at `s = 0` of `T_μ(τ, z; s)`. -/
noncomputable def twKerD (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  iteratedDeriv lam (T.twThetaD μ τ z) 0

/-- **The `S`-law of the twisted kernel**:
`K_μ(−1/τ) = τ^λ |τ| i (−iτ/2)^{1/2} (K_0 + (1 − 2μ) K_1)(τ)`. -/
theorem twKerD_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    T.twKerD lam μ (-1 / τ) z = τ ^ lam * (‖τ‖ * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ))) *
      (T.twKerD lam 0 τ z + (1 - 2 * (μ : ℂ)) * T.twKerD lam 1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  set C := (‖τ‖ : ℂ) * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ))
  set σ := 1 - 2 * (μ : ℂ)
  have hfun : (fun s ↦ T.twThetaD μ (-1 / τ) z (τ⁻¹ * s)) =
      fun s ↦ C * (T.twThetaD 0 τ z s + σ * T.twThetaD 1 τ z s) := by
    funext s
    rw [show τ⁻¹ * s = s / τ by field_simp, T.twThetaD_S T.sId hτ z s μ hμ]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twThetaD hτ' z μ).contDiff (n := lam)) τ⁻¹) 0
  have hc0 := (T.differentiable_twThetaD hτ z 0).contDiff (n := lam)
  have hc1 := (T.differentiable_twThetaD hτ z 1).contDiff (n := lam)
  rw [hfun, mul_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hc0.contDiffAt (contDiffAt_const.mul hc1.contDiffAt),
    iteratedDeriv_const_mul_field] at h1
  have hp : τ ^ lam * τ⁻¹ ^ lam = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ0, one_pow]
  unfold twKerD
  linear_combination (-τ ^ lam) * h1 - iteratedDeriv lam (T.twThetaD μ (-1 / τ) z) 0 * hp

/-- **The `T`-law of the twisted kernel**: `K_μ(τ + 1) = e(−μ/4) K_μ(τ)`. -/
theorem twKerD_T (τ : ℂ) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    T.twKerD lam μ (τ + 1) z = cexp (-(π * I * μ / 2)) * T.twKerD lam μ τ z := by
  unfold twKerD
  have h : T.twThetaD μ (τ + 1) z = fun s ↦ cexp (-(π * I * μ / 2)) * T.twThetaD μ τ z s :=
    funext fun s ↦ T.twThetaD_T τ z s μ
  rw [h, iteratedDeriv_const_mul_field]

/-- **Only odd `λ`**: the even Taylor coefficients of the twisted theta vanish. -/
theorem twKerD_even_eq_zero {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) {lam : ℕ}
    (hl : Even lam) : T.twKerD lam μ τ z = 0 := by
  have hc := (T.differentiable_twThetaD hτ z μ).contDiff (n := lam)
  have h1 := congrFun (iteratedDeriv_comp_const_mul hc (-1)) 0
  have hfun : (fun s ↦ T.twThetaD μ τ z (-1 * s)) = fun s ↦ (-1 : ℂ) * T.twThetaD μ τ z s := by
    funext s; rw [neg_one_mul, twThetaD_neg_s, neg_one_mul]
  rw [hfun, iteratedDeriv_const_mul_field, mul_zero, hl.neg_one_pow, one_mul] at h1
  unfold twKerD
  linear_combination (-1 / 2 : ℂ) * h1

/-- The weight-`(λ + ½)` normalisation `√v K_μ(τ, z)`. -/
noncomputable def twKerVD (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  (Real.sqrt τ.im : ℂ) * T.twKerD lam μ τ z

/-- **The kernel `√v K_μ` has weight `λ + ½` and type `ρ*`.** -/
theorem twKerVD_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    T.twKerVD lam μ (-1 / τ) z = τ ^ lam * (Complex.sqrt τ * ((1 + I) / 2)) *
      (T.twKerVD lam 0 τ z + (1 - 2 * (μ : ℂ)) * T.twKerVD lam 1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hn : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hτ0)
  have hpre := prefactor_S hτ 1
  have hsq : Real.sqrt (-1 / τ).im = Real.sqrt τ.im / ‖τ‖ := by
    have h1 : 0 < Real.sqrt (-1 / τ).im := Real.sqrt_pos.mpr (by rw [neg_one_div_im]; positivity)
    have h2 : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr hτ
    have h3 : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
    set A := Real.sqrt (-1 / τ).im
    set B := Real.sqrt τ.im
    set n := ‖τ‖
    rw [eq_div_iff h3.ne']
    rw [div_eq_iff h1.ne', one_div, mul_assoc, inv_mul_eq_div, eq_comm,
      mul_div_assoc', div_eq_one_iff_eq h2.ne'] at hpre
    linarith
  unfold twKerVD
  rw [T.twKerD_S hτ z lam μ hμ, hsq, ← cpow_half_mul_one_add_I hτ]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The `T`-law of `√v K_μ`.** -/
theorem twKerVD_T (τ : ℂ) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    T.twKerVD lam μ (τ + 1) z = cexp (-(π * I * μ / 2)) * T.twKerVD lam μ τ z := by
  unfold twKerVD
  rw [T.twKerD_T, show (τ + 1).im = τ.im by simp]
  ring

/-! ## The Taylor coefficients as series -/

/-- **The `s`-derivatives of the twisted theta, termwise.** -/
theorem iteratedDeriv_twThetaD {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (n : ℕ) :
    iteratedDeriv n (T.twThetaD μ τ z) = fun s ↦ ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ n *
        cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im s Q.a Q.b Q.c)) := by
  induction n with
  | zero =>
    funext s
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hτt := T.im_div_t_pos hτ
    set S := ‖s‖ + 1
    have hδ : 0 < π * (τ / T.t).im / (4 * majK z) := by have := majK_pos z; positivity
    have hsum := Complex.hasSum_deriv_of_summable_norm (U := Metric.ball 0 S) (z := s)
      (F := fun (Q : BQF) (w : ℂ) ↦ (T.W μ Q.a Q.b Q.c : ℂ) *
        (qz z.re z.im Q.a Q.b Q.c ^ n *
          cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im w Q.a Q.b Q.c)))
      (((summable_gauss3 hδ).mul_left
        (Real.exp ((S + 1) ^ 2 / (π * (τ / T.t).im * z.im ^ 2)))).mul_left (n.factorial : ℝ))
      (fun Q ↦ ((differentiable_const _).mul ((differentiable_const _).mul
        (differentiable_sgExp _ _ _ _ _ _ _).cexp)).differentiableOn)
      Metric.isOpen_ball (fun Q w hw ↦ ?_) (mem_ball_zero_iff.mpr (lt_add_one _))
    · beta_reduce at hsum
      rw [← hsum.tsum_eq]
      refine tsum_congr fun Q ↦ ?_
      have hd := (((hasDerivAt_sgExp (τ / T.t).re (τ / T.t).im z.re z.im Q.a Q.b Q.c
        s).cexp).const_mul (qz z.re z.im Q.a Q.b Q.c ^ n)).const_mul (T.W μ Q.a Q.b Q.c : ℂ)
      rw [hd.deriv]
      ring
    · rw [norm_mul]
      have hb := norm_qz_pow_mul_le (τ := τ / T.t) (w := w) hτt z.im_pos
        ⟨le_rfl, le_rfl, le_rfl, (mem_ball_zero_iff.mp hw).le⟩ n Q
      exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
        (le_of_eq (one_mul _))

/-- **The twisted kernel as a series**: `K_μ^{(λ)}(τ, z) = Σ_Q W_μ(Q) (Q(z,1)/y²)^λ e^{sgExp}`
at `τ/t` and `s = 0`. -/
theorem twKerD_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    T.twKerD lam μ τ z = ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)) := by
  unfold twKerD
  rw [T.iteratedDeriv_twThetaD hτ z μ lam]

/-- **The theta side of CS-3**: `K_μ^{(λ)}` is bounded on `Im τ ≥ t v₀`, `Im z ≥ y₀`,
`majK z ≤ M`, uniformly in `Re τ`. -/
theorem norm_twKerD_le {v₀ y₀ M : ℝ} (hv₀ : 0 < v₀) (hy₀ : 0 < y₀) (hM : 0 < M) {τ : ℂ}
    {z : ℍ} (hτ : v₀ ≤ (τ / T.t).im) (hz : y₀ ≤ z.im) (hK : majK z ≤ M) (lam : ℕ) (μ : ℤ) :
    ‖T.twKerD lam μ τ z‖ ≤ lam.factorial * (Real.exp (1 / (π * v₀ * y₀ ^ 2)) *
      ∑' Q : BQF,
        Real.exp (-(π * v₀ / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have hτ' : 0 < τ.im := by
    have h := hv₀.trans_le hτ
    rw [div_natCast_im] at h
    have ht : (0 : ℝ) < T.t := by exact_mod_cast T.t_pos
    exact (div_pos_iff_of_pos_right ht).mp h
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  have hs := ((summable_gauss3 hδ).mul_left
    (Real.exp (1 / (π * v₀ * y₀ ^ 2)))).mul_left (lam.factorial : ℝ)
  rw [T.twKerD_eq_tsum hτ' z lam μ, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_of_norm_bounded hs.hasSum fun Q ↦ ?_
  rw [norm_mul]
  have hb := norm_qz_pow_mul_le (τ := τ / T.t) (w := 0) (S := 0) hv₀ hy₀
    ⟨hτ, hz, hK, by simp⟩ lam Q
  rw [zero_add, one_pow] at hb
  exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
    (le_of_eq (one_mul _))

/-! ## The `z`-side: weight `(0, 2λ)` in `z` -/

/-- **`T` in `z`**: `T_μ(τ, z + 1; s) = T_μ(τ, z; s)`. -/
theorem twThetaD_smulT (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (s : ℂ) :
    T.twThetaD μ τ (ModularGroup.T • z) s = T.twThetaD μ τ z s := by
  unfold TwistDatum.twThetaD
  rw [smulT_re, smulT_im]
  simp_rw [sgExp_z_T]
  conv_rhs => rw [← ShimuraKohnen.formT.tsum_eq]
  refine tsum_congr fun Q ↦ ?_
  simp only [ShimuraKohnen.formT, Equiv.coe_fn_mk]
  rw [T.formT μ hμ Q.a Q.b Q.c]

/-- **`S` in `z`**: `T_μ(τ, −1/z; s) = T_μ(τ, z; s z̄²)`. -/
theorem twThetaD_smulS (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (s : ℂ) :
    T.twThetaD μ τ (ModularGroup.S • z) s =
      T.twThetaD μ τ z (s * ((z.re : ℂ) - z.im * I) ^ 2) := by
  unfold TwistDatum.twThetaD
  rw [smulS_re, smulS_im]
  simp_rw [sgExp_z_S _ _ z.re z.im z.im_pos.ne']
  conv_rhs => rw [← ShimuraKohnen.formS.tsum_eq]
  refine tsum_congr fun Q ↦ ?_
  simp only [ShimuraKohnen.formS, Equiv.coe_fn_mk]
  rw [T.formS μ hμ Q.a Q.b Q.c]

theorem twKerD_smulT (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) :
    T.twKerD lam μ τ (ModularGroup.T • z) = T.twKerD lam μ τ z := by
  unfold twKerD
  rw [show T.twThetaD μ τ (ModularGroup.T • z) = T.twThetaD μ τ z from
    funext fun s ↦ T.twThetaD_smulT μ hμ τ z s]

/-- **The kernel has weight `(0, 2λ)` in `z`**: `K_μ(τ, −1/z) = z̄^{2λ} K_μ(τ, z)`. -/
theorem twKerD_smulS {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (z : ℍ) :
    T.twKerD lam μ τ (ModularGroup.S • z) =
      ((z.re : ℂ) - z.im * I) ^ (2 * lam) * T.twKerD lam μ τ z := by
  unfold twKerD
  have h : T.twThetaD μ τ (ModularGroup.S • z) =
      fun s ↦ T.twThetaD μ τ z (((z.re : ℂ) - z.im * I) ^ 2 * s) :=
    funext fun s ↦ by rw [T.twThetaD_smulS μ hμ τ z s, mul_comm]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twThetaD hτ z μ).contDiff (n := lam)) (((z.re : ℂ) - z.im * I) ^ 2)) 0
  rw [h, h1, mul_zero, ← pow_mul]

/-! ## No `(0, 0)` term -/

/-- **`Ŵ_μ(0, b, 0) = Σ_{c mod t} W_μ(0, b, c) = 0`.** -/
theorem what_zero_zero (μ b : ℤ) : T.what μ 0 b 0 = 0 := by
  unfold TwistDatum.what
  have h : ((∑ c : Fin T.t, T.W μ 0 b ((c : ℕ) : ℤ) : ℤ) : ℂ) = 0 := by
    rw [T.zero_sum μ b, Int.cast_zero]
  push_cast at h
  simpa using h

theorem twTermD_zero_zero (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) : T.twTermD μ τ z s (0, 0) = 0 := by
  unfold TwistDatum.twTermD
  simp only [Int.cast_zero, zero_div, T.what_zero_zero, zero_mul, Finset.sum_const_zero,
    mul_zero]

end KDatum

end TauTrack.ShimuraKohnen
