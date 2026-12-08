import TauTrack.S73.DyadicBlowup

/-!
# The infinite dyadic model: local existence, uniqueness and blow-up (S73 F2, §16)

S73-PLAN §4, §9.2 and §16. `DyadicBlowup.lifespan_le` bounds the lifespan of any *regular
solution* of the inviscid dyadic model `a_j' = λ^{j−1} a_{j−1}² − λ^j a_j a_{j+1}`. Here
solutions are constructed, so that the bound becomes a blow-up theorem.

The space is `X = {a : sup_j λ^j |a_j| < ∞}`: in the variables `b_j = λ^j a_j` it is the Banach
space `ℕ →ᵇ ℝ` (`Seq`) with the sup norm, matching the decay `|a_j| ≤ K λ^{−j}` of `Decays`.

* `Phi`, `norm_Phi_le`, `dist_Phi_le`: the rescaled field `Φ(b)_j = λ b_{j−1}² − λ⁻¹ b_j b_{j+1}`
  is a bounded quadratic map, `‖Φ(b)‖ ≤ C ‖b‖²`, `C = |λ| + |λ|⁻¹`, Lipschitz on balls.
* `exists_local`: **local existence** by Picard–Lindelöf for the clamped field `Φ ∘ clamp_R`
  (bounded and globally Lipschitz) and the mean value theorem: data of norm `≤ R` give a
  solution on `(s − ε, s + ε)`, `ε = 1/(4CR)`, of norm `≤ 2R`.
* `eqOn_sol`: **uniqueness** on open intervals (Gronwall); `dist_sol_le`: **Lipschitz dependence
  on the data**, `‖y(t) − z(t)‖ ≤ ‖y(a) − z(a)‖ e^{2CM(t − a)}` for solutions of norm `≤ M`.
* `field_amp`, `regularSolution_amp`: a solution of norm `≤ M` is a `RegularSolution` with
  `|a_j| ≤ M λ^{−j}`; `weights_inv`: `ρ = λ⁻¹` satisfies the weights of `DyadicBlowup` for every
  `q ∈ (1, λ)`.
* `lifespan_le_sol`: `lifespan_le` for every solution, with no norm bound assumed.
* `Reach`, `Tmax`, `add_mem_reach`: the maximal time, and **continuation**: a solution that stays
  of norm `≤ M` on `[0, T)` extends to `T + ε(M + 1)/2` (restart near `T`, glue by uniqueness).
* `blowup`: **for `H(0) = ∑ q^j a_j(0) > 0`, `0 < Tmax ≤ 1/((q − 1)(1 − q/λ) H(0))`**, solutions
  exist on `(−δ, T)` for all `T < Tmax`, and the norm `sup_j λ^j |a_j(t)|` is unbounded as
  `t → Tmax`.
* `blowup_of_nonneg`: non-negative non-zero data blow up; `blowup_unit`: from one excited shell
  `a(0) = (1, 0, 0, …)` the solution blows up before `4λ/(λ − 1)²` (`8` for `λ = 2`).

Classical: finite-time blow-up of the inviscid dyadic model is due to Katz–Pavlović (Trans. AMS
357, 2005), Kiselev–Zlatoš (IMRN 2005), Waleffe (Proc. AMS 134, 2006) and Cheskidov (Trans. AMS
360, 2008), with local well-posedness in the same weighted spaces. The existence theory here is
the standard Banach-space ODE argument (Mathlib's Picard–Lindelöf and Gronwall uniqueness).
The viscous model of `DyadicViscous` is not covered: its dissipation `ν κ^j` is unbounded on `X`.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction NNReal

namespace TauTrack.S73.DyadicExistence

open DyadicBlowup

/-- The state space: bounded sequences `b`, standing for `a_j = λ^{−j} b_j`. -/
abbrev Seq := ℕ →ᵇ ℝ

variable {lam : ℝ}

/-! ### The rescaled field -/

/-- The constant `C = |λ| + |λ|⁻¹`. -/
noncomputable def C (lam : ℝ) : ℝ := |lam| + |lam|⁻¹

lemma C_nonneg (lam : ℝ) : 0 ≤ C lam := by unfold C; positivity

lemma C_pos (hlam : lam ≠ 0) : 0 < C lam := by
  unfold C; have := abs_pos.2 hlam; positivity

/-- The field in the variables `b_j = λ^j a_j`: `Φ(b)_j = λ b_{j−1}² − λ⁻¹ b_j b_{j+1}`. -/
noncomputable def phiFun (lam : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 0 else lam * b (j - 1) ^ 2) - lam⁻¹ * b j * b (j + 1)

lemma abs_sub_le' (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

lemma abs_phiFun_le {b : ℕ → ℝ} {R : ℝ} (hb : ∀ i, |b i| ≤ R) (j : ℕ) :
    |phiFun lam b j| ≤ C lam * R ^ 2 := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (hb 0)
  have h1 : |(if j = 0 then 0 else lam * b (j - 1) ^ 2 : ℝ)| ≤ |lam| * R ^ 2 := by
    split_ifs
    · simp only [abs_zero]; positivity
    · rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb _) 2) (abs_nonneg _)
  have h2 : |lam⁻¹ * b j * b (j + 1)| ≤ |lam|⁻¹ * R ^ 2 := by
    rw [abs_mul, abs_mul, abs_inv, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j) (by positivity)) (hb _) (abs_nonneg _)
      (by positivity)
  calc |phiFun lam b j| ≤ |(if j = 0 then 0 else lam * b (j - 1) ^ 2 : ℝ)| +
        |lam⁻¹ * b j * b (j + 1)| := abs_sub_le' _ _
    _ ≤ |lam| * R ^ 2 + |lam|⁻¹ * R ^ 2 := add_le_add h1 h2
    _ = C lam * R ^ 2 := by unfold C; ring

lemma abs_phiFun_sub_le {b c : ℕ → ℝ} {R D : ℝ} (hb : ∀ i, |b i| ≤ R) (hc : ∀ i, |c i| ≤ R)
    (hbc : ∀ i, |b i - c i| ≤ D) (j : ℕ) :
    |phiFun lam b j - phiFun lam c j| ≤ 2 * C lam * R * D := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (hb 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hbc 0)
  have key : phiFun lam b j - phiFun lam c j =
      (if j = 0 then 0 else lam * ((b (j - 1) - c (j - 1)) * (b (j - 1) + c (j - 1)))) -
        lam⁻¹ * (b j * (b (j + 1) - c (j + 1)) + (b j - c j) * c (j + 1)) := by
    unfold phiFun; split_ifs <;> ring
  rw [key]
  have h1 : |(if j = 0 then 0 else lam * ((b (j - 1) - c (j - 1)) * (b (j - 1) + c (j - 1))) :
      ℝ)| ≤ |lam| * (D * (2 * R)) := by
    split_ifs
    · simp only [abs_zero]; positivity
    · rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hbc _) ?_ (abs_nonneg _) hD) (abs_nonneg _)
      calc |b (j - 1) + c (j - 1)| ≤ |b (j - 1)| + |c (j - 1)| := abs_add_le _ _
        _ ≤ R + R := add_le_add (hb _) (hc _)
        _ = 2 * R := by ring
  have h2 : |lam⁻¹ * (b j * (b (j + 1) - c (j + 1)) + (b j - c j) * c (j + 1))| ≤
      |lam|⁻¹ * (2 * R * D) := by
    rw [abs_mul, abs_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |b j * (b (j + 1) - c (j + 1)) + (b j - c j) * c (j + 1)|
        ≤ |b j| * |b (j + 1) - c (j + 1)| + |b j - c j| * |c (j + 1)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ R * D + D * R := add_le_add (mul_le_mul (hb j) (hbc _) (abs_nonneg _) hR)
          (mul_le_mul (hbc j) (hc _) (abs_nonneg _) hD)
      _ = 2 * R * D := by ring
  calc _ ≤ _ := abs_sub_le' _ _
    _ ≤ |lam| * (D * (2 * R)) + |lam|⁻¹ * (2 * R * D) := add_le_add h1 h2
    _ = 2 * C lam * R * D := by unfold C; ring

lemma abs_le_norm (b : Seq) (i : ℕ) : |b i| ≤ ‖b‖ := by
  rw [← Real.norm_eq_abs]; exact b.norm_coe_le_norm i

/-- The rescaled dyadic field `Φ`, a bounded quadratic map of `ℕ →ᵇ ℝ`. -/
noncomputable def Phi (lam : ℝ) (b : Seq) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (phiFun lam b) (C lam * ‖b‖ ^ 2)
    fun j => by rw [Real.norm_eq_abs]; exact abs_phiFun_le (fun i => abs_le_norm b i) j

lemma Phi_apply (b : Seq) (j : ℕ) : Phi lam b j = phiFun lam b j := rfl

lemma norm_Phi_le {b : Seq} {R : ℝ} (hb : ‖b‖ ≤ R) : ‖Phi lam b‖ ≤ C lam * R ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg b).trans hb
  refine (BoundedContinuousFunction.norm_le (by have := C_nonneg lam; positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs, Phi_apply]
  exact abs_phiFun_le (fun i => (abs_le_norm b i).trans hb) j

lemma dist_Phi_le {b c : Seq} {R : ℝ} (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) :
    dist (Phi lam b) (Phi lam c) ≤ 2 * C lam * R * dist b c := by
  have hR : 0 ≤ R := (norm_nonneg b).trans hb
  refine (BoundedContinuousFunction.dist_le
    (by have := C_nonneg lam; have := dist_nonneg (x := b) (y := c); positivity)).2 fun j => ?_
  rw [Real.dist_eq, Phi_apply, Phi_apply]
  refine abs_phiFun_sub_le (fun i => (abs_le_norm b i).trans hb)
    (fun i => (abs_le_norm c i).trans hc) (fun i => ?_) j
  rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist i

lemma lipschitzOnWith_Phi (R : ℝ≥0) :
    LipschitzOnWith (Real.toNNReal (2 * C lam * R)) (Phi lam) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun b hb c hc => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hb hc
  rw [Real.coe_toNNReal _ (by have := C_nonneg lam; positivity)]
  exact dist_Phi_le hb hc

/-! ### Local existence -/

/-- Clamping to `[−R, R]`. -/
noncomputable def clampF (R x : ℝ) : ℝ := max (-R) (min R x)

lemma abs_clampF_le' (R x : ℝ) : |clampF R x| ≤ |R| := by
  unfold clampF
  exact abs_le.2 ⟨(neg_le_neg (le_abs_self R)).trans (le_max_left _ _),
    max_le (neg_le_abs R) ((min_le_left _ _).trans (le_abs_self R))⟩

lemma clampF_of_abs_le {R x : ℝ} (h : |x| ≤ R) : clampF R x = x := by
  unfold clampF
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

lemma abs_clampF_sub_le (R x y : ℝ) : |clampF R x - clampF R y| ≤ |x - y| := by
  unfold clampF
  rw [max_comm (-R), max_comm (-R)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

/-- Coordinatewise clamping of a bounded sequence to `[−R, R]`. -/
noncomputable def clampS (R : ℝ) (b : Seq) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j => clampF R (b j)) |R|
    fun j => by rw [Real.norm_eq_abs]; exact abs_clampF_le' R (b j)

lemma clampS_apply (R : ℝ) (b : Seq) (j : ℕ) : clampS R b j = clampF R (b j) := rfl

lemma norm_clampS_le {R : ℝ} (hR : 0 ≤ R) (b : Seq) : ‖clampS R b‖ ≤ R := by
  refine (BoundedContinuousFunction.norm_le hR).2 fun j => ?_
  rw [Real.norm_eq_abs, clampS_apply]
  exact (abs_clampF_le' R _).trans_eq (abs_of_nonneg hR)

lemma clampS_of_norm_le {R : ℝ} {b : Seq} (h : ‖b‖ ≤ R) : clampS R b = b := by
  ext j
  rw [clampS_apply]
  exact clampF_of_abs_le ((abs_le_norm b j).trans h)

lemma dist_clampS_le (R : ℝ) (b c : Seq) : dist (clampS R b) (clampS R c) ≤ dist b c := by
  refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun j => ?_
  rw [Real.dist_eq, clampS_apply, clampS_apply]
  refine (abs_clampF_sub_le R _ _).trans ?_
  rw [← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist j

/-- The cut-off field `Φ ∘ clamp_R`: bounded and globally Lipschitz, equal to `Φ` on the ball of
radius `R`. -/
noncomputable def PhiC (lam R : ℝ) (b : Seq) : Seq := Phi lam (clampS R b)

lemma norm_PhiC_le {R : ℝ} (hR : 0 ≤ R) (b : Seq) : ‖PhiC lam R b‖ ≤ C lam * R ^ 2 :=
  norm_Phi_le (norm_clampS_le hR b)

lemma lipschitzWith_PhiC {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith (Real.toNNReal (2 * C lam * R)) (PhiC lam R) := by
  refine LipschitzWith.of_dist_le_mul fun b c => ?_
  rw [Real.coe_toNNReal _ (by have := C_nonneg lam; positivity)]
  calc dist (PhiC lam R b) (PhiC lam R c)
      ≤ 2 * C lam * R * dist (clampS R b) (clampS R c) :=
        dist_Phi_le (norm_clampS_le hR b) (norm_clampS_le hR c)
    _ ≤ 2 * C lam * R * dist b c :=
        mul_le_mul_of_nonneg_left (dist_clampS_le R b c) (by have := C_nonneg lam; positivity)

/-- The local existence time `ε(R) = 1/(4 C R)` for data of norm at most `R`. -/
noncomputable def eps (lam R : ℝ) : ℝ := 1 / (4 * C lam * R)

lemma eps_pos (hlam : lam ≠ 0) {R : ℝ} (hR : 0 < R) : 0 < eps lam R := by
  unfold eps; have := C_pos hlam; positivity

/-- **Local existence** (Picard–Lindelöf in `ℕ →ᵇ ℝ`): data of norm at most `R` at time `s` give
a solution of `b' = Φ(b)` on `(s − ε(R), s + ε(R))`, of norm at most `2R`. -/
theorem exists_local (hlam : lam ≠ 0) {R : ℝ} (hR : 0 < R) {b₀ : Seq} (hb₀ : ‖b₀‖ ≤ R)
    (s : ℝ) :
    ∃ y : ℝ → Seq, y s = b₀ ∧ ∀ t ∈ Ioo (s - eps lam R) (s + eps lam R),
      HasDerivAt y (Phi lam (y t)) t ∧ ‖y t‖ ≤ 2 * R := by
  set e := eps lam R with he_def
  have hC := C_pos hlam
  have he : 0 < e := eps_pos hlam hR
  set L : ℝ≥0 := Real.toNNReal (C lam * (2 * R) ^ 2)
  have hL : (L : ℝ) = C lam * (2 * R) ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hLe : (L : ℝ) * e = R := by
    rw [hL, he_def, eps]; field_simp; ring
  have hs : s ∈ Icc (s - e) (s + e) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun _ => PhiC lam (2 * R)) (⟨s, hs⟩ : Icc (s - e) (s + e)) b₀
      (Real.toNNReal R) 0 L (Real.toNNReal (2 * C lam * (2 * R))) := by
    refine IsPicardLindelof.of_time_independent (fun b _ => ?_)
      (lipschitzWith_PhiC (by linarith)).lipschitzOnWith ?_
    · rw [hL]; exact norm_PhiC_le (by linarith) b
    · have h1 : max (s + e - s) (s - (s - e)) = e := by
        rw [add_sub_cancel_left, sub_sub_cancel, max_self]
      simp only [NNReal.coe_zero, sub_zero, Real.coe_toNNReal R hR.le]
      rw [h1, hLe]
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy0' : y s = b₀ := hy0
  have hyd : ∀ t ∈ Ioo (s - e) (s + e), HasDerivAt y (PhiC lam (2 * R) (y t)) t := fun t ht =>
    (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨y, hy0', fun t ht => ?_⟩
  have hsI : s ∈ Ioo (s - e) (s + e) := ⟨by linarith, by linarith⟩
  have hmv : ‖y t - y s‖ ≤ (L : ℝ) * ‖t - s‖ :=
    (convex_Ioo (s - e) (s + e)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hyd x hx).hasDerivWithinAt)
      (fun x _ => by rw [hL]; exact norm_PhiC_le (by linarith) _) hsI ht
  have hts : ‖t - s‖ ≤ e := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hnorm : ‖y t‖ ≤ 2 * R := by
    have h1 : ‖y t‖ ≤ ‖y t - y s‖ + ‖y s‖ := norm_le_norm_sub_add _ _
    have h2 : (L : ℝ) * ‖t - s‖ ≤ L * e := mul_le_mul_of_nonneg_left hts L.2
    rw [hy0'] at h1 hmv
    linarith
  refine ⟨?_, hnorm⟩
  have := hyd t ht
  rwa [PhiC, clampS_of_norm_le hnorm] at this

/-! ### Uniqueness -/

/-- **Uniqueness**: two solutions of `b' = Φ(b)` on an open interval that agree at one time agree
on the interval (Gronwall, with `Φ` Lipschitz on the ball containing both on a compact piece). -/
theorem eqOn_sol {a b t₀ : ℝ} {y z : ℝ → Seq} (ht₀ : t₀ ∈ Ioo a b)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (Phi lam (y t)) t)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z (Phi lam (z t)) t) (h0 : y t₀ = z t₀) :
    EqOn y z (Ioo a b) := by
  intro t ht
  set a' := (a + min t₀ t) / 2 with ha'
  set b' := (max t₀ t + b) / 2 with hb'
  have ham : a < min t₀ t := lt_min ht₀.1 ht.1
  have hMb : max t₀ t < b := max_lt ht₀.2 ht.2
  have hsub : Icc a' b' ⊆ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1, min_le_left t₀ t], by linarith [hx.2, le_max_left t₀ t]⟩
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun x hx => (hy x (hsub hx)).continuousAt.continuousWithinAt)
  obtain ⟨Rz, hRz⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun x hx => (hz x (hsub hx)).continuousAt.continuousWithinAt)
  set R : ℝ≥0 := Real.toNNReal (max Ry Rz)
  have hmem : ∀ (w : ℝ → Seq) (Rw : ℝ), Rw ≤ max Ry Rz → (∀ x ∈ Icc a' b', ‖w x‖ ≤ Rw) →
      ∀ x ∈ Ioo a' b', w x ∈ Metric.closedBall (0 : Seq) R := by
    intro w Rw hRw hw x hx
    rw [mem_closedBall_zero_iff]
    exact ((hw x (Ioo_subset_Icc_self hx)).trans hRw).trans (Real.le_coe_toNNReal _)
  have hin : ∀ x, x = t₀ ∨ x = t → x ∈ Ioo a' b' := by
    rintro x (h | h) <;> rw [h]
    · exact ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
    · exact ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => Phi lam)
    (s := fun _ => Metric.closedBall (0 : Seq) R) (fun _ _ => lipschitzOnWith_Phi R)
    (hin t₀ (Or.inl rfl))
    (fun x hx => ⟨hy x (hsub (Ioo_subset_Icc_self hx)), hmem y Ry (le_max_left _ _) hRy x hx⟩)
    (fun x hx => ⟨hz x (hsub (Ioo_subset_Icc_self hx)), hmem z Rz (le_max_right _ _) hRz x hx⟩)
    h0 (hin t (Or.inr rfl))

/-- **Lipschitz dependence on the data** (Gronwall): two solutions of `b' = Φ(b)` on `[a, b]` of
norm at most `M` satisfy `‖y(t) − z(t)‖ ≤ ‖y(a) − z(a)‖ e^{2CM(t − a)}`; along them `Φ` agrees
with the cut-off field `Φ ∘ clamp_M`, which is `2CM`-Lipschitz. -/
theorem dist_sol_le {a b M : ℝ} (hM : 0 ≤ M) {y z : ℝ → Seq}
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (Phi lam (y t)) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (Phi lam (z t)) t)
    (hyM : ∀ t ∈ Icc a b, ‖y t‖ ≤ M) (hzM : ∀ t ∈ Icc a b, ‖z t‖ ≤ M) :
    ∀ t ∈ Icc a b, dist (y t) (z t) ≤ dist (y a) (z a) * Real.exp (2 * C lam * M * (t - a)) := by
  have hK : (Real.toNNReal (2 * C lam * M) : ℝ) = 2 * C lam * M :=
    Real.coe_toNNReal _ (by have := C_nonneg lam; positivity)
  have h := dist_le_of_trajectories_ODE (v := fun _ => PhiC lam M)
    (K := Real.toNNReal (2 * C lam * M)) (f := y) (g := z) (a := a) (b := b)
    (δ := dist (y a) (z a)) (fun _ => lipschitzWith_PhiC hM)
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      show HasDerivWithinAt y (PhiC lam M (y t)) (Ici t) t
      rw [PhiC, clampS_of_norm_le (hyM t (Ico_subset_Icc_self ht))]
      exact (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      show HasDerivWithinAt z (PhiC lam M (z t)) (Ici t) t
      rw [PhiC, clampS_of_norm_le (hzM t (Ico_subset_Icc_self ht))]
      exact (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    le_rfl
  intro t ht
  have := h t ht
  rwa [hK] at this

/-! ### Back to the dyadic amplitudes -/

/-- The dyadic amplitudes `a_j(t) = λ^{−j} b_j(t)` of a curve of rescaled states. -/
noncomputable def amp (lam : ℝ) (y : ℝ → Seq) (j : ℕ) (t : ℝ) : ℝ := lam⁻¹ ^ j * y t j

lemma field_amp (hlam : lam ≠ 0) (b : Seq) (j : ℕ) :
    field lam (fun i => lam⁻¹ ^ i * b i) j = lam⁻¹ ^ j * Phi lam b j := by
  rw [Phi_apply]
  rcases j with _ | j
  · simp [field, phiFun]
    ring
  · simp only [field, inflow_succ, phiFun, Nat.add_sub_cancel, add_eq_zero, one_ne_zero,
      and_false, ite_false, inv_pow]
    field_simp
    ring

/-- **Solutions are regular solutions**: a solution in `ℕ →ᵇ ℝ` of norm at most `M` on `(t₀, T)`
gives a `DyadicBlowup.RegularSolution` with decay `|a_j| ≤ M λ^{−j}`. -/
theorem regularSolution_amp (hlam : 0 < lam) {y : ℝ → Seq} {t₀ T M : ℝ}
    (hy : ∀ t ∈ Ioo t₀ T, HasDerivAt y (Phi lam (y t)) t) (hM : ∀ t ∈ Ioo t₀ T, ‖y t‖ ≤ M) :
    RegularSolution lam M lam⁻¹ t₀ T (amp lam y) where
  hasDerivAt j t ht := by
    have h := ((BoundedContinuousFunction.evalCLM ℝ j).hasFDerivAt.comp_hasDerivAt t
      (hy t ht)).const_mul (lam⁻¹ ^ j)
    rw [show (fun i => amp lam y i t) = fun i => lam⁻¹ ^ i * y t i from rfl,
      field_amp hlam.ne']
    exact h
  decays t ht j := by
    have hp : 0 < lam⁻¹ ^ j := pow_pos (inv_pos.2 hlam) j
    calc |amp lam y j t| = lam⁻¹ ^ j * |y t j| := by rw [amp, abs_mul, abs_of_pos hp]
      _ ≤ lam⁻¹ ^ j * M := mul_le_mul_of_nonneg_left ((abs_le_norm _ j).trans (hM t ht)) hp.le
      _ = M * lam⁻¹ ^ j := mul_comm _ _

lemma weights_inv (hlam : 1 < lam) {q : ℝ} (hq : 1 < q) (hql : q < lam) :
    Weights lam q lam⁻¹ where
  one_lt_lam := hlam
  one_lt_q := hq
  q_lt_lam := hql
  rho_pos := inv_pos.2 (by linarith)
  key := by
    have hl : 0 < lam := by linarith
    have e : q * lam * lam⁻¹ ^ 2 = q / lam := by field_simp
    rw [e, div_lt_one hl]
    exact hql

/-- The linear moment `H = ∑ q^j a_j` of a rescaled state. -/
noncomputable def moment (lam q : ℝ) (b : Seq) : ℝ := ∑' j, q ^ j * (lam⁻¹ ^ j * b j)

/-- The lifespan bound `T* = 1/((q − 1)(1 − q/λ) H)`. -/
noncomputable def Tstar (lam q : ℝ) (b : Seq) : ℝ := 1 / ((q - 1) * (1 - q / lam) * moment lam q b)

/-- **`DyadicBlowup.lifespan_le` for solutions in `ℕ →ᵇ ℝ`**: no bound on the norm is assumed;
on each compact piece of the interval the solution is bounded, hence regular. -/
theorem lifespan_le_sol (hlam : 1 < lam) {q : ℝ} (hq : 1 < q) (hql : q < lam) {δ T : ℝ}
    (hδ : 0 < δ) {y : ℝ → Seq} (hy : ∀ t ∈ Ioo (-δ) T, HasDerivAt y (Phi lam (y t)) t)
    (hH : 0 < moment lam q (y 0)) : T ≤ Tstar lam q (y 0) := by
  have hc : 0 < (q - 1) * (1 - q / lam) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hql))
  have hTs : 0 < Tstar lam q (y 0) := by unfold Tstar; positivity
  refine le_of_forall_lt_imp_le_of_dense fun T' hT' => ?_
  rcases le_or_gt T' 0 with h | h
  · linarith
  · have hsub : Icc (-δ / 2) T' ⊆ Ioo (-δ) T := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun x hx => (hy x (hsub hx)).continuousAt.continuousWithinAt)
    have hs := regularSolution_amp (by linarith) (t₀ := -δ / 2) (T := T')
      (fun t ht => hy t (hsub (Ioo_subset_Icc_self ht))) (fun t ht => hM t (Ioo_subset_Icc_self ht))
    have hH' : 0 < ∑' j, q ^ j * amp lam y j 0 := by simpa only [moment, amp] using hH
    have h := lifespan_le (weights_inv hlam hq hql) hs (by linarith) hH'
    rw [Tstar, moment]
    simpa only [amp] using h

/-! ### The maximal time and blow-up -/

/-- The times reached by solutions from `b₀`: `T` such that some solution with `b(0) = b₀` lives
on `(−δ, T)` for some `δ > 0`. -/
def Reach (lam : ℝ) (b₀ : Seq) : Set ℝ :=
  {T | ∃ δ > 0, ∃ y : ℝ → Seq, y 0 = b₀ ∧ ∀ t ∈ Ioo (-δ) T, HasDerivAt y (Phi lam (y t)) t}

/-- **The maximal existence time** of the solution from `b₀`. -/
noncomputable def Tmax (lam : ℝ) (b₀ : Seq) : ℝ := sSup (Reach lam b₀)

variable {b₀ : Seq}

lemma reach_mono {T T' : ℝ} (h : T' ≤ T) (hT : T ∈ Reach lam b₀) : T' ∈ Reach lam b₀ := by
  obtain ⟨δ, hδ, y, hy0, hy⟩ := hT
  exact ⟨δ, hδ, y, hy0, fun t ht => hy t ⟨ht.1, ht.2.trans_le h⟩⟩

lemma eps_mem_reach (hlam : lam ≠ 0) {R : ℝ} (hR : 0 < R) (hb₀ : ‖b₀‖ ≤ R) :
    eps lam R ∈ Reach lam b₀ := by
  obtain ⟨y, hy0, hy⟩ := exists_local hlam hR hb₀ 0
  refine ⟨eps lam R, eps_pos hlam hR, y, hy0, fun t ht => (hy t ?_).1⟩
  simpa only [zero_sub, zero_add] using ht

/-- **Continuation**: a solution on `(−δ, T)` that stays of norm at most `M` on `[0, T)` extends
past `T`, by `ε(M + 1)/2`. Restart at `s ≥ T − ε/2`, and glue by uniqueness. -/
theorem add_mem_reach (hlam : lam ≠ 0) {δ T M : ℝ} (hδ : 0 < δ) (hT : 0 < T) {y : ℝ → Seq}
    (hy0 : y 0 = b₀) (hy : ∀ t ∈ Ioo (-δ) T, HasDerivAt y (Phi lam (y t)) t)
    (hM : ∀ t ∈ Ico 0 T, ‖y t‖ ≤ M) : T + eps lam (M + 1) / 2 ∈ Reach lam b₀ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hR : 0 < M + 1 := by linarith
  set e := eps lam (M + 1) with he_def
  have he : 0 < e := eps_pos hlam hR
  set s := max (T / 2) (T - e / 2) with hs_def
  have hs0 : 0 < s := lt_max_of_lt_left (by linarith)
  have hsT : s < T := max_lt (by linarith) (by linarith)
  have hTs : T - e / 2 ≤ s := le_max_right _ _
  have hys : ‖y s‖ ≤ M + 1 := (hM s ⟨hs0.le, hsT⟩).trans (by linarith)
  obtain ⟨z, hzs, hz⟩ := exists_local hlam hR hys s
  set I := Ioo (max (-δ) (s - e)) (min T (s + e))
  have hsI : s ∈ I := ⟨max_lt (by linarith) (by linarith), lt_min hsT (by linarith)⟩
  have hyz : EqOn y z I := eqOn_sol hsI
    (fun t ht => hy t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    (fun t ht => (hz t ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩).1)
    hzs.symm
  set w : ℝ → Seq := fun t => if t < s then y t else z t with hw_def
  refine ⟨δ, hδ, w, ?_, fun t ht => ?_⟩
  · simp only [hw_def, hs0, ite_true, hy0]
  · rcases lt_or_ge t s with hts | hts
    · have hev : w =ᶠ[𝓝 t] y := by
        filter_upwards [Iio_mem_nhds hts] with x hx
        simp only [hw_def, show x < s from hx, ite_true]
      have hwt : w t = y t := by simp only [hw_def, hts, ite_true]
      rw [hwt]
      exact (hy t ⟨ht.1, hts.trans hsT⟩).congr_of_eventuallyEq hev
    · have hev : w =ᶠ[𝓝 t] z := by
        have hU : IsOpen (I ∪ Ioi s) := isOpen_Ioo.union isOpen_Ioi
        have htU : t ∈ I ∪ Ioi s := by
          rcases hts.lt_or_eq with h | h
          · exact Or.inr h
          · exact Or.inl (h ▸ hsI)
        filter_upwards [hU.mem_nhds htU] with x hx
        by_cases hxs : x < s
        · have hxI : x ∈ I := hx.resolve_right fun h => lt_asymm hxs h
          simp only [hw_def, hxs, ite_true]
          exact hyz hxI
        · simp only [hw_def, hxs, ite_false]
      have hwt : w t = z t := by simp only [hw_def, not_lt.2 hts, ite_false]
      rw [hwt]
      have htz : t ∈ Ioo (s - e) (s + e) := ⟨by linarith, by linarith [ht.2]⟩
      exact (hz t htz).1.congr_of_eventuallyEq hev

/-- **Blow-up for the infinite inviscid dyadic model** in the weighted space
`{a : sup_j λ^j |a_j| < ∞}` (rescaled: `ℕ →ᵇ ℝ`). Let `1 < q < λ` and `H(0) = ∑ q^j a_j(0) > 0`.
Then the maximal time `Tmax` satisfies `0 < Tmax ≤ T* = 1/((q − 1)(1 − q/λ) H(0))`; the solution
exists on `(−δ, T)` for every `T < Tmax`; and a solution on `(−δ, T)` that stays of norm at most
`M` on `[0, T)` has `T + ε(M + 1)/2 ≤ Tmax`, `ε(R) = 1/(4 C R)`: the norm is unbounded as
`T → Tmax`. -/
theorem blowup (hlam : 1 < lam) {q : ℝ} (hq : 1 < q) (hql : q < lam)
    (hH : 0 < moment lam q b₀) :
    0 < Tmax lam b₀ ∧ Tmax lam b₀ ≤ Tstar lam q b₀ ∧
      (∀ T < Tmax lam b₀, ∃ δ > 0, ∃ y : ℝ → Seq, y 0 = b₀ ∧
        ∀ t ∈ Ioo (-δ) T, HasDerivAt y (Phi lam (y t)) t) ∧
      ∀ T > 0, ∀ δ > 0, ∀ y : ℝ → Seq, y 0 = b₀ →
        (∀ t ∈ Ioo (-δ) T, HasDerivAt y (Phi lam (y t)) t) →
        ∀ M, (∀ t ∈ Ico 0 T, ‖y t‖ ≤ M) → T + eps lam (M + 1) / 2 ≤ Tmax lam b₀ := by
  have hl0 : lam ≠ 0 := by linarith
  have hR : 0 < ‖b₀‖ + 1 := by positivity
  have hmem := eps_mem_reach hl0 hR (le_add_of_nonneg_right zero_le_one)
  have hne : (Reach lam b₀).Nonempty := ⟨_, hmem⟩
  have hub : ∀ T ∈ Reach lam b₀, T ≤ Tstar lam q b₀ := by
    rintro T ⟨δ, hδ, y, hy0, hy⟩
    have := lifespan_le_sol hlam hq hql hδ hy (by rwa [hy0])
    rwa [hy0] at this
  have hbdd : BddAbove (Reach lam b₀) := ⟨_, hub⟩
  refine ⟨(eps_pos hl0 hR).trans_le (le_csSup hbdd hmem), csSup_le hne hub, fun T hT => ?_,
    fun T hT δ hδ y hy0 hy M hM => le_csSup hbdd (add_mem_reach hl0 hδ hT hy0 hy hM)⟩
  obtain ⟨T', hT', hTT'⟩ := exists_lt_of_lt_csSup hne hT
  exact reach_mono hTT'.le hT'

/-! ### Data in the dyadic amplitudes -/

/-- The rescaled state `b_j = λ^j a_j` of amplitudes with `|a_j| ≤ K λ^{−j}`. -/
noncomputable def ofAmp (lam K : ℝ) (a : ℕ → ℝ) (ha : Decays K lam⁻¹ a) (hlam : 0 < lam) :
    Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j => lam ^ j * a j) K fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hlam j)]
    calc lam ^ j * |a j| ≤ lam ^ j * (K * lam⁻¹ ^ j) :=
          mul_le_mul_of_nonneg_left (ha j) (pow_pos hlam j).le
      _ = K := by rw [inv_pow]; field_simp

lemma amp_ofAmp {K : ℝ} {a : ℕ → ℝ} (ha : Decays K lam⁻¹ a) (hlam : 0 < lam) (j : ℕ) :
    lam⁻¹ ^ j * ofAmp lam K a ha hlam j = a j := by
  change lam⁻¹ ^ j * (lam ^ j * a j) = a j
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow, one_mul]

/-- **Non-negative data blow up.** Amplitudes `a_j(0) ≥ 0`, not all zero, with
`|a_j(0)| ≤ K λ^{−j}`: the maximal time is positive and at most
`1/((q − 1)(1 − q/λ) ∑ q^j a_j(0))` for every `q ∈ (1, λ)`. -/
theorem blowup_of_nonneg (hlam : 1 < lam) {q : ℝ} (hq : 1 < q) (hql : q < lam) {K : ℝ}
    {a : ℕ → ℝ} (ha : Decays K lam⁻¹ a) (h0 : ∀ j, 0 ≤ a j) {k : ℕ} (hk : 0 < a k) :
    0 < Tmax lam (ofAmp lam K a ha (by linarith)) ∧
      Tmax lam (ofAmp lam K a ha (by linarith)) ≤
        1 / ((q - 1) * (1 - q / lam) * ∑' j, q ^ j * a j) := by
  have hm : moment lam q (ofAmp lam K a ha (by linarith)) = ∑' j, q ^ j * a j := by
    unfold moment
    simp only [amp_ofAmp ha (by linarith : (0 : ℝ) < lam)]
  have hH : 0 < moment lam q (ofAmp lam K a ha (by linarith)) := by
    rw [hm]; exact moment_pos (weights_inv hlam hq hql) ha h0 hk
  obtain ⟨h1, h2, -, -⟩ := blowup hlam hq hql hH
  refine ⟨h1, ?_⟩
  rw [Tstar, hm] at h2
  exact h2

/-- One excited shell: `a = (1, 0, 0, …)`. -/
noncomputable def unitAmp (j : ℕ) : ℝ := if j = 0 then 1 else 0

lemma decays_unitAmp (hlam : 0 < lam) : Decays 1 lam⁻¹ unitAmp := by
  intro j
  rcases j with _ | j
  · simp [unitAmp]
  · simp only [unitAmp, add_eq_zero, one_ne_zero, and_false, ite_false, abs_zero, one_mul]
    positivity

/-- **A witness**: from one excited shell, `a(0) = (1, 0, 0, …)`, the solution blows up before
`4λ/(λ − 1)²` (take `q = (1 + λ)/2`); for `λ = 2`, before `8`. -/
theorem blowup_unit (hlam : 1 < lam) :
    0 < Tmax lam (ofAmp lam 1 unitAmp (decays_unitAmp (by linarith)) (by linarith)) ∧
      Tmax lam (ofAmp lam 1 unitAmp (decays_unitAmp (by linarith)) (by linarith)) ≤
        4 * lam / (lam - 1) ^ 2 := by
  have hq : 1 < (1 + lam) / 2 := by linarith
  have hql : (1 + lam) / 2 < lam := by linarith
  obtain ⟨h1, h2⟩ := blowup_of_nonneg hlam hq hql (decays_unitAmp (by linarith))
    (fun j => by unfold unitAmp; split_ifs <;> norm_num) (k := 0) (by norm_num [unitAmp])
  refine ⟨h1, h2.trans_eq ?_⟩
  have hs : ∑' j : ℕ, ((1 + lam) / 2) ^ j * unitAmp j = 1 := by
    rw [tsum_eq_single 0 fun j hj => by simp [unitAmp, hj]]
    simp [unitAmp]
  have hl0 : lam ≠ 0 := by linarith
  have e1 : ((1 + lam) / 2 - 1) * (1 - (1 + lam) / 2 / lam) * 1 = (lam - 1) ^ 2 / (4 * lam) := by
    field_simp; ring
  rw [hs, e1, one_div_div]

end TauTrack.S73.DyadicExistence
