module

public import TauTrack.ShimuraKohnen.LiftIntegralD
public import TauTrack.ShimuraKohnen.LiftUnfold

/-!
# Round 15: the unfolding of the theta lift of a Kohnen–Zagier datum

Round 6 (`LiftUnfold`, CS-4 steps 1–3) for any `KDatum` `T` (`D = −t`), with
`κ = √t` in place of `2`.

**The termwise `T`-law.** `thetaIndex_T` (`θ_{t,ρ}(τ + 1) = e(ρ²/4t) θ_{t,ρ}(τ)`),
`differentiable_thetaIndex`, `what_T` (on the support `b² − 4ac = −t(μ + 4m)`, so
`Ŵ_μ(a, b, d) e(b²/4t) = e(−μ/4) Ŵ_μ(a, b, d + a)`; no table needed), and **`twTermD_T`**.

**CS-4(1), the kernel at the `s^λ` level.** `differentiable_twTermD`, the majorant
`exists_twTermD_bound` (through `twBsumD`, `|Ŵ| ≤ t`, Gaussian `δ/t²`), `twKerTerm`, and
**`hasSum_twKerVD`**: `√v K_μ(τ, z) = (y/√t) Σ_{(a, d) ∈ ℤ²} ∂_s^λ T_{a,d}|₀`.

**CS-4(2), the termwise law for every `γ`.** `twKerTerm_S` (from the datum's `S`-law
`twTermD_S` and its finite identity `sId`), `twKerTerm_T`, `termDensity`, `hasSum_termDensity`,
`termDensity_T`, `termDensity_S`, and **`termDensity_smul`**: `F_z(γτ; p) = F_z(τ; pγ)`.

**CS-4(3), the unfolding.** `unfoldG`, `unfoldG_periodic`, **`liftDensity_eq_tsum_unfoldG`**:
`F_z(τ) = (2y/√t) Σ_{q ∈ PSL₂(ℤ)/Γ∞} G_z(q⁻¹τ)`, and **`shkLift_eq_strip`**:
`Φ(z) = (2y/√t) ∫_{strip} G_z dμ` under measurability and `∫_{strip} |G_z| dμ < ∞`
(discharged for `D = −3` in `LiftDominateM3`).

No named inputs (`shkLift_eq_strip` states its two hypotheses). No novelty is claimed.

**Links reached.** At `t = 4`, `2y/√t = y`: round 6's `LiftUnfold.liftDensity_eq_tsum_unfoldG`.

Classical: Borcherds, *Invent. Math.* 132 (1998), Thms 5.2, 7.1; Shintani, *Nagoya Math. J.* 58
(1975); Kohnen, *Math. Ann.* 271 (1985) `[memory]` (the unfolding of such lifts); Rankin (1939)
and Selberg (1940) for the unfolding of `Γ∞ \ SL₂(ℤ)`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-- `θ_{N,μ}(τ + 1, z) = e(μ²/4N) θ_{N,μ}(τ, z)`. -/
theorem thetaIndex_T (N : ℕ) [NeZero N] (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaIndex N μ (τ + 1) z = phase4N N (μ ^ 2) * thetaIndex N μ τ z := by
  have h1 := hasSum_thetaIndex N μ (τ := τ + 1) (by simpa using hτ) z
  refine h1.unique ?_
  convert (hasSum_thetaIndex N μ hτ z).mul_left (phase4N N (μ ^ 2)) using 1
  funext n
  have hph : phase4N N ((μ + 2 * N * n) ^ 2) = phase4N N (μ ^ 2) :=
    phase4N_congr N ⟨μ * n + N * n ^ 2, by ring⟩
  rw [← hph]
  unfold thetaIndexTerm phase4N
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  congr 1
  push_cast
  field_simp
  ring

/-- `θ_{N,μ}(τ, ·)` is entire. -/
theorem differentiable_thetaIndex (N : ℕ) [NeZero N] (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (thetaIndex N μ τ) := by
  have h2 := im_two_mul_natCast_pos (N := N) hτ
  have e : thetaIndex N μ τ =
      fun w ↦ cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * w)) *
        jacobiTheta₂ (μ * τ + 2 * N * w) (2 * N * τ) := funext fun w ↦ rfl
  rw [e]
  intro w
  have hE : DifferentiableAt ℂ
      (fun w : ℂ ↦ cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * w))) w := by
    fun_prop
  have hJ : DifferentiableAt ℂ
      (fun w : ℂ ↦ jacobiTheta₂ (μ * τ + 2 * N * w) (2 * N * τ)) w :=
    (differentiableAt_jacobiTheta₂_fst _ h2).comp w (by fun_prop)
  exact hE.mul hJ

namespace KDatum

variable (T : KDatum)

/-! ## The termwise `T`-law -/

theorem cexp_phase_T {μ a b d r m : ℤ} (hm : b ^ 2 - 4 * a * r = -(T.t : ℤ) * (μ + 4 * m)) :
    cexp (2 * π * I * (r : ℂ) * d / T.t) * phase4N T.t (b ^ 2) =
      cexp (-(π * I * μ / 2)) * cexp (2 * π * I * (r : ℂ) * ((d + a : ℤ) : ℂ) / T.t) := by
  have ht : (T.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.t_pos.ne'
  have hb : ((b : ℂ)) ^ 2 = 4 * a * r - T.t * μ - 4 * T.t * m := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) hm
    push_cast at this
    linear_combination this
  unfold phase4N
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  push_cast
  rw [hb]
  field_simp
  ring

/-- **The `T`-law of the weights, from the support**: `Ŵ_μ(a, b, d) e(b²/4t) =
e(−μ/4) Ŵ_μ(a, b, d + a)` (on `b² − 4ac = −t(μ + 4m)`, `e(b²/4t) = e(ac/t) e(−μ/4)`). -/
theorem what_T (μ a b d : ℤ) :
    T.what μ a b d * phase4N T.t (b ^ 2) = cexp (-(π * I * μ / 2)) * T.what μ a b (d + a) := by
  unfold TwistDatum.what
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hW : T.W μ a b r = 0
  · simp [hW]
  obtain ⟨m, hm⟩ := T.supp μ a b r hW
  have key := T.cexp_phase_T (d := d) hm
  linear_combination ((T.W μ a b r : ℤ) : ℂ) * key

/-- **The termwise `T`-law**: `T^μ_{(a,d)}(τ + 1) = e(−μ/4) T^μ_{(a, d + a)}(τ)`. -/
theorem twTermD_T {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) (p : ℤ × ℤ) :
    T.twTermD μ (τ + 1) z s p =
      cexp (-(π * I * μ / 2)) * T.twTermD μ τ z s (p.1, p.2 + p.1) := by
  obtain ⟨a, d⟩ := p
  unfold TwistDatum.twTermD
  dsimp only
  rw [show (τ + 1).re = τ.re + 1 by simp, show (τ + 1).im = τ.im by simp, pExpC_T, xiC_T,
    show ((d : ℂ) / T.kap + (a : ℂ) / T.kap) = (((d + a : ℤ) : ℂ) / T.kap) by
      push_cast; ring]
  set ξ := xiC τ.re τ.im z.re z.im (T.kap * s) ((a : ℂ) / T.kap)
    (((d + a : ℤ) : ℂ) / T.kap)
  set P := pExpC τ.re τ.im z.re z.im (T.kap * s) ((a : ℂ) / T.kap)
    (((d + a : ℤ) : ℂ) / T.kap)
  have hs : ∑ ρ : ZMod (2 * T.t),
        T.what μ a ρ.val d * thetaIndex T.t ρ.val (τ + 1) (ξ / T.kap) =
      cexp (-(π * I * μ / 2)) * ∑ ρ : ZMod (2 * T.t),
        T.what μ a ρ.val (d + a) * thetaIndex T.t ρ.val τ (ξ / T.kap) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [thetaIndex_T T.t _ hτ, ← mul_assoc, T.what_T]
    ring
  rw [hs]
  ring

/-! ## CS-4(1): the kernel at the `s^λ` level -/

/-- **Each `(a, d)`-term is entire in `s`.** -/
theorem differentiable_twTermD {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (p : ℤ × ℤ) :
    Differentiable ℂ fun s ↦ T.twTermD μ τ z s p := by
  have hP : Differentiable ℂ fun s : ℂ ↦
      pExpC τ.re τ.im z.re z.im (T.kap * s) ((p.1 : ℂ) / T.kap) ((p.2 : ℂ) / T.kap) := by
    unfold pExpC; fun_prop
  have hξ : Differentiable ℂ fun s : ℂ ↦
      xiC τ.re τ.im z.re z.im (T.kap * s) ((p.1 : ℂ) / T.kap)
        ((p.2 : ℂ) / T.kap) / T.kap := by
    unfold xiC; fun_prop
  unfold TwistDatum.twTermD
  refine hP.cexp.mul ?_
  refine Differentiable.fun_sum fun ρ _ ↦ ?_
  exact (differentiable_const _).mul ((differentiable_thetaIndex T.t _ hτ).comp hξ)

/-- **A summable majorant of the `(a, d)`-terms, uniform on `‖s‖ ≤ S`**: through `twBsumD`,
`|T_{a,d}(s)| ≤ Σ_b t e^{K − δ(a² + d² + b²)/t²}`. -/
theorem exists_twTermD_bound {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (S : ℝ) :
    ∃ u : ℤ × ℤ → ℝ, Summable u ∧
      ∀ p w, ‖w‖ ≤ S → ‖T.twTermD μ τ z w p‖ ≤ u p := by
  have hτt := T.im_div_t_pos hτ
  have ht1 : (1 : ℝ) ≤ T.t := by exact_mod_cast T.t_pos
  obtain ⟨K, δ, hδ, h⟩ := re_bExpC_le_unif (u := (τ / T.t).re) (x := z.re) hτt z.im_pos S
  set ε := δ / (T.t : ℝ) ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  set g : ℤ × ℤ × ℤ → ℝ := fun q ↦
    T.t * Real.exp (K - ε * ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 + (q.2.2 : ℝ) ^ 2)) with hg
  have hgs : Summable g := by
    have := (summable_int3_of_re_le (E := fun q : ℤ × ℤ × ℤ ↦
      (((K - ε * ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 + (q.2.2 : ℝ) ^ 2)) : ℝ) : ℂ))
      (K := K) (δ := ε) hε0 (fun q ↦ by rw [ofReal_re])).norm.mul_left (T.t : ℝ)
    refine this.congr fun q ↦ ?_
    simp only [hg, Complex.norm_exp, ofReal_re]
  have hslice : ∀ a d : ℤ, Summable fun b : ℤ ↦ g (a, d, b) := fun a d ↦
    hgs.comp_injective (fun b b' hb ↦ by simpa using hb)
  refine ⟨fun p ↦ ∑' b : ℤ, g (p.1, p.2, b),
    ((Equiv.prodAssoc ℤ ℤ ℤ).summable_iff.mpr hgs).prod, fun p w hw ↦ ?_⟩
  have e : T.twTermD μ τ z w p = ∑' b : ℤ, T.what μ p.1 b p.2 *
      cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im w p.1 b ((p.2 : ℂ) / T.t)) :=
    (T.twBsumD hτ z w μ p.1 p.2).symm
  rw [e]
  refine tsum_of_norm_bounded (hslice p.1 p.2).hasSum fun b ↦ ?_
  rw [norm_mul, Complex.norm_exp, bExpC_intCastT]
  have h1 := h w hw (p.1 : ℝ) (b : ℝ) ((p.2 : ℝ) / T.t)
  have h2 := T.norm_what_le μ p.1 b p.2
  have h3 : ε * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤
      δ * ((p.1 : ℝ) ^ 2 + (b : ℝ) ^ 2 + ((p.2 : ℝ) / T.t) ^ 2) := by
    have ht2 : (1 : ℝ) ≤ (T.t : ℝ) ^ 2 := one_le_pow₀ ht1
    have hA : (p.1 : ℝ) ^ 2 / (T.t : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 := div_le_self (sq_nonneg _) ht2
    have hB : (b : ℝ) ^ 2 / (T.t : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := div_le_self (sq_nonneg _) ht2
    have e1 : ε * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2) = δ * ((p.1 : ℝ) ^ 2 /
        (T.t : ℝ) ^ 2 + (b : ℝ) ^ 2 / (T.t : ℝ) ^ 2 + ((p.2 : ℝ) / T.t) ^ 2) := by
      rw [hε]; field_simp; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  calc ‖T.what μ p.1 b p.2‖ * Real.exp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im w
        ((p.1 : ℝ) : ℂ) ((b : ℝ) : ℂ) (((p.2 / T.t : ℝ)) : ℂ)).re
      ≤ T.t * Real.exp (K - ε * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
        refine mul_le_mul h2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (by positivity)
    _ = g (p.1, p.2, b) := rfl

/-- `∂_s^λ` of the `(a, d)`-term at `s = 0`. -/
noncomputable def twKerTerm (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) (p : ℤ × ℤ) : ℂ :=
  iteratedDeriv lam (fun s ↦ T.twTermD μ τ z s p) 0

theorem hasSum_twKerTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    HasSum (T.twKerTerm lam μ τ z)
      (iteratedDeriv lam (fun s ↦ ∑' p, T.twTermD μ τ z s p) 0) :=
  hasSum_iteratedDeriv_of_bound (F := fun p s ↦ T.twTermD μ τ z s p)
    (fun p ↦ T.differentiable_twTermD hτ z μ p)
    (fun S ↦ T.exists_twTermD_bound hτ z μ S) lam 0

/-- **CS-4(1): the kernel in Borcherds' form**:
`√v K_μ(τ, z) = (y/√t) Σ_{(a, d)} ∂_s^λ T_{a,d}|₀`. -/
theorem hasSum_twKerVD {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    HasSum (fun p ↦ ((z.im / Real.sqrt T.t : ℝ) : ℂ) * T.twKerTerm lam μ τ z p)
      (T.twKerVD lam μ τ z) := by
  have h := (T.hasSum_twKerTerm hτ z lam μ).mul_left ((z.im / Real.sqrt T.t : ℝ) : ℂ)
  convert h using 1
  unfold KDatum.twKerVD KDatum.twKerD
  have hfun : T.twThetaD μ τ z = fun s ↦
      (((z.im / Real.sqrt T.t) / Real.sqrt τ.im : ℝ) : ℂ) * ∑' p, T.twTermD μ τ z s p :=
    funext fun s ↦ T.twThetaD_eq hτ z s μ
  have hv : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hτ).ne'
  rw [hfun, iteratedDeriv_const_mul_field]
  push_cast
  field_simp

/-! ## CS-4(2): the termwise law for every `γ ∈ SL₂(ℤ)` -/

/-- **The termwise `S`-law at the `s^λ` level**: `∂^λ T^μ_{(−d, a)}(−1/τ) =
τ^λ √τ (1 + i)/2 (∂^λ T⁰_{(a, d)} + (1 − 2μ) ∂^λ T¹_{(a, d)})(τ)`. -/
theorem twKerTerm_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) (p : ℤ × ℤ) :
    T.twKerTerm lam μ (-1 / τ) z (-p.2, p.1) = τ ^ lam * (Complex.sqrt τ * ((1 + I) / 2)) *
      (T.twKerTerm lam 0 τ z p + (1 - 2 * (μ : ℂ)) * T.twKerTerm lam 1 τ z p) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  set C := I * (-I * (τ / 2)) ^ (1 / 2 : ℂ)
  set σ := 1 - 2 * (μ : ℂ)
  have hfun : (fun s ↦ T.twTermD μ (-1 / τ) z (τ⁻¹ * s) (-p.2, p.1)) =
      fun s ↦ C * (T.twTermD 0 τ z s p + σ * T.twTermD 1 τ z s p) := by
    funext s
    rw [show τ⁻¹ * s = s / τ by field_simp, T.twTermD_S T.sId hτ z s μ hμ p]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twTermD hτ' z μ (-p.2, p.1)).contDiff (n := lam)) τ⁻¹) 0
  have hc0 := (T.differentiable_twTermD hτ z 0 p).contDiff (n := lam)
  have hc1 := (T.differentiable_twTermD hτ z 1 p).contDiff (n := lam)
  rw [hfun, mul_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hc0.contDiffAt (contDiffAt_const.mul hc1.contDiffAt),
    iteratedDeriv_const_mul_field] at h1
  have hp : τ ^ lam * τ⁻¹ ^ lam = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ0, one_pow]
  rw [← I_mul_cpow_half hτ]
  unfold KDatum.twKerTerm
  linear_combination (-τ ^ lam) * h1 -
    iteratedDeriv lam (fun s ↦ T.twTermD μ (-1 / τ) z s (-p.2, p.1)) 0 * hp

/-- **The termwise `T`-law at the `s^λ` level.** -/
theorem twKerTerm_T (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (p : ℤ × ℤ) :
    T.twKerTerm lam μ (τ + 1) z p =
      cexp (-(π * I * μ / 2)) * T.twKerTerm lam μ τ z (p.1, p.2 + p.1) := by
  unfold KDatum.twKerTerm
  have h : (fun s ↦ T.twTermD μ (τ + 1) z s p) =
      fun s ↦ cexp (-(π * I * μ / 2)) * T.twTermD μ τ z s (p.1, p.2 + p.1) :=
    funext fun s ↦ T.twTermD_T hτ z s μ p
  rw [h, iteratedDeriv_const_mul_field]

/-! ### The termwise density -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- **The termwise lift density**
`F_z(τ; a, d) = Σ_μ h_μ(τ) \overline{∂^λ T^μ_{(a,d)}(τ)} v^{k−½}`. -/
noncomputable def termDensity (z τ : ℍ) (p : ℤ × ℤ) : ℂ :=
  (H.hMu0 τ * conj (T.twKerTerm lam 0 τ z p) + H.hMu1 τ * conj (T.twKerTerm lam 1 τ z p)) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem hasSum_termDensity (z τ : ℍ) :
    HasSum (fun p ↦ ((z.im / Real.sqrt T.t : ℝ) : ℂ) * T.termDensity H z τ p)
      (T.liftDensity H z τ) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have h0 := Complex.hasSum_conj'.mpr (T.hasSum_twKerVD hτ z lam 0)
  have h1 := Complex.hasSum_conj'.mpr (T.hasSum_twKerVD hτ z lam 1)
  have h := ((h0.mul_left (H.hMu0 τ)).add (h1.mul_left (H.hMu1 τ))).mul_right
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  convert h using 1
  · funext p
    unfold KDatum.termDensity
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · rfl

theorem termDensity_T (z τ : ℍ) (p : ℤ × ℤ) :
    T.termDensity H z (ModularGroup.T • τ) p = T.termDensity H z τ (p.1, p.2 + p.1) := by
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  have hi : (ModularGroup.T • τ).im = τ.im := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
  have e0 : cexp (-(π * I * ((0 : ℤ) : ℂ) / 2)) = 1 := by simp
  have e1 : cexp (-(π * I * ((1 : ℤ) : ℂ) / 2)) = -I := by
    rw [show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  unfold KDatum.termDensity
  rw [hc, hi, H.hMu0_T, H.hMu1_T, T.twKerTerm_T lam 0 hτ, T.twKerTerm_T lam 1 hτ, e0, e1]
  simp only [one_mul, map_mul, map_neg, Complex.conj_I, neg_neg]
  set R := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  linear_combination (-(H.hMu1 τ * conj (T.twKerTerm lam 1 τ z (p.1, p.2 + p.1)) * R)) * I_sq

theorem termDensity_S (hk : Even ((lam : ℤ) + 1)) (z τ : ℍ) (p : ℤ × ℤ) :
    T.termDensity H z (ModularGroup.S • τ) (-p.2, p.1) = T.termDensity H z τ p := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hτ0 : (τ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hτ
  set N := ‖(τ : ℂ)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.mpr hτ0
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have hi : (ModularGroup.S • τ).im = τ.im / N ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hc, hN, ← Complex.normSq_eq_norm_sq, neg_div, one_div, neg_im,
      inv_im, neg_div, neg_neg, UpperHalfPlane.coe_im]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2 * ((lam : ℤ) + 1) - 1 := ⟨_, rfl⟩
  have hs : ‖Complex.sqrt τ‖ ^ 2 = N := by rw [← norm_pow, Complex.sq_sqrt]
  have hz : ‖Complex.sqrt τ ^ m‖ ^ 2 = N ^ m := by
    rw [norm_zpow, sq, ← mul_zpow, ← sq, hs]
  have hI : ‖(1 + I) / 2‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have hr : (τ.im / N ^ 2) ^ ((lam : ℝ) + 1 / 2) = τ.im ^ ((lam : ℝ) + 1 / 2) / N ^ m := by
    rw [Real.div_rpow τ.im_pos.le (sq_nonneg N), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show ((2 : ℕ) : ℝ) * ((lam : ℝ) + 1 / 2) = ((m : ℤ) : ℝ) by
        rw [hm]; push_cast; ring,
      Real.rpow_intCast]
  have hNm : ((N : ℂ) ^ m) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hNpos.ne')
  obtain ⟨B, hB⟩ : ∃ B, B = Complex.sqrt τ ^ m * ((1 + I) / 2) := ⟨_, rfl⟩
  have hA : (τ : ℂ) ^ lam * (Complex.sqrt τ * ((1 + I) / 2)) = B := by
    rw [hB, hm, show 2 * ((lam : ℤ) + 1) - 1 = ((2 * lam + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_succ, pow_mul, Complex.sq_sqrt]
    ring
  have hBB : B * conj B = (N : ℂ) ^ m / 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hB, norm_mul, mul_pow, hz, hI]
    push_cast
    ring
  have hV0 : T.twKerTerm lam 0 (-1 / (τ : ℂ)) z (-p.2, p.1) =
      B * (T.twKerTerm lam 0 τ z p + T.twKerTerm lam 1 τ z p) := by
    rw [T.twKerTerm_S hτ z lam 0 (Or.inl rfl), hA]; push_cast; ring
  have hV1 : T.twKerTerm lam 1 (-1 / (τ : ℂ)) z (-p.2, p.1) =
      B * (T.twKerTerm lam 0 τ z p - T.twKerTerm lam 1 τ z p) := by
    rw [T.twKerTerm_S hτ z lam 1 (Or.inr rfl), hA]; push_cast; ring
  have hh0 : H.hMu0 (-1 / (τ : ℂ)) = B * (H.hMu0 τ + H.hMu1 τ) := by
    rw [H.hMu0_S hk hτ, hB, hm]
  have hh1 : H.hMu1 (-1 / (τ : ℂ)) = B * (H.hMu0 τ - H.hMu1 τ) := by
    rw [H.hMu1_S hk hτ, hB, hm]
  have hinv : (N : ℂ) ^ m * ((N : ℂ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hNm
  unfold KDatum.termDensity
  rw [hc, hi, hh0, hh1, hV0, hV1, hr]
  simp only [map_mul, map_add, map_sub]
  push_cast
  set X := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set P := H.hMu0 τ * conj (T.twKerTerm lam 0 τ z p) +
    H.hMu1 τ * conj (T.twKerTerm lam 1 τ z p)
  linear_combination (2 * P * X * ((N : ℂ) ^ m)⁻¹) * hBB + (P * X) * hinv

/-- **CS-4(2): the termwise law for every `γ ∈ SL₂(ℤ)`**: `F_z(γτ; p) = F_z(τ; p γ)`. -/
theorem termDensity_smul (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (g : SL(2, ℤ)) (τ : ℍ)
    (p : ℤ × ℤ) : T.termDensity H z (g • τ) p = T.termDensity H z τ (rowAct p g) := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing τ p with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [rowAct_S]
      have := T.termDensity_S H hk z τ (p.2, -p.1)
      simp only [neg_neg] at this
      exact this
    · rw [rowAct_T]
      exact T.termDensity_T H z τ p
  | one => rw [one_smul, rowAct_one]
  | mul g h _ _ ihg ihh => rw [mul_smul, ihg, ihh, rowAct_mul]
  | inv g _ ihg =>
    have := ihg (g⁻¹ • τ) (rowAct p g⁻¹)
    rw [smul_inv_smul, ← rowAct_mul, inv_mul_cancel, rowAct_one] at this
    exact this.symm

/-! ## CS-4(3): the unfolded function and the strip integral -/

section Assembly

open TauTrack.RankinSelberg
open scoped Pointwise

theorem twKerTerm_zero (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) :
    T.twKerTerm lam μ τ z 0 = 0 := by
  unfold KDatum.twKerTerm
  have h : (fun s ↦ T.twTermD μ τ z s 0) = fun _ ↦ 0 :=
    funext fun s ↦ T.twTermD_zero_zero μ τ z s
  rw [h, iteratedDeriv_const]
  simp

theorem termDensity_zero (z τ : ℍ) : T.termDensity H z τ 0 = 0 := by
  simp [KDatum.termDensity, twKerTerm_zero]

/-- **The unfolded function** `G_z(τ) = Σ_{n ≥ 1} F_z(τ; 0, n)`. -/
noncomputable def unfoldG (z τ : ℍ) : ℂ :=
  ∑' n : ℕ+, T.termDensity H z τ (0, ((n : ℕ) : ℤ))

theorem unfoldG_periodic (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (m : ℤ) (τ : ℍ) :
    T.unfoldG H z ((m : ℝ) +ᵥ τ) = T.unfoldG H z τ := by
  unfold KDatum.unfoldG
  refine tsum_congr fun n ↦ ?_
  rw [← UpperHalfPlane.modular_T_zpow_smul, T.termDensity_smul H hk, rowAct_zero_left,
    ModularGroup.coe_T_zpow]
  simp

/-- **The lift density, unfolded**: `F_z(τ) = (2y/√t) Σ_{q ∈ PSL₂(ℤ)/Γ∞} G_z(q⁻¹ τ)`
(sort `(a, d) ≠ 0` as `n v` with `v` primitive, move `v` to `(0, 1)` by `γ_v`, and count each coset
twice through `±v`). -/
theorem liftDensity_eq_tsum_unfoldG (hk : Even ((lam : ℤ) + 1)) (z τ : ℍ) :
    T.liftDensity H z τ = ((2 * z.im / Real.sqrt T.t : ℝ) : ℂ) *
      ∑' q : PSL(2, ℤ) ⧸ GammaInf, T.unfoldG H z (((q.out : PSL(2, ℤ)))⁻¹ • τ) := by
  have hc : ((z.im / Real.sqrt T.t : ℝ) : ℂ) ≠ 0 := by
    have := z.im_pos
    have := T.sqrt_t_pos
    exact_mod_cast (by positivity : z.im / Real.sqrt T.t ≠ 0)
  have hS := T.hasSum_termDensity H z τ
  have hsum : Summable (T.termDensity H z τ) := (summable_mul_left_iff hc).mp hS.summable
  obtain ⟨hs, hdec⟩ := tsum_eq_tsum_pairs hsum (T.termDensity_zero H z τ)
  have hrow : ∀ (v : Pairs) (n : ℕ+), T.termDensity H z τ (mulPair (v, n)) =
      T.termDensity H z (pairLift v • τ) (0, ((n : ℕ) : ℤ)) := by
    intro v n
    rw [T.termDensity_smul H hk, rowAct_zero_left]
    have h0 := congrFun (pairLift_row v) 0
    have h1 := congrFun (pairLift_row v) 1
    simp only [mulPair]
    rw [h0, h1]
  have hpair : ∀ v : Pairs, ∑' n : ℕ+, T.termDensity H z τ (mulPair (v, n)) =
      T.unfoldG H z (pairLift v • τ) := fun v ↦ by
    unfold KDatum.unfoldG
    exact tsum_congr fun n ↦ hrow v n
  have hper := T.unfoldG_periodic H hk z
  have hsv : Summable fun v : Pairs ↦
      T.unfoldG H z ((((cosetOfPair v).out : PSL(2, ℤ)))⁻¹ • τ) := by
    simp only [out_inv_smul_cosetOfPair hper]
    exact hs.prod.congr fun v ↦ hpair v
  have hcos := tsum_cosetOfPair_complex
    (fun q ↦ T.unfoldG H z (((q.out : PSL(2, ℤ)))⁻¹ • τ)) hsv
  simp only [out_inv_smul_cosetOfPair hper] at hcos
  rw [← hS.tsum_eq, tsum_mul_left, hdec]
  simp only [hpair]
  rw [hcos]
  push_cast
  ring

/-- **CS-4(3), the unfolding**: if `G_z` is measurable with `∫_{strip} |G_z| dμ < ∞`, then
`Φ(z) = (2y/√t) ∫_{strip} G_z dμ`. -/
theorem shkLift_eq_strip (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (hGm : Measurable (T.unfoldG H z))
    (hfin : ∫⁻ τ in strip, ‖T.unfoldG H z τ‖ₑ ≠ ⊤) :
    T.shkLift H z =
      ((2 * z.im / Real.sqrt T.t : ℝ) : ℂ) * ∫ τ in strip, T.unfoldG H z τ := by
  rw [integral_strip_eq_fdo_tsum hGm (T.unfoldG_periodic H hk z) hfin, ← integral_const_mul]
  unfold KDatum.shkLift
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  exact T.liftDensity_eq_tsum_unfoldG H hk z τ

end Assembly

end KDatum

end TauTrack.ShimuraKohnen
