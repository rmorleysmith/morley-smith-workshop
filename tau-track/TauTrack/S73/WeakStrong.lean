import TauTrack.S73.WeakStrongTools

/-!
# Weak–strong uniqueness for Leray–Hopf solutions on `T³` (S73 round 16)

S73-PLAN §20, modelling only. **A Leray–Hopf weak solution agrees with a strong solution from
the same data for as long as the strong one exists** (Leray 1934; Prodi 1959; Serrin 1963), in
Fourier variables, for the Leray–Hopf solutions of `LerayHopf.lean`.

**The strong class** (`IsStrong ν T M u₀ v`): on `[0, T]`, `v` is real, divergence free, with
zero mean and continuous modes, satisfies the same weak form of Navier–Stokes, and its gradient
is in the Wiener algebra uniformly in time: `∑_k |k| |v̂_k(t)| ≤ M` (`Wiener`). This bounds
`‖∇v‖_∞`, the classical Lipschitz condition. `shear_isStrong` shows the class is not empty: the
decaying shear `v̂_{±e₂}(t) = e^{−νt} û_{±e₂}` with `û_{±e₂} ∥ e₁` belongs to it.

**Main results.**
* **`nsq_sub_eq`**: for each mode, the product rule for primitives (`pair_of_integral`) applied
  to `|v̂_k|²` and `Re ⟨Û_k, v̂_k⟩` gives
  `|ŵ_k(t)|² = |Û_k(t)|² − |û_k(0)|² + ∫₀ᵗ (2r_k − 2ν|k|²|ŵ_k|² + 2ν|k|²|Û_k|²)`, with `w = U − v`
  and `r_k = ⟨B_k(U), v̂_k⟩ + ⟨B_k(v), Û_k⟩ − ⟨B_k(v), v̂_k⟩` (`rk`).
* **`relative_energy`**: the **relative energy inequality**. For every finite set `K` of modes,
  `∑_K |ŵ_k(t)|² + 2ν ∫₀ᵗ ∑_K |k|²|ŵ_k|² ≤ 2 ∫₀ᵗ Re[b(U, U, v) + b(v, v, U) − b(v, v, v)]`. The
  energy inequality of `U` is used with `E₀ = ∑|û_k(0)|²`. The passage `K → ℤ³` in the nonlinear
  term is dominated convergence, with the bounds of `WeakStrongTools.lean`.
* **`rel_eq`**: the trilinear identity `b(U, U, v) + b(v, v, U) − b(v, v, v) = −b(w, v, w)`, from
  antisymmetry (`tri_swap`), so the right side is at most `6M ∫₀ᵗ ∑|ŵ_k|²`.
* **`weak_strong`**: Gronwall (`eq_zero_of_le_integral`) gives `Û_k(t) = v̂_k(t)` for every `k`
  and every `t ∈ [0, T]`.
* **`lerayHopf_shear`**: every Leray–Hopf solution from shear data is the decaying shear, for all
  `t ≥ 0`. In particular so is every limit of the Galerkin approximants (`exists_lerayHopf`).

Classical sources: J. Leray, Acta Math. 63 (1934); G. Prodi, Ann. Mat. Pura Appl. 48 (1959);
J. Serrin, *The initial value problem for the Navier–Stokes equations* (1963); the energy method
in the form of P. Constantin and C. Foias, *Navier–Stokes Equations* (1988).
-/

open Finset Set Filter Topology MeasureTheory
open scoped Interval

namespace TauTrack.S73.WeakStrong

open GalerkinEnergy GalerkinExistence GalerkinLiouville LatticeGalerkin LerayHopf

/-! ### Strong solutions -/

/-- **A strong solution on `[0, T]`**: the weak form of Navier–Stokes up to time `T`, with the
gradient in the Wiener algebra uniformly in time, `∑_k |k| |v̂_k(t)| ≤ M`. -/
structure IsStrong (ν T M : ℝ) (u₀ : Wave → Vec) (v : Wave → ℝ → Vec) : Prop where
  init : ∀ k, v k 0 = u₀ k
  real : ∀ k, ∀ t ∈ Icc 0 T, v (-k) t = star (v k t)
  divFree : ∀ k, ∀ t ∈ Icc 0 T, dot (v k t) (kc k) = 0
  mean : ∀ t ∈ Icc 0 T, v 0 t = 0
  cont : ∀ k, Continuous (v k)
  integrable : ∀ k, IntervalIntegrable (fun s => B k fun q => v q s) volume 0 T
  weak : ∀ k, ∀ t ∈ Icc 0 T, v k t = u₀ k - lerayL k (∫ s in (0 : ℝ)..t, B k fun q => v q s) -
    ((ν * ksq k : ℝ) : ℂ) • ∫ s in (0 : ℝ)..t, v k s
  wiener : ∀ t ∈ Icc 0 T, Wiener (fun k => v k t) M

lemma one_le_norm_dotL {k : Wave} (hk : k ≠ 0) : 1 ≤ ‖dotL k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have he : ‖(Pi.single i (1 : ℂ) : Vec)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h1 := (dotL k).le_opNorm (Pi.single i (1 : ℂ))
  have h2 : dotL k (Pi.single i 1) = (k i : ℂ) := by
    simp [dotL_apply, dot, kc, Pi.single_apply]
  have h3 : (1 : ℝ) ≤ ‖((k i : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hi
  rw [h2] at h1
  nlinarith [norm_nonneg (dotL k)]

lemma nsq_le_three (v : Vec) : nsq v ≤ 3 * ‖v‖ ^ 2 := by
  unfold nsq
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin 3, ‖v‖ ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = 3 * ‖v‖ ^ 2 := by simp

/-- A Wiener-class field with zero mean has finite energy, `∑|ŷ_k|² ≤ 3M²`. -/
lemma Wiener.ebound {y : Wave → Vec} {M : ℝ} (h : Wiener y M) (h0 : y 0 = 0) :
    EBound y (3 * M ^ 2) := by
  intro K
  have hM := h.nonneg
  have hle : ∀ k, ‖y k‖ ≤ ‖dotL k‖ * ‖y k‖ := fun k => by
    by_cases hk : k = 0
    · simp [hk, h0]
    · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_dotL hk)
  have hsingle : ∀ k ∈ K, ‖dotL k‖ * ‖y k‖ ≤ M := fun k hk =>
    (single_le_sum (f := fun k => ‖dotL k‖ * ‖y k‖) (fun _ _ => by positivity) hk).trans (h K)
  calc ∑ k ∈ K, nsq (y k) ≤ ∑ k ∈ K, 3 * ((‖dotL k‖ * ‖y k‖) * M) := sum_le_sum fun k hk => by
        have h1 := nsq_le_three (y k)
        have h2 := hle k
        have h3 := hsingle k hk
        have h4 := norm_nonneg (y k)
        nlinarith
    _ = 3 * M * ∑ k ∈ K, ‖dotL k‖ * ‖y k‖ := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ 3 * M * M := by gcongr; exact h K
    _ = 3 * M ^ 2 := by ring

lemma nsq_sub_le (a b : Vec) : nsq (a - b) ≤ 2 * nsq a + 2 * nsq b := by
  unfold nsq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := norm_sub_le (a i) (b i)
  simp only [Pi.sub_apply]
  nlinarith [norm_nonneg (a i - b i), norm_nonneg (a i), norm_nonneg (b i),
    sq_nonneg (‖a i‖ - ‖b i‖)]

lemma ebound_sub {x y : Wave → Vec} {Ex Ey : ℝ} (hx : EBound x Ex) (hy : EBound y Ey) :
    EBound (fun k => x k - y k) (2 * Ex + 2 * Ey) := fun K => by
  calc ∑ k ∈ K, nsq (x k - y k) ≤ ∑ k ∈ K, (2 * nsq (x k) + 2 * nsq (y k)) :=
        sum_le_sum fun k _ => nsq_sub_le _ _
    _ = 2 * ∑ k ∈ K, nsq (x k) + 2 * ∑ k ∈ K, nsq (y k) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * Ex + 2 * Ey := by linarith [hx K, hy K]

lemma lh_ebound {ν E₀ : ℝ} {u₀ : Wave → Vec} {U : Wave → ℝ → Vec}
    (hU : IsLerayHopf ν u₀ E₀ U) (hν : 0 ≤ ν) {s : ℝ} (hs : 0 ≤ s) :
    EBound (fun k => U k s) E₀ := fun K => by
  have h1 := hU.energy s hs K
  have h2 : 0 ≤ ∫ r in (0 : ℝ)..s, ∑ k ∈ K, ksq k * nsq (U k r) :=
    intervalIntegral.integral_nonneg hs fun r _ =>
      sum_nonneg fun k _ => mul_nonneg (ksq_nonneg k) (nsq_nonneg _)
  nlinarith [mul_nonneg hν h2]

lemma continuous_pair {X : Type*} [TopologicalSpace X] {F G : X → Vec} (hF : Continuous F)
    (hG : Continuous G) : Continuous fun x => pair (F x) (G x) := by
  simp only [pair_eq]
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun x => F x i := (continuous_apply i).comp hF
  have h2 : Continuous fun x => G x i := (continuous_apply i).comp hG
  exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
    ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))

/-! ### The weak form as an integral equation -/

/-- The Navier–Stokes field of mode `k`: `−P_k B_k(W) − ν|k|² Ŵ_k`. -/
noncomputable def fld (ν : ℝ) (W : Wave → ℝ → Vec) (k : Wave) (s : ℝ) : Vec :=
  -lerayL k (B k fun q => W q s) - ((ν * ksq k : ℝ) : ℂ) • W k s

lemma intervalIntegrable_fld {ν : ℝ} {W : Wave → ℝ → Vec} {k : Wave} {t : ℝ}
    (hB : IntervalIntegrable (fun s => B k fun q => W q s) volume 0 t) (hc : Continuous (W k)) :
    IntervalIntegrable (fld ν W k) volume 0 t := by
  have hcs : Continuous fun s => ((ν * ksq k : ℝ) : ℂ) • W k s := by fun_prop
  exact (hB.clm (lerayL k)).neg.sub (hcs.intervalIntegrable 0 t)

lemma form_of_weak {ν : ℝ} {u₀ : Wave → Vec} {W : Wave → ℝ → Vec} {k : Wave} {t : ℝ}
    (hB : IntervalIntegrable (fun s => B k fun q => W q s) volume 0 t) (hc : Continuous (W k))
    (h0 : W k 0 = u₀ k)
    (hw : W k t = u₀ k - lerayL k (∫ s in (0 : ℝ)..t, B k fun q => W q s) -
      ((ν * ksq k : ℝ) : ℂ) • ∫ s in (0 : ℝ)..t, W k s) :
    W k t = W k 0 + ∫ s in (0 : ℝ)..t, fld ν W k s := by
  have h1 : IntervalIntegrable (fun s => -lerayL k (B k fun q => W q s)) volume 0 t :=
    (hB.clm (lerayL k)).neg
  have h2 : IntervalIntegrable (fun s => ((ν * ksq k : ℝ) : ℂ) • W k s) volume 0 t :=
    (by fun_prop : Continuous fun s => ((ν * ksq k : ℝ) : ℂ) • W k s).intervalIntegrable 0 t
  have e : ∫ s in (0 : ℝ)..t, fld ν W k s = -lerayL k (∫ s in (0 : ℝ)..t, B k fun q => W q s) -
      ((ν * ksq k : ℝ) : ℂ) • ∫ s in (0 : ℝ)..t, W k s := by
    unfold fld
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_neg,
      (lerayL k).intervalIntegral_comp_comm hB, intervalIntegral.integral_smul]
  rw [e, h0, hw]
  abel

variable {ν T M E₀ : ℝ} {u₀ : Wave → Vec} {U v : Wave → ℝ → Vec}

lemma mem_uIcc_of_mem {s : ℝ} (hs : s ∈ Icc 0 T) : s ∈ uIcc 0 T := by
  rw [uIcc_of_le (hs.1.trans hs.2)]; exact hs

lemma IsStrong.integrable' (hv : IsStrong ν T M u₀ v) (k : Wave) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => B k fun q => v q s) volume 0 t :=
  (hv.integrable k).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_mem ht))

lemma IsStrong.form (hv : IsStrong ν T M u₀ v) (k : Wave) {s : ℝ} (hs : s ∈ Icc 0 T) :
    v k s = v k 0 + ∫ r in (0 : ℝ)..s, fld ν v k r :=
  form_of_weak (hv.integrable' k hs) (hv.cont k) (hv.init k) (hv.weak k s hs)

lemma lh_form (hU : IsLerayHopf ν u₀ E₀ U) (k : Wave) {s : ℝ} (hs : 0 ≤ s) :
    U k s = U k 0 + ∫ r in (0 : ℝ)..s, fld ν U k r :=
  form_of_weak (hU.integrable k s hs) (hU.cont k) (hU.init k) (hU.weak k s hs)

/-! ### The relative energy, mode by mode -/

/-- `r_k = ⟨B_k(U), v̂_k⟩ + ⟨B_k(v), Û_k⟩ − ⟨B_k(v), v̂_k⟩`. -/
noncomputable def rk (U v : Wave → ℝ → Vec) (k : Wave) (s : ℝ) : ℝ :=
  pair (B k fun q => U q s) (v k s) + pair (B k fun q => v q s) (U k s) -
    pair (B k fun q => v q s) (v k s)

lemma intervalIntegrable_rk (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v) (k : Wave)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable (rk U v k) volume 0 t := by
  have hBU := hU.integrable k t ht.1
  have hBv := hv.integrable' k ht
  have hcU : ContinuousOn (U k) (uIcc 0 t) := (hU.cont k).continuousOn
  have hcv : ContinuousOn (v k) (uIcc 0 t) := (hv.cont k).continuousOn
  exact ((intervalIntegrable_pair hBU hcv).add (intervalIntegrable_pair hBv hcU)).sub
    (intervalIntegrable_pair hBv hcv)

/-- **The relative energy of one mode.** -/
theorem nsq_sub_eq (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v) (k : Wave) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    nsq (U k t - v k t) = nsq (U k t) - nsq (u₀ k) + ∫ s in (0 : ℝ)..t,
      (2 * rk U v k s - 2 * (ν * ksq k) * nsq (U k s - v k s) +
        2 * (ν * ksq k) * nsq (U k s)) := by
  have ht0 := ht.1
  have hI : ∀ s ∈ uIcc 0 t, s ∈ Icc 0 t := fun s hs => by rwa [uIcc_of_le ht0] at hs
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hBU := hU.integrable k t ht0
  have hBv := hv.integrable' k ht
  have hfU := intervalIntegrable_fld (ν := ν) hBU (hU.cont k)
  have hfv := intervalIntegrable_fld (ν := ν) hBv (hv.cont k)
  have hcU : ContinuousOn (U k) (uIcc 0 t) := (hU.cont k).continuousOn
  have hcv : ContinuousOn (v k) (uIcc 0 t) := (hv.cont k).continuousOn
  have hFU : ∀ s ∈ Icc 0 t, U k s = U k 0 + ∫ r in (0 : ℝ)..s, fld ν U k r := fun s hs =>
    lh_form hU k hs.1
  have hFv : ∀ s ∈ Icc 0 t, v k s = v k 0 + ∫ r in (0 : ℝ)..s, fld ν v k r := fun s hs =>
    hv.form k (hsub s hs)
  have hvv := pair_of_integral ht0 hfv hfv hcv hcv hFv hFv
  have hUv := pair_of_integral ht0 hfU hfv hcU hcv hFU hFv
  have e1 : ∀ s ∈ uIcc 0 t, pair (fld ν v k s) (v k s) + pair (v k s) (fld ν v k s) =
      -2 * pair (B k fun q => v q s) (v k s) - 2 * (ν * ksq k) * nsq (v k s) := by
    intro s hs
    have hs' := hsub s (hI s hs)
    rw [pair_comm (v k s), fld, pair_sub_left, pair_neg_left, pair_leray (hv.divFree k s hs'),
      pair_ofReal_smul, pair_self]
    ring
  have e2 : ∀ s ∈ uIcc 0 t, pair (fld ν U k s) (v k s) + pair (U k s) (fld ν v k s) =
      -pair (B k fun q => U q s) (v k s) - pair (B k fun q => v q s) (U k s) -
        2 * (ν * ksq k) * pair (U k s) (v k s) := by
    intro s hs
    have hs1 := hI s hs
    have hs' := hsub s hs1
    rw [pair_comm (U k s), fld, fld, pair_sub_left, pair_neg_left,
      pair_leray (hv.divFree k s hs'), pair_ofReal_smul, pair_sub_left, pair_neg_left,
      pair_leray (hU.divFree k s hs1.1), pair_ofReal_smul, pair_comm (v k s) (U k s)]
    ring
  rw [intervalIntegral.integral_congr e1, hv.init, pair_self, pair_self] at hvv
  rw [intervalIntegral.integral_congr e2, hU.init, hv.init, pair_self] at hUv
  have iBUv := intervalIntegrable_pair hBU hcv
  have iBvU := intervalIntegrable_pair hBv hcU
  have iBvv := intervalIntegrable_pair hBv hcv
  have cnv : Continuous fun s => nsq (v k s) := continuous_nsq.comp (hv.cont k)
  have cpUv : Continuous fun s => pair (U k s) (v k s) := continuous_pair (hU.cont k) (hv.cont k)
  have iA : IntervalIntegrable (fun s => -2 * pair (B k fun q => v q s) (v k s) -
      2 * (ν * ksq k) * nsq (v k s)) volume 0 t :=
    (iBvv.const_mul _).sub ((cnv.intervalIntegrable 0 t).const_mul _)
  have iC : IntervalIntegrable (fun s => -pair (B k fun q => U q s) (v k s) -
      pair (B k fun q => v q s) (U k s) - 2 * (ν * ksq k) * pair (U k s) (v k s)) volume 0 t :=
    (iBUv.neg.sub iBvU).sub ((cpUv.intervalIntegrable 0 t).const_mul _)
  have hJ : (∫ s in (0 : ℝ)..t, (2 * rk U v k s - 2 * (ν * ksq k) * nsq (U k s - v k s) +
        2 * (ν * ksq k) * nsq (U k s))) =
      (∫ s in (0 : ℝ)..t, (-2 * pair (B k fun q => v q s) (v k s) -
        2 * (ν * ksq k) * nsq (v k s))) -
      2 * ∫ s in (0 : ℝ)..t, (-pair (B k fun q => U q s) (v k s) -
        pair (B k fun q => v q s) (U k s) - 2 * (ν * ksq k) * pair (U k s) (v k s)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub iA (iC.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [rk]
    rw [nsq_sub]
    ring
  rw [nsq_sub, hvv, hUv, hJ]
  ring

/-- Summed over a finite set of modes, with the energy inequality of `U`. -/
theorem sum_nsq_sub_le (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (K : Finset Wave) :
    ∑ k ∈ K, nsq (U k t - v k t) +
        2 * ν * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s - v k s) ≤
      E₀ - ∑ k ∈ K, nsq (u₀ k) + 2 * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, rk U v k s := by
  have hE := hU.energy t ht.1 K
  have iR : IntervalIntegrable (fun s => ∑ k ∈ K, rk U v k s) volume 0 t :=
    intervalIntegrable_fsum K fun k _ => intervalIntegrable_rk hU hv k ht
  have cW : Continuous fun s => ∑ k ∈ K, ksq k * nsq (U k s - v k s) :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_nsq.comp ((hU.cont k).sub (hv.cont k)))
  have cU : Continuous fun s => ∑ k ∈ K, ksq k * nsq (U k s) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_nsq.comp (hU.cont k))
  have iJ : ∀ k ∈ K, IntervalIntegrable (fun s => 2 * rk U v k s -
      2 * (ν * ksq k) * nsq (U k s - v k s) + 2 * (ν * ksq k) * nsq (U k s)) volume 0 t :=
    fun k _ => (((intervalIntegrable_rk hU hv k ht).const_mul _).sub
      ((continuous_nsq.comp ((hU.cont k).sub (hv.cont k))).intervalIntegrable 0 t
        |>.const_mul _)).add
      (((continuous_nsq.comp (hU.cont k)).intervalIntegrable 0 t).const_mul _)
  have hsum : ∑ k ∈ K, (∫ s in (0 : ℝ)..t, (2 * rk U v k s -
        2 * (ν * ksq k) * nsq (U k s - v k s) + 2 * (ν * ksq k) * nsq (U k s))) =
      2 * (∫ s in (0 : ℝ)..t, ∑ k ∈ K, rk U v k s) -
        2 * ν * (∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s - v k s)) +
        2 * ν * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s) := by
    rw [← intervalIntegral.integral_finsetSum iJ, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (iR.const_mul _) ((cW.intervalIntegrable 0 t).const_mul _),
      ← intervalIntegral.integral_add
        ((iR.const_mul _).sub ((cW.intervalIntegrable 0 t).const_mul _))
        ((cU.intervalIntegrable 0 t).const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
    congr 1
    · congr 1
      exact sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun k _ => by ring
  have hk : ∀ k ∈ K, nsq (U k t - v k t) = nsq (U k t) - nsq (u₀ k) +
      ∫ s in (0 : ℝ)..t, (2 * rk U v k s - 2 * (ν * ksq k) * nsq (U k s - v k s) +
        2 * (ν * ksq k) * nsq (U k s)) := fun k _ => nsq_sub_eq hU hv k ht
  rw [sum_congr rfl hk, sum_add_distrib, sum_sub_distrib, hsum]
  linarith

/-! ### The trilinear identity -/

lemma tt_decomp (v w : Wave → Vec) (kp : Wave × Wave) :
    tt (fun q => v q + w q) (fun q => v q + w q) v kp + tt v v (fun q => v q + w q) kp -
        tt v v v kp =
      tt w w v kp + tt v w v kp + tt v v w kp + tt w v v kp + tt v v v kp := by
  obtain ⟨k, p⟩ := kp
  simp only [tt, dot_add_left, dot_add_right, star_add]
  ring

/-- **The trilinear identity**: with `u = v + w`,
`b(u, u, v) + b(v, v, u) − b(v, v, v) = −b(w, v, w)`, for divergence-free real `u, v` of finite
energy and `v` in the Wiener class. -/
theorem tri_decomp {v w : Wave → Vec} {Eu Ev M : ℝ}
    (hud : ∀ p, dot (v p + w p) (kc p) = 0) (hvd : ∀ p, dot (v p) (kc p) = 0)
    (hur : ∀ k, v (-k) + w (-k) = star (v k + w k)) (hvr : ∀ k, v (-k) = star (v k))
    (huE : EBound (fun q => v q + w q) Eu) (hvE : EBound v Ev) (hW : Wiener v M) :
    tri (fun q => v q + w q) (fun q => v q + w q) v + tri v v (fun q => v q + w q) -
      tri v v v = -tri w v w := by
  have hwd : ∀ p, dot (w p) (kc p) = 0 := fun p => by
    have h := hud p
    rw [dot_add_left, hvd p, zero_add] at h
    exact h
  have hwr : ∀ k, w (-k) = star (w k) := fun k => by
    have h := hur k
    rw [star_add, hvr k] at h
    exact add_left_cancel h
  have hwE : EBound w (2 * Eu + 2 * Ev) := by
    have h := ebound_sub huE hvE
    simpa using h
  have S1 := summable_of_bound (sum_norm_tt_le_last hud huE huE hW)
  have S2 := summable_of_bound (sum_norm_tt_le_mid hvE huE hW)
  have S3 := summable_of_bound (sum_norm_tt_le_mid hvE hvE hW)
  have T1 := summable_of_bound (sum_norm_tt_le_last hwd hwE hwE hW)
  have T2 := summable_of_bound (sum_norm_tt_le_last hvd hvE hwE hW)
  have T3 := summable_of_bound (sum_norm_tt_le_mid hvE hwE hW)
  have T4 := summable_of_bound (sum_norm_tt_le_mid hwE hvE hW)
  have e1 : tri (fun q => v q + w q) (fun q => v q + w q) v + tri v v (fun q => v q + w q) -
      tri v v v = tri w w v + tri v w v + tri v v w + tri w v v + tri v v v := by
    rw [tri, tri, tri, ← S1.tsum_add S2, ← (S1.add S2).tsum_sub S3]
    simp only [tt_decomp]
    rw [(((T1.add T2).add T3).add T4).tsum_add S3, ((T1.add T2).add T3).tsum_add T4,
      (T1.add T2).tsum_add T3, T1.tsum_add T2]
    rfl
  rw [e1, tri_swap (x := w) (y := v) (z := w) hwd hvr hwr,
    tri_swap (x := v) (y := w) (z := v) hvd hwr hvr, tri_self hwd hvr, tri_self hvd hvr]
  ring

/-! ### Passage to all modes -/

/-- `Re[b(U, U, v) + b(v, v, U) − b(v, v, v)]` at time `s`. -/
noncomputable def rel (U v : Wave → ℝ → Vec) (s : ℝ) : ℝ :=
  (tri (fun q => U q s) (fun q => U q s) (fun q => v q s) +
    tri (fun q => v q s) (fun q => v q s) (fun q => U q s) -
    tri (fun q => v q s) (fun q => v q s) (fun q => v q s)).re

/-- The bound of the three trilinear series. -/
noncomputable def relBound (E₀ M : ℝ) : ℝ :=
  3 * M * ((E₀ + E₀) / 2) + 3 * M * ((3 * M ^ 2 + E₀) / 2) +
    3 * M * ((3 * M ^ 2 + 3 * M ^ 2) / 2)

lemma IsStrong.ebound (hv : IsStrong ν T M u₀ v) {s : ℝ} (hs : s ∈ Icc 0 T) :
    EBound (fun k => v k s) (3 * M ^ 2) :=
  (hv.wiener s hs).ebound (hv.mean s hs)

lemma rk_eq (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v) {s : ℝ}
    (hs : s ∈ Icc 0 T) (k : Wave) :
    rk U v k s = (∑' p, tt (fun q => U q s) (fun q => U q s) (fun q => v q s) (k, p) +
      ∑' p, tt (fun q => v q s) (fun q => v q s) (fun q => U q s) (k, p) -
      ∑' p, tt (fun q => v q s) (fun q => v q s) (fun q => v q s) (k, p)).re := by
  have sU := summable_trm (lh_ebound hU hν hs.1) (fun p => hU.divFree p s hs.1) k
  have sv := summable_trm (hv.ebound hs) (fun p => hv.divFree p s hs) k
  rw [tsum_fiber_eq sU, tsum_fiber_eq sv, tsum_fiber_eq sv]
  simp only [rk, pair, Complex.add_re, Complex.sub_re]

lemma bounds_at (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v) {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    (∀ F, ∑ kp ∈ F, ‖tt (fun q => U q s) (fun q => U q s) (fun q => v q s) kp‖ ≤
      3 * M * ((E₀ + E₀) / 2)) ∧
    (∀ F, ∑ kp ∈ F, ‖tt (fun q => v q s) (fun q => v q s) (fun q => U q s) kp‖ ≤
      3 * M * ((3 * M ^ 2 + E₀) / 2)) ∧
    (∀ F, ∑ kp ∈ F, ‖tt (fun q => v q s) (fun q => v q s) (fun q => v q s) kp‖ ≤
      3 * M * ((3 * M ^ 2 + 3 * M ^ 2) / 2)) := by
  have hUE := lh_ebound hU hν hs.1
  have hvE := hv.ebound hs
  have hW := hv.wiener s hs
  exact ⟨sum_norm_tt_le_last (fun p => hU.divFree p s hs.1) hUE hUE hW,
    sum_norm_tt_le_mid hvE hUE hW, sum_norm_tt_le_mid hvE hvE hW⟩

lemma hasSum_rk (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v) {s : ℝ}
    (hs : s ∈ Icc 0 T) : HasSum (fun k => rk U v k s) (rel U v s) := by
  obtain ⟨b1, b2, b3⟩ := bounds_at hν hU hv hs
  have h := ((hasSum_fiber (summable_of_bound b1)).add
    (hasSum_fiber (summable_of_bound b2))).sub (hasSum_fiber (summable_of_bound b3))
  have h' := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply] at h'
  convert h' using 1
  · funext k
    exact rk_eq hν hU hv hs k
  · rfl

lemma abs_sum_rk_le (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v)
    {s : ℝ} (hs : s ∈ Icc 0 T) (K : Finset Wave) :
    |∑ k ∈ K, rk U v k s| ≤ relBound E₀ M := by
  obtain ⟨b1, b2, b3⟩ := bounds_at hν hU hv hs
  have f1 := sum_norm_fiber_le b1 K
  have f2 := sum_norm_fiber_le b2 K
  have f3 := sum_norm_fiber_le b3 K
  calc |∑ k ∈ K, rk U v k s| ≤ ∑ k ∈ K, |rk U v k s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K, (‖∑' p, tt (fun q => U q s) (fun q => U q s) (fun q => v q s) (k, p)‖ +
        ‖∑' p, tt (fun q => v q s) (fun q => v q s) (fun q => U q s) (k, p)‖ +
        ‖∑' p, tt (fun q => v q s) (fun q => v q s) (fun q => v q s) (k, p)‖) :=
        sum_le_sum fun k _ => by
          rw [rk_eq hν hU hv hs k]
          refine (Complex.abs_re_le_norm _).trans ?_
          exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ relBound E₀ M := by
        rw [sum_add_distrib, sum_add_distrib]
        unfold relBound
        linarith

/-- Dominated convergence on `[0, t]` with a constant bound. -/
lemma tendsto_integral_of_bound {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (hF : ∀ m, IntervalIntegrable (F m) volume 0 t)
    (hlim : ∀ s ∈ Icc 0 t, Tendsto (fun m => F m s) atTop (𝓝 (f s)))
    (hb : ∀ m, ∀ s ∈ Icc 0 t, |F m s| ≤ C) :
    Tendsto (fun m => ∫ s in (0 : ℝ)..t, F m s) atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  have hsub : ∀ s ∈ Ι (0 : ℝ) t, s ∈ Icc 0 t := fun s hs => by
    rw [uIoc_of_le ht] at hs; exact Ioc_subset_Icc_self hs
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun m => (hF m).aestronglyMeasurable_restrict_uIoc) ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun m => Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs]; exact hb m s (hsub s hs)
  · exact Eventually.of_forall fun s hs => hlim s (hsub s hs)

/-- A bounded pointwise limit of integrable functions on `[0, t]` is integrable. -/
lemma intervalIntegrable_of_tendsto {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (hF : ∀ m, IntervalIntegrable (F m) volume 0 t)
    (hlim : ∀ s ∈ Icc 0 t, Tendsto (fun m => F m s) atTop (𝓝 (f s)))
    (hb : ∀ s ∈ Icc 0 t, |f s| ≤ C) : IntervalIntegrable f volume 0 t := by
  have hsub : ∀ s ∈ Ι (0 : ℝ) t, s ∈ Icc 0 t := fun s hs => by
    rw [uIoc_of_le ht] at hs; exact Ioc_subset_Icc_self hs
  have hm : AEStronglyMeasurable f (volume.restrict (Ι (0 : ℝ) t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hF m).aestronglyMeasurable_restrict_uIoc)
      ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs =>
        hlim s (hsub s hs)))
  refine (intervalIntegrable_const (c := C)).mono_fun hm ?_
  exact (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs => by
    simp only [Real.norm_eq_abs]
    exact (hb s (hsub s hs)).trans (le_abs_self C))

lemma abs_rel_le (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v) {s : ℝ}
    (hs : s ∈ Icc 0 T) : |rel U v s| ≤ relBound E₀ M :=
  le_of_tendsto' ((continuous_abs.tendsto _).comp ((hasSum_rk hν hU hv hs).comp tendsto_head))
    fun m => abs_sum_rk_le hν hU hv hs (head m)

lemma intervalIntegrable_rel (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ E₀ U)
    (hv : IsStrong ν T M u₀ v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (rel U v) volume 0 t := by
  have hT : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  exact intervalIntegrable_of_tendsto ht.1
    (fun m => intervalIntegrable_fsum (head m) fun k _ => intervalIntegrable_rk hU hv k ht)
    (fun s hs => (hasSum_rk hν hU hv (hT s hs)).comp tendsto_head)
    (fun s hs => abs_rel_le hν hU hv (hT s hs))

/-- **The relative energy inequality**: for every finite set `K` of modes and `t ∈ [0, T]`,
`∑_K |Û_k − v̂_k|²(t) + 2ν ∫₀ᵗ ∑_K |k|²|Û_k − v̂_k|² ≤ 2 ∫₀ᵗ Re[b(U,U,v) + b(v,v,U) − b(v,v,v)]`.
-/
theorem relative_energy (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ (∑' k, nsq (u₀ k)) U)
    (hv : IsStrong ν T M u₀ v) {t : ℝ} (ht : t ∈ Icc 0 T) (K : Finset Wave) :
    ∑ k ∈ K, nsq (U k t - v k t) +
        2 * ν * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s - v k s) ≤
      2 * ∫ s in (0 : ℝ)..t, rel U v s := by
  set E₀ := ∑' k, nsq (u₀ k)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hE0 : HasSum (fun k => nsq (u₀ k)) E₀ := by
    have hb : EBound u₀ (3 * M ^ 2) := by
      have h := hv.ebound h0T
      simpa [hv.init] using h
    exact (summable_of_sum_le (fun _ => nsq_nonneg _) hb).hasSum
  have hT : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  let Km : ℕ → Finset Wave := fun m => K ∪ head m
  have hKm : Tendsto Km atTop atTop :=
    tendsto_atTop_mono (fun m => subset_union_right) tendsto_head
  have h1 : Tendsto (fun m => ∑ k ∈ Km m, nsq (u₀ k)) atTop (𝓝 E₀) := hE0.comp hKm
  have h2 : Tendsto (fun m => ∫ s in (0 : ℝ)..t, ∑ k ∈ Km m, rk U v k s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, rel U v s)) :=
    tendsto_integral_of_bound ht.1
      (fun m => intervalIntegrable_fsum _ fun k _ => intervalIntegrable_rk hU hv k ht)
      (fun s hs => (hasSum_rk hν hU hv (hT s hs)).comp hKm)
      (fun m s hs => abs_sum_rk_le hν hU hv (hT s hs) (Km m))
  have h3 : ∀ m, ∑ k ∈ K, nsq (U k t - v k t) +
        2 * ν * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s - v k s) ≤
      E₀ - ∑ k ∈ Km m, nsq (u₀ k) + 2 * ∫ s in (0 : ℝ)..t, ∑ k ∈ Km m, rk U v k s := by
    intro m
    refine le_trans ?_ (sum_nsq_sub_le hU hv ht (Km m))
    have hsub : K ⊆ Km m := subset_union_left
    have c1 : ∀ L : Finset Wave, Continuous fun s => ∑ k ∈ L, ksq k * nsq (U k s - v k s) :=
      fun L => continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_nsq.comp ((hU.cont k).sub (hv.cont k)))
    have a1 : ∑ k ∈ K, nsq (U k t - v k t) ≤ ∑ k ∈ Km m, nsq (U k t - v k t) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => nsq_nonneg _
    have a2 : ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s - v k s) ≤
        ∫ s in (0 : ℝ)..t, ∑ k ∈ Km m, ksq k * nsq (U k s - v k s) :=
      intervalIntegral.integral_mono_on ht.1 ((c1 K).intervalIntegrable 0 t)
        ((c1 (Km m)).intervalIntegrable 0 t) fun s _ =>
          sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
            mul_nonneg (ksq_nonneg k) (nsq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 2 * ν)]
  have h4 : Tendsto (fun m => E₀ - ∑ k ∈ Km m, nsq (u₀ k) +
      2 * ∫ s in (0 : ℝ)..t, ∑ k ∈ Km m, rk U v k s) atTop
      (𝓝 (E₀ - E₀ + 2 * ∫ s in (0 : ℝ)..t, rel U v s)) :=
    (tendsto_const_nhds.sub h1).add (h2.const_mul 2)
  have h5 := ge_of_tendsto' h4 h3
  linarith

/-! ### Gronwall -/

/-- The nonlinear term is at most `3M |w|²`. -/
theorem rel_le (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ E₀ U) (hv : IsStrong ν T M u₀ v) {s : ℝ}
    (hs : s ∈ Icc 0 T) : rel U v s ≤ 3 * M * ∑' k, nsq (U k s - v k s) := by
  have hUE := lh_ebound hU hν hs.1
  have hvE := hv.ebound hs
  have hW := hv.wiener s hs
  have hM := hW.nonneg
  set w : Wave → Vec := fun q => U q s - v q s with hw
  have hu : (fun q => U q s) = fun q => v q s + w q := by funext q; simp [w]
  have hsw : Summable fun k => nsq (w k) :=
    summable_of_sum_le (fun _ => nsq_nonneg _) (ebound_sub hUE hvE)
  have hwE : EBound w (∑' k, nsq (w k)) := fun K =>
    hsw.sum_le_tsum K fun _ _ => nsq_nonneg _
  have key := tri_decomp (v := fun q => v q s) (w := w) (Eu := E₀)
    (fun p => by simpa [w] using hU.divFree p s hs.1) (fun p => hv.divFree p s hs)
    (fun k => by simpa [w] using hU.real k s hs.1)
    (fun k => hv.real k s hs) (by simpa [w] using hUE) hvE hW
  have hb := norm_tsum_le_of_bound (sum_norm_tt_le_mid hwE hwE hW)
  unfold rel
  rw [hu, key, Complex.neg_re]
  have := Complex.abs_re_le_norm (tri w (fun q => v q s) w)
  rw [tri] at this
  calc -(tri w (fun q => v q s) w).re ≤ ‖∑' kp, tt w (fun q => v q s) w kp‖ := by
        rw [tri]; linarith [neg_abs_le (∑' kp, tt w (fun q => v q s) w kp).re]
    _ ≤ 3 * M * ((∑' k, nsq (w k) + ∑' k, nsq (w k)) / 2) := hb
    _ = 3 * M * ∑' k, nsq (w k) := by ring

/-- **Weak–strong uniqueness.** A Leray–Hopf solution whose energy inequality starts from the
energy of the data, `E₀ = ∑|û_k(0)|²`, agrees on `[0, T]` with any strong solution from the same
data whose gradient stays in the Wiener algebra. -/
theorem weak_strong (hν : 0 ≤ ν) (hU : IsLerayHopf ν u₀ (∑' k, nsq (u₀ k)) U)
    (hv : IsStrong ν T M u₀ v) : ∀ k, ∀ t ∈ Icc 0 T, U k t = v k t := by
  set E₀ := ∑' k, nsq (u₀ k)
  intro k t ht
  have hM : 0 ≤ M := (hv.wiener 0 ⟨le_rfl, ht.1.trans ht.2⟩).nonneg
  let φ : ℝ → ℝ := fun s => ∑' k, nsq (U k s - v k s)
  have hsum : ∀ s ∈ Icc 0 T, Summable fun k => nsq (U k s - v k s) := fun s hs =>
    summable_of_sum_le (fun _ => nsq_nonneg _)
      (ebound_sub (lh_ebound hU hν hs.1) (hv.ebound hs))
  have hφ0 : ∀ s ∈ Icc 0 T, 0 ≤ φ s := fun s _ => tsum_nonneg fun _ => nsq_nonneg _
  have hφB : ∀ s ∈ Icc 0 T, φ s ≤ 2 * E₀ + 2 * (3 * M ^ 2) := fun s hs =>
    Real.tsum_le_of_sum_le (fun _ => nsq_nonneg _)
      (ebound_sub (lh_ebound hU hν hs.1) (hv.ebound hs))
  have hint : ∀ t ∈ Icc 0 T, IntervalIntegrable φ volume 0 t := fun t ht => by
    have hTt : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    refine intervalIntegrable_of_tendsto (F := fun m s => ∑ k ∈ head m, nsq (U k s - v k s))
      (C := 2 * E₀ + 2 * (3 * M ^ 2)) ht.1 (fun m => ?_)
      (fun s hs => (hsum s (hTt s hs)).hasSum.comp tendsto_head) (fun s hs => ?_)
    · exact (continuous_finsetSum _ fun k _ =>
        continuous_nsq.comp ((hU.cont k).sub (hv.cont k))).intervalIntegrable 0 t
    · rw [abs_of_nonneg (hφ0 s (hTt s hs))]
      exact hφB s (hTt s hs)
  have hgr : ∀ t ∈ Icc 0 T, φ t ≤ 6 * M * ∫ s in (0 : ℝ)..t, φ s := fun t ht => by
    have hTt : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have h1 : φ t ≤ 2 * ∫ s in (0 : ℝ)..t, rel U v s :=
      Real.tsum_le_of_sum_le (fun _ => nsq_nonneg _) fun K => by
        have h := relative_energy hν hU hv ht K
        have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s - v k s) :=
          intervalIntegral.integral_nonneg ht.1 fun s _ =>
            sum_nonneg fun k _ => mul_nonneg (ksq_nonneg k) (nsq_nonneg _)
        nlinarith [mul_nonneg hν h2]
    have h2 : ∫ s in (0 : ℝ)..t, rel U v s ≤ ∫ s in (0 : ℝ)..t, 3 * M * φ s :=
      intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_rel hν hU hv ht)
        ((hint t ht).const_mul _) fun s hs => rel_le hν hU hv (hTt s hs)
    rw [intervalIntegral.integral_const_mul] at h2
    linarith
  have hzero := eq_zero_of_le_integral (by positivity : 0 ≤ 6 * M) hφ0
    (hint T ⟨ht.1.trans ht.2, le_rfl⟩) hgr t ht
  have hk : nsq (U k t - v k t) ≤ φ t := (hsum t ht).le_tsum k fun _ _ => nsq_nonneg _
  have hk0 : nsq (U k t - v k t) = 0 := le_antisymm (hk.trans hzero.le) (nsq_nonneg _)
  exact sub_eq_zero.1 (nsq_eq_zero hk0)

/-! ### The decaying shear: a strong solution -/

/-- `e₂ = (0, 1, 0)`. -/
def e2 : Wave := Pi.single 1 1

/-- `e₁` as a complex vector. -/
def e1v : Vec := Pi.single 0 1

lemma e2_zero : e2 0 = 0 := by simp [e2]

lemma neg_e2_zero : (-e2) 0 = 0 := by simp [e2]

lemma e2_ne_neg : e2 ≠ -e2 := by
  intro h
  have := congrFun h 1
  simp [e2] at this

lemma e2_ne_zero : e2 ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [e2] at this

lemma dot_e1v (q : Wave) : dot e1v (kc q) = q 0 := by
  simp [dot, e1v, kc, Pi.single_apply]

lemma star_e1v : star e1v = e1v := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [e1v]
  · simp [e1v, hi]

/-- The coefficient of the shear data at `k`. -/
noncomputable def shearC (a : ℂ) (k : Wave) : ℂ :=
  if k = e2 then a else if k = -e2 then star a else 0

/-- **Shear data** `û_{e₂} = a e₁`, `û_{−e₂} = conj(a) e₁`: the field `2 Re(a e^{i x₂}) e₁`. -/
noncomputable def shear (a : ℂ) (k : Wave) : Vec := shearC a k • e1v

/-- **The decaying shear** `v̂_k(t) = e^{−ν|k|²t} û_k`. -/
noncomputable def shearFlow (ν : ℝ) (a : ℂ) (k : Wave) (t : ℝ) : Vec :=
  ((Real.exp (-(ν * ksq k) * t) : ℝ) : ℂ) • shear a k

lemma shearC_of_zero {a : ℂ} {q : Wave} (hq : q 0 ≠ 0) : shearC a q = 0 := by
  have h1 : q ≠ e2 := fun h => hq (h ▸ e2_zero)
  have h2 : q ≠ -e2 := fun h => hq (h ▸ neg_e2_zero)
  simp [shearC, h1, h2]

lemma shearC_zero (a : ℂ) : shearC a 0 = 0 := by
  have h1 : (0 : Wave) ≠ e2 := fun h => e2_ne_zero h.symm
  have h2 : (0 : Wave) ≠ -e2 := fun h => e2_ne_zero (neg_eq_zero.1 h.symm)
  simp [shearC, h1, h2]

lemma shearC_neg (a : ℂ) (k : Wave) : shearC a (-k) = star (shearC a k) := by
  unfold shearC
  by_cases h1 : k = e2
  · subst h1
    simp [e2_ne_neg.symm]
  · by_cases h2 : k = -e2
    · subst h2
      simp [e2_ne_neg.symm]
    · have h3 : -k ≠ e2 := fun h => h2 (by rw [← h, neg_neg])
      have h4 : -k ≠ -e2 := fun h => h1 (neg_injective h)
      simp [h1, h2, h3, h4]

lemma shearC_support {a : ℂ} {k : Wave} (hk : k ∉ ({e2, -e2} : Finset Wave)) :
    shearC a k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [shearC, hk.1, hk.2]

/-- Fields of the form `f(q) e₁` with `f(q) = 0` unless `q₁ = 0` have no triads: each
`û_p · (k − p)` vanishes when `û_{k−p} ≠ 0`. -/
lemma trm_shear_eq_zero (f : Wave → ℂ) (hf : ∀ q : Wave, q 0 ≠ 0 → f q = 0) (k p : Wave) :
    trm k (fun q => f q • e1v) p = 0 := by
  show (Complex.I * dot (f p • e1v) (kc (k - p))) • (f (k - p) • e1v) = 0
  by_cases hq : (k - p) 0 = 0
  · rw [dot_csmul_left, dot_e1v, hq]
    simp
  · rw [hf _ hq, zero_smul, smul_zero]

lemma shearFlow_eq (ν : ℝ) (a : ℂ) (t : ℝ) :
    (fun q => shearFlow ν a q t) =
      fun q => (((Real.exp (-(ν * ksq q) * t) : ℝ) : ℂ) * shearC a q) • e1v := by
  funext q
  simp only [shearFlow, shear, smul_smul]

lemma B_shearFlow (ν : ℝ) (a : ℂ) (k : Wave) (t : ℝ) : B k (fun q => shearFlow ν a q t) = 0 := by
  rw [shearFlow_eq]
  have h : ∀ p, trm k (fun q => (((Real.exp (-(ν * ksq q) * t) : ℝ) : ℂ) * shearC a q) • e1v)
      p = 0 := fun p =>
    trm_shear_eq_zero _ (fun q hq => by simp [shearC_of_zero hq]) k p
  simp only [B, h, tsum_zero]

lemma exp_eq_one_sub (c t : ℝ) :
    Real.exp (-c * t) = 1 - c * ∫ s in (0 : ℝ)..t, Real.exp (-c * s) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.exp (-c * s)) (f' := fun s => -c * Real.exp (-c * s)) (a := 0) (b := t)
    (fun x _ => by
      have := ((hasDerivAt_id x).const_mul (-c)).exp
      exact this.congr_deriv (by simp only [id]; ring))
    ((by fun_prop : Continuous fun s => -c * Real.exp (-c * s)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [mul_zero, Real.exp_zero] at h
  linarith

lemma norm_shearFlow_le (hν : 0 ≤ ν) (a : ℂ) (k : Wave) {t : ℝ} (ht : 0 ≤ t) :
    ‖shearFlow ν a k t‖ ≤ ‖shear a k‖ := by
  rw [shearFlow, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-(ν * ksq k) * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hν (ksq_nonneg k)])
  calc Real.exp (-(ν * ksq k) * t) * ‖shear a k‖ ≤ 1 * ‖shear a k‖ := by gcongr
    _ = ‖shear a k‖ := one_mul _

/-- The Wiener norm of the shear: `|e₂| |û_{e₂}| + |−e₂| |û_{−e₂}|`. -/
noncomputable def shearM (a : ℂ) : ℝ :=
  ‖dotL e2‖ * ‖shear a e2‖ + ‖dotL (-e2)‖ * ‖shear a (-e2)‖

lemma shear_wiener (hν : 0 ≤ ν) (a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Wiener (fun k => shearFlow ν a k t) (shearM a) := by
  classical
  intro K
  set g : Wave → ℝ := fun k => ‖dotL k‖ * ‖shear a k‖
  have h1 : ∑ k ∈ K, ‖dotL k‖ * ‖shearFlow ν a k t‖ ≤ ∑ k ∈ K, g k :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (norm_shearFlow_le hν a k ht) (norm_nonneg _)
  have h2 : ∑ k ∈ K, g k = ∑ k ∈ K with k ∈ ({e2, -e2} : Finset Wave), g k := by
    refine (sum_filter_of_ne fun k _ hk => ?_).symm
    by_contra hS
    exact hk (by simp [g, shear, shearC_support hS])
  have h3 : ∑ k ∈ K with k ∈ ({e2, -e2} : Finset Wave), g k ≤
      ∑ k ∈ ({e2, -e2} : Finset Wave), g k :=
    sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2) fun k _ _ => by positivity
  rw [sum_pair e2_ne_neg] at h3
  unfold shearM
  linarith

/-- **The decaying shear is a strong solution** on every `[0, T]`, with Wiener norm `shearM a`.
This is the witness that `IsStrong` is not empty. -/
theorem shear_isStrong (hν : 0 ≤ ν) (a : ℂ) (T : ℝ) :
    IsStrong ν T (shearM a) (shear a) (shearFlow ν a) where
  init k := by simp [shearFlow]
  real k t _ := by
    simp only [shearFlow, shear, ksq_neg, shearC_neg, star_smul, star_e1v, Complex.star_def,
      Complex.conj_ofReal]
  divFree k t _ := by
    simp only [shearFlow, shear, dot_csmul_left, dot_e1v]
    by_cases hk : k 0 = 0
    · simp [hk]
    · simp [shearC_of_zero hk]
  mean t _ := by simp [shearFlow, shear, shearC_zero]
  cont k := by unfold shearFlow; fun_prop
  integrable k := by
    simp only [B_shearFlow]
    exact intervalIntegrable_const
  weak k t _ := by
    simp only [B_shearFlow, intervalIntegral.integral_zero, map_zero, sub_zero]
    simp only [shearFlow]
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal]
    conv_lhs => rw [exp_eq_one_sub]
    simp only [neg_mul]
    rw [← smul_assoc, smul_eq_mul, ← Complex.ofReal_mul]
    rw [show (fun s : ℝ => Real.exp (-(ν * ksq k * s))) = fun s => Real.exp (-(ν * ksq k) * s) by
      funext s; ring_nf]
    push_cast
    rw [sub_smul, one_smul]
  wiener t ht := shear_wiener hν a ht.1

lemma shear_isData (a : ℂ) : IsData (shear a) (∑' k, nsq (shear a k)) where
  real k := by simp only [shear, shearC_neg, star_smul, star_e1v, Complex.star_def]
  divFree k := by
    simp only [shear, dot_csmul_left, dot_e1v]
    by_cases hk : k 0 = 0
    · simp [hk]
    · simp [shearC_of_zero hk]
  zero := by simp [shear, shearC_zero]
  energy K := by
    have hs : Summable fun k => nsq (shear a k) :=
      summable_of_ne_finset_zero (s := {e2, -e2}) fun k hk => by
        simp [shear, shearC_support hk, nsq]
    exact hs.sum_le_tsum K fun _ _ => nsq_nonneg _

/-- **Every Leray–Hopf solution from shear data is the decaying shear**, for all `t ≥ 0`. -/
theorem lerayHopf_shear (hν : 0 ≤ ν) (a : ℂ) {U : Wave → ℝ → Vec}
    (hU : IsLerayHopf ν (shear a) (∑' k, nsq (shear a k)) U) :
    ∀ k t, 0 ≤ t → U k t = shearFlow ν a k t := fun k t ht =>
  weak_strong hν hU (shear_isStrong hν a t) k t ⟨ht, le_rfl⟩

/-- **The Galerkin limit from shear data is the decaying shear**: a subsequence of the Galerkin
approximants converges, mode by mode at every `t ≥ 0`, to `shearFlow ν a`. -/
theorem galerkin_shear (hν : 0 < ν) (a : ℂ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ k t, 0 ≤ t → Tendsto (fun n => approx (shear_isData a) ν (φ n) k t) atTop
      (𝓝 (shearFlow ν a k t)) := by
  obtain ⟨U, φ, hφ, hT, hU⟩ := exists_lerayHopf (shear_isData a) hν
  exact ⟨φ, hφ, fun k t ht => lerayHopf_shear hν.le a hU k t ht ▸ hT k t ht⟩

end TauTrack.S73.WeakStrong
