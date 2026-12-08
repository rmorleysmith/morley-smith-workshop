import TauTrack.S73.GalerkinLiouville

/-!
# Leray–Hopf solutions on `T³`, part 1: bounds uniform in the truncation (S73 round 14)

S73-PLAN §18, modelling only. This file prepares the passage `N → ∞` from the Galerkin systems
on the lattice balls `S_N = {0 < |k|² ≤ N}` to a Leray–Hopf weak solution of Navier–Stokes on
`T³` in Fourier variables (`LerayHopf.lean`).

* **Triad terms.** `trm k u p = i (û_p · (k − p)) û_{k−p}`, so that the Galerkin nonlinearity is
  `B_k = ∑_{p ∈ S} trm k u p` (`nonlin_eq_sum`). For divergence-free `u`,
  `û_p · (k − p) = û_p · k`, so `|trm k u p| ≤ c_k |û_p| |û_{k−p}|` with `c_k = ‖v ↦ v · k‖`
  (`norm_trm_le`).
* **Bounds from the energy alone.** If every finite partial energy of `u` is at most `E`
  (`EBound u E`), then `∑_{p ∈ F} |û_p||û_{k−p}| ≤ E` for every finite `F` (`sum_mul_norm_le`,
  using that `p ↦ k − p` is injective), so every finite sum of triad terms has norm at most
  `c_k E` (`norm_sum_trm_le`).
* **The tail bound.** On modes with `|p|² ≥ m²`,
  `|û_p||û_{k−p}| ≤ (|p|²|û_p|² + |û_{k−p}|²)/(2m)` (`sum_mul_norm_tail`), so the triads with
  `|p| ≥ m` cost at most `c_k (D + E)/(2m)`, where `D = ∑|p|²|û_p|²` is the dissipation density.
* **The Galerkin approximants** `approx h ν N`, the solutions on `S_N` from the truncated data
  `trunc N u₀`, with the bounds uniform in `N` (for `ν ≥ 0`, `t ≥ 0`):
  - `ebound_approx`: every finite partial energy is at most `E₀`;
  - `energy_add_integral_diss`: Leray's energy equality `E(t) + 2ν ∫₀ᵗ D = E(0)`;
  - `integral_diss_le`: `∫₀ᵗ D ≤ E₀/(2ν)`;
  - `norm_approx_sub_le`: each mode is Lipschitz in time with a constant independent of `N`;
  - `norm_nonlin_sub_head_le`: the triads outside the head `{|p| ≤ m}` cost at most
    `c_k (D + E₀)/(2m)` at each time.

Classical sources: J. Leray, Acta Math. 63 (1934); E. Hopf, Math. Nachr. 4 (1951). The Fourier
form of the compactness argument is standard (Constantin–Foias, *Navier–Stokes Equations*, 1988).
-/

open Finset Set Filter Topology MeasureTheory
open scoped NNReal

namespace TauTrack.S73.LerayHopf

open GalerkinEnergy GalerkinExistence GalerkinLiouville LatticeGalerkin

/-! ### Triad terms and the energy -/

/-- `|v|² = ∑_i |v_i|²`. -/
noncomputable def nsq (v : Vec) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma nsq_nonneg (v : Vec) : 0 ≤ nsq v := by unfold nsq; positivity

lemma sq_norm_le_nsq (v : Vec) : ‖v‖ ^ 2 ≤ nsq v := by
  have h : ‖v‖ ≤ Real.sqrt (nsq v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (nsq v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = nsq v := Real.sq_sqrt (nsq_nonneg v)

lemma norm_le_sqrt_nsq (v : Vec) : ‖v‖ ≤ Real.sqrt (nsq v) :=
  Real.le_sqrt_of_sq_le (sq_norm_le_nsq v)

lemma mul_norm_le (a b : Vec) : ‖a‖ * ‖b‖ ≤ (nsq a + nsq b) / 2 := by
  nlinarith [sq_norm_le_nsq a, sq_norm_le_nsq b, sq_nonneg (‖a‖ - ‖b‖)]

/-- Every finite partial energy is at most `E`. -/
def EBound (u : Wave → Vec) (E : ℝ) : Prop := ∀ K : Finset Wave, ∑ k ∈ K, nsq (u k) ≤ E

lemma EBound.nsq_le {u : Wave → Vec} {E : ℝ} (h : EBound u E) (k : Wave) : nsq (u k) ≤ E := by
  simpa using h {k}

lemma EBound.nonneg {u : Wave → Vec} {E : ℝ} (h : EBound u E) : 0 ≤ E := by
  simpa using h ∅

/-- **The shift `p ↦ k − p` is injective**, so a shifted finite partial energy is a partial
energy. -/
lemma EBound.sum_shift {u : Wave → Vec} {E : ℝ} (h : EBound u E) (F : Finset Wave) (k : Wave) :
    ∑ p ∈ F, nsq (u (k - p)) ≤ E := by
  have hinj : ∀ a ∈ F, ∀ b ∈ F, k - a = k - b → a = b := fun a _ b _ hab => by
    simpa using hab
  rw [← Finset.sum_image (f := fun q => nsq (u q)) hinj]
  exact h _

lemma EBound.sum_mul_norm_le {u : Wave → Vec} {E : ℝ} (h : EBound u E) (F : Finset Wave)
    (k : Wave) : ∑ p ∈ F, ‖u p‖ * ‖u (k - p)‖ ≤ E := by
  calc ∑ p ∈ F, ‖u p‖ * ‖u (k - p)‖ ≤ ∑ p ∈ F, (nsq (u p) + nsq (u (k - p))) / 2 :=
        Finset.sum_le_sum fun p _ => mul_norm_le _ _
    _ = ((∑ p ∈ F, nsq (u p)) + ∑ p ∈ F, nsq (u (k - p))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (E + E) / 2 := by linarith [h F, h.sum_shift F k]
    _ = E := by ring

/-- **The tail bound**: on modes with `|p|² ≥ m²`,
`∑ |û_p||û_{k−p}| ≤ (∑ |p|²|û_p|² + E)/(2m)`. -/
lemma EBound.sum_mul_norm_tail {u : Wave → Vec} {E : ℝ} (h : EBound u E) {F : Finset Wave}
    {m : ℕ} (hm : 0 < m) (hF : ∀ p ∈ F, (m : ℝ) ^ 2 ≤ ksq p) (k : Wave) :
    ∑ p ∈ F, ‖u p‖ * ‖u (k - p)‖ ≤ ((∑ p ∈ F, ksq p * nsq (u p)) + E) / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ p ∈ F, ‖u p‖ * ‖u (k - p)‖ ≤ (ksq p * nsq (u p) + nsq (u (k - p))) / (2 * m) := by
    intro p hp
    rw [le_div_iff₀ (by positivity)]
    have h1 := sq_norm_le_nsq (u p)
    have h2 := sq_norm_le_nsq (u (k - p))
    have h3 : (m : ℝ) ^ 2 * ‖u p‖ ^ 2 ≤ ksq p * nsq (u p) :=
      mul_le_mul (hF p hp) h1 (sq_nonneg _) (ksq_nonneg p)
    nlinarith [sq_nonneg ((m : ℝ) * ‖u p‖ - ‖u (k - p)‖)]
  calc ∑ p ∈ F, ‖u p‖ * ‖u (k - p)‖
      ≤ ∑ p ∈ F, (ksq p * nsq (u p) + nsq (u (k - p))) / (2 * m) := Finset.sum_le_sum hterm
    _ = ((∑ p ∈ F, ksq p * nsq (u p)) + ∑ p ∈ F, nsq (u (k - p))) / (2 * m) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ ((∑ p ∈ F, ksq p * nsq (u p)) + E) / (2 * m) := by
        gcongr; exact h.sum_shift F k

/-- The triad term `i (û_p · (k − p)) û_{k−p}`. -/
noncomputable def trm (k : Wave) (u : Wave → Vec) (p : Wave) : Vec :=
  (Complex.I * dot (u p) (kc (k - p))) • u (k - p)

lemma nonlin_eq_sum (S : Finset Wave) (u : Wave → Vec) (k : Wave) :
    nonlin S u k = ∑ p ∈ S, trm k u p := by
  funext i
  simp [nonlin, trm, Finset.sum_apply, smul_eq_mul]

lemma trm_of_eq_zero {k p : Wave} {u : Wave → Vec} (h : u p = 0) : trm k u p = 0 := by
  simp [trm, h, dot_zero_left]

/-- `v ↦ v · k` as a real continuous linear map. -/
noncomputable def dotL (k : Wave) : Vec →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => dot v (kc k)
      map_add' := fun v w => dot_add_left v w _
      map_smul' := fun c v => by rw [dot_smul_left, Complex.real_smul]; rfl }

lemma dotL_apply (k : Wave) (v : Vec) : dotL k v = dot v (kc k) := rfl

lemma dot_kc_sub (v : Vec) (a b : Wave) : dot v (kc (a - b)) = dot v (kc a) - dot v (kc b) := by
  rw [sub_eq_add_neg, dot_kc_add, dot_kc_neg, ← sub_eq_add_neg]

/-- `|trm k u p| ≤ c_k |û_p| |û_{k−p}|` for divergence-free `û_p`. -/
lemma norm_trm_le {k p : Wave} {u : Wave → Vec} (hp : dot (u p) (kc p) = 0) :
    ‖trm k u p‖ ≤ ‖dotL k‖ * (‖u p‖ * ‖u (k - p)‖) := by
  unfold trm
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, dot_kc_sub, hp, sub_zero, ← mul_assoc]
  gcongr
  exact (dotL k).le_opNorm (u p)

/-- **Every finite sum of triad terms has norm at most `c_k E`.** -/
lemma norm_sum_trm_le {u : Wave → Vec} {E : ℝ} (hE : EBound u E)
    (hdiv : ∀ p, dot (u p) (kc p) = 0) (F : Finset Wave) (k : Wave) :
    ‖∑ p ∈ F, trm k u p‖ ≤ ‖dotL k‖ * E := by
  calc ‖∑ p ∈ F, trm k u p‖ ≤ ∑ p ∈ F, ‖trm k u p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ F, ‖dotL k‖ * (‖u p‖ * ‖u (k - p)‖) :=
        Finset.sum_le_sum fun p _ => norm_trm_le (hdiv p)
    _ = ‖dotL k‖ * ∑ p ∈ F, ‖u p‖ * ‖u (k - p)‖ := by rw [Finset.mul_sum]
    _ ≤ ‖dotL k‖ * E := by gcongr; exact hE.sum_mul_norm_le F k

/-- The Leray projection at `k` as a real continuous linear map. -/
noncomputable def lerayL (k : Wave) : Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := leray k
      map_add' := leray_add k
      map_smul' := leray_smul k }

lemma lerayL_apply (k : Wave) (v : Vec) : lerayL k v = leray k v := rfl

/-! ### Heads and tails -/

/-- The head `{0} ∪ {0 < |p|² ≤ m²}`. -/
def head (m : ℕ) : Finset Wave := insert 0 (ball (m ^ 2))

lemma ksq_ge_of_notMem_head {m : ℕ} {p : Wave} (hp : p ∉ head m) : (m : ℝ) ^ 2 ≤ ksq p := by
  have h0 : p ≠ 0 := fun h => hp (h ▸ mem_insert_self _ _)
  have hb : p ∉ ball (m ^ 2) := fun h => hp (mem_insert_of_mem h)
  rw [mem_ball, not_and_or] at hb
  rw [LatticeShells.ksq_eq_normSq]
  rcases hb with hb | hb
  · exfalso
    apply hb
    rw [Nat.pos_iff_ne_zero]
    intro hn
    apply h0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)).1 hn i (mem_univ _)
    simpa using this
  · exact_mod_cast (lt_of_not_ge hb).le

/-- On fields supported in `S`, the sum over `S` splits into the head and the part of `S`
outside it. -/
lemma sum_trm_split {S : Finset Wave} {u : Wave → Vec} (hu : ∀ p ∉ S, u p = 0)
    (F : Finset Wave) (k : Wave) :
    ∑ p ∈ S, trm k u p = ∑ p ∈ F, trm k u p + ∑ p ∈ S \ F, trm k u p := by
  have h1 : ∑ p ∈ F, trm k u p = ∑ p ∈ S ∩ F, trm k u p := by
    rw [← Finset.sum_inter_add_sum_sdiff F S, Finset.inter_comm]
    have : ∑ p ∈ F \ S, trm k u p = 0 :=
      Finset.sum_eq_zero fun p hp => trm_of_eq_zero (hu p (mem_sdiff.1 hp).2)
    rw [this, add_zero]
  rw [h1, Finset.sum_inter_add_sum_sdiff]

/-- The dissipation density `D = ∑_{k ∈ S} |k|² |û_k|²`. -/
noncomputable def diss (S : Finset Wave) (u : Wave → Vec) : ℝ := ∑ k ∈ S, ksq k * nsq (u k)

lemma diss_nonneg (S : Finset Wave) (u : Wave → Vec) : 0 ≤ diss S u :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ksq_nonneg k) (nsq_nonneg _)

/-- **The triads outside the head cost at most `c_k (D + E)/(2m)`.** -/
lemma norm_nonlin_sub_head {S : Finset Wave} {u : Wave → Vec} {E : ℝ} (hE : EBound u E)
    (hdiv : ∀ p, dot (u p) (kc p) = 0) (hu : ∀ p ∉ S, u p = 0) {m : ℕ} (hm : 0 < m)
    (k : Wave) :
    ‖nonlin S u k - ∑ p ∈ head m, trm k u p‖ ≤ ‖dotL k‖ * ((diss S u + E) / (2 * m)) := by
  rw [nonlin_eq_sum, sum_trm_split hu (head m), add_sub_cancel_left]
  have hF : ∀ p ∈ S \ head m, (m : ℝ) ^ 2 ≤ ksq p := fun p hp =>
    ksq_ge_of_notMem_head (mem_sdiff.1 hp).2
  have hD : ∑ p ∈ S \ head m, ksq p * nsq (u p) ≤ diss S u :=
    Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
      mul_nonneg (ksq_nonneg p) (nsq_nonneg _)
  calc ‖∑ p ∈ S \ head m, trm k u p‖ ≤ ∑ p ∈ S \ head m, ‖trm k u p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ S \ head m, ‖dotL k‖ * (‖u p‖ * ‖u (k - p)‖) :=
        Finset.sum_le_sum fun p _ => norm_trm_le (hdiv p)
    _ = ‖dotL k‖ * ∑ p ∈ S \ head m, ‖u p‖ * ‖u (k - p)‖ := by rw [Finset.mul_sum]
    _ ≤ ‖dotL k‖ * (((∑ p ∈ S \ head m, ksq p * nsq (u p)) + E) / (2 * m)) := by
        gcongr; exact hE.sum_mul_norm_tail hm hF k
    _ ≤ ‖dotL k‖ * ((diss S u + E) / (2 * m)) := by gcongr

/-! ### The Galerkin approximants -/

/-- Finite-energy real divergence-free data with zero mean. -/
structure IsData (u₀ : Wave → Vec) (E₀ : ℝ) : Prop where
  real : ∀ k, u₀ (-k) = star (u₀ k)
  divFree : ∀ k, dot (u₀ k) (kc k) = 0
  zero : u₀ 0 = 0
  energy : EBound u₀ E₀

variable {u₀ : Wave → Vec} {E₀ : ℝ}

/-- The data truncated to the ball `S_N`. -/
noncomputable def trunc (N : ℕ) (u₀ : Wave → Vec) (k : Wave) : Vec :=
  if k ∈ ball N then u₀ k else 0

lemma trunc_isGalerkinField (h : IsData u₀ E₀) (N : ℕ) :
    IsGalerkinField (ball N) (trunc N u₀) where
  support k hk := ite_eq_right hk
  real k := by
    unfold trunc
    by_cases hk : k ∈ ball N
    · rw [ite_eq_left (neg_mem_ball.2 hk), ite_eq_left hk, h.real]
    · rw [ite_eq_right (mt neg_mem_ball.1 hk), ite_eq_right hk, star_zero]
  divFree k := by
    unfold trunc
    split_ifs
    · exact h.divFree k
    · exact dot_zero_left _

lemma trunc_eventually (k : Wave) (hk : k ≠ 0) :
    ∀ᶠ N in atTop, trunc N u₀ k = u₀ k := by
  refine eventually_atTop.2 ⟨LatticeShells.normSq k, fun N hN => ite_eq_left (mem_ball.2 ⟨?_, hN⟩)⟩
  rw [Nat.pos_iff_ne_zero]
  intro hn
  apply hk
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)).1 hn i (mem_univ _)
  simpa using this

/-- **The Galerkin approximant** on `S_N`: the global solution from the truncated data. -/
noncomputable def approx (h : IsData u₀ E₀) (ν : ℝ) (N : ℕ) : Wave → ℝ → Vec :=
  Classical.choose (exists_galerkinSolution_ball N ν (trunc_isGalerkinField h N))

variable (h : IsData u₀ E₀) (ν : ℝ) (N : ℕ)

lemma approx_sol : GalerkinSolution (ball N) ν (approx h ν N) :=
  (Classical.choose_spec (exists_galerkinSolution_ball N ν (trunc_isGalerkinField h N))).1

lemma approx_zero (k : Wave) : approx h ν N k 0 = trunc N u₀ k :=
  (Classical.choose_spec (exists_galerkinSolution_ball N ν (trunc_isGalerkinField h N))).2.1 k

lemma approx_support (t : ℝ) {k : Wave} (hk : k ∉ ball N) : approx h ν N k t = 0 :=
  ((approx_sol h ν N).field t).support k hk

lemma approx_divFree (t : ℝ) (k : Wave) : dot (approx h ν N k t) (kc k) = 0 :=
  ((approx_sol h ν N).field t).divFree k

lemma approx_real (t : ℝ) (k : Wave) : approx h ν N (-k) t = star (approx h ν N k t) :=
  ((approx_sol h ν N).field t).real k

lemma hasDerivAt_approx {k : Wave} (hk : k ∈ ball N) (t : ℝ) :
    HasDerivAt (fun s => approx h ν N k s)
      (galerkinField (ball N) ν (fun q => approx h ν N q t) k) t :=
  hasDerivAt_pi.2 fun i => (approx_sol h ν N).hasDerivAt k hk i t

lemma continuous_approx (k : Wave) : Continuous fun s => approx h ν N k s := by
  by_cases hk : k ∈ ball N
  · exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_approx h ν N hk t).continuousAt
  · have : (fun s => approx h ν N k s) = fun _ => 0 := funext fun s => approx_support h ν N s hk
    rw [this]; exact continuous_const

/-- A sum over a finite set of a function vanishing off `S` is at most the sum over `S`. -/
lemma sum_le_sum_of_support {S K : Finset Wave} {f : Wave → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hS : ∀ k ∉ S, f k = 0) : ∑ k ∈ K, f k ≤ ∑ k ∈ S, f k := by
  rw [← Finset.sum_filter_of_ne (p := fun k => k ∈ S) fun k _ hk => by_contra fun h' =>
    hk (hS k h')]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2)
    fun k _ _ => hf k

lemma energy_approx_zero_le : energy (ball N) (approx h ν N) 0 ≤ E₀ := by
  unfold energy
  simp only [approx_zero]
  calc ∑ k ∈ ball N, ∑ i, ‖trunc N u₀ k i‖ ^ 2 = ∑ k ∈ ball N, nsq (u₀ k) :=
        Finset.sum_congr rfl fun k hk => by unfold trunc; rw [ite_eq_left hk]; rfl
    _ ≤ E₀ := h.energy _

variable {ν}

/-- **Every finite partial energy of an approximant is at most `E₀`** at times `t ≥ 0`. -/
theorem ebound_approx (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    EBound (fun k => approx h ν N k t) E₀ := by
  intro K
  have hanti := energy_antitone hν (approx_sol h ν N) ht
  calc ∑ k ∈ K, nsq (approx h ν N k t) ≤ ∑ k ∈ ball N, nsq (approx h ν N k t) :=
        sum_le_sum_of_support (fun k => nsq_nonneg _) fun k hk => by
          rw [approx_support h ν N t hk]; simp [nsq]
    _ = energy (ball N) (approx h ν N) t := rfl
    _ ≤ energy (ball N) (approx h ν N) 0 := hanti
    _ ≤ E₀ := energy_approx_zero_le h ν N

lemma continuous_diss_approx : Continuous fun s => diss (ball N) fun q => approx h ν N q s := by
  show Continuous fun s => ∑ k ∈ ball N, ksq k * ∑ i, ‖approx h ν N k s i‖ ^ 2
  have hk : ∀ k, Continuous fun s => ∑ i, ‖approx h ν N k s i‖ ^ 2 := fun k => by
    have hc : ∀ i, Continuous fun s => ‖approx h ν N k s i‖ ^ 2 := fun i =>
      (((continuous_apply i).comp (continuous_approx h ν N k)).norm).pow 2
    exact continuous_finsetSum _ fun i _ => hc i
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hk k)

/-- **Leray's energy equality** for the approximants: `E(t) + 2ν ∫₀ᵗ D = E(0)`. -/
theorem energy_add_integral_diss (t : ℝ) :
    energy (ball N) (approx h ν N) t +
      2 * ν * ∫ s in (0 : ℝ)..t, diss (ball N) (fun q => approx h ν N q s) =
      energy (ball N) (approx h ν N) 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (energy (ball N) (approx h ν N))
      (-2 * ν * diss (ball N) (fun q => approx h ν N q x)) x :=
    fun x _ => hasDerivAt_energy (approx_sol h ν N) x
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_diss_approx h N)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  linarith

/-- **The dissipation integral is at most `E₀/(2ν)`**, uniformly in `N`. -/
theorem integral_diss_le (hν : 0 < ν) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, diss (ball N) (fun q => approx h ν N q s) ≤ E₀ / (2 * ν) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 := energy_add_integral_diss h (ν := ν) N t
  have h2 := energy_approx_zero_le h ν N
  have h3 : 0 ≤ energy (ball N) (approx h ν N) t := by
    unfold energy; positivity
  nlinarith

/-- The Lipschitz constant in time of the mode `k`, independent of `N`. -/
noncomputable def lip (ν E₀ : ℝ) (k : Wave) : ℝ :=
  ‖lerayL k‖ * (‖dotL k‖ * E₀) + |ν| * ksq k * Real.sqrt E₀

lemma lip_nonneg (hE : 0 ≤ E₀) (k : Wave) : 0 ≤ lip ν E₀ k :=
  add_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hE))
    (mul_nonneg (mul_nonneg (abs_nonneg _) (ksq_nonneg k)) (Real.sqrt_nonneg _))

lemma galerkinField_eq (S : Finset Wave) (u : Wave → Vec) (k : Wave) :
    galerkinField S ν u k = -lerayL k (nonlin S u k) - ((ν * ksq k : ℝ) : ℂ) • u k := by
  funext i
  simp [galerkinField, lerayL_apply, smul_eq_mul]

/-- **The velocity of a mode is bounded uniformly in `N`.** -/
lemma norm_galerkinField_approx_le (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) (k : Wave) :
    ‖galerkinField (ball N) ν (fun q => approx h ν N q t) k‖ ≤ lip ν E₀ k := by
  have hE := ebound_approx h N hν ht
  rw [galerkinField_eq]
  have h1 : ‖lerayL k (nonlin (ball N) (fun q => approx h ν N q t) k)‖ ≤
      ‖lerayL k‖ * (‖dotL k‖ * E₀) := by
    refine ((lerayL k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [nonlin_eq_sum]
    exact norm_sum_trm_le hE (fun p => approx_divFree h ν N t p) _ k
  have h2 : ‖((ν * ksq k : ℝ) : ℂ) • approx h ν N k t‖ ≤ |ν| * ksq k * Real.sqrt E₀ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ksq_nonneg k)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (ksq_nonneg k))
    exact (norm_le_sqrt_nsq _).trans (Real.sqrt_le_sqrt (hE.nsq_le k))
  calc _ ≤ ‖-lerayL k (nonlin (ball N) (fun q => approx h ν N q t) k)‖ +
        ‖((ν * ksq k : ℝ) : ℂ) • approx h ν N k t‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_neg]; unfold lip; linarith

/-- **Each mode is Lipschitz in time on `[0, ∞)`, uniformly in `N`.** -/
theorem norm_approx_sub_le (hν : 0 ≤ ν) (k : Wave) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖approx h ν N k t - approx h ν N k s‖ ≤ lip ν E₀ k * |t - s| := by
  by_cases hk : k ∈ ball N
  · have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => approx h ν N k s)
      (fun x _ => (hasDerivAt_approx h ν N hk x).hasDerivWithinAt)
      (fun x hx => norm_galerkinField_approx_le h N hν hx k) hs ht
    simpa [Real.norm_eq_abs] using this
  · rw [approx_support h ν N t hk, approx_support h ν N s hk, sub_zero, norm_zero]
    exact mul_nonneg (lip_nonneg h.energy.nonneg k) (abs_nonneg _)

/-- **The tail of the nonlinearity along an approximant**, at each time `t ≥ 0`. -/
theorem norm_nonlin_sub_head_le (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m)
    (k : Wave) :
    ‖nonlin (ball N) (fun q => approx h ν N q t) k -
        ∑ p ∈ head m, trm k (fun q => approx h ν N q t) p‖ ≤
      ‖dotL k‖ * ((diss (ball N) (fun q => approx h ν N q t) + E₀) / (2 * m)) :=
  norm_nonlin_sub_head (ebound_approx h N hν ht) (fun p => approx_divFree h ν N t p)
    (fun _ hp => approx_support h ν N t hp) hm k

end TauTrack.S73.LerayHopf
