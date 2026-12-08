import TauTrack.S73.LerayHopfBounds

/-!
# Leray–Hopf weak solutions on `T³` in Fourier variables (S73 round 14)

S73-PLAN §18, modelling only. For `ν > 0` and finite-energy real divergence-free data `u₀` with
zero mean, a subsequence of the Galerkin approximants on the lattice balls `S_N` converges, mode
by mode and at every time `t ≥ 0`, to a **Leray–Hopf weak solution** (`exists_lerayHopf`):

* `U(0) = u₀`, `U(t)` is real, divergence free, with zero mean, and each mode is continuous;
* **the energy inequality**: for every finite set `K` of modes,
  `∑_{k ∈ K} |û_k(t)|² + 2ν ∫₀ᵗ ∑_{k ∈ K} |k|² |û_k|² ≤ E₀`;
* **the weak form of Navier–Stokes, mode by mode**: the series
  `B_k(u) = ∑_p i (û_p · (k − p)) û_{k−p}` converges absolutely, `s ↦ B_k(U(s))` is integrable,
  and `û_k(t) = û_k(0) − P_k ∫₀ᵗ B_k(U(s)) ds − ν|k|² ∫₀ᵗ û_k(s) ds`.

Testing the Navier–Stokes equations against `e^{ik·x}` gives exactly the last identity, so this is
Leray's weak formulation with trigonometric test functions.

## Proof

* **Compactness** (`exists_subseq`). The values of the approximants at the countably many points
  `(k, q) ∈ ℤ³ × ℚ` lie in a product of closed balls of radius `E₀^{1/2}`, which is compact
  (Tychonoff) and metrizable, so a subsequence converges at every `(k, q)`. Since each mode is
  Lipschitz in time uniformly in `N` (`norm_approx_sub_le`), it then converges at every `t ≥ 0`
  (`cauchySeq_approx`), and the limit is Lipschitz.
* **Closed conditions** pass to the limit pointwise: reality, divergence-freeness, the partial
  energies (`IsLimit.ebound`), and the energy inequality, by dominated convergence in time for
  each finite `K` (`IsLimit.energy`).
* **The nonlinear term** (`IsLimit.tendsto_integral_nonlin`). For a fixed head `{|p| ≤ m}` the
  head of `B_k` converges under the integral by dominated convergence. The rest costs at most
  `c_k (E₀/(2ν) + tE₀)/(2m)` uniformly in `N` (`norm_nonlin_sub_head_le` and the dissipation
  bound `integral_diss_le`), and the heads of the limit converge to `B_k` (absolute convergence,
  `summable_trm`). A three-`ε` argument (`tendsto_of_approx`) concludes.
* The Galerkin equations in integrated form (`approx_eq`) then pass to the limit (`IsLimit.weak`).

Classical sources: J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta
Math. 63 (1934); E. Hopf, *Über die Anfangswertaufgabe für die hydrodynamischen
Grundgleichungen*, Math. Nachr. 4 (1951); P. Constantin and C. Foias, *Navier–Stokes Equations*
(1988), for the Fourier–Galerkin form.
-/

open Finset Set Filter Topology MeasureTheory
open scoped NNReal

namespace TauTrack.S73.LerayHopf

open GalerkinEnergy GalerkinExistence GalerkinLiouville LatticeGalerkin

/-! ### Triad terms along continuous and convergent fields -/

lemma continuous_trm {X : Type*} [TopologicalSpace X] {u : X → Wave → Vec}
    (hu : ∀ p, Continuous fun x => u x p) (k p : Wave) : Continuous fun x => trm k (u x) p := by
  have h1 : Continuous fun x => Complex.I * dot (u x p) (kc (k - p)) :=
    continuous_const.mul (continuous_dot (hu p) continuous_const)
  exact h1.smul (hu (k - p))

lemma tendsto_trm {ι : Type*} {l : Filter ι} {u : ι → Wave → Vec} {v : Wave → Vec} {k p : Wave}
    (h1 : Tendsto (fun n => u n p) l (𝓝 (v p)))
    (h2 : Tendsto (fun n => u n (k - p)) l (𝓝 (v (k - p)))) :
    Tendsto (fun n => trm k (u n) p) l (𝓝 (trm k v p)) := by
  have hd : Continuous fun a : Vec => dot a (kc (k - p)) :=
    continuous_dot continuous_id continuous_const
  exact (tendsto_const_nhds.mul ((hd.tendsto _).comp h1)).smul h2

lemma continuous_nsq : Continuous nsq := by
  have hc : ∀ i, Continuous fun v : Vec => ‖v i‖ ^ 2 := fun i => (continuous_apply i).norm.pow 2
  exact continuous_finsetSum _ fun i _ => hc i

lemma normSq_pos {p : Wave} (hp : p ≠ 0) : 0 < LatticeShells.normSq p := by
  rw [Nat.pos_iff_ne_zero]
  intro hn
  apply hp
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)).1 hn i (mem_univ _)
  simpa using this

/-! ### The full nonlinearity -/

/-- `B_k(u) = ∑_p i (û_p · (k − p)) û_{k−p}`. -/
noncomputable def B (k : Wave) (u : Wave → Vec) : Vec := ∑' p, trm k u p

lemma EBound.summable_nsq {u : Wave → Vec} {E : ℝ} (hE : EBound u E) :
    Summable fun p => nsq (u p) :=
  summable_of_sum_le (fun _ => nsq_nonneg _) hE

/-- **The series `B_k(u)` converges absolutely** for finite-energy divergence-free `u`. -/
theorem summable_trm {u : Wave → Vec} {E : ℝ} (hE : EBound u E)
    (hdiv : ∀ p, dot (u p) (kc p) = 0) (k : Wave) : Summable fun p => trm k u p := by
  have h1 := hE.summable_nsq
  have h2 : Summable fun p => nsq (u (k - p)) := (Equiv.subLeft k).summable_iff.2 h1
  refine Summable.of_norm_bounded ((h1.add h2).mul_left (‖dotL k‖ / 2)) fun p => ?_
  calc ‖trm k u p‖ ≤ ‖dotL k‖ * (‖u p‖ * ‖u (k - p)‖) := norm_trm_le (hdiv p)
    _ ≤ ‖dotL k‖ * ((nsq (u p) + nsq (u (k - p))) / 2) := by gcongr; exact mul_norm_le _ _
    _ = ‖dotL k‖ / 2 * (nsq (u p) + nsq (u (k - p))) := by ring

lemma tendsto_head : Tendsto head atTop atTop := by
  refine tendsto_atTop_atTop.2 fun T => ⟨∑ p ∈ T, LatticeShells.normSq p, fun m hm p hp => ?_⟩
  by_cases h0 : p = 0
  · rw [h0]; exact mem_insert_self _ _
  · refine mem_insert_of_mem (mem_ball.2 ⟨normSq_pos h0, ?_⟩)
    calc LatticeShells.normSq p ≤ ∑ q ∈ T, LatticeShells.normSq q :=
          single_le_sum (f := LatticeShells.normSq) (fun _ _ => Nat.zero_le _) hp
      _ ≤ m := hm
      _ ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m

lemma tendsto_head_sum {u : Wave → Vec} {k : Wave} (hs : Summable fun p => trm k u p) :
    Tendsto (fun m => ∑ p ∈ head m, trm k u p) atTop (𝓝 (B k u)) :=
  hs.hasSum.comp tendsto_head

lemma norm_B_le {u : Wave → Vec} {E : ℝ} (hE : EBound u E) (hdiv : ∀ p, dot (u p) (kc p) = 0)
    (k : Wave) : ‖B k u‖ ≤ ‖dotL k‖ * E :=
  le_of_tendsto' ((continuous_norm.tendsto _).comp (tendsto_head_sum (summable_trm hE hdiv k)))
    fun _ => norm_sum_trm_le hE hdiv _ k

/-- **A three-`ε` lemma**: if `b n m → c m` for each `m`, `c m → A`, and `|a n − b n m| ≤ C/m`
uniformly in `n`, then `a n → A`. -/
lemma tendsto_of_approx {V : Type*} [SeminormedAddCommGroup V] {a : ℕ → V} {b : ℕ → ℕ → V}
    {c : ℕ → V} {A : V} {C : ℝ}
    (hb : ∀ m, Tendsto (fun n => b n m) atTop (𝓝 (c m))) (hc : Tendsto c atTop (𝓝 A))
    (hab : ∀ n m, 0 < m → ‖a n - b n m‖ ≤ C / m) : Tendsto a atTop (𝓝 A) := by
  rw [Metric.tendsto_atTop] at hc ⊢
  intro ε hε
  obtain ⟨m₁, hm₁⟩ := hc (ε / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (3 * C / ε)
  set m := max (max m₁ m₂) 1
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hCm : C / m < ε / 3 := by
    rw [div_lt_iff₀ hm']
    have h1 : (m₂ : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : 3 * C / ε < m := lt_of_lt_of_le hm₂ h1
    rw [div_lt_iff₀ hε] at h3
    nlinarith
  have hcm := hm₁ m (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (hb m) (ε / 3) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hab n m hm
  have h2 := hn₀ n hn
  rw [dist_eq_norm] at h2 hcm ⊢
  have e1 := norm_sub_le_norm_sub_add_norm_sub (a n) (b n m) A
  have e2 := norm_sub_le_norm_sub_add_norm_sub (b n m) (c m) A
  linarith

/-! ### Limits of approximants -/

variable {u₀ : Wave → Vec} {E₀ ν : ℝ} (h : IsData u₀ E₀)

/-- `U` is a limit of the approximants along `φ`, mode by mode at every time `t ≥ 0`, with
continuous modes. -/
structure IsLimit (h : IsData u₀ E₀) (ν : ℝ) (φ : ℕ → ℕ) (U : Wave → ℝ → Vec) : Prop where
  mono : StrictMono φ
  tendsto : ∀ k t, 0 ≤ t → Tendsto (fun n => approx h ν (φ n) k t) atTop (𝓝 (U k t))
  cont : ∀ k, Continuous (U k)

variable {h} {φ : ℕ → ℕ} {U : Wave → ℝ → Vec}

lemma IsLimit.ebound (hL : IsLimit h ν φ U) (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    EBound (fun k => U k t) E₀ := fun K =>
  le_of_tendsto' (tendsto_finsetSum _ fun k _ =>
    (continuous_nsq.tendsto _).comp (hL.tendsto k t ht)) fun n => ebound_approx h (φ n) hν ht K

lemma IsLimit.real (hL : IsLimit h ν φ U) (k : Wave) {t : ℝ} (ht : 0 ≤ t) :
    U (-k) t = star (U k t) := by
  have h2 : Tendsto (fun n => approx h ν (φ n) (-k) t) atTop (𝓝 (star (U k t))) := by
    refine ((continuous_star.tendsto (U k t)).comp (hL.tendsto k t ht)).congr fun n => ?_
    simp [Function.comp, approx_real]
  exact tendsto_nhds_unique (hL.tendsto (-k) t ht) h2

lemma IsLimit.divFree (hL : IsLimit h ν φ U) (k : Wave) {t : ℝ} (ht : 0 ≤ t) :
    dot (U k t) (kc k) = 0 := by
  have h1 : Tendsto (fun n => dot (approx h ν (φ n) k t) (kc k)) atTop (𝓝 (dot (U k t) (kc k))) :=
    ((dotL k).continuous.tendsto _).comp (hL.tendsto k t ht)
  have h2 : Tendsto (fun n => dot (approx h ν (φ n) k t) (kc k)) atTop (𝓝 0) := by
    simp only [approx_divFree]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

lemma IsLimit.mean (hL : IsLimit h ν φ U) {t : ℝ} (ht : 0 ≤ t) : U 0 t = 0 := by
  have h2 : Tendsto (fun n => approx h ν (φ n) 0 t) atTop (𝓝 0) := by
    simp only [approx_support h ν _ t (zero_notMem_ball _)]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (hL.tendsto 0 t ht) h2

lemma IsLimit.init (hL : IsLimit h ν φ U) (k : Wave) : U k 0 = u₀ k := by
  by_cases hk : k = 0
  · rw [hk, hL.mean le_rfl, h.zero]
  · have h2 : Tendsto (fun n => approx h ν (φ n) k 0) atTop (𝓝 (u₀ k)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hL.mono.tendsto_atTop.eventually (trunc_eventually (u₀ := u₀) k hk)]
        with n hn
      rw [approx_zero, hn]
    exact tendsto_nhds_unique (hL.tendsto k 0 le_rfl) h2

lemma IsLimit.norm_sub_le (hL : IsLimit h ν φ U) (hν : 0 ≤ ν) (k : Wave) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : ‖U k t - U k s‖ ≤ lip ν E₀ k * |t - s| :=
  le_of_tendsto' ((continuous_norm.tendsto _).comp ((hL.tendsto k t ht).sub (hL.tendsto k s hs)))
    fun n => norm_approx_sub_le h (φ n) hν k hs ht

/-! ### The energy inequality -/

lemma continuous_sum_ksq_nsq {X : Type*} [TopologicalSpace X] {u : X → Wave → Vec}
    (hu : ∀ p, Continuous fun x => u x p) (K : Finset Wave) :
    Continuous fun x => ∑ k ∈ K, ksq k * nsq (u x k) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_nsq.comp (hu k))

/-- The energy inequality for the approximants, on any finite set of modes. -/
lemma energy_approx_le (hν : 0 ≤ ν) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (K : Finset Wave) :
    ∑ k ∈ K, nsq (approx h ν N k t) +
      2 * ν * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (approx h ν N k s) ≤ E₀ := by
  have hsupp : ∀ s, ∀ k ∉ ball N, approx h ν N k s = 0 := fun s k hk => approx_support h ν N s hk
  have h1 : ∑ k ∈ K, nsq (approx h ν N k t) ≤ energy (ball N) (approx h ν N) t :=
    sum_le_sum_of_support (fun k => nsq_nonneg _) fun k hk => by rw [hsupp t k hk]; simp [nsq]
  have h2 : ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (approx h ν N k s) ≤
      ∫ s in (0 : ℝ)..t, diss (ball N) (fun q => approx h ν N q s) := by
    refine intervalIntegral.integral_mono_on ht
      ((continuous_sum_ksq_nsq (fun p => continuous_approx h ν N p) K).intervalIntegrable _ _)
      ((continuous_diss_approx h N).intervalIntegrable _ _) fun s _ => ?_
    exact sum_le_sum_of_support (fun k => mul_nonneg (ksq_nonneg k) (nsq_nonneg _))
      fun k hk => by rw [hsupp s k hk]; simp [nsq]
  have h3 := energy_add_integral_diss h (ν := ν) N t
  have h4 := energy_approx_zero_le h ν N
  nlinarith

/-- **The energy inequality passes to the limit.** -/
theorem IsLimit.energy (hL : IsLimit h ν φ U) (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t)
    (K : Finset Wave) :
    ∑ k ∈ K, nsq (U k t) + 2 * ν * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s) ≤ E₀ := by
  have hint : Tendsto (fun n => ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (approx h ν (φ n) k s))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∑ k ∈ K, ksq k * E₀) (Eventually.of_forall fun n =>
        (continuous_sum_ksq_nsq (fun p => continuous_approx h ν (φ n) p) K).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_)
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    · have hs0 : 0 ≤ s := by rw [uIoc_of_le ht] at hs; exact hs.1.le
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ =>
        mul_nonneg (ksq_nonneg k) (nsq_nonneg _))]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        ((ebound_approx h (φ n) hν hs0).nsq_le k) (ksq_nonneg k)
    · have hs0 : 0 ≤ s := by rw [uIoc_of_le ht] at hs; exact hs.1.le
      exact tendsto_finsetSum _ fun k _ =>
        ((continuous_nsq.tendsto _).comp (hL.tendsto k s hs0)).const_mul _
  have hsum : Tendsto (fun n => ∑ k ∈ K, nsq (approx h ν (φ n) k t)) atTop
      (𝓝 (∑ k ∈ K, nsq (U k t))) :=
    tendsto_finsetSum _ fun k _ => (continuous_nsq.tendsto _).comp (hL.tendsto k t ht)
  exact le_of_tendsto' (hsum.add (hint.const_mul (2 * ν)))
    fun n => energy_approx_le hν (φ n) ht K

/-! ### The nonlinear term -/

lemma continuous_nonlin_approx (N : ℕ) (k : Wave) :
    Continuous fun s => nonlin (ball N) (fun q => approx h ν N q s) k := by
  have e : (fun s => nonlin (ball N) (fun q => approx h ν N q s) k) =
      fun s => ∑ p ∈ ball N, trm k (fun q => approx h ν N q s) p :=
    funext fun s => nonlin_eq_sum _ _ _
  rw [e]
  exact continuous_finsetSum _ fun p _ => continuous_trm (fun q => continuous_approx h ν N q) k p

lemma continuous_head {u : ℝ → Wave → Vec} (hu : ∀ p, Continuous fun s => u s p) (m : ℕ)
    (k : Wave) : Continuous fun s => ∑ p ∈ head m, trm k (u s) p :=
  continuous_finsetSum _ fun p _ => continuous_trm hu k p

/-- **The nonlinear term converges under the integral.** -/
theorem IsLimit.tendsto_integral_nonlin (hL : IsLimit h ν φ U) (hν : 0 < ν) (k : Wave) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, nonlin (ball (φ n)) (fun q => approx h ν (φ n) q s) k)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, B k fun q => U q s)) := by
  have hν0 := hν.le
  have hpos : ∀ s ∈ uIoc (0 : ℝ) t, 0 ≤ s := fun s hs => by
    rw [uIoc_of_le ht] at hs; exact hs.1.le
  set C := ‖dotL k‖ * (E₀ / (2 * ν) + t * E₀) / 2
  refine tendsto_of_approx (C := C)
    (b := fun n m => ∫ s in (0 : ℝ)..t, ∑ p ∈ head m, trm k (fun q => approx h ν (φ n) q s) p)
    (c := fun m => ∫ s in (0 : ℝ)..t, ∑ p ∈ head m, trm k (fun q => U q s) p) ?_ ?_ ?_
  · -- each head converges, by dominated convergence
    intro m
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖dotL k‖ * E₀) (Eventually.of_forall fun n =>
        (continuous_head (fun p => continuous_approx h ν (φ n) p) m k).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s hs =>
        norm_sum_trm_le (ebound_approx h (φ n) hν0 (hpos s hs))
          (fun p => approx_divFree h ν (φ n) s p) _ k)
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    exact tendsto_finsetSum _ fun p _ =>
      tendsto_trm (hL.tendsto p s (hpos s hs)) (hL.tendsto (k - p) s (hpos s hs))
  · -- the heads of the limit converge to `B_k`
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖dotL k‖ * E₀) (Eventually.of_forall fun m =>
        (continuous_head (fun p => hL.cont p) m k).aestronglyMeasurable)
      (Eventually.of_forall fun m => Eventually.of_forall fun s hs =>
        norm_sum_trm_le (hL.ebound hν0 (hpos s hs)) (fun p => hL.divFree p (hpos s hs)) _ k)
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    exact tendsto_head_sum (summable_trm (hL.ebound hν0 (hpos s hs))
      (fun p => hL.divFree p (hpos s hs)) k)
  · -- the rest is uniformly small
    intro n m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set N := φ n
    have hi1 := (continuous_nonlin_approx (h := h) (ν := ν) N k).intervalIntegrable
      (μ := volume) 0 t
    have hi2 := (continuous_head (fun p => continuous_approx h ν N p) m k).intervalIntegrable
      (μ := volume) 0 t
    have hg : Continuous fun s => ‖dotL k‖ *
        ((diss (ball N) (fun q => approx h ν N q s) + E₀) / (2 * m)) :=
      continuous_const.mul (((continuous_diss_approx h N).add continuous_const).div_const _)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun s hs => norm_nonlin_sub_head_le h N hν0 hs.1.le hm k)
      (hg.intervalIntegrable _ _)).trans ?_
    have e : ∫ s in (0 : ℝ)..t, ‖dotL k‖ *
        ((diss (ball N) (fun q => approx h ν N q s) + E₀) / (2 * m)) =
        ‖dotL k‖ / (2 * m) *
          ((∫ s in (0 : ℝ)..t, diss (ball N) (fun q => approx h ν N q s)) + t * E₀) := by
      have e1 : (fun s => ‖dotL k‖ *
          ((diss (ball N) (fun q => approx h ν N q s) + E₀) / (2 * m))) =
          fun s => ‖dotL k‖ / (2 * m) * (diss (ball N) (fun q => approx h ν N q s) + E₀) := by
        funext s; ring
      rw [e1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((continuous_diss_approx h N).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [e]
    have hD := integral_diss_le h N hν t
    have hk0 : 0 ≤ ‖dotL k‖ / (2 * m) := by positivity
    calc ‖dotL k‖ / (2 * m) * ((∫ s in (0 : ℝ)..t, diss (ball N) (fun q => approx h ν N q s)) +
          t * E₀) ≤ ‖dotL k‖ / (2 * m) * (E₀ / (2 * ν) + t * E₀) := by gcongr
      _ = C / m := by simp only [C]; field_simp

/-- **`s ↦ B_k(U(s))` is integrable** on `[0, t]`. -/
theorem IsLimit.intervalIntegrable_B (hL : IsLimit h ν φ U) (hν : 0 ≤ ν) (k : Wave) {t : ℝ}
    (ht : 0 ≤ t) : IntervalIntegrable (fun s => B k fun q => U q s) volume 0 t := by
  rw [intervalIntegrable_iff, uIoc_of_le ht]
  have hpos : ∀ s ∈ Ioc (0 : ℝ) t, 0 ≤ s := fun s hs => hs.1.le
  have hmeas : AEStronglyMeasurable (fun s => B k fun q => U q s) (volume.restrict (Ioc 0 t)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m =>
      (continuous_head (fun p => hL.cont p) m k).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    exact tendsto_head_sum (summable_trm (hL.ebound hν (hpos s hs))
      (fun p => hL.divFree p (hpos s hs)) k)
  refine ⟨hmeas, HasFiniteIntegral.restrict_of_bounded (C := ‖dotL k‖ * E₀) measure_Ioc_lt_top ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
  exact norm_B_le (hL.ebound hν (hpos s hs)) (fun p => hL.divFree p (hpos s hs)) k

/-! ### The weak form -/

/-- The Galerkin equation of a mode in `S_N`, integrated. -/
lemma approx_eq {N : ℕ} {k : Wave} (hk : k ∈ ball N) (t : ℝ) :
    approx h ν N k t = approx h ν N k 0 -
      lerayL k (∫ s in (0 : ℝ)..t, nonlin (ball N) (fun q => approx h ν N q s) k) -
      ((ν * ksq k : ℝ) : ℂ) • ∫ s in (0 : ℝ)..t, approx h ν N k s := by
  have hc1 := continuous_nonlin_approx (h := h) (ν := ν) N k
  have hc2 := continuous_approx h ν N k
  have hc3 : Continuous fun s => ((ν * ksq k : ℝ) : ℂ) • approx h ν N k s := by
    fun_prop
  have hcont : Continuous fun s => galerkinField (ball N) ν (fun q => approx h ν N q s) k := by
    have e : (fun s => galerkinField (ball N) ν (fun q => approx h ν N q s) k) = fun s =>
        -lerayL k (nonlin (ball N) (fun q => approx h ν N q s) k) -
          ((ν * ksq k : ℝ) : ℂ) • approx h ν N k s := funext fun s => galerkinField_eq _ _ _
    rw [e]
    exact ((lerayL k).continuous.comp hc1).neg.sub hc3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_approx h ν N hk s) (hcont.intervalIntegrable 0 t)
  have i1 : IntervalIntegrable
      (fun s => -lerayL k (nonlin (ball N) (fun q => approx h ν N q s) k)) volume 0 t :=
    ((lerayL k).continuous.comp hc1).neg.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => ((ν * ksq k : ℝ) : ℂ) • approx h ν N k s) volume 0 t :=
    hc3.intervalIntegrable _ _
  have e2 : ∫ s in (0 : ℝ)..t, galerkinField (ball N) ν (fun q => approx h ν N q s) k =
      -lerayL k (∫ s in (0 : ℝ)..t, nonlin (ball N) (fun q => approx h ν N q s) k) -
        ((ν * ksq k : ℝ) : ℂ) • ∫ s in (0 : ℝ)..t, approx h ν N k s := by
    simp_rw [galerkinField_eq]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_neg,
      (lerayL k).intervalIntegral_comp_comm (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_smul]
  rw [e2] at hftc
  calc approx h ν N k t = approx h ν N k 0 + (approx h ν N k t - approx h ν N k 0) := by abel
    _ = _ := by rw [← hftc]; abel

/-- **The weak form of Navier–Stokes passes to the limit.** -/
theorem IsLimit.weak (hL : IsLimit h ν φ U) (hν : 0 < ν) (k : Wave) {t : ℝ} (ht : 0 ≤ t) :
    U k t = u₀ k - lerayL k (∫ s in (0 : ℝ)..t, B k fun q => U q s) -
      ((ν * ksq k : ℝ) : ℂ) • ∫ s in (0 : ℝ)..t, U k s := by
  by_cases hk : k = 0
  · subst hk
    have hB : ∀ s, 0 ≤ s → B 0 (fun q => U q s) = 0 := fun s hs => by
      have e : (fun p => trm 0 (fun q => U q s) p) = fun _ => 0 := by
        funext p
        have : dot (U p s) (kc (-p)) = 0 := by
          rw [dot_kc_neg, hL.divFree p hs, neg_zero]
        simp [trm, this]
      rw [B, e, tsum_zero]
    have hI : ∫ s in (0 : ℝ)..t, B 0 (fun q => U q s) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : Vec)) ?_]
      · simp
      · refine Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le ht] at hs
        exact hB s hs.1.le
    have hk0 : ksq (0 : Wave) = 0 := by simp [ksq]
    rw [hI, map_zero, hk0, mul_zero, Complex.ofReal_zero, zero_smul, sub_zero, sub_zero,
      hL.mean ht, h.zero]
  · have hν0 := hν.le
    have hev : ∀ᶠ n in atTop, k ∈ ball (φ n) := by
      have h1 := hL.mono.tendsto_atTop.eventually (eventually_ge_atTop (LatticeShells.normSq k))
      filter_upwards [h1] with n hn using mem_ball.2 ⟨normSq_pos hk, hn⟩
    have h0 : Tendsto (fun n => approx h ν (φ n) k 0) atTop (𝓝 (u₀ k)) := by
      rw [← hL.init k]; exact hL.tendsto k 0 le_rfl
    have hU : Tendsto (fun n => ∫ s in (0 : ℝ)..t, approx h ν (φ n) k s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, U k s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => Real.sqrt E₀) (Eventually.of_forall fun n =>
          (continuous_approx h ν (φ n) k).aestronglyMeasurable)
        (Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_)
        intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
      · rw [uIoc_of_le ht] at hs
        exact (norm_le_sqrt_nsq _).trans (Real.sqrt_le_sqrt
          ((ebound_approx h (φ n) hν0 hs.1.le).nsq_le k))
      · rw [uIoc_of_le ht] at hs
        exact hL.tendsto k s hs.1.le
    have hlim := (h0.sub (((lerayL k).continuous.tendsto _).comp
      (hL.tendsto_integral_nonlin hν k ht))).sub (hU.const_smul (((ν * ksq k : ℝ) : ℂ)))
    refine tendsto_nhds_unique (hL.tendsto k t ht) (hlim.congr' ?_)
    filter_upwards [hev] with n hn
    exact (approx_eq hn t).symm

/-! ### Existence -/

/-- **A Leray–Hopf weak solution on `T³` in Fourier variables**, for times `t ≥ 0`. -/
structure IsLerayHopf (ν : ℝ) (u₀ : Wave → Vec) (E₀ : ℝ) (U : Wave → ℝ → Vec) : Prop where
  init : ∀ k, U k 0 = u₀ k
  real : ∀ k t, 0 ≤ t → U (-k) t = star (U k t)
  divFree : ∀ k t, 0 ≤ t → dot (U k t) (kc k) = 0
  mean : ∀ t, 0 ≤ t → U 0 t = 0
  cont : ∀ k, Continuous (U k)
  energy : ∀ t, 0 ≤ t → ∀ K : Finset Wave,
    ∑ k ∈ K, nsq (U k t) + 2 * ν * ∫ s in (0 : ℝ)..t, ∑ k ∈ K, ksq k * nsq (U k s) ≤ E₀
  summable : ∀ k t, 0 ≤ t → Summable fun p => trm k (fun q => U q t) p
  integrable : ∀ k t, 0 ≤ t → IntervalIntegrable (fun s => B k fun q => U q s) volume 0 t
  weak : ∀ k t, 0 ≤ t → U k t = u₀ k - lerayL k (∫ s in (0 : ℝ)..t, B k fun q => U q s) -
    ((ν * ksq k : ℝ) : ℂ) • ∫ s in (0 : ℝ)..t, U k s

theorem IsLimit.isLerayHopf (hL : IsLimit h ν φ U) (hν : 0 < ν) : IsLerayHopf ν u₀ E₀ U where
  init := hL.init
  real k _ ht := hL.real k ht
  divFree k _ ht := hL.divFree k ht
  mean _ ht := hL.mean ht
  cont := hL.cont
  energy _ ht K := hL.energy hν.le ht K
  summable k _ ht := summable_trm (hL.ebound hν.le ht) (fun p => hL.divFree p ht) k
  integrable k _ ht := hL.intervalIntegrable_B hν.le k ht
  weak k _ ht := hL.weak hν k ht

variable (h)

/-- The values of the approximants at the points `(k, q) ∈ ℤ³ × ℚ`, at time `max q 0`. -/
noncomputable def sample (ν : ℝ) (N : ℕ) : Wave × ℚ → Vec :=
  fun x => approx h ν N x.1 (max (x.2 : ℝ) 0)

/-- **Compactness**: a subsequence of the samples converges at every point (Tychonoff). -/
lemma exists_subseq (hν : 0 ≤ ν) : ∃ a : Wave × ℚ → Vec, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => sample h ν (φ n)) atTop (𝓝 a) := by
  set R := Real.sqrt E₀
  have hK : IsCompact (Set.pi univ fun _ : Wave × ℚ => Metric.closedBall (0 : Vec) R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ N, sample h ν N ∈ Set.pi univ fun _ : Wave × ℚ => Metric.closedBall (0 : Vec) R :=
    fun N x _ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_sqrt_nsq _).trans (Real.sqrt_le_sqrt
        ((ebound_approx h N hν (le_max_right _ _)).nsq_le x.1))
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨a, φ, hφ, hlim⟩

/-- **Convergence at every time `t ≥ 0`**, from convergence at rational times and the uniform
Lipschitz bound. -/
lemma cauchySeq_approx (hν : 0 ≤ ν) {a : Wave × ℚ → Vec} {φ : ℕ → ℕ}
    (hlim : Tendsto (fun n => sample h ν (φ n)) atTop (𝓝 a)) (k : Wave) {t : ℝ} (ht : 0 ≤ t) :
    CauchySeq fun n => approx h ν (φ n) k t := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set L := lip ν E₀ k
  have hL0 : 0 ≤ L := lip_nonneg h.energy.nonneg k
  set δ := ε / (4 * (L + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
  have hq0 : (0 : ℝ) ≤ q := ht.trans hq1.le
  have hconv : Tendsto (fun n => approx h ν (φ n) k q) atTop (𝓝 (a (k, q))) := by
    have := (continuous_apply (k, q)).tendsto a |>.comp hlim
    simpa [Function.comp_def, sample, max_eq_left hq0] using this
  obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff.1 hconv.cauchySeq (ε / 2) (by positivity)
  refine ⟨n₀, fun m hm n hn => ?_⟩
  have h1 := norm_approx_sub_le h (φ m) hν k ht hq0
  have h2 := norm_approx_sub_le h (φ n) hν k ht hq0
  have h3 := hn₀ m hm n hn
  rw [dist_eq_norm] at h3 ⊢
  have hqt : |(q : ℝ) - t| ≤ δ := by rw [abs_of_nonneg (by linarith)]; linarith
  have hLδ : L * δ < ε / 4 := by
    simp only [δ]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e : approx h ν (φ m) k t - approx h ν (φ n) k t =
      -(approx h ν (φ m) k q - approx h ν (φ m) k t) +
        (approx h ν (φ m) k q - approx h ν (φ n) k q) +
          (approx h ν (φ n) k q - approx h ν (φ n) k t) := by abel
  rw [e]
  calc _ ≤ ‖-(approx h ν (φ m) k q - approx h ν (φ m) k t)‖ +
        ‖approx h ν (φ m) k q - approx h ν (φ n) k q‖ +
          ‖approx h ν (φ n) k q - approx h ν (φ n) k t‖ := norm_add₃_le
    _ ≤ L * |(q : ℝ) - t| + ε / 2 + L * |(q : ℝ) - t| := by rw [norm_neg]; gcongr
    _ ≤ L * δ + ε / 2 + L * δ := by gcongr
    _ < ε := by linarith

/-- **Existence of Leray–Hopf weak solutions** on `T³`, in Fourier variables: for `ν > 0` and
finite-energy real divergence-free data with zero mean, a subsequence of the Galerkin approximants
on the lattice balls converges, mode by mode at every time `t ≥ 0`, to a Leray–Hopf weak
solution. -/
theorem exists_lerayHopf (hν : 0 < ν) : ∃ U : Wave → ℝ → Vec, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ k t, 0 ≤ t → Tendsto (fun n => approx h ν (φ n) k t) atTop (𝓝 (U k t))) ∧
    IsLerayHopf ν u₀ E₀ U := by
  obtain ⟨a, φ, hφ, hlim⟩ := exists_subseq h hν.le
  set U : Wave → ℝ → Vec := fun k t =>
    limUnder atTop fun n => approx h ν (φ n) k (max t 0) with hUdef
  have hT : ∀ k t, 0 ≤ t → Tendsto (fun n => approx h ν (φ n) k t) atTop (𝓝 (U k t)) := by
    intro k t ht
    have := (cauchySeq_approx h hν.le hlim k ht).tendsto_limUnder
    simpa [U, max_eq_left ht] using this
  have hmax : ∀ k t, U k t = U k (max t 0) := fun k t => by simp [U]
  have hlip : ∀ k s t, 0 ≤ s → 0 ≤ t → ‖U k t - U k s‖ ≤ lip ν E₀ k * |t - s| :=
    fun k s t hs ht => le_of_tendsto' ((continuous_norm.tendsto _).comp
      ((hT k t ht).sub (hT k s hs))) fun n => norm_approx_sub_le h (φ n) hν.le k hs ht
  have hcont : ∀ k, Continuous (U k) := by
    intro k
    have hl : LipschitzWith ⟨lip ν E₀ k, lip_nonneg h.energy.nonneg k⟩ (U k) := by
      refine LipschitzWith.of_dist_le_mul fun t s => ?_
      rw [hmax k t, hmax k s, dist_eq_norm, Real.dist_eq]
      refine (hlip k _ _ (le_max_right _ _) (le_max_right _ _)).trans ?_
      exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs t s 0)
        (lip_nonneg h.energy.nonneg k)
    exact hl.continuous
  exact ⟨U, φ, hφ, hT, (IsLimit.isLerayHopf ⟨hφ, hT, hcont⟩ hν)⟩

end TauTrack.S73.LerayHopf
