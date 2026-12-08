import TauTrack.S73.GalerkinExistence
import Mathlib.Dynamics.Flow

/-!
# The Galerkin flow (S73 §17)

S73-PLAN §16.3 (b) and §17. `GalerkinExistence.exists_global_sol` gives, for every state `w` of
the truncation subspace `V(S)` (real, divergence-free fields on a symmetric set of modes `S`), a
global solution of the Galerkin system `y' = F(y)`, unique by `eqOn_of_sol`. Here these
solutions are assembled into a flow.

* `traj`, `flowMap`: the trajectory through `w` and the time-`t` map `φ_t : V(S) → V(S)`.
* `eq_traj`: every global solution in `V(S)` is a trajectory (uniqueness).
* `flowMap_zero`, `flowMap_add`: `φ_0 = id` and the group law `φ_{s+t} = φ_s ∘ φ_t`
  (uniqueness and time translation).
* `galerkinSolution_flowMap`, `flowMap_restrict`: the flow and `GalerkinSolution`s are the same
  thing: every orbit is a Galerkin solution, and every Galerkin solution is an orbit.
* `En_traj_le`: `E(φ_t w) ≤ E(w) e^{κ|t|}`; `En_flowMap_inviscid`: for `ν = 0` the energy is
  conserved (the bound in both time directions), so the inviscid flow preserves each energy
  sphere.
* `exists_dist_traj_le`: on `{E ≤ E₀}` and for `|t| < T`, trajectories separate at most like
  `e^{K|t|}` (Gronwall's `dist_le_of_trajectories_ODE` for the cut-off field `G_A`, which equals
  `F` along these trajectories; backwards in time through `s ↦ y(−s)`, a solution of
  `y' = −G_A(y)`).
* `continuous_flowMap`: `(t, w) ↦ φ_t w` is jointly continuous (continuous in `t`, Lipschitz in
  `w` locally uniformly in `t`).
* `galerkinFlow`: **the Galerkin flow** as a Mathlib `Flow ℝ (V S)`, for every viscosity `ν`;
  `galerkinFlowBall N ν` on each lattice ball `S_N`; `homeomorph_flowMap`: each `φ_t` is a
  homeomorphism of `V(S)`, with inverse `φ_{−t}`.

Classical: the Galerkin system and its global solutions are Leray's (1934) and Hopf's (1951);
the flow is the standard ODE theory (Picard–Lindelöf, Gronwall). For `ν = 0` the truncated
Euler flow also preserves Lebesgue measure on `V(S)` (Lee, 1952; Kraichnan); this is not
formalised here.
-/

open Set Filter Topology
open scoped NNReal

namespace TauTrack.S73.GalerkinFlow

open GalerkinEnergy GalerkinExistence

variable {S : Finset Wave} (hS : NegStable S) (ν : ℝ)

/-- The global trajectory through `w ∈ V(S)` at time `0`. -/
noncomputable def traj (w : V S) : ℝ → St S :=
  Classical.choose (exists_global_sol hS ν w.2)

lemma traj_zero (w : V S) : traj hS ν w 0 = w :=
  (Classical.choose_spec (exists_global_sol hS ν w.2)).1

lemma traj_mem (w : V S) (t : ℝ) : traj hS ν w t ∈ V S :=
  (Classical.choose_spec (exists_global_sol hS ν w.2)).2.1 t

lemma hasDerivAt_traj (w : V S) (t : ℝ) :
    HasDerivAt (traj hS ν w) (F S ν (traj hS ν w t)) t :=
  (Classical.choose_spec (exists_global_sol hS ν w.2)).2.2 t

lemma continuous_traj (w : V S) : Continuous (traj hS ν w) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_traj hS ν w t).continuousAt

/-- **Uniqueness**: a global solution in `V(S)` with value `w` at time `0` is the trajectory
of `w`. -/
theorem eq_traj {y : ℝ → St S} (hyV : ∀ t, y t ∈ V S)
    (hy : ∀ t, HasDerivAt y (F S ν (y t)) t) {w : V S} (h0 : y 0 = w) (t : ℝ) :
    y t = traj hS ν w t :=
  eqOn_of_sol (T := |t| + 1) hyV (traj_mem hS ν w) (fun s _ => hy s)
    (fun s _ => hasDerivAt_traj hS ν w s) (h0.trans (traj_zero hS ν w).symm)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- **The time-`t` map** `φ_t : V(S) → V(S)` of the Galerkin system. -/
noncomputable def flowMap (t : ℝ) (w : V S) : V S := ⟨traj hS ν w t, traj_mem hS ν w t⟩

lemma coe_flowMap (t : ℝ) (w : V S) : (flowMap hS ν t w : St S) = traj hS ν w t := rfl

theorem flowMap_zero (w : V S) : flowMap hS ν 0 w = w := Subtype.ext (traj_zero hS ν w)

/-- **The group law** `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem flowMap_add (s t : ℝ) (w : V S) :
    flowMap hS ν (s + t) w = flowMap hS ν s (flowMap hS ν t w) :=
  Subtype.ext (eq_traj hS ν (y := fun r => traj hS ν w (r + t)) (fun r => traj_mem hS ν w _)
    (fun r => (hasDerivAt_traj hS ν w (r + t)).comp_add_const r t)
    (by show traj hS ν w (0 + t) = traj hS ν w t; rw [zero_add]) s)

/-! ### The flow and Galerkin solutions -/

/-- **Every orbit is a Galerkin solution**: `t ↦ φ_t w`, extended by zero off `S`. -/
theorem galerkinSolution_flowMap (w : V S) :
    GalerkinSolution S ν fun k t => extZ (flowMap hS ν t w : St S) k := by
  refine ⟨fun k hk i t => ?_, fun t => (flowMap hS ν t w).2⟩
  have h := (coordL S k i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_traj hS ν w t)
  simp only [Function.comp_def, coordL_apply] at h
  rwa [extZ_F_of_mem ν _ hk] at h

/-- **Every Galerkin solution is an orbit**: its restriction to `S` at time `t` is `φ_t` of its
restriction at time `0`. -/
theorem flowMap_restrict {U : Wave → ℝ → Vec} (hU : GalerkinSolution S ν U) (t : ℝ) :
    (flowMap hS ν t ⟨fun k : S => U k 0, restrict_mem_V hU 0⟩ : St S) = fun k : S => U k t :=
  (eq_traj hS ν (y := fun s => fun k : S => U k s) (restrict_mem_V hU)
    (hasDerivAt_restrict hU) rfl t).symm

/-! ### Energy along the flow -/

/-- The energy along a trajectory: `E(φ_t w) ≤ E(w) e^{κ|t|}`, `κ = 2|ν| ∑ |k|²`. -/
theorem En_traj_le (w : V S) (t : ℝ) :
    En S (traj hS ν w t) ≤ En S w * Real.exp (kappa S ν * |t|) := by
  have h := En_le_exp (c := fun _ => 1) (T := |t| + 1) (traj_mem hS ν w)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun s _ => by simpa using hasDerivAt_traj hS ν w s)
    (t := t) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  rwa [traj_zero] at h

/-- **The inviscid flow conserves energy**: for `ν = 0`, `E(φ_t w) = E(w)` (the bound of
`En_traj_le` has `κ = 0`, forwards and, through `φ_{−t}`, backwards). -/
theorem En_flowMap_inviscid (w : V S) (t : ℝ) : En S (flowMap hS 0 t w) = En S w := by
  have hk : kappa S 0 = 0 := by simp [kappa]
  have h1 : ∀ (v : V S) (s : ℝ), En S (flowMap hS 0 s v) ≤ En S v := fun v s => by
    have := En_traj_le hS 0 v s
    rwa [hk, zero_mul, Real.exp_zero, mul_one] at this
  refine le_antisymm (h1 w t) ?_
  have e : flowMap hS 0 (-t) (flowMap hS 0 t w) = w := by
    rw [← flowMap_add, neg_add_cancel, flowMap_zero]
  calc En S w = En S (flowMap hS 0 (-t) (flowMap hS 0 t w)) := by rw [e]
    _ ≤ _ := h1 _ _

/-! ### Continuous dependence -/

/-- **Lipschitz dependence on the data**: for energies at most `E₀` and `|t| < T`, trajectories
separate at most like `e^{K|t|}`. -/
theorem exists_dist_traj_le (E₀ T : ℝ) : ∃ K : ℝ≥0, ∀ w w' : V S, En S w ≤ E₀ →
    En S w' ≤ E₀ → ∀ t, |t| < T →
      dist (traj hS ν w t) (traj hS ν w' t) ≤ dist w w' * Real.exp (K * |t|) := by
  set A := max E₀ 0 * Real.exp (kappa S ν * T) + 1 with hA_def
  have hA : 0 < A := by positivity
  obtain ⟨K, hK⟩ := exists_lipschitzWith_G (S := S) (ν := ν) hA
  have hGF : ∀ v : V S, En S v ≤ E₀ → ∀ s, |s| < T →
      G S ν A (traj hS ν v s) = F S ν (traj hS ν v s) := by
    intro v hv s hs
    refine G_eq_F hA ?_
    have h1 := En_traj_le hS ν v s
    have h2 : En S v * Real.exp (kappa S ν * |s|) ≤ max E₀ 0 * Real.exp (kappa S ν * T) :=
      mul_le_mul (hv.trans (le_max_left _ _))
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.le kappa_nonneg))
        (Real.exp_pos _).le (le_max_right _ _)
    linarith
  have h0 : ∀ w w' : V S, dist (traj hS ν w 0) (traj hS ν w' 0) ≤ dist w w' := fun w w' => by
    rw [traj_zero, traj_zero, Subtype.dist_eq]
  refine ⟨K, fun w w' hw hw' t ht => ?_⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · have hsT : ∀ s ∈ Ico 0 t, |s| < T := fun s hs => by
      rw [abs_of_nonneg hs.1]; linarith [hs.2, le_abs_self t]
    have h := dist_le_of_trajectories_ODE (v := fun _ => G S ν A) (K := K)
      (f := traj hS ν w) (g := traj hS ν w') (a := 0) (b := t) (fun _ => hK)
      (continuous_traj hS ν w).continuousOn
      (fun s hs => by
        rw [hGF w hw s (hsT s hs)]
        exact (hasDerivAt_traj hS ν w s).hasDerivWithinAt)
      (continuous_traj hS ν w').continuousOn
      (fun s hs => by
        rw [hGF w' hw' s (hsT s hs)]
        exact (hasDerivAt_traj hS ν w' s).hasDerivWithinAt)
      (h0 w w') t ⟨ht0, le_rfl⟩
    rw [abs_of_nonneg ht0]
    rwa [sub_zero] at h
  · have hsT : ∀ s ∈ Ico 0 (-t), |-s| < T := fun s hs => by
      rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2, neg_abs_le t]
    have hrev : ∀ v : V S, ∀ s, HasDerivAt (fun s => traj hS ν v (-s))
        (-F S ν (traj hS ν v (-s))) s := fun v s => by
      have := (hasDerivAt_traj hS ν v (-s)).scomp s (hasDerivAt_neg s)
      simp only [Function.comp_def, neg_smul, one_smul] at this
      exact this
    have hKn : LipschitzWith K (fun x => -G S ν A x) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_neg_neg]; exact hK.dist_le_mul x y
    have h := dist_le_of_trajectories_ODE (v := fun _ x => -G S ν A x) (K := K)
      (f := fun s => traj hS ν w (-s)) (g := fun s => traj hS ν w' (-s)) (a := 0) (b := -t)
      (fun _ => hKn)
      ((continuous_traj hS ν w).comp continuous_neg).continuousOn
      (fun s hs => by
        show HasDerivWithinAt (fun s => traj hS ν w (-s)) (-G S ν A (traj hS ν w (-s))) (Ici s) s
        rw [hGF w hw (-s) (hsT s hs)]
        exact (hrev w s).hasDerivWithinAt)
      ((continuous_traj hS ν w').comp continuous_neg).continuousOn
      (fun s hs => by
        show HasDerivWithinAt (fun s => traj hS ν w' (-s)) (-G S ν A (traj hS ν w' (-s)))
          (Ici s) s
        rw [hGF w' hw' (-s) (hsT s hs)]
        exact (hrev w' s).hasDerivWithinAt)
      (by simpa using h0 w w') (-t) ⟨by linarith, le_rfl⟩
    simp only [neg_neg, sub_zero] at h
    rwa [abs_of_neg ht0]

/-- **The flow is jointly continuous** in time and state. -/
theorem continuous_flowMap : Continuous fun p : ℝ × V S => flowMap hS ν p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, w₀⟩
  set E₀ := En S w₀ + 1 with hE₀
  set T := |t₀| + 1 with hT
  obtain ⟨K, hK⟩ := exists_dist_traj_le hS ν E₀ T
  have hopen : IsOpen {w : V S | En S w < E₀} :=
    isOpen_lt (contDiff_En.continuous.comp continuous_subtypeVal) continuous_const
  have hc : ContinuousOn (fun p : ℝ × V S => flowMap hS ν p.1 p.2)
      (Ioo (-T) T ×ˢ {w : V S | En S w < E₀}) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _
      (Real.toNNReal (Real.exp (K * T))) (fun t ht => ?_) (fun w _ => ?_)
    · refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
      show dist (flowMap hS ν t w) (flowMap hS ν t w') ≤ _
      rw [Subtype.dist_eq, coe_flowMap, coe_flowMap,
        Real.coe_toNNReal _ (Real.exp_pos _).le]
      have habs : |t| < T := abs_lt.2 ⟨ht.1, ht.2⟩
      refine (hK w w' (show En S w < E₀ from hw).le (show En S w' < E₀ from hw').le t
        habs).trans ?_
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habs.le (NNReal.coe_nonneg K)))
        dist_nonneg
    · exact ((continuous_traj hS ν w).subtype_mk _).continuousOn
  refine hc.continuousAt (prod_mem_nhds (Ioo_mem_nhds ?_ ?_) (hopen.mem_nhds ?_))
  · linarith [neg_abs_le t₀]
  · linarith [le_abs_self t₀]
  · show En S w₀ < E₀
    linarith

/-! ### The flow -/

/-- **The Galerkin flow** on the truncation subspace `V(S)` of a symmetric set of modes, for
every viscosity `ν`: a continuous action of `(ℝ, +)` by the time-`t` maps. -/
noncomputable def galerkinFlow : Flow ℝ (V S) where
  toFun := flowMap hS ν
  cont' := continuous_flowMap hS ν
  map_add' := flowMap_add hS ν
  map_zero' := flowMap_zero hS ν

theorem galerkinFlow_apply (t : ℝ) (w : V S) : galerkinFlow hS ν t w = flowMap hS ν t w := rfl

/-- **Each time-`t` map is a homeomorphism** of `V(S)`, with inverse `φ_{−t}`. -/
theorem homeomorph_flowMap (t : ℝ) :
    ∃ h : V S ≃ₜ V S, (∀ w, h w = flowMap hS ν t w) ∧ ∀ w, h.symm w = flowMap hS ν (-t) w :=
  ⟨(galerkinFlow hS ν).toHomeomorph t, fun _ => rfl, fun _ => rfl⟩

/-- **The Galerkin flow on the lattice ball** `S_N = {0 < |k|² ≤ N}`, for every viscosity. -/
noncomputable def galerkinFlowBall (N : ℕ) (ν : ℝ) : Flow ℝ (V (LatticeGalerkin.ball N)) :=
  galerkinFlow (negStable_ball N) ν

end TauTrack.S73.GalerkinFlow
