import TauTrack.S73.LatticeGalerkin

/-!
# Galerkin truncations on `T³`: existence, invariance and uniqueness (S73 F3, §16)

S73-PLAN §9.3 and §16. The energy identity (`GalerkinEnergy.hasDerivAt_energy`), the helicity
identity (`GalerkinHelicity.hasDerivAt_helicity`) and the shell budgets of `LatticeGalerkin` are
stated for a `GalerkinSolution`: a solution of `û_k' = −P_k B_k − ν|k|² û_k` (`k ∈ S`) that is
real and divergence free at every time. Here such solutions are constructed, so those identities
hold for the actual Galerkin flow.

* `V S`, `mem_V`: **the truncation subspace** of real divergence-free fields on `S`, a real
  subspace of the finite-dimensional state space `St S = S → ℂ³`.
* `F_mem_V`: **invariance**. On a symmetric `S` (`NegStable`) the Galerkin field maps `V S` to
  itself: `k · P_k w = 0` (`dot_leray_kc`) keeps the divergence zero, and `B_{−k} = conj B_k`
  (`nonlin_neg`, the reindexing `p ↦ −p`) with `P_{−k} conj = conj P_k` (`leray_neg_star`)
  keeps it real.
* `G`, `exists_lipschitzWith_G`, `exists_bound_G`: the cut-off field `G_A = cut_A(E) F`, equal to
  `F` on `{E ≤ A}` and zero on `{E ≥ 2A}`; it is `C¹` with compact support, hence bounded and
  globally Lipschitz.
* `exists_sol_cut`: **Picard–Lindelöf** in `V S` for `G_A`, on every `(−T, T)`.
* `En_le_exp`: **the energy bound** `E(t) ≤ E(0) e^{κ|t|}`, `κ = 2|ν| ∑_{k ∈ S} |k|²`, along
  `y' = c F(y)` with `0 ≤ c ≤ 1`, from `|E'| ≤ κ E` (the nonlinearity is energy-neutral, F3) and
  a two-sided Gronwall argument (`le_exp_of_abs_deriv_le`).
* `eqOn_of_sol`: **uniqueness** on `(−T, T)`: two solutions are solutions of one globally
  Lipschitz cut-off system.
* `exists_global_sol`, `exists_galerkinSolution`: **global existence** for all `t ∈ ℝ` and all
  `ν ∈ ℝ`. With `A_n = E(0) e^{κ(n+1)} + 1` the cut-off solutions on `(−(n+1), n+1)` solve the
  true system, agree by uniqueness, and glue.
* `galerkinSolution_unique`, `energy_antitone` (`ν ≥ 0`).
* `exists_galerkinSolution_ball`: on the lattice balls `S_N` of `LatticeGalerkin`, a unique global
  solution along which the energy and helicity identities hold at every time.
* `exists_beltrami_flow`: the inviscid flow on `S_1` from the Beltrami mode keeps helicity `1`.

Classical: the Faedo–Galerkin method of Leray (1934) and Hopf (1951); finite-dimensional
truncations of the Euler and Navier–Stokes equations exist globally because the nonlinearity
conserves energy. The proof here uses Mathlib's Picard–Lindelöf theorem
(`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) and Gronwall uniqueness
(`ODE_solution_unique_of_mem_Ioo`).
-/

open Finset Complex Set Filter Topology
open scoped NNReal

namespace TauTrack.S73.GalerkinExistence

open GalerkinEnergy

variable {S : Finset Wave}

/-! ### The state space and the invariant subspace -/

/-- The state space: one coefficient vector for each mode of `S`. -/
abbrev St (S : Finset Wave) := S → Vec

/-- Extension by zero from `S` to all wavevectors. -/
def extZ (v : St S) (k : Wave) : Vec := if h : k ∈ S then v ⟨k, h⟩ else 0

lemma extZ_of_mem (v : St S) {k : Wave} (h : k ∈ S) : extZ v k = v ⟨k, h⟩ := by
  simp [extZ, h]

lemma extZ_of_notMem (v : St S) {k : Wave} (h : k ∉ S) : extZ v k = 0 := by
  simp [extZ, h]

lemma extZ_add (v w : St S) (k : Wave) : extZ (v + w) k = extZ v k + extZ w k := by
  unfold extZ; split_ifs <;> simp

lemma extZ_smul (c : ℝ) (v : St S) (k : Wave) : extZ (c • v) k = c • extZ v k := by
  unfold extZ; split_ifs <;> simp

lemma extZ_zero (k : Wave) : extZ (0 : St S) k = 0 := by
  unfold extZ; split_ifs <;> rfl

/-- The coordinate `v ↦ (extZ v m) j` as a real continuous linear map. -/
noncomputable def coordL (S : Finset Wave) (m : Wave) (j : Fin 3) : St S →L[ℝ] ℂ :=
  if h : m ∈ S then
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Vec) ⟨m, h⟩)
  else 0

lemma coordL_apply (m : Wave) (j : Fin 3) (v : St S) : coordL S m j v = extZ v m j := by
  unfold coordL extZ; split_ifs <;> rfl

lemma dot_add_left (v w z : Vec) : dot (v + w) z = dot v z + dot w z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot_smul_left (c : ℝ) (v z : Vec) : dot (c • v) z = c * dot v z := by
  simp only [dot, Pi.smul_apply, Complex.real_smul, mul_assoc, Finset.mul_sum]

lemma star_real_smul (c : ℝ) (v : Vec) : star (c • v) = c • star v := by
  funext i; simp [Complex.real_smul]

/-- **The truncation subspace**: real divergence-free fields on `S`, a real subspace. -/
def V (S : Finset Wave) : Submodule ℝ (St S) where
  carrier := {v | IsGalerkinField S (extZ v)}
  add_mem' {v w} hv hw :=
    { support := fun k hk => by rw [extZ_of_notMem _ hk]
      real := fun k => by rw [extZ_add, extZ_add, hv.real, hw.real, star_add]
      divFree := fun k => by rw [extZ_add, dot_add_left, hv.divFree, hw.divFree, add_zero] }
  zero_mem' :=
    { support := fun k _ => extZ_zero k
      real := fun k => by rw [extZ_zero, extZ_zero, star_zero]
      divFree := fun k => by rw [extZ_zero]; exact dot_zero_left _ }
  smul_mem' c v hv :=
    { support := fun k hk => by rw [extZ_of_notMem _ hk]
      real := fun k => by rw [extZ_smul, extZ_smul, hv.real, star_real_smul]
      divFree := fun k => by rw [extZ_smul, dot_smul_left, hv.divFree, mul_zero] }

lemma mem_V {v : St S} : v ∈ V S ↔ IsGalerkinField S (extZ v) := Iff.rfl

/-! ### Invariance: the Galerkin field is tangent to the truncation subspace -/

/-- `S` is symmetric: `−S = S`. -/
def NegStable (S : Finset Wave) : Prop := ∀ k ∈ S, -k ∈ S

lemma kc_neg (k : Wave) : kc (-k) = -kc k := by
  funext i; simp [kc]

lemma star_kc (k : Wave) (i : Fin 3) : star (kc k i) = kc k i := by simp [kc]

lemma star_dot_kc (v : Vec) (m : Wave) : star (dot v (kc m)) = dot (star v) (kc m) := by
  simp only [dot, star_sum, Pi.star_apply, star_mul', star_kc]

lemma dot_kc_kc_ne_zero {k : Wave} (hk : k ≠ 0) : dot (kc k) (kc k) ≠ 0 := by
  have e : dot (kc k) (kc k) = ((∑ i, k i ^ 2 : ℤ) : ℂ) := by simp [dot, kc, sq]
  rw [e, Int.cast_ne_zero]
  intro h0
  apply hk
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (k i))).1 h0 i (mem_univ _)
  simpa using this

/-- The Leray projection lands in the divergence-free vectors: `k · P_k w = 0`. -/
lemma dot_leray_kc (k : Wave) (w : Vec) : dot (leray k w) (kc k) = 0 := by
  unfold leray
  split_ifs with h
  · subst h; simp [dot, kc]
  · rw [dot_sub_mul, dot_comm w (kc k)]
    field_simp [dot_kc_kc_ne_zero h]
    ring

lemma leray_neg_star (k : Wave) (w : Vec) : leray (-k) (star w) = star (leray k w) := by
  unfold leray
  by_cases h : k = 0
  · simp [h]
  · have h' : -k ≠ 0 := neg_ne_zero.2 h
    simp only [h, h', ite_false]
    funext i
    have e1 : dot (kc (-k)) (star w) = -star (dot (kc k) w) := by
      rw [dot_comm, ← star_dot_kc, dot_kc_neg, dot_comm, star_neg]
    have e2 : dot (kc (-k)) (kc (-k)) = dot (kc k) (kc k) := by
      simp [dot, kc_neg]
    have e3 : star (dot (kc k) (kc k)) = dot (kc k) (kc k) := by
      rw [star_dot_kc]; congr 1
    simp only [Pi.star_apply]
    rw [e1, e2, kc_neg]
    simp only [Pi.neg_apply, star_sub, star_mul', star_div₀, e3, star_kc]
    ring

/-- **The nonlinearity respects reality**: `B_{−k} = conj B_k` for real fields on symmetric `S`. -/
lemma nonlin_neg (hS : NegStable S) {u : Wave → Vec} (hu : ∀ k, u (-k) = star (u k)) (k : Wave) :
    nonlin S u (-k) = star (nonlin S u k) := by
  funext i
  simp only [nonlin, Pi.star_apply, star_sum]
  refine Finset.sum_nbij' (fun p => -p) (fun p => -p) (fun p hp => hS p hp)
    (fun p hp => hS p hp) (fun p _ => neg_neg p) (fun p _ => neg_neg p) fun p _ => ?_
  have e1 : star (u (-p)) = u p := by rw [hu, star_star]
  have e2 : star (u (k - -p) i) = u (-k - p) i := by
    rw [show -k - p = -(k - -p) by abel, hu]; rfl
  have e3 : kc (-k - p) = -kc (k - -p) := by
    rw [← kc_neg]; congr 1; abel
  simp only [star_mul', e2, star_dot_kc, e1, Complex.star_def, Complex.conj_I, e3]
  have e4 : dot (u p) (-kc (k - -p)) = -dot (u p) (kc (k - -p)) := by
    simp [dot, mul_neg, sum_neg_distrib]
  rw [e4]
  ring

lemma ksq_neg (k : Wave) : ksq (-k) = ksq k := by simp [ksq]

/-- **The Galerkin field respects reality**: `F_{−k} = conj F_k`. -/
lemma galerkinField_neg (hS : NegStable S) {u : Wave → Vec} (hu : ∀ k, u (-k) = star (u k))
    (ν : ℝ) (k : Wave) : galerkinField S ν u (-k) = star (galerkinField S ν u k) := by
  funext i
  simp only [galerkinField, nonlin_neg hS hu, leray_neg_star, ksq_neg, hu, Pi.star_apply,
    star_sub, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- **The Galerkin field is divergence free**: `k · F_k = 0` when `k · û_k = 0`. -/
lemma dot_galerkinField_kc {u : Wave → Vec} (hu : ∀ k, dot (u k) (kc k) = 0) (ν : ℝ)
    (k : Wave) : dot (galerkinField S ν u k) (kc k) = 0 := by
  have h1 := dot_leray_kc k (nonlin S u k)
  have h2 := hu k
  simp only [dot] at h1 h2 ⊢
  simp only [galerkinField, sub_mul, neg_mul, sum_sub_distrib, sum_neg_distrib, mul_assoc,
    ← Finset.mul_sum, h1, h2]
  simp

/-- The Galerkin vector field on the state space. -/
noncomputable def F (S : Finset Wave) (ν : ℝ) (v : St S) : St S :=
  fun k => galerkinField S ν (extZ v) k

lemma extZ_F_of_mem (ν : ℝ) (v : St S) {k : Wave} (hk : k ∈ S) :
    extZ (F S ν v) k = galerkinField S ν (extZ v) k := by
  rw [extZ_of_mem _ hk]; rfl

/-- **Invariance of the truncation subspace**: on a symmetric `S`, the Galerkin field maps real
divergence-free fields to real divergence-free fields. -/
theorem F_mem_V (hS : NegStable S) (ν : ℝ) {v : St S} (hv : v ∈ V S) : F S ν v ∈ V S where
  support k hk := extZ_of_notMem _ hk
  real k := by
    by_cases hk : k ∈ S
    · rw [extZ_F_of_mem ν v (hS k hk), extZ_F_of_mem ν v hk, galerkinField_neg hS hv.real]
    · have hk' : -k ∉ S := fun h => hk (by simpa using hS _ h)
      rw [extZ_of_notMem _ hk, extZ_of_notMem _ hk', star_zero]
  divFree k := by
    by_cases hk : k ∈ S
    · rw [extZ_F_of_mem ν v hk]; exact dot_galerkinField_kc hv.divFree ν k
    · rw [extZ_of_notMem _ hk]; exact dot_zero_left _

/-! ### Smoothness, the energy and the cut-off field -/

variable {ν A : ℝ}

lemma contDiff_extZ (m : Wave) (j : Fin 3) : ContDiff ℝ 1 fun v : St S => extZ v m j := by
  simp only [← coordL_apply]; exact (coordL S m j).contDiff

lemma contDiff_dot_extZ (m : Wave) (z : Vec) :
    ContDiff ℝ 1 fun v : St S => dot (extZ v m) z := by
  unfold dot
  exact ContDiff.sum fun j _ => (contDiff_extZ m j).mul contDiff_const

lemma contDiff_nonlin (k : Wave) (j : Fin 3) :
    ContDiff ℝ 1 fun v : St S => nonlin S (extZ v) k j := by
  unfold nonlin
  exact ContDiff.sum fun p _ =>
    (contDiff_const.mul (contDiff_dot_extZ p _)).mul (contDiff_extZ _ j)

lemma contDiff_leray_nonlin (k : Wave) (j : Fin 3) :
    ContDiff ℝ 1 fun v : St S => leray k (nonlin S (extZ v) k) j := by
  unfold leray
  split_ifs with h
  · exact contDiff_nonlin k j
  · have hd : ContDiff ℝ 1 fun v : St S => dot (kc k) (nonlin S (extZ v) k) :=
      ContDiff.sum fun l _ => contDiff_const.mul (contDiff_nonlin k l)
    exact (contDiff_nonlin k j).sub ((hd.div_const _).mul contDiff_const)

/-- The Galerkin field is a polynomial map, in particular `C¹`. -/
lemma contDiff_F : ContDiff ℝ 1 (F S ν) := by
  refine contDiff_pi.2 fun k => contDiff_pi.2 fun j => ?_
  exact (contDiff_leray_nonlin k j).neg.sub (contDiff_const.mul (contDiff_extZ k j))

/-- The energy `∑_{k ∈ S} |û_k|²` of a state. -/
noncomputable def En (S : Finset Wave) (v : St S) : ℝ := ∑ k ∈ S, ∑ i, ‖extZ v k i‖ ^ 2

lemma contDiff_En : ContDiff ℝ 1 (En S) :=
  ContDiff.sum fun k _ => ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_extZ k i)

lemma En_nonneg (v : St S) : 0 ≤ En S v := by unfold En; positivity

lemma sq_norm_le_En (v : St S) (k : S) (i : Fin 3) : ‖v k i‖ ^ 2 ≤ En S v := by
  have h1 : ‖v k i‖ ^ 2 ≤ ∑ j, ‖extZ v k j‖ ^ 2 := by
    rw [extZ_of_mem v k.2]
    exact Finset.single_le_sum (f := fun j => ‖v k j‖ ^ 2) (fun j _ => by positivity) (mem_univ i)
  exact h1.trans (Finset.single_le_sum (f := fun m => ∑ j, ‖extZ v m j‖ ^ 2)
    (fun m _ => by positivity) k.2)

lemma norm_le_of_En_le {v : St S} {r : ℝ} (hr : 0 ≤ r) (h : En S v ≤ r ^ 2) : ‖v‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun k => (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).1 ((sq_norm_le_En v k i).trans h)

/-- The cut-off profile: `1` on `(−∞, A]`, `0` on `[2A, ∞)`, smooth in between. -/
noncomputable def cut (A x : ℝ) : ℝ := Real.smoothTransition (2 - x / A)

lemma cut_eq_one (hA : 0 < A) {x : ℝ} (hx : x ≤ A) : cut A x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := (div_le_one hA).2 hx
  linarith

lemma cut_eq_zero (hA : 0 < A) {x : ℝ} (hx : 2 * A ≤ x) : cut A x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ x / A := (le_div_iff₀ hA).2 (by linarith)
  linarith

lemma cut_nonneg (A x : ℝ) : 0 ≤ cut A x := Real.smoothTransition.nonneg _

lemma cut_le_one (A x : ℝ) : cut A x ≤ 1 := Real.smoothTransition.le_one _

/-- **The cut-off Galerkin field** `G_A = cut_A(E) · F`: equal to `F` where `E ≤ A`, zero where
`E ≥ 2A`. -/
noncomputable def G (S : Finset Wave) (ν A : ℝ) (v : St S) : St S := cut A (En S v) • F S ν v

lemma G_eq_F (hA : 0 < A) {v : St S} (h : En S v ≤ A) : G S ν A v = F S ν v := by
  simp [G, cut_eq_one hA h]

lemma G_mem_V (hS : NegStable S) {v : St S} (hv : v ∈ V S) : G S ν A v ∈ V S :=
  (V S).smul_mem _ (F_mem_V hS ν hv)

lemma contDiff_G : ContDiff ℝ 1 (G S ν A) :=
  ((Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub (contDiff_En.div_const A))).smul contDiff_F

lemma hasCompactSupport_G (hA : 0 < A) : HasCompactSupport (G S ν A) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : St S) (Real.sqrt (2 * A)))
    fun v hv => ?_
  have h2 : 2 * A ≤ En S v := by
    by_contra hlt
    apply hv
    rw [mem_closedBall_zero_iff]
    apply norm_le_of_En_le (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact (not_le.1 hlt).le
  simp [G, cut_eq_zero hA h2]

lemma exists_lipschitzWith_G (hA : 0 < A) : ∃ K, LipschitzWith K (G S ν A) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_G hA) contDiff_G one_ne_zero

lemma exists_bound_G (hA : 0 < A) : ∃ C, ∀ v, ‖G S ν A v‖ ≤ C :=
  contDiff_G.continuous.bounded_above_of_compact_support (hasCompactSupport_G hA)

/-! ### The energy along the flow -/

lemma ksq_nonneg (k : Wave) : 0 ≤ ksq k := by unfold ksq; positivity

/-- The rate constant `κ = 2|ν| ∑_{k ∈ S} |k|²`. -/
noncomputable def kappa (S : Finset Wave) (ν : ℝ) : ℝ := 2 * |ν| * ∑ k ∈ S, ksq k

lemma kappa_nonneg : 0 ≤ kappa S ν := by
  unfold kappa
  have := Finset.sum_nonneg fun k (_ : k ∈ S) => ksq_nonneg k
  positivity

/-- The energy rate of the Galerkin field (the algebra of `GalerkinEnergy.hasDerivAt_energy`):
`∑ 2 Re(û_k · conj F_k) = −2ν ∑ |k|² |û_k|²`. -/
lemma sum_inner_galerkinField {u : Wave → Vec} (hu : IsGalerkinField S u) (ν : ℝ) :
    ∑ k ∈ S, ∑ i, 2 * inner ℝ (u k i) (galerkinField S ν u k i) =
      -2 * ν * ∑ k ∈ S, ksq k * ∑ i, ‖u k i‖ ^ 2 := by
  have h1 : ∀ k, ∑ i, 2 * inner ℝ (u k i) (galerkinField S ν u k i) =
      2 * (dot (galerkinField S ν u k) (star (u k))).re := by
    intro k
    simp only [Complex.inner, dot, re_sum, Finset.mul_sum, Pi.star_apply, Complex.star_def]
  have h2 : ∀ k, dot (galerkinField S ν u k) (star (u k)) =
      -dot (leray k (nonlin S u k)) (star (u k)) -
        ((ν * ksq k : ℝ) : ℂ) * dot (u k) (star (u k)) := by
    intro k
    simp only [galerkinField, dot, Finset.mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hA : ∑ k ∈ S, (dot (leray k (nonlin S u k)) (star (u k))).re = 0 := by
    rw [← re_sum, pair_leray_nonlin hu, zero_re]
  have hk : ∀ k, ∑ i, 2 * inner ℝ (u k i) (galerkinField S ν u k i) =
      -2 * (dot (leray k (nonlin S u k)) (star (u k))).re - 2 * ν * (ksq k * ∑ i, ‖u k i‖ ^ 2) := by
    intro k
    rw [h1 k, h2 k, sub_re, neg_re, re_ofReal_mul, re_dot_star]
    ring
  rw [sum_congr rfl fun k _ => hk k, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA]
  ring

lemma hasDerivAt_En {y : ℝ → St S} {y' : St S} {t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => En S (y s))
      (∑ k ∈ S, ∑ i, 2 * inner ℝ (extZ (y t) k i) (extZ y' k i)) t := by
  unfold En
  refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun i _ => ?_
  have h := (coordL S k i).hasFDerivAt.comp_hasDerivAt t hy
  simp only [Function.comp_def, coordL_apply] at h
  exact h.norm_sq

/-- Along `y' = c · F(y)` with `0 ≤ c ≤ 1`, the energy rate is at most `κ E` in size. -/
lemma abs_rate_le {v : St S} (hv : v ∈ V S) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |∑ k ∈ S, ∑ i, 2 * inner ℝ (extZ v k i) (extZ (c • F S ν v) k i)| ≤ kappa S ν * En S v := by
  have e : ∑ k ∈ S, ∑ i, 2 * inner ℝ (extZ v k i) (extZ (c • F S ν v) k i) =
      c * (-2 * ν * ∑ k ∈ S, ksq k * ∑ i, ‖extZ v k i‖ ^ 2) := by
    rw [← sum_inner_galerkinField hv ν, Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [extZ_smul, extZ_F_of_mem ν v hk, Pi.smul_apply, real_inner_smul_right]
    ring
  have hQ : ∑ k ∈ S, ksq k * ∑ i, ‖extZ v k i‖ ^ 2 ≤ (∑ k ∈ S, ksq k) * En S v := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (ksq_nonneg k)
    exact Finset.single_le_sum (f := fun m => ∑ j, ‖extZ v m j‖ ^ 2) (fun m _ => by positivity) hk
  have hQ0 : 0 ≤ ∑ k ∈ S, ksq k * ∑ i, ‖extZ v k i‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ksq_nonneg k) (by positivity)
  rw [e, abs_mul, abs_of_nonneg hc0, abs_mul, abs_mul, abs_neg, abs_two,
    abs_of_nonneg hQ0, kappa]
  calc c * (2 * |ν| * ∑ k ∈ S, ksq k * ∑ i, ‖extZ v k i‖ ^ 2)
      ≤ 1 * (2 * |ν| * ((∑ k ∈ S, ksq k) * En S v)) := by
        gcongr
    _ = 2 * |ν| * (∑ k ∈ S, ksq k) * En S v := by ring

/-- A two-sided Gronwall bound: `|e'| ≤ κ e` on `(−T, T)` gives `e(t) ≤ e(0) e^{κ|t|}`. -/
lemma le_exp_of_abs_deriv_le {e r : ℝ → ℝ} {κ T : ℝ}
    (he : ∀ s ∈ Ioo (-T) T, HasDerivAt e (r s) s) (hr : ∀ s ∈ Ioo (-T) T, |r s| ≤ κ * e s)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) : e t ≤ e 0 * Real.exp (κ * |t|) := by
  rcases le_or_gt 0 t with h0 | h0
  · -- forward: `e(s) e^{−κs}` is antitone on `[0, t]`
    have hsub : Icc 0 t ⊆ Ioo (-T) T := fun s hs =>
      ⟨by linarith [ht.1, ht.2, hs.1], hs.2.trans_lt ht.2⟩
    have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => e s * Real.exp (-(κ * s)))
        (r s * Real.exp (-(κ * s)) + e s * (Real.exp (-(κ * s)) * -(κ * 1))) s := fun s hs =>
      (he s (hsub hs)).mul (((hasDerivAt_id s).const_mul κ).neg.exp)
    have hanti : AntitoneOn (fun s => e s * Real.exp (-(κ * s))) (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
      have hs' := hsub (interior_subset hs)
      have := (abs_le.1 (hr s hs')).2
      have hpos := Real.exp_pos (-(κ * s))
      nlinarith
    have := hanti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    rw [abs_of_nonneg h0]
    have hexp : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc e t = e t * Real.exp (-(κ * t)) * Real.exp (κ * t) := by rw [mul_assoc, hexp, mul_one]
      _ ≤ e 0 * Real.exp (κ * t) := by gcongr
  · -- backward: `e(s) e^{κs}` is monotone on `[t, 0]`
    have hsub : Icc t 0 ⊆ Ioo (-T) T := fun s hs =>
      ⟨ht.1.trans_le hs.1, by linarith [ht.1, ht.2, hs.2]⟩
    have hd : ∀ s ∈ Icc t 0, HasDerivAt (fun s => e s * Real.exp (κ * s))
        (r s * Real.exp (κ * s) + e s * (Real.exp (κ * s) * (κ * 1))) s := fun s hs =>
      (he s (hsub hs)).mul (((hasDerivAt_id s).const_mul κ).exp)
    have hmono : MonotoneOn (fun s => e s * Real.exp (κ * s)) (Icc t 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 0)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
      have hs' := hsub (interior_subset hs)
      have := (abs_le.1 (hr s hs')).1
      have hpos := Real.exp_pos (κ * s)
      nlinarith
    have := hmono ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    rw [abs_of_neg h0]
    have hexp : Real.exp (κ * t) * Real.exp (κ * -t) = 1 := by
      rw [← Real.exp_add]; simp
    calc e t = e t * Real.exp (κ * t) * Real.exp (κ * -t) := by rw [mul_assoc, hexp, mul_one]
      _ ≤ e 0 * Real.exp (κ * -t) := by gcongr

/-- **The energy bound** along `y' = c(t) F(y)`, `0 ≤ c ≤ 1`, in the truncation subspace:
`E(t) ≤ E(0) e^{κ|t|}`. -/
theorem En_le_exp {y : ℝ → St S} {c : ℝ → ℝ} {T : ℝ} (hyV : ∀ t, y t ∈ V S)
    (hc : ∀ t, 0 ≤ c t ∧ c t ≤ 1) (hy : ∀ t ∈ Ioo (-T) T, HasDerivAt y (c t • F S ν (y t)) t)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    En S (y t) ≤ En S (y 0) * Real.exp (kappa S ν * |t|) :=
  le_exp_of_abs_deriv_le (fun s hs => hasDerivAt_En (hy s hs))
    (fun s _ => abs_rate_le (hyV s) (hc s).1 (hc s).2) ht

/-! ### Solutions: Picard–Lindelöf in the truncation subspace, uniqueness, gluing -/

/-- The cut-off field on the truncation subspace. -/
noncomputable def GV (hS : NegStable S) (ν A : ℝ) (w : V S) : V S :=
  ⟨G S ν A w, G_mem_V hS w.2⟩

/-- **Solutions of the cut-off system** exist on every `(−T, T)` and stay in the truncation
subspace (Picard–Lindelöf for the bounded, globally Lipschitz field `G_A` on `V`). -/
theorem exists_sol_cut (hS : NegStable S) (hA : 0 < A) {T : ℝ} (hT : 0 ≤ T) {v₀ : St S}
    (hv₀ : v₀ ∈ V S) :
    ∃ y : ℝ → St S, y 0 = v₀ ∧ (∀ t, y t ∈ V S) ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt y (G S ν A (y t)) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_G (S := S) (ν := ν) hA
  obtain ⟨C, hC⟩ := exists_bound_G (S := S) (ν := ν) hA
  have hKV : LipschitzWith K (GV hS ν A) :=
    LipschitzWith.of_dist_le_mul fun w w' => by
      simpa [GV, Subtype.dist_eq] using hK.dist_le_mul w w'
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hPL : IsPicardLindelof (fun _ => GV hS ν A) (⟨0, h0⟩ : Icc (-T) T) (⟨v₀, hv₀⟩ : V S)
      (C.toNNReal * T.toNNReal) 0 C.toNNReal K := by
    refine IsPicardLindelof.of_time_independent (fun w _ => ?_) hKV.lipschitzOnWith ?_
    · have h := (hC w).trans (Real.le_coe_toNNReal C)
      simpa [GV] using h
    · simp [Real.coe_toNNReal T hT]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨fun t => (α t : St S), congrArg Subtype.val hα0, fun t => (α t).2, fun t ht => ?_⟩
  have h1 := (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact (V S).subtypeL.hasFDerivAt.comp_hasDerivAt t h1

lemma exp_kappa_le {t T : ℝ} (ht : t ∈ Ioo (-T) T) :
    Real.exp (kappa S ν * |t|) ≤ Real.exp (kappa S ν * T) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_lt.2 ⟨ht.1, ht.2⟩).le kappa_nonneg)

/-- **Uniqueness** in the truncation subspace: two solutions of `y' = F(y)` on `(−T, T)` with the
same value at `0` agree there. Both are solutions of one globally Lipschitz cut-off system. -/
theorem eqOn_of_sol {T : ℝ} {y₁ y₂ : ℝ → St S} (h₁V : ∀ t, y₁ t ∈ V S)
    (h₂V : ∀ t, y₂ t ∈ V S) (h₁ : ∀ t ∈ Ioo (-T) T, HasDerivAt y₁ (F S ν (y₁ t)) t)
    (h₂ : ∀ t ∈ Ioo (-T) T, HasDerivAt y₂ (F S ν (y₂ t)) t) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Ioo (-T) T) := by
  intro t ht
  have hT : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  set A := En S (y₁ 0) * Real.exp (kappa S ν * T) + 1
  have hA : 0 < A := by have := En_nonneg (y₁ 0); positivity
  obtain ⟨K, hK⟩ := exists_lipschitzWith_G (S := S) (ν := ν) hA
  have hG : ∀ y : ℝ → St S, (∀ t, y t ∈ V S) →
      (∀ t ∈ Ioo (-T) T, HasDerivAt y (F S ν (y t)) t) → y 0 = y₁ 0 →
      ∀ t ∈ Ioo (-T) T, HasDerivAt y (G S ν A (y t)) t ∧ y t ∈ (univ : Set (St S)) := by
    intro y hyV hy hy0 t ht
    refine ⟨?_, trivial⟩
    have hb := En_le_exp (c := fun _ => 1) hyV (fun _ => ⟨zero_le_one, le_rfl⟩)
      (fun s hs => by simpa using hy s hs) ht
    have h2 := mul_le_mul_of_nonneg_left (exp_kappa_le (S := S) (ν := ν) ht) (En_nonneg (y 0))
    rw [hy0] at hb h2
    rw [G_eq_F hA (by linarith)]
    exact hy t ht
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => G S ν A) (s := fun _ => univ) (K := K)
    (fun _ _ => hK.lipschitzOnWith) hT (hG y₁ h₁V h₁ rfl) (hG y₂ h₂V h₂ h0.symm) h0 ht

/-- **Global solutions** in the truncation subspace: for `v₀ ∈ V` there is `Y` with `Y(0) = v₀`,
`Y(t) ∈ V` and `Y' = F(Y)` at every time. The cut-off solutions on `(−(n+1), n+1)` solve the true
system by the energy bound, agree by uniqueness, and are glued. -/
theorem exists_global_sol (hS : NegStable S) (ν : ℝ) {v₀ : St S} (hv₀ : v₀ ∈ V S) :
    ∃ Y : ℝ → St S, Y 0 = v₀ ∧ (∀ t, Y t ∈ V S) ∧ ∀ t, HasDerivAt Y (F S ν (Y t)) t := by
  have hloc : ∀ n : ℕ, ∃ y : ℝ → St S, y 0 = v₀ ∧ (∀ t, y t ∈ V S) ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), HasDerivAt y (F S ν (y t)) t := by
    intro n
    set A := En S v₀ * Real.exp (kappa S ν * ((n : ℝ) + 1)) + 1
    have hA : 0 < A := by have := En_nonneg v₀; positivity
    obtain ⟨y, hy0, hyV, hy⟩ :=
      exists_sol_cut (ν := ν) hS hA (T := (n : ℝ) + 1) (by positivity) hv₀
    refine ⟨y, hy0, hyV, fun t ht => ?_⟩
    have hb := En_le_exp (c := fun s => cut A (En S (y s))) hyV
      (fun s => ⟨cut_nonneg _ _, cut_le_one _ _⟩) hy ht
    have h2 := mul_le_mul_of_nonneg_left (exp_kappa_le (S := S) (ν := ν) ht) (En_nonneg (y 0))
    rw [hy0] at hb h2
    rw [← G_eq_F hA (by linarith)]
    exact hy t ht
  choose y hy0 hyV hy using hloc
  have hcompat : ∀ n m : ℕ, n ≤ m →
      EqOn (y n) (y m) (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine eqOn_of_sol (hyV n) (hyV m) (hy n) (fun t ht => hy m t ?_)
      ((hy0 n).trans (hy0 m).symm)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : ∀ t : ℝ, t ∈ Ioo (-((⌈|t|⌉₊ : ℝ) + 1)) ((⌈|t|⌉₊ : ℝ) + 1) := by
    intro t
    have := Nat.le_ceil |t|
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  set Y : ℝ → St S := fun t => y ⌈|t|⌉₊ t with hYdef
  have hYN : ∀ (N : ℕ) (t : ℝ), ⌈|t|⌉₊ ≤ N → Y t = y N t :=
    fun N t h => hcompat _ N h (hmem t)
  refine ⟨Y, ?_, fun t => hyV _ t, fun t => ?_⟩
  · simp [Y, hy0]
  · set N := ⌈|t|⌉₊ + 1
    have hev : Y =ᶠ[𝓝 t] y N := by
      filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds (lt_add_one |t|))]
        with s hs
      refine hYN N s (Nat.ceil_le.2 ?_)
      push_cast [N]
      linarith [Nat.le_ceil |t|]
    have htN : t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := by
      have := hmem t
      push_cast [N]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [hYN N t (Nat.le_succ _)]
    exact (hy N t htN).congr_of_eventuallyEq hev

/-! ### Galerkin solutions -/

/-- **Global existence for the Galerkin system.** On a symmetric set of modes `S`, real
divergence-free data `u₀` give a `GalerkinSolution` for all times: the flow stays real and
divergence free (the invariance of `F_mem_V`), and exists globally (the energy bound). -/
theorem exists_galerkinSolution (hS : NegStable S) (ν : ℝ) {u₀ : Wave → Vec}
    (hu₀ : IsGalerkinField S u₀) :
    ∃ U : Wave → ℝ → Vec, GalerkinSolution S ν U ∧ ∀ k, U k 0 = u₀ k := by
  set v₀ : St S := fun k => u₀ k
  have hext : extZ v₀ = u₀ := by
    funext k
    by_cases hk : k ∈ S
    · rw [extZ_of_mem _ hk]
    · rw [extZ_of_notMem _ hk, hu₀.support k hk]
  have hv₀ : v₀ ∈ V S := by rw [mem_V, hext]; exact hu₀
  obtain ⟨Y, hY0, hYV, hY⟩ := exists_global_sol hS ν hv₀
  refine ⟨fun k t => extZ (Y t) k, ⟨fun k hk i t => ?_, fun t => hYV t⟩, fun k => ?_⟩
  · have h := (coordL S k i).hasFDerivAt.comp_hasDerivAt t (hY t)
    simp only [Function.comp_def, coordL_apply] at h
    rwa [extZ_F_of_mem ν _ hk] at h
  · simp only [hY0, hext]

lemma extZ_restrict {U : Wave → ℝ → Vec} {ν : ℝ} (hU : GalerkinSolution S ν U) (t : ℝ) :
    extZ (fun k : S => U k t) = fun k => U k t := by
  funext k
  by_cases hk : k ∈ S
  · rw [extZ_of_mem _ hk]
  · rw [extZ_of_notMem _ hk, (hU.field t).support k hk]

lemma restrict_mem_V {U : Wave → ℝ → Vec} {ν : ℝ} (hU : GalerkinSolution S ν U) (t : ℝ) :
    (fun k : S => U k t) ∈ V S := by
  rw [mem_V, extZ_restrict hU]; exact hU.field t

lemma hasDerivAt_restrict {U : Wave → ℝ → Vec} {ν : ℝ} (hU : GalerkinSolution S ν U) (t : ℝ) :
    HasDerivAt (fun s => fun k : S => U k s) (F S ν fun k : S => U k t) t := by
  refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun i => ?_
  have h := hU.hasDerivAt k k.2 i t
  simp only [F, extZ_restrict hU t]
  exact h

/-- **Uniqueness for the Galerkin system**: two solutions with the same data agree. -/
theorem galerkinSolution_unique {U U' : Wave → ℝ → Vec} {ν : ℝ} (hU : GalerkinSolution S ν U)
    (hU' : GalerkinSolution S ν U') (h0 : ∀ k, U k 0 = U' k 0) : U = U' := by
  funext k t
  have ht : t ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := eqOn_of_sol (restrict_mem_V hU) (restrict_mem_V hU')
    (fun s _ => hasDerivAt_restrict hU s) (fun s _ => hasDerivAt_restrict hU' s)
    (funext fun k => h0 k) ht
  have e := congrArg (fun v => extZ v k) h
  simpa only [extZ_restrict hU, extZ_restrict hU'] using e

/-! ### Consequences: the energy and helicity identities for actual solutions -/

/-- For `ν ≥ 0` the energy of a Galerkin solution does not increase. -/
theorem energy_antitone {U : Wave → ℝ → Vec} {ν : ℝ} (hν : 0 ≤ ν)
    (hU : GalerkinSolution S ν U) : Antitone (energy S U) := by
  refine antitone_of_hasDerivAt_nonpos (hasDerivAt_energy hU) fun t => ?_
  have : 0 ≤ ∑ k ∈ S, ksq k * ∑ i, ‖U k t i‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ksq_nonneg k) (by positivity)
  have := mul_nonneg hν this
  simp only [Pi.zero_apply]
  linarith

/-- The lattice balls `S_N` are symmetric. -/
theorem negStable_ball (N : ℕ) : NegStable (LatticeGalerkin.ball N) :=
  fun _ hk => LatticeGalerkin.neg_mem_ball.2 hk

/-- **The Galerkin flow on a lattice ball.** For real divergence-free data on
`S_N = {0 < |k|² ≤ N}` the Galerkin system has a unique global solution, and along it Leray's
energy identity and the helicity identity hold at every time. -/
theorem exists_galerkinSolution_ball (N : ℕ) (ν : ℝ) {u₀ : Wave → Vec}
    (hu₀ : IsGalerkinField (LatticeGalerkin.ball N) u₀) :
    ∃ U : Wave → ℝ → Vec, GalerkinSolution (LatticeGalerkin.ball N) ν U ∧
      (∀ k, U k 0 = u₀ k) ∧
      (∀ U' : Wave → ℝ → Vec, GalerkinSolution (LatticeGalerkin.ball N) ν U' →
        (∀ k, U' k 0 = u₀ k) → U' = U) ∧
      (∀ t, HasDerivAt (energy (LatticeGalerkin.ball N) U)
        (-2 * ν * ∑ k ∈ LatticeGalerkin.ball N, ksq k * ∑ i, ‖U k t i‖ ^ 2) t) ∧
      ∀ t, HasDerivAt (GalerkinHelicity.helicity (LatticeGalerkin.ball N) U)
        (-2 * ν * ∑ k ∈ LatticeGalerkin.ball N,
          ksq k * (dot (U k t) (star (GalerkinHelicity.vort k (U k t)))).re) t := by
  obtain ⟨U, hU, hU0⟩ := exists_galerkinSolution (negStable_ball N) ν hu₀
  refine ⟨U, hU, hU0, fun U' hU' hU'0 => galerkinSolution_unique hU' hU fun k => ?_,
    hasDerivAt_energy hU, GalerkinHelicity.hasDerivAt_helicity hU⟩
  rw [hU'0, hU0]

/-- **A witness**: the inviscid Galerkin flow on `S_1` from the Beltrami mode
`u = (sin x₃, cos x₃, 0)` exists for all times and keeps helicity `1`. -/
theorem exists_beltrami_flow :
    ∃ U : Wave → ℝ → Vec, GalerkinSolution (LatticeGalerkin.ball 1) 0 U ∧
      (∀ k, U k 0 = GalerkinHelicity.beltrami k) ∧
      ∀ t, GalerkinHelicity.helicity (LatticeGalerkin.ball 1) U t = 1 := by
  obtain ⟨U, hU, hU0⟩ :=
    exists_galerkinSolution (negStable_ball 1) 0 LatticeGalerkin.beltrami_isGalerkinField_ball
  refine ⟨U, hU, hU0, fun t => ?_⟩
  rw [GalerkinHelicity.helicity_const hU t 0, GalerkinHelicity.helicity]
  simp only [hU0]
  rw [← GalerkinHelicity.helicity_beltrami]
  symm
  refine sum_subset LatticeGalerkin.pair_e₃_subset fun k _ hk => ?_
  have h0 : GalerkinHelicity.beltrami k = 0 :=
    GalerkinHelicity.beltrami_isGalerkinField.support k hk
  simp [h0, dot]

end TauTrack.S73.GalerkinExistence
