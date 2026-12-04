import Mathlib

/-!
# A dyadic shell model: energy conservation and the Riccati blow-up step

S73 stage (b) (`docs/S73-PLAN.md`), modelling only. The inviscid dyadic model of
Desnyansky–Novikov, Katz–Pavlović and Cheskidov,

  `a_j' = λ^{j−1} a_{j−1}² − λ^j a_j a_{j+1}`,

is a caricature of the Fourier cascade of Navier–Stokes: shell `j` holds the energy `a_j²` at
wavenumber `λ^j`, and energy only moves upward, one shell at a time. Truncated at shell `N`:

* `sum_mul_field_eq_zero`: the nonlinear term is energy-neutral (the flux
  `Φ_j = λ^j a_j² a_{j+1}` telescopes);
* `energy_const`, `shell_sq_le_energy`: along any solution the energy `∑ a_j²` is constant, so
  every shell is bounded by the initial energy;
* `lifespan_le_of_riccati`: if a moment `M` obeys `M' ≥ c M²` with `c, M(0) > 0` on `[0, T)`,
  then `T ≤ 1/(c M(0))`. This is the ODE half of the Katz–Pavlović / Cheskidov blow-up argument;
  the estimate that produces such an inequality for the infinite system is not formalised here.
-/

open Finset

namespace TauTrack.S73.DyadicShell

/-- The truncated dyadic vector field on shells `0, …, N`: inflow from shell `j − 1`, outflow
to shell `j + 1` (none at `j = 0`, none at `j = N`). -/
noncomputable def field (r : ℝ) (N : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 0 else r ^ (j - 1) * a (j - 1) ^ 2) -
    (if j < N then r ^ j * a j * a (j + 1) else 0)

/-- The energy flux from shell `j` to shell `j + 1`. -/
noncomputable def flux (r : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ := r ^ j * a j ^ 2 * a (j + 1)

/-- The nonlinearity conserves energy: `∑_{j ≤ N} a_j F_j = 0` (telescoping flux). -/
theorem sum_mul_field_eq_zero (r : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ range (N + 1), a j * field r N a j = 0 := by
  have h1 : ∑ j ∈ range (N + 1), a j * (if j = 0 then 0 else r ^ (j - 1) * a (j - 1) ^ 2)
      = ∑ i ∈ range N, flux r a i := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    simp [flux]; ring
  have h2 : ∑ j ∈ range (N + 1), a j * (if j < N then r ^ j * a j * a (j + 1) else 0)
      = ∑ i ∈ range N, flux r a i := by
    rw [sum_range_succ]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    simp [mem_range.mp hi, flux]; ring
  simp only [field, mul_sub, sum_sub_distrib, h1, h2, sub_self]

/-- Energy conservation along a solution of the truncated model. -/
theorem energy_const (r : ℝ) (N : ℕ) (a : ℕ → ℝ → ℝ)
    (ha : ∀ j t, HasDerivAt (a j) (field r N (fun i => a i t) j) t) (t : ℝ) :
    ∑ j ∈ range (N + 1), a j t ^ 2 = ∑ j ∈ range (N + 1), a j 0 ^ 2 := by
  have hd : ∀ s, HasDerivAt (fun s => ∑ j ∈ range (N + 1), a j s ^ 2) 0 s := by
    intro s
    have := HasDerivAt.fun_sum (u := range (N + 1)) fun j _ => (ha j s).pow 2
    convert this using 1
    rw [← mul_zero (2 : ℝ), ← sum_mul_field_eq_zero r N (fun i => a i s), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

/-- Bounded energy: each shell is bounded by the initial energy for all time. -/
theorem shell_sq_le_energy (r : ℝ) (N : ℕ) (a : ℕ → ℝ → ℝ)
    (ha : ∀ j t, HasDerivAt (a j) (field r N (fun i => a i t) j) t) (t : ℝ) {j : ℕ}
    (hj : j ≤ N) : a j t ^ 2 ≤ ∑ i ∈ range (N + 1), a i 0 ^ 2 := by
  rw [← energy_const r N a ha t]
  exact single_le_sum (f := fun i => a i t ^ 2) (fun i _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The Riccati step: a moment with `M' ≥ c M²`, `c > 0`, `M(0) > 0`, cannot live on `[0, T)`
for `T > 1/(c M(0))`. -/
theorem lifespan_le_of_riccati {M M' : ℝ → ℝ} {c T : ℝ} (hc : 0 < c) (hM0 : 0 < M 0)
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt M (M' t) t)
    (hineq : ∀ t ∈ Set.Ico 0 T, c * M t ^ 2 ≤ M' t) :
    T ≤ 1 / (c * M 0) := by
  have hconv : Convex ℝ (Set.Ico 0 T) := convex_Ico 0 T
  have hcont : ContinuousOn M (Set.Ico 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hint : ∀ t ∈ interior (Set.Ico 0 T), HasDerivWithinAt M (M' t) (interior (Set.Ico 0 T)) t :=
    fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
  -- `M` is nondecreasing, hence positive.
  have hmono : MonotoneOn M (Set.Ico 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg hconv hcont hint fun t ht =>
      le_trans (by positivity) (hineq t (interior_subset ht))
  have hpos : ∀ t ∈ Set.Ico 0 T, 0 < M t := fun t ht =>
    lt_of_lt_of_le hM0 (hmono ⟨le_refl 0, lt_of_le_of_lt ht.1 ht.2⟩ ht ht.1)
  -- `h = −1/M − c t` is nondecreasing.
  set h : ℝ → ℝ := fun t => -(M t)⁻¹ - c * t
  have hh : ∀ t ∈ Set.Ico 0 T, HasDerivAt h (M' t / M t ^ 2 - c) t := by
    intro t ht
    have := ((hd t ht).inv (hpos t ht).ne').neg.sub ((hasDerivAt_id t).const_mul c)
    convert this using 1
    · funext s; simp [h, Pi.sub_apply]
    · field_simp
  have hhmono : MonotoneOn h (Set.Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hconv
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    have hp := hpos t ht'
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    exact hineq t ht'
  by_contra hT
  push Not at hT
  have hT0 : 0 < T := lt_trans (by positivity) hT
  have hmem : 1 / (c * M 0) ∈ Set.Ico 0 T := ⟨by positivity, hT⟩
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_refl 0, hT0⟩
  have key := hhmono h0 hmem (by positivity)
  simp only [h, mul_zero, sub_zero] at key
  have hp := hpos _ hmem
  have : c * (1 / (c * M 0)) = (M 0)⁻¹ := by field_simp
  rw [this] at key
  have : 0 < (M (1 / (c * M 0)))⁻¹ := inv_pos.mpr hp
  linarith

end TauTrack.S73.DyadicShell
