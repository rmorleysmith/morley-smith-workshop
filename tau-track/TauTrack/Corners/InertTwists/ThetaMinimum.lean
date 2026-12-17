/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Braiding.SiegelMetaplecticTower

/-!
# Recovering every boundary component from its minimum shell

Extend the block factorization and Gaussian domination argument of
`Braiding/SiegelMetaplecticTower`. The first occupied shell includes its
multiplicity, which must be divided out to recover the parent component.
This limit concerns a block-diagonal path through lattice theta series.
-/

open Matrix Complex Filter Topology
open scoped Real
open TauCeti TauTrack TauTrack.Braiding TauTrack.Braiding.Metaplectic
open TauTrack.Braiding.SiegelMetaplecticTower

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Submodule ℤ E} [DiscreteTopology L]

/-- The minimum of Q = ‖·‖²/2 and all the lattice shifts attaining it. -/
structure MinimumShell (L : Submodule ℤ E) (v : E) where
  m : ℝ
  shell : Finset L
  occupied : shell.Nonempty
  lower : ∀ x : L, m ≤ ‖v + (x : E)‖ ^ 2 / 2
  exact_shell : ∀ x : L, x ∈ shell ↔ ‖v + (x : E)‖ ^ 2 / 2 = m

private theorem summable_shift_gaussian (L : Submodule ℤ E) [DiscreteTopology L] (v : E) :
    Summable fun x : L ↦ Real.exp (-(π * ‖v + (x : E)‖ ^ 2)) := by
  have h := (Equiv.funUnique (Fin 1) L).symm.summable_iff.mpr
    (summable_norm_thetaShiftTerm L (fun _ : Fin 1 ↦ v) (Siegel.isSiegel_itPt one_pos).2)
  simp only [Function.comp_def, thetaShiftTerm_itPt, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_one] at h
  exact h

/-- Discreteness suffices. Only finitely many terms in the shifted Gaussian
are at least as large as the term indexed by the lattice origin. -/
theorem minimumShell_exists (L : Submodule ℤ E) [DiscreteTopology L] (v : E) :
    Nonempty (MinimumShell L v) := by
  classical
  let q : L → ℝ := fun x ↦ ‖v + (x : E)‖ ^ 2 / 2
  have hf : {x : L | q x ≤ q 0}.Finite := by
    have h := (summable_shift_gaussian L v).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (Real.exp_pos (-(π * ‖v + ((0 : L) : E)‖ ^ 2))))
    refine (eventually_cofinite.mp h).subset ?_
    intro x hx
    change ¬ Real.exp _ < Real.exp _
    rw [Real.exp_lt_exp, not_lt]
    change q x ≤ q 0 at hx
    unfold q at hx
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
  have he (x : L) : x ∈ hf.toFinset ↔ q x ≤ q 0 := by simp
  obtain ⟨x,hx,hmin⟩ := hf.toFinset.exists_min_image q ⟨0,(he _).mpr le_rfl⟩
  refine ⟨q x, hf.toFinset.filter (fun y ↦ q y = q x),
    ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ hf.toFinset
    · exact hmin y hy
    · exact ((he _).mp hx).trans (le_of_not_ge (mt (he _).mpr hy))
  · intro y
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hy ↦ ⟨(he _).mpr (hy.le.trans ((he _).mp hx)), hy⟩⟩

variable {v : E}

/-- Multiplying by the leading exponential leaves precisely the shell cardinality. -/
theorem MinimumShell.leading_limit (s : MinimumShell L v) :
    Tendsto (fun t : ℝ ↦ (Real.exp (2 * π * s.m * t) : ℂ) *
      siegelThetaShift (n := Fin 1) L (fun _ ↦ v) (Siegel.itPt t))
      atTop (𝓝 (s.shell.card : ℂ)) := by
  classical
  let gap (x : L) := ‖v + (x : E)‖ ^ 2 - 2 * s.m
  let f (t : ℝ) (x : L) : ℂ := Real.exp (-(π * t * gap x))
  have he (t : ℝ) : (Real.exp (2 * π * s.m * t) : ℂ) *
      siegelThetaShift (n := Fin 1) L (fun _ ↦ v) (Siegel.itPt t) = ∑' x, f t x := by
    unfold siegelThetaShift
    rw [← (Equiv.funUnique (Fin 1) L).symm.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [thetaShiftTerm_itPt, ← Complex.ofReal_mul, ← Real.exp_add]
    change (Real.exp (2 * π * s.m * t + -(π * t * ‖v + (x : E)‖ ^ 2)) : ℂ) = _
    unfold f gap
    congr 2
    ring
  let g (x : L) : ℂ := if x ∈ s.shell then 1 else 0
  have hg : (s.shell.card : ℂ) = ∑' x, g x := by
    rw [tsum_eq_sum (s := s.shell) (fun x hx ↦ by simp [g, hx])]
    simp [g, Finset.sum_ite_mem]
  simp_rw [he]
  rw [hg]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_shift_gaussian L v).mul_left (Real.exp (2 * π * s.m))) (fun x ↦ ?_) ?_
  · by_cases hx : x ∈ s.shell
    · have hz : gap x = 0 := by unfold gap; linarith [(s.exact_shell x).mp hx]
      simp [f, g, hx, hz]
    · have hp : 0 < gap x := by
        unfold gap
        linarith [lt_of_le_of_ne (s.lower x) (Ne.symm (mt (s.exact_shell x).mpr hx))]
      have ht : Tendsto (fun t : ℝ ↦ π * t * gap x) atTop atTop :=
        (tendsto_id.const_mul_atTop Real.pi_pos).atTop_mul_const hp
      have hc := (Complex.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
      rw [Complex.ofReal_zero] at hc
      simp only [g, hx, ↓reduceIte]
      exact hc
  · filter_upwards [eventually_ge_atTop 1] with t ht x
    have hx : 0 ≤ gap x := by unfold gap; linarith [s.lower x]
    unfold f
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_add, Real.exp_le_exp]
    have hb := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) hx
    unfold gap at *
    linarith

variable [IsZLattice ℝ L] {n : Type*} [Fintype n] [DecidableEq n]

/-- The normalized companion of the ordinary Siegel boundary limit. Any
dual-lattice representative of the last coset may be used for the shell. -/
theorem normalized_pinch (hEven : ZLattice.IsEven L) (Z : Siegel.SiegelUpperHalfSpace n)
    (a : n → latticeModule hEven) (b : latticeModule hEven)
    {w : ZLattice.dual L} (hb : (latticeEquiv hEven).symm b = Submodule.Quotient.mk w)
    (s : MinimumShell L (w : E)) :
    Tendsto
      (fun t : ℝ ↦ (Real.exp (2 * π * s.m * t) : ℂ) / s.shell.card *
        siegelThetaVec hEven (Siegel.pinch Z t).1 (Sum.elim a (fun _ ↦ b)))
      atTop (𝓝 (siegelThetaVec hEven Z.1 a)) := by
  let C := siegelThetaVec hEven Z.1 a
  have hc : (s.shell.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.occupied.card_pos.ne'
  have hl := (s.leading_limit.div_const (s.shell.card : ℂ)).const_mul C
  rw [div_self hc, mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have he : siegelThetaVec (n := Fin 1) hEven (Siegel.itPt t) (fun _ ↦ b) =
      siegelThetaShift (n := Fin 1) L (fun _ ↦ (w : E)) (Siegel.itPt t) := by
    simp only [siegelThetaVec, hb]
    exact siegelThetaCosetTuple_mk L (fun _ : Fin 1 ↦ w) _
  have hsplit :
      siegelThetaVec hEven (Siegel.pinch Z t).1 (Sum.elim a (fun _ ↦ b)) =
        C * siegelThetaVec (n := Fin 1) hEven (Siegel.itPt (max t 1)) (fun _ ↦ b) :=
    siegelThetaVec_fromBlocks hEven Z.2.2
      (Siegel.isSiegel_itPt (lt_of_lt_of_le one_pos (le_max_right t 1))).2 a (fun _ ↦ b)
  rw [hsplit, max_eq_left ht, he]
  ring

/-- The same shell and normalization work over every parent genus. -/
theorem normalized_tower (hEven : ZLattice.IsEven L) (b : latticeModule hEven) :
    ∃ s : MinimumShell L ((Quotient.out ((latticeEquiv hEven).symm b) : ZLattice.dual L) : E),
      ∀ (g : ℕ) (Z : Siegel.SiegelUpperHalfSpace (Siegel.tower g))
        (a : Siegel.tower g → latticeModule hEven),
      Tendsto
        (fun t : ℝ ↦ (Real.exp (2 * π * s.m * t) : ℂ) / s.shell.card *
          siegelThetaTower hEven (g + 1) (Siegel.pinch Z t) (Sum.elim a (fun _ ↦ b)))
        atTop (𝓝 (siegelThetaTower hEven g Z a)) := by
  obtain ⟨s⟩ := minimumShell_exists L
    ((Quotient.out ((latticeEquiv hEven).symm b) : ZLattice.dual L) : E)
  exact ⟨s, fun _ Z a ↦ normalized_pinch hEven Z a b (Submodule.Quotient.mk_out _).symm s⟩

/-- A nonzero parent value has simultaneously nonzero children on this
block diagonal for all sufficiently large t, even at nonzero last cosets. -/
theorem eventually_ne_zero_children (hEven : ZLattice.IsEven L) (g : ℕ)
    (Z : Siegel.SiegelUpperHalfSpace (Siegel.tower g))
    (a : Siegel.tower g → latticeModule hEven)
    (ha : siegelThetaTower hEven g Z a ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ b : latticeModule hEven,
      siegelThetaTower hEven (g + 1) (Siegel.pinch Z t) (Sum.elim a (fun _ ↦ b)) ≠ 0 := by
  rw [eventually_all]
  intro b
  obtain ⟨s,hs⟩ := normalized_tower hEven b
  filter_upwards [(hs g Z a).eventually_ne ha] with t ht
  exact right_ne_zero_of_mul ht

/-- At each genus there is a single point at which all the coset
components are nonzero. No linear independence is asserted. -/
theorem tower_simultaneous_ne_zero (hEven : ZLattice.IsEven L) (g : ℕ) :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Siegel.tower g),
      ∀ a, siegelThetaTower hEven g Z a ≠ 0 := by
  induction g with
  | zero =>
    let Z : Siegel.SiegelUpperHalfSpace (Siegel.tower 0) :=
      ⟨_, Siegel.isSiegel_I_smul_cx (n := Siegel.tower 0) PosDef.one⟩
    refine ⟨Z, fun a ↦ ?_⟩
    let : IsEmpty (Siegel.tower 0) := inferInstanceAs (IsEmpty (Fin 0))
    change siegelThetaVec hEven Z.1 a ≠ 0
    rw [siegelThetaVec_of_isEmpty]
    exact one_ne_zero
  | succ g ih =>
    obtain ⟨Z,hZ⟩ := ih
    have h : ∀ᶠ t : ℝ in atTop, ∀ (a : Siegel.tower g → latticeModule hEven)
        (b : latticeModule hEven),
        siegelThetaTower hEven (g + 1) (Siegel.pinch Z t) (Sum.elim a (fun _ ↦ b)) ≠ 0 :=
      eventually_all.mpr fun a ↦ eventually_ne_zero_children hEven g Z a (hZ a)
    obtain ⟨t,ht⟩ := h.exists
    refine ⟨Siegel.pinch Z t, ?_⟩
    intro a
    have he : a = Sum.elim (fun i ↦ a (Sum.inl i)) (fun _ : Fin 1 ↦ a (Sum.inr 0)) := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => rw [Subsingleton.elim j 0]; rfl
    rw [he]
    exact ht _ _

end TauTrack.Corners.InertTwists
