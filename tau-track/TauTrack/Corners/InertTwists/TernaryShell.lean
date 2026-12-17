/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Braiding.SiegelMetaplecticTower

/-!
# Two nonzero branches of the A₂ theta tower

Work in the sum-zero plane with the coordinates multiplied by three.
The plus coset consists of triples congruent to −1 in each coordinate.
The minus coset is its negative. In these coordinates the true Gram
entries are obtained by dividing the dot products by nine.

We count the entire fibre of a rank-one Gram matrix in every nonempty
degree, and keep the off-diagonal variable on the genus-two minimum shell.
-/

namespace TauTrack.Corners.InertTwists
namespace TernaryShell

abbrev Triple := Fin 3 → ℤ

def plus (x : Triple) : Prop := (∑ j, x j) = 0 ∧ ∀ j, x j % 3 = 2

def vertex (i : Fin 3) : Triple := fun j => if i = j then 2 else -1

def dot (x y : Triple) : ℤ := ∑ j, x j * y j

theorem plus_vertex (i : Fin 3) : plus (vertex i) := by
  constructor
  · fin_cases i <;> simp [Fin.sum_univ_succ, vertex]
  · intro j
    unfold vertex
    split <;> decide

theorem dot_vertex (i j : Fin 3) : dot (vertex i) (vertex j) = if i = j then 6 else -3 := by
  fin_cases i <;> fin_cases j <;> decide

theorem vertex_injective : Function.Injective vertex := by
  intro i j he
  by_contra h
  have hd := dot_vertex i j
  rw [ite_eq_right h, he, dot_vertex, ite_eq_left rfl] at hd
  contradiction

theorem minimum (x : Triple) (hx : plus x) :
    dot x x ≤ 6 ↔ ∃ i, x = vertex i := by
  constructor
  · intro h
    obtain ⟨hs,hr⟩ := hx
    simp [dot, Fin.sum_univ_succ] at h hs
    have hb (j : Fin 3) : x j = -1 ∨ x j = 2 := by
      have hj : x j * x j ≤ 6 := by
        fin_cases j <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hl : -2 ≤ x j := by nlinarith
      have hu : x j ≤ 2 := by nlinarith
      have := hr j
      omega
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    by_cases hz : x 0 = 2
    · refine ⟨0, ?_⟩
      funext j
      fin_cases j <;> simp [vertex] <;> omega
    by_cases ho : x 1 = 2
    · refine ⟨1, ?_⟩
      funext j
      fin_cases j <;> simp [vertex] <;> omega
    · refine ⟨2, ?_⟩
      funext j
      fin_cases j <;> simp [vertex] <;> omega
  · rintro ⟨i,rfl⟩
    simp [dot_vertex]

/-- The scaled plus coset is exactly 3 A₂ translated by (2,−1,−1). -/
theorem plus_iff (x : Triple) : plus x ↔
    ∃ y : Triple, (∑ j, y j) = 0 ∧ ∀ j, x j = vertex 0 j + 3 * y j := by
  constructor
  · rintro ⟨hs,hr⟩
    have hv (j : Fin 3) : 3 ∣ x j - vertex 0 j := by
      have := hr j
      have := (plus_vertex 0).2 j
      omega
    choose y hy using hv
    refine ⟨y, ?_, fun j => by linarith [hy j]⟩
    have hs' := (plus_vertex 0).1
    simp only [Fin.sum_univ_three] at hs hs' ⊢
    linarith [hy 0, hy 1, hy 2]
  · rintro ⟨y,hs,he⟩
    constructor
    · simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hs, (plus_vertex 0).1]
      simp
    · intro j
      rw [he]
      have := (plus_vertex 0).2 j
      omega

def sign (s : Bool) : ℤ := if s then 1 else -1

variable {ι : Type*}

/-- Scaled by 9 relative to the Gram of the unscaled coset. -/
def gram (t : ι → Bool) (x : ι → Triple) (i j : ι) : ℤ :=
  sign (t i) * sign (t j) * dot (x i) (x j)

def target (s : ι → Bool) (i j : ι) : ℤ := sign (s i) * sign (s j) * 6

def fibre (t : ι → Bool) (M : ι → ι → ℤ) : Set (ι → Triple) :=
  {x | (∀ i, plus (x i)) ∧ gram t x = M}

/-- Every Gram coefficient is finite in finite degree. -/
theorem fibre_finite [Finite ι] (t : ι → Bool) (M : ι → ι → ℤ) :
    (fibre t M).Finite := by
  refine (Set.Finite.pi fun i : ι =>
    Set.Finite.pi fun _ : Fin 3 => Set.finite_Icc (-(M i i)) (M i i)).subset ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i j
  have he := congrFun (congrFun hx.2 i) i
  have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> decide
  rw [gram,hs,one_mul] at he
  have hj : x i j * x i j ≤ M i i := by
    rw [← he]
    exact Finset.single_le_sum (f := fun a => x i a * x i a)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h1 := Int.le_self_sq (x i j)
  have h2 := Int.le_self_sq (-(x i j))
  rw [neg_sq] at h2
  constructor <;> linarith

theorem fibre_iff [Nonempty ι] (s t : ι → Bool) (x : ι → Triple) :
    x ∈ fibre t (target s) ↔
      (t = s ∨ t = fun i => !(s i)) ∧ ∃ k, x = fun _ => vertex k := by
  constructor
  · rintro ⟨hx,hg⟩
    have he (i j : ι) := congrFun (congrFun hg i) j
    have hm (i : ι) : ∃ k, x i = vertex k := by
      apply (minimum (x i) (hx i)).mp
      have h := he i i
      unfold gram target at h
      have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> decide
      rw [hs,hs,one_mul,one_mul] at h
      exact h.le
    choose k hk using hm
    obtain ⟨a⟩ := ‹Nonempty ι›
    have hc (i : ι) : k i = k a ∧ (t i = s i ↔ t a = s a) := by
      have h := he i a
      rw [gram, target, hk i, hk a, dot_vertex] at h
      revert h
      cases t i <;> cases t a <;> cases s i <;> cases s a <;> split <;> simp_all [sign]
    refine ⟨?_,k a, funext fun i => (hk i).trans (congrArg vertex (hc i).1)⟩
    by_cases ha : t a = s a
    · exact .inl (funext fun i => (hc i).2.mpr ha)
    · right
      funext i
      have h := mt (hc i).2.mp ha
      cases ht : t i <;> cases hs : s i <;> simp_all
  · rintro ⟨rfl|rfl,k,rfl⟩
    · refine ⟨fun i => plus_vertex k, ?_⟩
      funext i j
      simp [gram,target,dot_vertex]
    · refine ⟨fun i => plus_vertex k, ?_⟩
      funext i j
      simp only [gram, target]
      cases s i <;> cases s j <;> simp [sign,dot_vertex]

noncomputable def coeff (t : ι → Bool) (M : ι → ι → ℤ) : ℂ := (fibre t M).ncard

open scoped Classical in
theorem coeff_target [Nonempty ι] (s t : ι → Bool) :
    coeff t (target s) = if (t = s ∨ t = fun i => !(s i)) then 3 else 0 := by
  unfold coeff
  split
  next h =>
    have hf : fibre t (target s) = Set.range (fun k : Fin 3 => fun _ : ι => vertex k) := by
      ext x
      rw [fibre_iff, and_iff_right h]
      simp [Set.mem_range,eq_comm]
    have hi : Function.Injective (fun k : Fin 3 => fun _ : ι => vertex k) := by
      obtain ⟨a⟩ := ‹Nonempty ι›
      exact fun _ _ he => vertex_injective (congrFun he a)
    rw [hf, Set.ncard_range_of_injective hi]
    simp
  next h =>
    have hf : fibre t (target s) = ∅ := by
      ext x
      simp [fibre_iff,h]
    simp [hf]

theorem coeff_neg (s : ι → Bool) :
    coeff (fun i => !(s i)) = coeff s := by
  have hg (x : ι → Triple) : gram (fun i => !(s i)) x = gram s x := by
    funext i j
    simp only [gram]
    cases s i <;> cases s j <;> simp [sign]
  funext M
  simp [coeff, fibre, hg]

theorem coeff_eq_iff [Nonempty ι] (s t : ι → Bool) :
    coeff t = coeff s ↔ t = s ∨ t = fun i => !(s i) := by
  classical
  constructor
  · intro h
    by_contra hn
    have he := congrFun h (target s)
    rw [coeff_target, coeff_target, ite_eq_right hn, ite_eq_left (.inl rfl)] at he
    norm_num at he
  · rintro (rfl | rfl)
    · rfl
    · exact coeff_neg s

/-- Fixing the first sign selects one word from each global sign pair. -/
def pinned (s : ι → Bool) : Option ι → Bool
  | none => true
  | some i => s i

open scoped Classical in
theorem coeff_pinned (s t : ι → Bool) :
    coeff (pinned t) (target (pinned s)) = if t = s then 3 else 0 := by
  have hn : pinned t ≠ fun i => !(pinned s i) := by
    intro h
    have ha : true = false := congrFun h none
    contradiction
  have hi : Function.Injective (pinned (ι := ι)) := fun _ _ he =>
    funext fun i => congrFun he (some i)
  simp [coeff_target, hn, hi.eq_iff]

/-- In degree g+1 these are the 2^g independent coefficient vectors.
This is an algebraic assertion before passage to analytic theta functions. -/
theorem independent :
    LinearIndependent ℂ (fun s : ι → Bool => coeff (pinned s)) := by
  classical
  rw [linearIndependent_iff']
  intro S g hg s hs
  have he := congrFun hg (target (pinned s))
  simpa [Finset.sum_apply, coeff_pinned, hs] using he

/-- The genus-two minimum-shell coefficient with u = exp(2πiz/3). -/
noncomputable def pairCoeff (s t : Bool) (u : ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    u ^ (sign s * sign t * dot (vertex i) (vertex j) / 3)

theorem pair_same (u : ℂ) : pairCoeff true true u = 3 * u^2 + 6 * u⁻¹ := by
  norm_num [pairCoeff, Fin.sum_univ_three, dot_vertex, sign, zpow_neg]
  ring

theorem pair_opposite (u : ℂ) : pairCoeff true false u = 3 * (u⁻¹)^2 + 6 * u := by
  norm_num [pairCoeff, Fin.sum_univ_three, dot_vertex, sign, zpow_neg]
  ring

theorem pair_difference (u : ℂ) (hu : u ≠ 0) :
    pairCoeff true true u - pairCoeff true false u =
      3 * (u - 1)^3 * (u + 1) / u^2 := by
  rw [pair_same, pair_opposite]
  field_simp
  ring

/-- With c = 2πi/3 this is the difference of the first joint shell coefficients
as a function of the transverse entry z. -/
noncomputable def gap (c z : ℂ) : ℂ :=
  pairCoeff true true (Complex.exp (c * z)) - pairCoeff true false (Complex.exp (c * z))

theorem transverse_deriv (c : ℂ) (n : ℕ) :
    iteratedDeriv n (gap c) 0 = 3 * (1 - (-1)^n) * (2^n - 2) * c^n := by
  have he : gap c = fun z : ℂ =>
      (3 * Complex.exp ((2*c)*z) + 6 * Complex.exp ((-c)*z)) -
      (3 * Complex.exp ((-2*c)*z) + 6 * Complex.exp (c*z)) := by
    funext z
    rw [gap, pair_same, pair_opposite, neg_mul, neg_mul, neg_mul, mul_assoc,
      two_mul, Complex.exp_neg, Complex.exp_neg, Complex.exp_add]
    simp [sq]
  rw [he, iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul,
    mul_zero, Complex.exp_zero, mul_one, mul_pow]
  rw [show -c = (-1) * c by ring, show (-2:ℂ) = (-1) * 2 by ring, mul_pow, mul_pow]
  ring

theorem third_contact (c : ℂ) (hc : c ≠ 0) :
    (∀ n < 3, iteratedDeriv n (gap c) 0 = 0) ∧
    iteratedDeriv 3 (gap c) 0 = 36 * c^3 ∧ iteratedDeriv 3 (gap c) 0 ≠ 0 := by
  have hd : iteratedDeriv 3 (gap c) 0 = 36 * c^3 := by
    rw [transverse_deriv]
    ring
  refine ⟨?_, hd, hd.symm ▸ mul_ne_zero (by norm_num) (pow_ne_zero _ hc)⟩
  intro n hn
  rw [transverse_deriv]
  interval_cases n <;> norm_num

end TernaryShell
end TauTrack.Corners.InertTwists
