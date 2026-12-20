module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Abel

/-!
# Successive approximation for a cyclic action on a complete filtered group

Let `M` be an abelian group with an additive endomorphism `φ` such that `φ^n = 1`, and let
`F 0 ⊇ F 1 ⊇ …` be subgroups stable under `φ`, separated (`⋂ F k = 0`) and complete (every series
`∑ x k` with `x k ∈ F k` has a limit `s`, in the sense that `s - ∑ i < k, x i ∈ F k`). Suppose
that on every step an element of norm zero is of the form `φ y - y` up to the next step. Then every
element of `F 0` of norm zero is of the form `φ s - s`.

This is the cyclic case, in degree `-1`, of the cohomology of a complete filtered module
(Serre, *Local Fields*, Chapter IX, §3, Lemma 2).

## Main result

* `TauTrack.Unramified.exists_eq_sub_of_filtration`.
-/

@[expose] public section

namespace TauTrack.Unramified

open Finset

variable {M : Type*} [AddCommGroup M]

/-- The norm `1 + φ + … + φ^(n-1)` of an additive endomorphism. -/
def cyclicNorm (φ : M →+ M) (n : ℕ) (m : M) : M := ∑ i ∈ range n, (φ^[i]) m

theorem cyclicNorm_sub (φ : M →+ M) (n : ℕ) (a b : M) :
    cyclicNorm φ n (a - b) = cyclicNorm φ n a - cyclicNorm φ n b := by
  simp only [cyclicNorm, iterate_map_sub, sum_sub_distrib]

theorem cyclicNorm_zero (φ : M →+ M) (n : ℕ) : cyclicNorm φ n 0 = 0 := by
  simp [cyclicNorm, iterate_map_zero]

/-- The norm of `φ y - y` is `φ^n y - y`. -/
theorem cyclicNorm_map_sub_self (φ : M →+ M) (n : ℕ) (y : M) :
    cyclicNorm φ n (φ y - y) = (φ^[n]) y - y := by
  induction n with
  | zero => simp [cyclicNorm]
  | succ n ih =>
    rw [cyclicNorm, sum_range_succ, ← cyclicNorm, ih, iterate_map_sub,
      ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    abel

/-- **Successive approximation.** Let `φ` be an additive endomorphism of `M` with `φ^n = 1`, and
`F` a separated and complete family of `φ`-stable subgroups. If every element of `F k` of norm
zero is congruent to some `φ y - y` with `y ∈ F k` modulo `F (k + 1)`, then every element of
`F 0` of norm zero is `φ s - s` for some `s`. -/
theorem exists_eq_sub_of_filtration (φ : M →+ M) (n : ℕ) (hn : ∀ x, (φ^[n]) x = x)
    (F : ℕ → AddSubgroup M) (hφ : ∀ k, ∀ x ∈ F k, φ x ∈ F k)
    (hsep : ∀ x : M, (∀ k, x ∈ F k) → x = 0)
    (hcomplete : ∀ x : ℕ → M, (∀ k, x k ∈ F k) →
      ∃ s : M, ∀ k, s - ∑ i ∈ range k, x i ∈ F k)
    (hstep : ∀ k, ∀ m ∈ F k, cyclicNorm φ n m = 0 →
      ∃ y ∈ F k, m - (φ y - y) ∈ F (k + 1))
    {m : M} (hm : m ∈ F 0) (hN : cyclicNorm φ n m = 0) : ∃ s, m = φ s - s := by
  classical
  have step (k : ℕ) (m : M) : ∃ y : M, m ∈ F k → cyclicNorm φ n m = 0 →
      y ∈ F k ∧ m - (φ y - y) ∈ F (k + 1) := by
    by_cases h : m ∈ F k ∧ cyclicNorm φ n m = 0
    · obtain ⟨y, hy, hy'⟩ := hstep k m h.1 h.2
      exact ⟨y, fun _ _ => ⟨hy, hy'⟩⟩
    · exact ⟨0, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose Y hY using step
  let r : ℕ → M := fun k => Nat.rec m (fun k r => r - (φ (Y k r) - Y k r)) k
  have hr : ∀ k, r k ∈ F k ∧ cyclicNorm φ n (r k) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨hm, hN⟩
    | succ k ih =>
      refine ⟨(hY k (r k) ih.1 ih.2).2, ?_⟩
      change cyclicNorm φ n (r k - (φ (Y k (r k)) - Y k (r k))) = 0
      rw [cyclicNorm_sub, ih.2, cyclicNorm_map_sub_self, hn, sub_self, sub_zero]
  have hrsum : ∀ k, r k = m - (φ (∑ i ∈ range k, Y i (r i)) - ∑ i ∈ range k, Y i (r i)) := by
    intro k
    induction k with
    | zero => simp [r]
    | succ k ih =>
      change r k - (φ (Y k (r k)) - Y k (r k)) = _
      rw [sum_range_succ, map_add]
      set y := Y k (r k)
      rw [ih]
      abel
  obtain ⟨s, hs⟩ := hcomplete (fun k => Y k (r k)) fun k => (hY k (r k) (hr k).1 (hr k).2).1
  refine ⟨s, sub_eq_zero.1 (hsep _ fun k => ?_)⟩
  have h1 : m - (φ s - s) = r k - (φ (s - ∑ i ∈ range k, Y i (r i)) -
      (s - ∑ i ∈ range k, Y i (r i))) := by
    rw [hrsum k, map_sub]
    abel
  rw [h1]
  exact sub_mem (hr k).1 (sub_mem (hφ k _ (hs k)) (hs k))

end TauTrack.Unramified
