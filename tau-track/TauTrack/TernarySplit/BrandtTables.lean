module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

/-!
# Coefficient lists for kernel checks

Theta tables are lists of representation numbers `[r(0), r(2), r(4), …]`. A linear relation between
theta series is checked to Sturm's bound in one comparison of lists, instead of one sum per
coefficient:

* `addL`: entrywise sum of two lists (padded with zeros), `getD_addL`;
* `combL s f = Σ_{(k, a) ∈ s} a · f k`, `getD_combL`: its `m`-th entry is
  `Σ_{(k, a) ∈ s} a · (f k)_m`;
* `sparse s k = Σ_{(k', a) ∈ s} [k' = k] a`, the dense row of a sparse list, and `sum_sparse_mul`:
  `Σ_k sparse s k · x_k = Σ_{(k, a) ∈ s} a · x_k`.

A row of a Brandt matrix has few nonzero entries (`deg = σ₁(m)`), so a sparse row makes each check
of `B(m₀) Θ = Θ B(m₀)` a combination of a handful of lists.
-/

@[expose] public section

namespace TauTrack.TernarySplit.BrandtTables

/-- Entrywise sum of two lists, padded with zeros. -/
def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: addL l l'

theorem getD_addL : ∀ (l l' : List ℕ) (m : ℕ), (addL l l').getD m 0 = l.getD m 0 + l'.getD m 0
  | [], l, m => by simp [addL]
  | a :: l, [], m => by simp [addL]
  | a :: l, b :: l', 0 => by simp [addL]
  | a :: l, b :: l', m + 1 => by
    simp only [addL, List.getD_cons_succ]
    exact getD_addL l l' m

/-- `Σ_{(k, a) ∈ s} a · f k`, entrywise. -/
def combL {α : Type*} (s : List (α × ℕ)) (f : α → List ℕ) : List ℕ :=
  s.foldr (fun p acc ↦ addL ((f p.1).map (p.2 * ·)) acc) []

theorem getD_combL {α : Type*} (s : List (α × ℕ)) (f : α → List ℕ) (m : ℕ) :
    (combL s f).getD m 0 = (s.map fun p ↦ p.2 * (f p.1).getD m 0).sum := by
  induction s with
  | nil => simp [combL]
  | cons p s ih =>
    simp only [combL, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [getD_addL, ih, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getD_eq_getElem?_getD]
    cases (f p.1)[m]? <;> simp

/-- The dense row of a sparse list: `sparse s k = Σ_{(k', a) ∈ s} [k' = k] a`. -/
def sparse {α : Type*} [DecidableEq α] (s : List (α × ℕ)) (k : α) : ℕ :=
  (s.map fun p ↦ if p.1 = k then p.2 else 0).sum

/-- `Σ_k sparse s k · x_k = Σ_{(k, a) ∈ s} a · x_k`. -/
theorem sum_sparse_mul {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (s : List (α × ℕ)) (x : α → R) :
    ∑ k, (sparse s k : R) * x k = (s.map fun p ↦ (p.2 : R) * x p.1).sum := by
  induction s with
  | nil => simp [sparse]
  | cons p s ih =>
    simp only [sparse, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    simp [Finset.sum_ite_eq]

end TauTrack.TernarySplit.BrandtTables
