/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormDescent
import TauTrack.Corners.InertTwists.NormPrecision

/-!
# Successive trace classes after vanishing

One shift costs one additional trace, with no division by the class
number. At offset j+1 the binomial indices needed are at most j+2.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve
open TauCeti.ContCohomology

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N d b j : ℕ}
    (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)

namespace SecondTrace

/-- The input norm coefficient already includes one transversal. -/
def sweep (j : ℕ) (x : A s) : A s := (orbit (H.R s))^[j] x

theorem sweep_succ (j : ℕ) (x : A s) :
    sweep H s (j+1) x = orbit (H.R s) (sweep H s j x) :=
  Function.iterate_succ_apply' _ _ _

def stage (j : ℕ) := sweep H s j (normPoint H s (s.card+j))

theorem stage_zero : stage H s 0 = normPoint H s s.card := rfl

theorem stage_one : stage H s 1 = twice H s := rfl

theorem shift_sweep {x y : A s} {g : Γ s}
    (h : x - g⁻¹ • x - y ∈ nsmulRange (p^d)) (j : ℕ) :
    sweep H s j x - g⁻¹ • sweep H s j x - sweep H s j y ∈ nsmulRange (p^d) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [sweep_succ,sweep_succ,orbit,orbit,Finset.smul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply AddSubgroup.sum_mem
    intro a _
    rw [smul_comm g⁻¹,← smul_sub,← smul_sub]
    exact smul_mem_nsmulRange a ih

/-- The preceding stage is exactly the obstruction before the last trace. -/
theorem stage_iff (hp : p.Prime) (hd : d+b ≤ N) (hj : j+2 < p^(b+1)) (hs : s.Nonempty) :
    let x := sweep H s j (normPoint H s (s.card+j+1))
    (∀ g ∈ conductor H s, g • x - x ∈ nsmulRange (p^d)) ↔
      stage H s j ∈ nsmulRange (p^d) := by
  intro x
  have test (i) (hi : i ∈ s) :
      H.σ s i • x - x ∈ nsmulRange (p^d) ↔ stage H s j ∈ nsmulRange (p^d) := by
    have hc := Finset.card_erase_add_one hi
    have he := shift_sweep H s (normPoint_precision H s hp hd hi (k := s.card+j) (by omega)) j
    rw [stage,← range_lower le_rfl he]
    constructor
    · intro h
      have v := smul_mem_nsmulRange (H.σ s i)⁻¹ h
      rwa [smul_sub,inv_smul_smul] at v
    · intro h
      have v := smul_mem_nsmulRange (H.σ s i) h
      rwa [smul_sub,smul_inv_smul] at v
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hs
    exact (test i hi).mp (h _ (Subgroup.subset_closure ⟨i,hi,rfl⟩))
  · intro h
    apply forall_mem_closure_smul_sub_mem
    rintro _ ⟨i,hi,rfl⟩
    exact (test i hi).mpr h

variable (hp : p.Prime) (hd : d+b ≤ N) (hj : j+2 < p^(b+1)) (hs : s.Nonempty)
    (h : stage H s j ∈ nsmulRange (p^d))

include hp hd hj hs h in
theorem stage_fixed (g : Γ s) :
    g • stage H s (j+1) - stage H s (j+1) ∈ nsmulRange (p^d) := by
  rw [stage,sweep_succ]
  exact smul_sum_sub_sum_mem (H.isTransversal s) ((stage_iff H s hp hd hj hs).mpr h) g

variable [E.IsElliptic] (hA : ∀ a : A s, p^d • a = 0 → a = 0)
    (hu : IsUnit ((p^d : ℕ) : F))

def afterZero : H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p^d)) :=
  ((H.level s).descentDatum hA (stage_fixed H s hp hd hj hs h)).kappa hu

theorem afterZero_zero :
    afterZero H s hp hd hj hs h hA hu = 0 ↔ stage H s (j+1) ∈ nsmulRange (p^d) :=
  datum_zero H s hu _

/-- At three, vanishing of the secondary class itself suffices when
one additional digit was available. No assumption on the quotient order. -/
def third_at_three (hs' : s.Nonempty) (h3 : p = 3) (extra : d+1 ≤ N)
    (lead : normPoint H s s.card ∈ nsmulRange (p^d))
    (zero : secondary H s hp (by rw [h3]; decide) (Nat.le_of_succ_le extra) lead hA hu = 0) :
    H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p^d)) := by
  have prev : stage H s 1 ∈ nsmulRange (p^d) :=
    (secondary_zero H s hp (by rw [h3]; decide) (Nat.le_of_succ_le extra) lead hA hu).mp zero
  exact afterZero H s hp extra (j := 1) (by norm_num [h3]) hs' prev hA hu

theorem third_at_three_zero (hs' : s.Nonempty) (h3 : p = 3) (extra : d+1 ≤ N)
    (lead : normPoint H s s.card ∈ nsmulRange (p^d))
    (zero : secondary H s hp (by rw [h3]; decide) (Nat.le_of_succ_le extra) lead hA hu = 0) :
    third_at_three H s hp hA hu hs' h3 extra lead zero = 0 ↔
      stage H s 2 ∈ nsmulRange (p^d) := by
  unfold third_at_three
  exact afterZero_zero H s hp extra _ _ _ hA hu

end SecondTrace
end TauTrack.Corners.InertTwists
