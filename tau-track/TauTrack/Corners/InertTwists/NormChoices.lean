/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormIterate

/-!
# Every trace may use its own transversal

If all preceding stages vanished, replacing any one transversal acts
on a conductor-invariant residue. The argument treats all slots equally.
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
variable {B V : Type*} [CommGroup B] [AddCommGroup V] [DistribMulAction B V]

def passes : List (Finset B) → V → V
  | [], x => x
  | U :: T, x => orbit U (passes T x)

private theorem move (U : Finset B) (T : List (Finset B)) (x : V) :
    passes T (orbit U x) = orbit U (passes T x) := by
  induction T with
  | nil => rfl
  | cons R T ih => rw [passes,passes,ih,commute]

private theorem change_all {G : Subgroup B} {R : Finset B} (hr : Reps G R)
    {x : V} {M : ℕ} (T : List (Finset B)) (ht : ∀ U ∈ T, Reps G U)
    (fix : ∀ L : List (Finset B), L.length + 1 = T.length →
      (∀ U ∈ L, Reps G U) → ∀ g ∈ G, g • passes L x - passes L x ∈ nsmulRange M) :
    passes T x - (orbit R)^[T.length] x ∈ nsmulRange M := by
  induction T generalizing x with
  | nil => simp [passes]
  | cons U T ih =>
    have h₁ := replace (ht U (by simp)) hr
      (fix T rfl (fun _ h => ht _ (List.mem_cons_of_mem _ h)))
    have h₂ := ih (x := orbit R x) (fun _ h => ht _ (List.mem_cons_of_mem _ h)) (by
      intro L hl hg g h
      rw [move]
      exact fix (R :: L) (by simp [hl]) (by
        intro t ht'
        rcases List.mem_cons.mp ht' with rfl|ht'
        · exact hr
        · exact hg _ ht') _ h)
    rw [move] at h₂
    rw [passes,List.length_cons,Function.iterate_succ_apply]
    simpa only [sub_add_sub_cancel] using add_mem h₁ h₂

local notation "ok" => Reps (conductor H s)

private theorem pass_shift (hp : p.Prime) (hd : d+b ≤ N) (hj : j+2 < p^(b+1))
    {i : ι} (hi : i ∈ s) (T : List (Finset (Γ s))) (ht : ∀ U ∈ T, ok U) (pos : 0 < T.length) :
    let x := passes T (raw H s (s.card+j+1))
    x - (H.σ s i)⁻¹ • x - passes T (raw H s (s.card+j)) ∈ nsmulRange (p^d) := by
  dsimp only
  induction T with
  | nil => simp at pos
  | cons U T ih =>
    by_cases hz : T = []
    · subst T
      have hu := ht U (by simp)
      have e := normPoint_precision (changeReps H s hu) s hp hd hi (k := s.card+j)
        (by have := Finset.card_erase_add_one hi; omega)
      simp only [normPoint,readOperator,changeReps] at e
      exact e
    have h := ih (fun _ h => ht _ (List.mem_cons_of_mem _ h)) (List.length_pos_iff.mpr hz)
    rw [passes,passes,orbit,orbit,Finset.smul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply AddSubgroup.sum_mem
    intro a _
    rw [smul_comm (H.σ s i)⁻¹,← smul_sub,← smul_sub]
    exact smul_mem_nsmulRange a h

theorem stage_independent (hp : p.Prime) (hd : d+b ≤ N) (hj : j+1 < p^(b+1))
    (prev : ∀ k < j, stage H s k ∈ nsmulRange (p^d))
    (T : List (Finset (Γ s))) (len : T.length = j+1) (ht : ∀ U ∈ T, ok U) :
    passes T (raw H s (s.card+j)) - stage H s j ∈ nsmulRange (p^d) := by
  have hr : ok (H.R s) := H.isTransversal s
  induction j generalizing T with
  | zero =>
    obtain ⟨U,rfl⟩ := List.length_eq_one_iff.mp len
    have hu := ht U (by simp)
    have eh := normPoint_leading (changeReps H s hu) s
    have hh := normPoint_leading H s
    have e : (changeReps H s hu).derivativePoint s - H.derivativePoint s ∈ nsmulRange (p^N) := by
      simp only [HeegnerSystem.derivativePoint,changeReps]
      exact replace hu hr (H.smul_derivative_sub_mem s)
    have v := (nsmulRange (p^N)).zsmul_mem e ((-1:ℤ)^s.card)
    rw [smul_sub] at v
    have w := add_mem (add_mem eh v) (neg_mem hh)
    rw [sub_add_sub_cancel,neg_sub,sub_add_sub_cancel] at w
    have w' := (range_lower (d := d) (by omega) (by rw [sub_zero]; exact w :
      normPoint (changeReps H s hu) s s.card - normPoint H s s.card - 0 ∈ nsmulRange (p^N))).mpr
      (zero_mem _)
    simp only [normPoint,readOperator,changeReps] at w'
    exact w'
  | succ j ih =>
    have e := change_all (x := raw H s (s.card+(j+1))) (M := p^d) hr T ht (by
      intro L hl hg
      have hv := ih (by omega) (fun k hk => prev k (by omega)) L (by omega) hg
      have hz := (range_lower le_rfl hv).mpr (prev j (by omega))
      apply forall_mem_closure_smul_sub_mem
      rintro _ ⟨i,hi,rfl⟩
      have he := pass_shift H s hp hd hj hi L hg (by omega)
      have v := smul_mem_nsmulRange (H.σ s i) ((range_lower le_rfl he).mpr hz)
      rwa [smul_sub,smul_inv_smul] at v)
    rw [len,Function.iterate_succ_apply] at e
    exact e

/-- Any list of j+2 representatives gives the same descended class. -/
theorem afterZero_independent [E.IsElliptic] (hp : p.Prime) (hd : d+b ≤ N)
    (hj : j+2 < p^(b+1)) (hs : s.Nonempty)
    (prev : ∀ k < j+1, stage H s k ∈ nsmulRange (p^d))
    (hA : ∀ a : A s, p^d • a = 0 → a = 0) (hu : IsUnit ((p^d : ℕ) : F))
    (T : List (Finset (Γ s))) (len : T.length = j+2) (ht : ∀ U ∈ T, ok U) :
    let x := passes T (raw H s (s.card+(j+1)))
    ∃ D : DescentDatum (H.level s).N (p^d) ((H.level s).incl x),
      D.kappa hu = afterZero H s hp hd hj hs (prev j (by omega)) hA hu := by
  intro x
  have he := stage_independent H s hp hd hj prev T len ht
  have h₀ := stage_fixed H s hp hd hj hs (prev j (by omega))
  have hx (g : Γ s) : g • x - x ∈ nsmulRange (p^d) := by
    have h₁ := smul_mem_nsmulRange g he
    rw [smul_sub] at h₁
    have h₂ := add_mem (add_mem h₁ (h₀ g)) (neg_mem he)
    rwa [sub_add_sub_cancel,neg_sub,sub_add_sub_cancel] at h₂
  let D := (H.level s).descentDatum hA hx
  refine ⟨D,?_⟩
  have e := class_congr H s hu ((H.level s).descentDatum hA h₀) D 1
    (by rw [one_smul]; exact he)
  rwa [one_smul] at e

end SecondTrace
end TauTrack.Corners.InertTwists
