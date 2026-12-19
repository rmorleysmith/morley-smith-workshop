/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormMixedPoint

/-!
# The next coefficient and the class group quotient

A vanishing leading coefficient makes the next one invariant under
the conductor subgroup. Trace it once more over the quotient to obtain
a point invariant under the full Galois group. Both choices of coset
representatives can then be changed independently.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N d : ℕ}


namespace SecondTrace
variable {B V : Type*} [CommGroup B] [AddCommGroup V] [DistribMulAction B V]

def orbit (U : Finset B) (x : V) := ∑ g ∈ U, g • x

def Reps (G : Subgroup B) (U : Finset B) : Prop :=
  ∀ g : B, ∃! r, r ∈ U ∧ r⁻¹ * g ∈ G

theorem commute (U T : Finset B) (x : V) : orbit U (orbit T x) = orbit T (orbit U x) := by
  simp only [orbit,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem replace {G : Subgroup B} {U T : Finset B} (hu : Reps G U) (ht : Reps G T)
    {M : ℕ} {x : V} (hx : ∀ g ∈ G, g • x - x ∈ nsmulRange M) :
    orbit U x - orbit T x ∈ nsmulRange M := by
  classical
  unfold Reps at hu ht
  choose f hf uf using hu
  choose g hg ug using ht
  have hgu (u) (h : u ∈ U) : f (g u) = u := by
    apply Eq.symm
    apply uf
    exact ⟨h,by simpa using G.inv_mem (hg u).2⟩
  have hft (t) (h : t ∈ T) : g (f t) = t := by
    apply Eq.symm
    apply ug
    exact ⟨h,by simpa using G.inv_mem (hf t).2⟩
  have eq : orbit U x = ∑ t ∈ T, f t • x := by
    symm
    exact Finset.sum_nbij' f g (fun t _ => (hf t).1) (fun u _ => (hg u).1)
      hft hgu (fun _ _ => rfl)
  rw [eq,orbit,← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro t _
  have h := smul_mem_nsmulRange (f t) (hx _ (hf t).2)
  rw [smul_sub,smul_smul,mul_inv_cancel_left] at h
  simpa only [neg_sub] using neg_mem h

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)

def conductor := Subgroup.closure (H.σ s '' (s : Set ι))

def next := normPoint H s (s.card+1)

def twice := orbit (H.R s) (next H s)

theorem invariant_iff (hp : p.Prime) (odd : 2 < p) (hd : d ≤ N) (hs : s.Nonempty) :
    (∀ g ∈ conductor H s, g • next H s - next H s ∈ nsmulRange (p^d)) ↔
      normPoint H s s.card ∈ nsmulRange (p^d) := by
  have test (i) (hi : i ∈ s) :
      H.σ s i • next H s - next H s ∈ nsmulRange (p^d) ↔
        normPoint H s s.card ∈ nsmulRange (p^d) := by
    have hc := Finset.card_erase_add_one hi
    rw [← range_lower hd (normPoint_step H s hp hi (k := s.card) (by omega))]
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


/-- Change just the transversal at this level. -/
def changeReps {U : Finset (Γ s)} (hu : Reps (conductor H s) U) :
    HeegnerSystem E (p^N) ι Γ A := { H with
  R := fun t => if e : s = t then e ▸ U else H.R t
  isTransversal := by
    intro t
    by_cases e : s = t
    · subst t
      simp only
      exact hu
    simp only [dite_eq_right e]
    exact H.isTransversal t }

def raw (k : ℕ) :=
  groupRingAct (Γ s) (A s) ((normProduct H s).coeff k) (H.y s)

theorem leading_reps {U : Finset (Γ s)} (hu : Reps (conductor H s) U) (hd : d ≤ N)
    (h : normPoint H s s.card ∈ nsmulRange (p^d)) :
    normPoint (changeReps H s hu) s s.card ∈ nsmulRange (p^d) := by
  have hx := (range_lower hd (normPoint_leading H s)).mp h
  rw [range_signed] at hx
  rw [range_lower hd (normPoint_leading _ _),range_signed]
  have hy : (changeReps H s hu).derivativePoint s - H.derivativePoint s ∈ nsmulRange (p^N) := by
    simp only [HeegnerSystem.derivativePoint, changeReps]
    exact replace hu (H.isTransversal s) (H.smul_derivative_sub_mem s)
  exact (range_lower hd hy).mpr hx

theorem independent (hp : p.Prime) (odd : 2 < p) (hd : d ≤ N) (hs : s.Nonempty)
    (h : normPoint H s s.card ∈ nsmulRange (p^d))
    {U T : Finset (Γ s)} (hu : Reps (conductor H s) U) (ht : Reps (conductor H s) T) :
    orbit T (orbit U (raw H s (s.card+1))) - twice H s ∈ nsmulRange (p^d) := by
  have h₀ := (invariant_iff H s hp odd hd hs).mpr h
  have h₁ : ∀ g ∈ conductor H s, g • orbit U (raw H s (s.card+1)) -
      orbit U (raw H s (s.card+1)) ∈ nsmulRange (p^d) := by
    have hi := (invariant_iff (changeReps H s hu) s hp odd hd hs).mpr (leading_reps H s hu hd h)
    have eq : next (changeReps H s hu) s = orbit U (raw H s (s.card+1)) := by
      change orbit ((changeReps H s hu).R s) _ = _
      simp only [changeReps]
      rfl
    rw [eq] at hi
    exact hi
  have hrs : Reps (conductor H s) (H.R s) := H.isTransversal s
  have a := replace ht hrs h₁
  rw [commute (H.R s) U] at a
  have b := replace hu hrs h₀
  change orbit U (orbit (H.R s) (raw H s (s.card+1))) - twice H s ∈ _ at b
  simpa only [sub_add_sub_cancel] using add_mem a b

theorem invariant (hp : p.Prime) (odd : 2 < p) (hd : d ≤ N)
    (h : normPoint H s s.card ∈ nsmulRange (p^d)) (g : Γ s) :
    g • twice H s - twice H s ∈ nsmulRange (p^d) := by
  apply smul_sum_sub_sum_mem (H.isTransversal s)
  rcases s.eq_empty_or_nonempty with hs|hs
  · subst s
    rw [HeegnerSystem.closure_empty_eq]
    intro a ha
    rw [Subgroup.mem_bot.mp ha,one_smul,sub_self]
    exact zero_mem _
  exact (invariant_iff H s hp odd hd hs).mpr h

end SecondTrace
end TauTrack.Corners.InertTwists
