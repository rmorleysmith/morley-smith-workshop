/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormDescent

/-!
# What the secondary inertia correction remembers

After division at depth d, precision N leaves N−d digits in the
original level group. These measure the leading coefficient divided
by p^d, multiplied by the order of the transversal.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N d : ℕ}

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)

namespace SecondTrace
variable (hp : p.Prime) (odd : 2 < p)

include hp odd in
theorem translate {i : ι} (hi : i ∈ s) :
    H.σ s i • twice H s - twice H s - (H.R s).card • normPoint H s s.card ∈
      nsmulRange (p^N) := by
  let a := (-1 : ℤ)^s.card • H.derivativePoint s
  have h : H.σ s i • next H s - next H s - H.σ s i • a ∈ nsmulRange (p^N) := by
    have e := smul_mem_nsmulRange (H.σ s i) (normPoint_difference H s hp odd hi)
    rwa [smul_sub,smul_sub,smul_inv_smul] at e
  rw [twice,orbit,Finset.smul_sum,← Finset.sum_const,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro g _
  have hv : (g * H.σ s i) • a - a ∈ nsmulRange (p^N) := by
    unfold a
    rw [smul_comm,← smul_sub]
    exact (nsmulRange (p^N)).zsmul_mem (H.smul_derivativePoint_sub_mem s _) _
  have ha := smul_mem_nsmulRange g h
  rw [smul_sub,smul_sub,smul_comm g (H.σ s i),← mul_smul g (H.σ s i)] at ha
  have lead : normPoint H s s.card - a ∈ nsmulRange (p^N) := normPoint_leading H s
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using sub_mem (add_mem ha hv) lead

/-- No cancellation of the class number, even when p divides it. -/
theorem correction (hd : d ≤ N) (h : normPoint H s s.card ∈ nsmulRange (p^d))
    (hA : ∀ a : A s, p^d • a = 0 → a = 0) (u : A s)
    (hu : p^d • u = normPoint H s s.card) {i : ι} (hi : i ∈ s)
    (g : AbsoluteGaloisGroup F) (hg : (H.level s).res g = H.σ s i) :
    ∃ Q : A s, (H.level s).incl Q = (datum H s hp odd hd h hA).Q g ∧
      Q - (H.R s).card • u ∈ nsmulRange (p^(N-d)) := by
  let D := datum H s hp odd hd h hA
  obtain ⟨Q,hQ⟩ := (H.level s).exists_incl_eq _ (D.smul_Q g)
  refine ⟨Q,hQ,?_⟩
  have eq := D.nsmul_Q g
  rw [← hQ,← map_nsmul,← (H.level s).incl_smul,← map_sub,hg] at eq
  have v := (H.level s).incl_injective eq
  obtain ⟨w,hw⟩ := translate H s hp odd hi
  refine ⟨w,sub_eq_zero.mp (hA _ ?_)⟩
  rw [nsmulAddMonoidHom_apply,smul_sub,smul_sub,← mul_smul,← pow_add,
    Nat.add_sub_of_le hd,v,smul_comm (p^d) (H.R s).card,hu]
  exact sub_eq_zero.mpr hw

end SecondTrace
end TauTrack.Corners.InertTwists
