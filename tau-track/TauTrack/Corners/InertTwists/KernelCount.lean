/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SingletonExponent

/-!
# Counting two successive localization kernels

The classes need only vanish at earlier places. No choice of splitting
or complementary subgroup is used.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {G I : Type*} [AddCommGroup G] {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (f : ∀ i, G →+ V i)

def jointKernel (s : Finset I) : AddSubgroup G where
  carrier := {x | ∀ i ∈ s, f i x = 0}
  zero_mem' i _ := map_zero _
  add_mem' := fun {x y} hx hy i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
  neg_mem' := fun {x} hx i hi => by rw [map_neg, hx i hi, neg_zero]

variable [DecidableEq I]

theorem kernel_step {s : Finset I} {i : I} {d : ℕ} {x : G}
    (hx : ∀ j ∈ s, f j x = 0) (ho : d ∣ addOrderOf (f i x)) :
    d * Nat.card (jointKernel f (insert i s)) ∣ Nat.card (jointKernel f s) := by
  let g := (f i).comp (jointKernel f s).subtype
  have h : jointKernel f (insert i s) ≤ jointKernel f s :=
    fun _ hu j hj => hu j (Finset.mem_insert_of_mem hj)
  have he : g.ker = (jointKernel f (insert i s)).addSubgroupOf (jointKernel f s) := by
    ext u
    change f i u.val = 0 ↔ ∀ j ∈ insert i s, f j u.val = 0
    rw [Finset.forall_mem_insert]
    exact ⟨fun e => ⟨e,u.property⟩,And.left⟩
  have hr := addOrderOf_dvd_natCard (⟨f i x,⟨x,hx⟩,rfl⟩ : g.range)
  rw [← AddSubgroup.addOrderOf_coe] at hr
  rw [← AddSubgroup.card_ker_mul_card_range g, he,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv, mul_comm d]
  exact Nat.mul_dvd_mul_left _ (ho.trans hr)

theorem kernel_pair {s : Finset I} {i j : I} {d p : ℕ} {x y : G}
    (hx : ∀ t ∈ insert i s, f t x = 0) (hy : ∀ t ∈ s, f t y = 0)
    (ho : p^d ∣ addOrderOf (f j x)) (hp : p^d ∣ addOrderOf (f i y)) :
    p^(2*d) * Nat.card (jointKernel f (insert j (insert i s))) ∣ Nat.card (jointKernel f s) := by
  rw [two_mul, pow_add, mul_assoc]
  exact (Nat.mul_dvd_mul_left _ (kernel_step f hx ho)).trans (kernel_step f hy hp)

end TauTrack.Corners.InertTwists
