/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.KernelCount

/-!
# A complement from two triangular localization tests

When the count is sharp, the two short lifts split off a pair. The
isomorphism is addition on the smaller subgroup, so the next kernel
really is the complementary summand.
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


variable {G V V' : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup V']
    {n : ℕ} [NeZero n]

private def cyclicLift (x : G) (hx : n • x = 0) : ZMod n →+ G where
  toFun a := a.val • x
  map_zero' := by simp
  map_add' a b := by
    rw [← add_smul]
    rcases lt_or_ge (a.val+b.val) n with h|h
    · rw [ZMod.val_add_of_lt h]
    rw [ZMod.val_add_val_of_le h, add_smul, hx, add_zero]

private theorem detect_digit {v : V} (hv : addOrderOf v = n)
    {a : ZMod n} (ha : a.val • v = 0) : a = 0 := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero ha
  rw [hv] at hd
  exact a.val_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd a.val_lt)

theorem split_pair {H J : AddSubgroup G} [Finite G] (le : J ≤ H)
    (f : G →+ V) (g : G →+ V') (hf : J ≤ f.ker) (hg : J ≤ g.ker)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H)
    (x0 : n • x = 0) (y0 : n • y = 0)
    (fx : f x = 0) (gx : addOrderOf (g x) = n) (fy : addOrderOf (f y) = n)
    (hc : Nat.card H = n^2 * Nat.card J) :
    ∃ e : (ZMod n × ZMod n) × J ≃+ H, ∀ z : J, (e (0,z)).val = z.val := by
  let X := cyclicLift x x0
  let Y := cyclicLift y y0
  let F : (ZMod n × ZMod n) × J →+ H :=
    { toFun := fun a => ⟨X a.1.1 + Y a.1.2 + a.2.val,
        H.add_mem (H.add_mem (H.nsmul_mem hx _) (H.nsmul_mem hy _)) (le a.2.property)⟩
      map_zero' := Subtype.ext (by
        change X 0 + Y 0 + 0 = 0
        simp)
      map_add' := fun a b => Subtype.ext (by
        change X (a.1.1 + b.1.1) + Y (a.1.2 + b.1.2) + (a.2.val + b.2.val) =
          X a.1.1 + Y a.1.2 + a.2.val + (X b.1.1 + Y b.1.2 + b.2.val)
        rw [map_add,map_add]
        abel) }
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a,b⟩,z⟩ h
    have e : a.val • x + b.val • y + z.val = 0 := congrArg Subtype.val h
    have hz : f z.val = 0 := hf z.property
    have hz' : g z.val = 0 := hg z.property
    have hb := congrArg f e
    rw [map_add,map_add,map_nsmul,map_nsmul,fx,nsmul_zero,zero_add,hz,add_zero,map_zero] at hb
    have eb := detect_digit fy hb
    subst b
    simp only [ZMod.val_zero, zero_smul, add_zero] at e
    have ha := congrArg g e
    rw [map_add,map_nsmul,hz',add_zero,map_zero] at ha
    have ea := detect_digit gx ha
    subst a
    have ez : z = 0 := Subtype.ext (by simpa using e)
    subst z
    rfl
  have hbij := (Nat.bijective_iff_injective_and_card F).mpr
    ⟨hi, by rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod n),
      ZMod.card, hc, sq]⟩
  refine ⟨AddEquiv.ofBijective F hbij,fun z => ?_⟩
  change X 0 + Y 0 + z.val = z.val
  simp


variable {I : Type*} [DecidableEq I] {L : I → Type*} [∀ i, AddCommGroup (L i)]
    (f : ∀ i, G →+ L i)

def SplitsOff (s t : Finset I) (n : ℕ) : Prop :=
  ∃ e : (ZMod n × ZMod n) × jointKernel f t ≃+ jointKernel f s,
    ∀ z : jointKernel f t, (e (0,z)).val = z.val

theorem kernel_split [Finite G] {s : Finset I} {i j : I} {x y : G}
    (hx : ∀ t ∈ insert i s, f t x = 0) (hy : ∀ t ∈ insert j s, f t y = 0)
    (ho : addOrderOf (f j x) = n) (hp : addOrderOf (f i y) = n)
    (hx0 : n • x = 0) (hy0 : n • y = 0)
    (hc : Nat.card (jointKernel f s) = n^2 * Nat.card (jointKernel f (insert j (insert i s)))) :
    SplitsOff f s (insert j (insert i s)) n := by
  exact split_pair
    (J := jointKernel f (insert j (insert i s))) (H := jointKernel f s)
    (fun _ hu t ht => hu t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)))
    (f i) (f j)
    (fun _ hu => hu i (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (fun _ hu => hu j (Finset.mem_insert_self _ _))
    (fun t ht => hx t (Finset.mem_insert_of_mem ht))
    (fun t ht => hy t (Finset.mem_insert_of_mem ht))
    hx0 hy0 (hx i (Finset.mem_insert_self _ _)) ho hp hc

end TauTrack.Corners.InertTwists
