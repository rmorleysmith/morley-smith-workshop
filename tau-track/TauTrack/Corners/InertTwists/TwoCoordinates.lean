/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.StrictCoordinate

/-!
# Three elements over two cyclic coordinates
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension


variable {p m : ℕ} [hp : Fact p.Prime] {G : Type*} [AddCommGroup G]

private theorem coordinate_multiple {x y : ZMod (p^(m+1))}
    (h : ordExp p y ≤ ordExp p x) : ∃ a : ℤ, a • x = y := by
  have gen (v : ZMod (p^(m+1))) : ∃ a : ℕ, v = a • (1 : ZMod (p^(m+1))) :=
    ⟨v.val, by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]⟩
  have k (v : ZMod (p^(m+1))) := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) v
  exact AddSubgroup.mem_zmultiples_iff.mp (cyclic_layer
    (p := p) (m := m) (u := (1 : ZMod (p^(m+1)))) (by simp [ZMod.addOrderOf_one])
    (ordExp_le_zmod (p := p) (N := m+1) x) (gen x) (addOrderOf_eq_pow_ordExp (k x))
    (gen y) ((pow_nsmul_eq_zero_iff_ordExp_le (k y) _).mpr h))

/-- One of three elements is a linear combination of the other two
modulo the common kernel. The coefficient of the chosen element is one
even over a non-field. -/
theorem two_coordinates (f g : G →+ ZMod (p^(m+1))) (x y z : G) :
    let rel := fun (u v w : G) => ∃ a b : ℤ,
      f (u - a • v - b • w) = 0 ∧ g (u - a • v - b • w) = 0
    rel x y z ∨ rel y x z ∨ rel z x y := by
  intro rel
  have swap {u v w : G} (h : rel u v w) : rel u w v := by
    obtain ⟨a,b,ha,hb⟩ := h
    exact ⟨b,a,by rw [sub_right_comm,ha],by rw [sub_right_comm,hb]⟩
  have pivot (u v w : G) (hv : ordExp p (f v) ≤ ordExp p (f u))
      (hw : ordExp p (f w) ≤ ordExp p (f u)) : rel v u w ∨ rel w u v := by
    obtain ⟨a,ha⟩ := coordinate_multiple hv
    obtain ⟨b,hb⟩ := coordinate_multiple hw
    have step (s t : G) (i j : ℤ) (hi : i • f u = f s) (hj : j • f u = f t)
        (le : ordExp p (g (s - i • u)) ≤ ordExp p (g (t - j • u))) : rel s u t := by
      obtain ⟨c,hc⟩ := coordinate_multiple le
      have eq : s - (i-c*j) • u - c • t = (s - i • u) - c • (t - j • u) := by
        rw [sub_smul,smul_sub,mul_smul]
        abel
      refine ⟨i-c*j,c,?_,?_⟩
      · rw [eq,map_sub,map_zsmul,map_sub,map_sub,map_zsmul,map_zsmul,hi,hj]
        simp
      rw [eq,map_sub,map_zsmul,hc,sub_self]
    rcases le_total (ordExp p (g (v - a • u))) (ordExp p (g (w - b • u))) with h|h
    · exact .inl (step v w a b ha hb h)
    exact .inr (step w v b a hb ha h)
  rcases le_total (ordExp p (f y)) (ordExp p (f x)) with h|h
  · rcases le_total (ordExp p (f z)) (ordExp p (f x)) with k|k
    · exact .inr (pivot x y z h k)
    rcases pivot z x y k (h.trans k) with t|t
    · exact .inl (swap t)
    exact .inr (.inl (swap t))
  rcases le_total (ordExp p (f z)) (ordExp p (f y)) with k|k
  · rcases pivot y x z h k with t|t
    · exact .inl t
    exact .inr (.inr (swap t))
  rcases pivot z x y (h.trans k) k with t|t
  · exact .inl (swap t)
  exact .inr (.inl (swap t))

end TauTrack.Corners.InertTwists
