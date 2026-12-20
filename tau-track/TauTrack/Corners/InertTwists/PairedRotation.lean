/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauTrack.Corners.InertTwists.SharpPrimary

/-!
# Rotation on a sharp primary component

Choose paired cyclic coordinates, then rotate each pair. This is an
existence statement about the additive group. The coordinates, and hence
the automorphism, are not canonical.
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

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

open Function

omit [Fact p.Prime] in
theorem PairedLayer.rotation {G : Type} [AddCommGroup G] (hg : PairedLayer p G) :
    ∃ J : G ≃+ G, ∀ x, J (J x) = -x := by
  obtain ⟨r,e,⟨f⟩⟩ := hg
  let L := (i : Fin r) → ZMod (p ^ e i) × ZMod (p ^ e i)
  let R : L ≃+ L :=
    { toFun := fun u i => (-(u i).2, (u i).1)
      invFun := fun u i => ((u i).2, -(u i).1)
      left_inv := by intro u; funext i; simp
      right_inv := by intro u; funext i; simp
      map_add' := by
        intro u v
        funext i
        refine Prod.ext ?_ rfl
        change -((u i).2 + (v i).2) = -(u i).2 + -(v i).2
        rw [neg_add] }
  have hr (u : L) : R (R u) = -u := by rfl
  refine ⟨(f.trans R).trans f.symm, ?_⟩
  intro x
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, hr, map_neg,
    AddEquiv.symm_apply_apply]

private theorem exact_four {G : Type} [AddCommGroup G] {J : G ≃+ G}
    (hj : ∀ x, J (J x) = -x) {x : G} (hx : (2 : ℕ) • x ≠ 0) :
    minimalPeriod J x = 4 := by
  have h4 : IsPeriodicPt J 4 x := by
    change J (J (J (J x))) = x
    rw [hj, hj, neg_neg]
  have h2 : ¬ IsPeriodicPt J 2 x := by
    intro h
    change J (J x) = x at h
    rw [hj] at h
    exact hx (by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.mp h)
  rw [isPeriodicPt_iff_minimalPeriod_dvd] at h4 h2
  have hle := Nat.le_of_dvd (by decide) h4
  generalize minimalPeriod (⇑J) x = k at *
  interval_cases k <;> first | rfl | contradiction

theorem TraceWitness.primary_rotation (hw : TraceWitness N q E W (p^(m+1)))
    (h : LocalFamily q W A) (h2 : p ≠ 2)
    (hl : p^(2*m) ∣ selmerSize W (p^m)) :
    let G := AddCommGroup.primaryComponent W.sha p
    ∃ J : G ≃+ G, (∀ x, J (J x) = -x) ∧ ∀ x ≠ 0, minimalPeriod J x = 4 := by
  obtain ⟨J,hj⟩ := (hw.sharp_primary h h2 hl).rotation
  refine ⟨J,hj,fun x hx => exact_four hj ?_⟩
  intro he
  have ht : (x : W.sha) ∈ AddSubgroup.torsionBy W.sha 2 := by
    have hval : (2 : ℕ) • (x : W.sha) = 0 := congrArg Subtype.val he
    simpa using AddSubgroup.torsionBy.nsmul_iff.mpr hval
  rw [h.sha_two, AddSubgroup.mem_bot] at ht
  exact hx (Subtype.ext ht)

end TauTrack.Corners.InertTwists
