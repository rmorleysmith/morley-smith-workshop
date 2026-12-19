/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteSystem

/-!
# Gluing two prime conductor fibres in one fixed ClassList

A prime fibre runs around subideals of I_i by the local CM action.
Intersecting the two subideals constructs a conductor product. Its
right-order test on the original order is exactly the conjunction
of the two local tests. No choice of a new maximal-order list enters.
-/

open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived


variable {N h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList N a b h)
    {D : ℤ} {hd : D % 4 = 0 ∨ D % 4 = 1} {l r : ℕ}

local notation "H" => ℍ[ℚ,a,0,b]

structure Neighbour (i : Fin h) (l : ℕ) where
  J : AddSubgroup H
  below : J ≤ C.I i
  above : ∀ y ∈ C.I i, l • y ∈ J
  left : ∀ o ∈ C.O 0, ∀ y ∈ J, o*y ∈ J
  index : J.relIndex (C.I i) = l^2

variable {C} {i : Fin h}

/-- Coprime neighbours span the entire original ideal. -/
theorem span (X : Neighbour C i l) (Y : Neighbour C i r) (hc : l.Coprime r) :
    X.J ⊔ Y.J = C.I i := by
  refine le_antisymm (sup_le X.below Y.below) fun y hy => ?_
  obtain ⟨s,t,he⟩ : IsCoprime (l:ℤ) (r:ℤ) := by exact_mod_cast hc
  have hhx := (X.J ⊔ Y.J).add_mem
    (AddSubgroup.mem_sup_left (X.J.zsmul_mem (X.above y hy) s))
    (AddSubgroup.mem_sup_right (Y.J.zsmul_mem (Y.above y hy) t))
  rw [← natCast_zsmul,← natCast_zsmul,← mul_smul,← mul_smul,← add_smul,he,one_smul] at hhx
  exact hhx

theorem glue_order (X : Neighbour C i l) (Y : Neighbour C i r) (hc : l.Coprime r)
    (z : H) (hz : z ∈ C.O i) :
    z ∈ rightOrder (X.J ⊓ Y.J) ↔ z ∈ rightOrder X.J ∧ z ∈ rightOrder Y.J := by
  have cancel {m n : ℕ} (A : Neighbour C i m) (B : Neighbour C i n) (hmn : m.Coprime n)
      (hh : z ∈ rightOrder (A.J ⊓ B.J)) : z ∈ rightOrder A.J := by
    intro y hy
    have h₁ := A.above (y*z) (C.right_mul i _ (A.below hy) _ hz)
    have h₂ : (n • y)*z ∈ A.J := (hh _ ⟨A.J.nsmul_mem hy n,B.above y (A.below hy)⟩).1
    rw [smul_mul_assoc] at h₂
    obtain ⟨s,t,he⟩ : IsCoprime (m:ℤ) (n:ℤ) := by exact_mod_cast hmn
    have hhx := A.J.add_mem (A.J.zsmul_mem h₁ s) (A.J.zsmul_mem h₂ t)
    rw [← natCast_zsmul,← natCast_zsmul,← mul_smul,← mul_smul,← add_smul,he,one_smul] at hhx
    exact hhx
  exact ⟨fun h => ⟨cancel X Y hc h,cancel Y X hc.symm (inf_comm X.J Y.J ▸ h)⟩,
    fun h y hy => ⟨h.1 _ hy.1,h.2 _ hy.2⟩⟩

def glue (X : Neighbour C i l) (Y : Neighbour C i r) (hc : l.Coprime r) :
    Neighbour C i (l*r) where
  J := X.J ⊓ Y.J
  below := inf_le_left.trans X.below
  above := fun y hy => ⟨by rw [mul_comm,mul_smul]; exact X.J.nsmul_mem (X.above y hy) r,
    by rw [mul_smul]; exact Y.J.nsmul_mem (Y.above y hy) l⟩
  left := fun o ho y hy => ⟨X.left o ho y hy.1,Y.left o ho y hy.2⟩
  index := by
    rw [← AddSubgroup.relIndex_inf_mul_relIndex,inf_of_le_left Y.below,
      ← AddSubgroup.relIndex_sup_left,span X Y hc,X.index,Y.index,mul_pow]

theorem Neighbour.lattice (X : Neighbour C i l) (hl : 0 < l) :
    IsLeftLattice (C.O 0) X.J := by
  obtain ⟨_,d,hd,hdO,_⟩ := C.isLeftLattice i
  refine ⟨X.left,l*d,Nat.mul_pos hl hd,fun y hy => ?_,fun y hy => ?_⟩
  · rw [Nat.cast_mul,mul_smul,Nat.cast_smul_eq_nsmul]
    exact X.above _ (hdO y hy)
  · rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (C.integral i (X.below hy)) _

def Neighbour.label (X : Neighbour C i l) (hl : 0 < l) : Fin h :=
  (C.classEquiv C.classOf_surjective_unconditional).symm
    (Quotient.mk (classSetoid (C.O 0)) ⟨X.J,X.lattice hl⟩)

theorem Neighbour.rep (X : Neighbour C i l) (hl : 0 < l) :
    ∃ g, qnrd g ≠ 0 ∧ X.J = rmul (C.I (X.label hl)) g :=
  Quotient.exact ((C.classEquiv C.classOf_surjective_unconditional).apply_symm_apply
    (Quotient.mk (classSetoid (C.O 0)) ⟨X.J,X.lattice hl⟩))

end TauTrack.Corners.InertTwists.Derived
