/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedIdeal

/-!
# Exact conductors from a cyclic walk

To certify an axis give the l+1 distinct ideals and a single quadratic
integer acting by a step. A step cannot fix a neighbour. Since l is
prime this determines the intersection of its right order with the CM
order. Coprime gluing then gives the product conductor.
-/

open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived

open TauTrack.TernarySplit.General
variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {hd : D % 4 = 0 ∨ D % 4 = 1} {l r : ℕ} {i : Fin h}

local notation "H" => ℍ[ℚ,a,0,b]

open TauCeti.QuadraticOrder

def omegaCM (C : ClassList N a b h) (e : EmbClass C hd) : H :=
  (embRep C hd e).1 (generator D)

theorem omega_mem (e : EmbClass C hd) : omegaCM C e ∈ C.O e.1 := by
  apply ((embRep C hd e).2 _).mpr
  exact (mem_toSubalgebra_iff D hd _).mpr ⟨0,1,by simp⟩

structure Cycle (e : EmbClass C hd) (l : ℕ) where
  prime : l.Prime
  pt : ZMod (l+1) → Neighbour C e.1 l
  distinct : Function.Injective fun z => (pt z).J
  u : ℤ
  v : ℤ
  step : ∀ z, (pt (z+1)).J = rmul (pt z).J (u • (1:H) + v • omegaCM C e) ⊔
    rmul (C.I e.1) ((l : ℚ) : H)

variable {e : EmbClass C hd}

theorem Cycle.not_stable (X : Cycle e l) (z : ZMod (l+1)) :
    omegaCM C e ∉ rightOrder (X.pt z).J := by
  intro h
  have hβ : X.u • (1:H) + X.v • omegaCM C e ∈ rightOrder (X.pt z).J :=
    (rightOrder _).add_mem ((rightOrder _).toAddSubgroup.zsmul_mem (one_mem (rightOrder (X.pt z).J)) _)
      ((rightOrder _).toAddSubgroup.zsmul_mem h _)
  have heq : (X.pt (z+1)).J = (X.pt z).J := by
    have hl : (X.pt (z+1)).J ≤ (X.pt z).J := by
      -- The recurrence also allows a change of representative by l I.
      rw [X.step]
      apply sup_le
      · rintro _ ⟨y,hy,rfl⟩
        exact hβ _ hy
      · rintro _ ⟨y,hy,rfl⟩
        change y * ((l : ℚ) : H) ∈ _
        rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul]
        exact (X.pt z).above _ hy
    have he := AddSubgroup.relIndex_mul_relIndex _ _ _ hl (X.pt z).below
    rw [(X.pt z).index,(X.pt (z+1)).index] at he
    exact le_antisymm hl (AddSubgroup.relIndex_eq_one.mp
      (mul_right_cancel₀ (pow_ne_zero 2 X.prime.ne_zero) (he.trans (one_mul _).symm)))
  have : (1:ZMod (l+1)) = 0 := add_left_cancel ((X.distinct heq).trans (add_zero z).symm)
  have hf : Fact (1 < l+1) := ⟨by have := X.prime.pos; omega⟩
  exact one_ne_zero this

theorem Cycle.conductor (X : Cycle e l) (z : ZMod (l+1)) (n : ℕ) :
    n • omegaCM C e ∈ rightOrder (X.pt z).J ↔ l ∣ n := by
  have hl : l • omegaCM C e ∈ rightOrder (X.pt z).J := by
    intro y hy
    rw [mul_smul_comm]
    exact (X.pt z).above _ (C.right_mul _ _ ((X.pt z).below hy) _ (omega_mem e))
  constructor
  · intro h
    by_contra hn
    obtain ⟨s,t,he⟩ : IsCoprime (l:ℤ) (n:ℤ) := by exact_mod_cast X.prime.coprime_iff_not_dvd.mpr hn
    let U := (rightOrder (X.pt z).J).toAddSubgroup
    have hh := U.add_mem (U.zsmul_mem hl s) (U.zsmul_mem h t)
    rw [← natCast_zsmul,← natCast_zsmul,← mul_smul,← mul_smul,← add_smul,he,one_smul] at hh
    exact X.not_stable z hh
  · rintro ⟨k,rfl⟩
    rw [mul_comm,mul_smul]
    exact (rightOrder _).toAddSubgroup.nsmul_mem hl _

theorem conductor_pair (X : Cycle e l) (Y : Cycle e r) (hc : l.Coprime r)
    (x : ZMod (l+1)) (y : ZMod (r+1)) (n : ℕ) :
    n • omegaCM C e ∈ rightOrder (glue (X.pt x) (Y.pt y) hc).J ↔ l*r ∣ n := by
  rw [glue,glue_order _ _ hc _ ((C.O e.1).toAddSubgroup.nsmul_mem (omega_mem e) _),
    X.conductor,Y.conductor]
  exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2, fun h =>
    ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩

theorem recover_left (X X' : Neighbour C i l) (Y : Neighbour C i r) (hc : l.Coprime r)
    (he : X.J ⊓ Y.J = X'.J ⊓ Y.J) : X.J = X'.J := by
  suffices ∀ A B : Neighbour C i l, A.J ⊓ Y.J ≤ B.J ⊓ Y.J → A.J ≤ B.J from
    le_antisymm (this X X' he.le) (this X' X he.ge)
  intro A B hsub y hy
  have hl := B.above y (A.below hy)
  have hr : r • y ∈ B.J := (hsub ⟨A.J.nsmul_mem hy r, Y.above y (A.below hy)⟩).1
  obtain ⟨s,t,hh⟩ : IsCoprime (l:ℤ) (r:ℤ) := by exact_mod_cast hc
  have hz := B.J.add_mem (B.J.zsmul_mem hl s) (B.J.zsmul_mem hr t)
  rw [← natCast_zsmul,← natCast_zsmul,← mul_smul,← mul_smul,← add_smul,hh,one_smul] at hz
  exact hz

end TauTrack.Corners.InertTwists.Derived
