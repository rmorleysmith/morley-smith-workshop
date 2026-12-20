/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedIdeal
import TauTrack.Corners.Embeddings.GeneralTrace

/-!
# A complete row of neighbours acts by the actual Brandt matrix

Normalize a child ideal by the right multiplier of its parent.
This embeds the children of a given class into a shell of translates.
The known row sum forces every injection to be a bijection.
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

theorem Neighbour.normalized (X : Neighbour C i l) (hl : 0 < l) :
    ∃ g, qnrd g = (l:ℚ)*C.nI i / C.nI (X.label hl) ∧
      X.J = rmul (C.I (X.label hl)) g := by
  obtain ⟨g,hg,hJ⟩ := X.rep hl
  have hg0 : g ≠ 0 := by rintro rfl; simp [qnrd] at hg
  have hn : 0 < C.nI i := by exact_mod_cast C.nI_pos i
  have he : (C.I i).relIndex (C.O 0).toAddSubgroup = C.nI i ^ 2 := by
    have hr := C.relIndex_rmul i (α := 1) one_ne_zero (by rw [rmul_one]; exact C.integral i)
    rw [rmul_one,show qnrd (1 : ℍ[ℚ,a,0,b]) = 1 by simp [qnrd],one_mul] at hr
    exact_mod_cast hr
  have hi : X.J.relIndex (C.O 0).toAddSubgroup = (l * C.nI i)^2 := by
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ X.below (C.integral i), X.index, he, mul_pow]
  have hm : X.J ∈ C.idealsOfNorm (X.label hl) (l*C.nI i) :=
    ⟨X.below.trans (C.integral i),hi,g,hg0,hJ⟩
  rw [C.idealsOfNorm_eq_translates _ (Nat.mul_pos hl hn)] at hm
  obtain ⟨u,hu,h⟩ := hm
  exact ⟨u,by simpa only [Nat.cast_mul] using hu.2,h⟩

def neighbours (C : ClassList N a b h) (i j : Fin h) (l : ℕ) :=
  translates (C.I j) (C.I i) (nrdScaleN C j i * l)

theorem shell_eq (C : ClassList N a b h) (i j : Fin h) (l : ℕ) :
    shell (C.I j) (C.I i) (nrdScaleN C j i * l) =
      {x : H | x ∈ bimodN C j i ∧ qnrd x = nrdScaleN C j i * l} := by
  ext; simp only [shell,Set.mem_ofPred_eq,mem_bimodN_iff]

theorem finite_neighbours (C : ClassList N a b h) (i j : Fin h) (l : ℕ) :
    (neighbours C i j l).Finite := by
  have hf : (shell (C.I j) (C.I i) (nrdScaleN C j i * l)).Finite := by
    rw [shell_eq]; exact bimodN_shell_finite C j i l
  exact (hf.image (rmul (C.I j))).subset fun _ ⟨x,hx,he⟩ => ⟨x,hx,he.symm⟩

theorem shell_symm (C : ClassList N a b h) (i j : Fin h) (l : ℕ) :
    r2 (C.glue i j).L l = r2 (C.glue j i).L l := by
  have flip (i j) (x : H) (hx : qnrd x = nrdScaleN C i j * l) :
      qnrd (adjN C i j x) = nrdScaleN C j i * l := by
    rw [qnrd_adjN,hx,← nrdScaleN_inv]
    have := nrdScaleN_ne_zero C i j
    field_simp
  rw [← bimodN_shell_ncard_eq_r2,← bimodN_shell_ncard_eq_r2,
    ← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr {
    toFun := fun x => ⟨adjN C i j x.1,adjN_mem_bimodN C x.2.1,flip i j _ x.2.2⟩
    invFun := fun x => ⟨adjN C j i x.1,adjN_mem_bimodN C x.2.1,flip j i _ x.2.2⟩
    left_inv := fun x => Subtype.ext (adjN_invol C i j _)
    right_inv := fun x => Subtype.ext (adjN_invol C j i _) }

theorem count_neighbours (C : ClassList N a b h) (i j : Fin h) (hl : 0 < l) :
    ((neighbours C i j l).ncard : ℚ) = brandtMatrix C l i j := by
  have hpos : 0 < nrdScaleN C j i * l := mul_pos (nrdScaleN_pos _ _ _) (by exact_mod_cast hl)
  have hm := natCard_translates_mul (C.I j) (C.I i) (C.O j) (C.right_order j) (C.nrd_unit j) hpos
  rw [C.card_units, shell_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    bimodN_shell_ncard_eq_r2,shell_symm C j i] at hm
  unfold brandtMatrix neighbours
  rw [eq_div_iff (by have := C.w_pos j; positivity)]
  exact_mod_cast hm

theorem nest {n : ℕ} (X : Neighbour C i n) (hn : 0 < n) (hl : 0 < l)
    {g : H} (hg : qnrd g = (n:ℚ)*C.nI i / C.nI (X.label hn))
    (hx : X.J = rmul (C.I (X.label hn)) g)
    (Y : Neighbour C i (n*l)) (hy : Y.J ≤ X.J) :
    rmul Y.J (qinv g) ∈ neighbours C (X.label hn) (Y.label (Nat.mul_pos hn hl)) l := by
  have h0 : qnrd g ≠ 0 := by
    rw [hg]; exact div_ne_zero (mul_ne_zero (by positivity) (C.nI_ne i)) (C.nI_ne _)
  obtain ⟨u,hu,hJ⟩ := Y.normalized (Nat.mul_pos hn hl)
  rw [hJ,rmul_rmul]
  refine ⟨u * qinv g,⟨fun y h => ?_,?_⟩,rfl⟩
  · have hmem : y*u ∈ X.J := hy (by rw [hJ]; exact mul_mem_rmul h u)
    rw [hx] at hmem
    have h' := mul_mem_rmul hmem (qinv g)
    rwa [rmul_rmul,mul_qinv h0,rmul_one,mul_assoc] at h'
  · rw [qnrd_mul,qnrd_qinv,hg,hu,Nat.cast_mul,nrdScaleN]
    have := C.nI_ne i
    field_simp

end TauTrack.Corners.InertTwists.Derived
