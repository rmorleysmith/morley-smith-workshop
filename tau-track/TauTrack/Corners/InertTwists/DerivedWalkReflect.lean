/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedWalkUnique
import TauTrack.Corners.InertTwists.DerivedLower

/-!
# Reflection of the conductor axes

Conjugation switches orientation. Composing with Atkin–Lehner
preserves the positive orbit and sends A to CW times its inverse.
On an l-neighbour J we implement this by intersecting with dualP
and removing the transition multiplier. The two indices are coprime.
That intersection agrees with multiplication by the ramified ideal
on the class of J. Its label is therefore the Atkin–Lehner partner.

The product of a quadratic step and its conjugate is an integer.
Consequently a step on the conjugate walk goes backwards on the
original walk. At the four base levels the Brandt row at the ramified
prime has degree one and the weighted eigenfunction is fixed, so this
proves the reflection hypothesis of DerivedLower and kills the two
singleton derivatives for every odd coefficient prime.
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

variable {e e' : EmbClass C hd} {ψ : Fin h → ℤ} {t : ℤ}

theorem Neighbour.dual_span (X : Neighbour C i l) (hc : l.Coprime N) :
    X.J ⊔ dualP C i = C.I i := by
  refine le_antisymm (sup_le X.below (dualP_le C i)) fun x hx => ?_
  obtain ⟨u,v,h⟩ : IsCoprime (l:ℤ) (N:ℤ) := by exact_mod_cast hc
  have hd : N • x ∈ dualP C i := by
    have := rmul_p_le_dualP C i (mul_mem_rmul hx ((N:ℚ) : H))
    rwa [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul] at this
  have hw := (X.J ⊔ dualP C i).add_mem
    (AddSubgroup.mem_sup_left (X.J.zsmul_mem (X.above x hx) u))
    (AddSubgroup.mem_sup_right ((dualP C i).zsmul_mem hd v))
  rw [← natCast_zsmul,← natCast_zsmul,← mul_smul,← mul_smul,← add_smul,h,one_smul] at hw
  exact hw

theorem Neighbour.dual_rep (X : Neighbour C i l) (hl : 0 < l) (hc : l.Coprime N) :
    ∃ g, qnrd g ≠ 0 ∧ X.J ⊓ dualP C i = rmul (C.I (alPerm C (X.label hl))) g := by
  obtain ⟨g,hg,hJ⟩ := X.rep hl
  let j := X.label hl
  have sub : rmul (dualP C j) g ≤ X.J ⊓ dualP C i := by
    apply le_inf
    · rw [hJ]
      exact AddSubgroup.map_mono (dualP_le C j)
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_rmul.mp hy
    rw [← mulSubgroup_ramIdeal_zero_I] at hz
    refine AddSubgroup.closure_induction (p := fun w _ => w*g ∈ dualP C i)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      rw [mul_assoc]
      exact ramIdeal_zero_mul_mem_dualP C i ha (X.below (by rw [hJ]; exact mul_mem_rmul hb _))
    · rw [zero_mul]; exact (dualP C i).zero_mem
    · intro x y _ _ hx hy; rw [add_mul]; exact (dualP C i).add_mem hx hy
    · intro x _ hx; rw [neg_mul]; exact (dualP C i).neg_mem hx
  have he := AddSubgroup.relIndex_mul_relIndex _ _ _ sub (inf_le_left (a := X.J))
  have hidx : (X.J ⊓ dualP C i).relIndex X.J = N^2 := by
    rw [AddSubgroup.inf_relIndex_left,← AddSubgroup.relIndex_sup_right,X.dual_span hc,relIndex_dualP]
  have hd : (rmul (dualP C j) g).relIndex X.J = N^2 := by
    rw [hJ]
    exact (AddSubgroup.relIndex_map_map_of_injective (dualP C j) (C.I j)
      (mulRight_injective hg)).trans (relIndex_dualP C j)
  rw [hidx,hd] at he
  have heq := le_antisymm sub (AddSubgroup.relIndex_eq_one.mp
    (mul_right_cancel₀ (pow_ne_zero 2 (hp_prime C).ne_zero) (he.trans (one_mul _).symm)))
  refine ⟨alElem C j * g,by rw [qnrd_mul]; exact mul_ne_zero (qnrd_alElem_ne_zero C j) hg,?_⟩
  rw [← heq,dualP_eq_rmul_alElem,rmul_rmul]

open TauCeti.QuadraticOrder
local notation "Kq" => QuadraticAlgebra ℚ (D:ℚ) 0

def stepK (D : ℤ) (u v : ℤ) : QuadraticAlgebra ℚ (D:ℚ) 0 :=
  u • 1 + v • generator D

theorem stepK_mem (hd : D % 4 = 0 ∨ D % 4 = 1) (u v : ℤ) :
    stepK D u v ∈ toSubalgebra D hd := (mem_toSubalgebra_iff D hd _).mpr ⟨u,v,rfl⟩

theorem norm_stepK (hd : D % 4 = 0 ∨ D % 4 = 1) (u v : ℤ) :
    ∃ n : ℤ, stepK D u v * conjK D (stepK D u v) = n • (1:Kq) := by
  let x := stepK D u v
  have hm := (toSubalgebra D hd).mul_mem (stepK_mem hd u v)
    ((conjK_mem_toSubalgebra_iff hd _).mpr (stepK_mem hd u v))
  obtain ⟨m,n,h⟩ := (mem_toSubalgebra_iff D hd _).mp hm
  have he : (x * conjK D x).im = 0 := by simp [conjK]; ring
  unfold x at he
  rw [h] at he
  simp [generator] at he
  exact ⟨m,by simpa [he] using h⟩


structure Flip (e e' : EmbClass C hd) where
  g : ℍ[ℚ,a,0,b]
  nz : qnrd g ≠ 0
  ideal : dualP C e.1 = rmul (C.I e'.1) g
  action : ∀ z, (embRep C hd e').1 z * g = g * (embRep C hd e).1 (conjK D z)

theorem flip_exists (he : alAct C hd (conjEmbClass C hd e) = e') : Nonempty (Flip e e') := by
  have hs : mkEmbClass C hd (alPerm C e.1)
      (alEmb C hd e.1 (conjOptEmb C hd e.1 (embRep C hd e))) =
      mkEmbClass C hd e'.1 (embRep C hd e') := by
    rw [← alAct_mk,← conjEmbClass_mk,mkEmbClass_embRep,mkEmbClass_embRep,he]
  have step (j : Fin h) (φ : OptEmb (C.O j) D hd)
      (h : mkEmbClass C hd (alPerm C e.1)
        (alEmb C hd e.1 (conjOptEmb C hd e.1 (embRep C hd e))) = mkEmbClass C hd j φ) :
      ∃ g, qnrd g ≠ 0 ∧ dualP C e.1 = rmul (C.I j) g ∧
        ∀ z, φ.1 z * g = g * (embRep C hd e).1 (conjK D z) := by
    have hj : alPerm C e.1 = j := congrArg Sigma.fst h
    subst j
    obtain ⟨u,hu⟩ := (mkEmbClass_eq_iff C hd).mp h
    let v : H := u.val.val
    have hv : qnrd v ≠ 0 := by rw [C.nrd_unit _ u]; exact one_ne_zero
    let g := v * alElem C e.1
    have hg : qnrd g ≠ 0 := by rw [qnrd_mul]; exact mul_ne_zero hv (qnrd_alElem_ne_zero _ _)
    refine ⟨g,hg,?_,?_⟩
    · unfold g
      rw [← rmul_rmul,rmul_unit (C.right_order _) u,dualP_eq_rmul_alElem]
    intro z
    have hz := congrFun (congrArg (fun p : OptEmb (C.O (alPerm C e.1)) D hd =>
      (p.1 : _ → _)) hu) z
    have heq : g * (embRep C hd e).1 (conjK D z) * qinv g = φ.1 z :=
      (congrFun (congrArg DFunLike.coe
        (conjAlgHom_mul hv (qnrd_alElem_ne_zero C e.1)
          (conjOptEmb C hd e.1 (embRep C hd e)).1)) z).trans hz
    rw [← heq,mul_assoc _ (qinv g),qinv_mul hg,mul_one]
  obtain ⟨g,hg,hI,hφ⟩ := step _ _ hs
  exact ⟨⟨g,hg,hI,hφ⟩⟩

namespace Flip

variable (T : Flip e e')

def carry (hc : l.Coprime N) (X : Neighbour C e.1 l) : Neighbour C e'.1 l where
  J := rmul (X.J ⊓ dualP C e.1) (qinv T.g)
  below := by
    have he := congrArg (fun s => rmul s (qinv T.g)) T.ideal
    rw [rmul_rmul,mul_qinv T.nz,rmul_one] at he
    rw [← he]
    exact AddSubgroup.map_mono inf_le_right
  above := by
    intro y hy
    have hh : y * T.g ∈ dualP C e.1 := by rw [T.ideal]; exact mul_mem_rmul hy _
    apply mem_rmul.mpr
    exact ⟨l • (y*T.g),⟨X.above _ (dualP_le C _ hh),(dualP C _).nsmul_mem hh _⟩,by
      rw [smul_mul_assoc,mul_assoc,mul_qinv T.nz,mul_one]⟩
  left := by
    intro o ho y hy
    obtain ⟨x,hx,rfl⟩ := mem_rmul.mp hy
    rw [← mul_assoc]
    exact mul_mem_rmul (show o*x ∈ X.J ⊓ dualP C e.1 from
      ⟨X.left o ho _ hx.1, dualP_mul_left C _ ho hx.2⟩) _
  index := by
    have hi := AddSubgroup.relIndex_map_map_of_injective
      (rmul (X.J ⊓ dualP C e.1) (qinv T.g)) (C.I e'.1) (mulRight_injective T.nz)
    rw [← hi,← rmul,← rmul,rmul_rmul,qinv_mul T.nz,rmul_one,← T.ideal,
      AddSubgroup.inf_relIndex_right,← AddSubgroup.relIndex_sup_left,X.dual_span hc,X.index]

theorem back (hc : l.Coprime N) (X : Neighbour C e.1 l) :
    rmul (T.carry hc X).J T.g = X.J ⊓ dualP C e.1 := by
  rw [carry,rmul_rmul,qinv_mul T.nz,rmul_one]

theorem label (hc : l.Coprime N) (hl : 0 < l) (X : Neighbour C e.1 l) :
    (T.carry hc X).label hl = alPerm C (X.label hl) := by
  obtain ⟨u,hu,h₁⟩ := X.dual_rep hl hc
  obtain ⟨v,hv,h₂⟩ := (T.carry hc X).rep hl
  have he := T.back hc X
  rw [h₂,rmul_rmul,h₁] at he
  apply C.eq_of_rmul_eq _ _ he
  · intro h
    exact (mul_ne_zero hv T.nz) (by rw [← qnrd_mul,h]; simp [qnrd])
  · rintro rfl
    simp [qnrd] at hu


theorem mem_carry (hc : l.Coprime N) (X : Neighbour C e.1 l) (x : H) :
    x ∈ (T.carry hc X).J ↔ x * T.g ∈ X.J ⊓ dualP C e.1 := by
  constructor
  · intro h
    rw [← T.back hc]
    exact mul_mem_rmul h _
  intro h
  exact mem_rmul.mpr ⟨_,h,by rw [mul_assoc,mul_qinv T.nz,mul_one]⟩

theorem backwards (hc : l.Coprime N) (X : Cycle e l) (z : ZMod (l+1)) {x : H}
    (hx : x ∈ (T.carry hc (X.pt (z+1))).J) :
    x * cm e' X.u X.v ∈ (T.carry hc (X.pt z)).J := by
  rw [T.mem_carry] at hx ⊢
  let a := stepK D X.u X.v
  let f := (embRep C hd e).1
  have hcj := T.action a
  have hflip : cm e' X.u X.v * T.g = T.g * f (conjK D a) := by
    refine Eq.trans ?_ hcj
    simp only [a,stepK,map_add,map_zsmul,map_one,cm,omegaCM]
  rw [mul_assoc,hflip,← mul_assoc]
  have hmem : f (conjK D a) ∈ C.O e.1 :=
    ((embRep C hd e).2 _).mpr ((conjK_mem_toSubalgebra_iff hd a).mpr (stepK_mem hd _ _))
  refine ⟨?_,dualP_mul_right C _ hx.2 hmem⟩
  have hs := hx.1
  rw [X.step] at hs
  obtain ⟨p,hp,q,hq,he⟩ := AddSubgroup.mem_sup.mp hs
  rw [← he,add_mul]
  apply (X.pt z).J.add_mem
  · obtain ⟨b,hb,rfl⟩ := mem_rmul.mp hp
    obtain ⟨n,hn⟩ := norm_stepK hd X.u X.v
    have ha : X.u • (1:H) + X.v • omegaCM C e = f a := by
      simp only [a,stepK,f,omegaCM,map_add,map_zsmul,map_one]
    rw [ha,mul_assoc,← map_mul,show a * conjK D a = n • (1:Kq) from hn,
      map_zsmul,map_one,mul_smul_comm,mul_one]
    exact (X.pt z).J.zsmul_mem hb n
  obtain ⟨b,hb,rfl⟩ := mem_rmul.mp hq
  rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul,smul_mul_assoc]
  exact (X.pt z).above _ (C.right_mul _ _ hb _ hmem)

include T in
theorem reflected_point (hc : l.Coprime N) (X : Cycle e l) (Y : Cycle e' l)
    (hu : Y.u = X.u) (hv : Y.v = X.v) (he : Eigen C ψ l t) :
    ∃ c, ∀ z, (Y.pt (c-z)).J = (T.carry hc (X.pt z)).J := by
  choose w hw using fun z => Y.exhaust he (T.carry hc (X.pt z))
  have shift (z : ZMod (l+1)) : w (z+1)+1 = w z := by
    apply Y.distinct
    dsimp only
    apply Neighbour.equal_of_le Y.prime.pos
    rw [Y.step,hw,hw,hu,hv]
    apply sup_le
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_rmul.mp ha
      exact T.backwards hc X z hx
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_rmul.mp ha
    rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul]
    exact (T.carry hc (X.pt z)).above _ hx
  have step (n : ℕ) : w n = w 0 - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← sub_sub,← ih]
      exact eq_sub_of_add_eq (shift _)
  refine ⟨w 0,fun z => ?_⟩
  have heq : w z = w 0 - z := by simpa only [ZMod.natCast_zmod_val] using step z.val
  rw [← heq,hw]

include T in
theorem reflected_label (hc : l.Coprime N) (X : Cycle e l) (Y : Cycle e' l)
    (hu : Y.u = X.u) (hv : Y.v = X.v) (he : Eigen C ψ l t) :
    ∃ c, ∀ z, (Y.pt (c-z)).label Y.prime.pos = alPerm C ((X.pt z).label X.prime.pos) := by
  obtain ⟨c,h⟩ := T.reflected_point hc X Y hu hv he
  refine ⟨c,fun z => ?_⟩
  rw [← T.label hc X.prime.pos]
  unfold Neighbour.label
  congr 2
  exact Subtype.ext (h z)

theorem carry_glue (X : Neighbour C e.1 l) (Y : Neighbour C e.1 r)
    (hc : l.Coprime r) (hl : l.Coprime N) (hr : r.Coprime N) :
    (T.carry (hl.mul_left hr) (glue X Y hc)).J =
      (T.carry hl X).J ⊓ (T.carry hr Y).J := by
  ext x
  rw [AddSubgroup.mem_inf,T.mem_carry,T.mem_carry,T.mem_carry]
  simp only [glue,AddSubgroup.mem_inf]
  tauto

end Flip

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

variable {hn hf hi}
theorem reflected (X : ∀ A : Cl, Cycle (point hn hf hi C A) l)
    (hs : ∀ A, (X A).u = (X 1).u ∧ (X A).v = (X 1).v)
    (hc : l.Coprime N) (he : Eigen C ψ l t)
    (hw : ∀ i, weighted C ψ (alPerm C i) = weighted C ψ i)
    (p : ℕ) [Fact p.Prime] : Reflects X ψ p := by
  have hj := jacobiSym_eq_neg_one_of_chiD C hf hi
  let c := CW C hn hf hj
  let f : Cl ≃ Cl := (Equiv.inv Cl).trans (Equiv.mulLeft c)
  have flip (A : Cl) : alAct C hf.emod_four_eq_zero_or_one (conjEmbClass C hf.emod_four_eq_zero_or_one
      (point hn hf hi C A)) = point hn hf hi C (f A) := alAct_conjEmbClass_clKAct C hn hf hj A
  choose w h using fun A => (Classical.choice (flip_exists (flip A))).reflected_label hc (X A)
    (X (f A)) ((hs (f A)).1.trans (hs A).1.symm) ((hs (f A)).2.trans (hs A).2.symm) he
  refine ⟨f,w,fun A z => ?_⟩
  rw [axis,axis,h,hw]

open Matrix

theorem ramified (C : ClassList N a b h) (ψ : Fin h → ℤ) (t : ℤ)
    (degree : ∀ i, ∑ j, brandtMatrix C N i j = 1)
    (eigen : brandtMatrix C N *ᵥ (fun i => (weighted C ψ i : ℚ)) =
      (t:ℚ) • (fun i => (weighted C ψ i : ℚ))) (i : Fin h) :
    weighted C ψ (alPerm C i) = t * weighted C ψ i := by
  have mem : dualP C i ∈ neighbours C i (alPerm C i) N := by
    refine ⟨alElem C i,⟨fun y hy => dualP_le C i ?_,?_⟩,dualP_eq_rmul_alElem _ _⟩
    · rw [dualP_eq_rmul_alElem]; exact mul_mem_rmul hy _
    · rw [qnrd_alElem,nrdScaleN]; ring
  let g := fun j => if j = alPerm C i then (1:ℚ) else 0
  have le (j) : g j ≤ brandtMatrix C N i j := by
    rw [← count_neighbours _ _ _ (hp_prime C).pos]
    unfold g
    split
    · subst j
      exact_mod_cast (Set.ncard_pos (finite_neighbours C _ _ _)).mpr ⟨_,mem⟩
    positivity
  have row (j) : g j = brandtMatrix C N i j := by
    by_contra hn
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => le k)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (le j) hn⟩
    rw [degree] at lt
    simp [g] at lt
  have ha := congrFun eigen i
  change (∑ j, brandtMatrix C N i j * (weighted C ψ j : ℚ)) =
    (t:ℚ) * (weighted C ψ i : ℚ) at ha
  simp_rw [← row] at ha
  simp [g] at ha
  exact_mod_cast ha


section Models
open TauTrack.Corners.Trace
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

theorem degree_level (hp : N.Prime) : (sigmaN N N : ℚ) = 1 := by
  have he := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
  simp [Finset.sum_range_succ] at he
  simp [sigmaN,he,Nat.div_self hp.pos]

structure Positive (C : ClassList N a b h) (ψ : Fin h → ℤ) (E : WeierstrassCurve ℚ) : Prop where
  good : ∀ {l : ℕ}, l.Prime → ¬ N ∣ l → Eigen C ψ l (E.LFunction l)
  fixed : ∀ i, weighted C ψ (alPerm C i) = weighted C ψ i


open TauTrack.TernarySplit.Q17 TauTrack.MassFormula.Level17 in
theorem positive17 : Positive classList17 psi17_0 E17Q := by
  refine ⟨fun hl hn => eigen17 hl hn,?_⟩
  have eq : brandtMatrix classList17 17 = brandt17 17 := by
    ext i j
    simp only [brandtMatrix,brandt17,classList17,qglueAll17_L]
  have hv : (fun j => (weighted classList17 psi17_0 j : ℚ)) = phi17_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  have h := ramified classList17 psi17_0 (E17Q.LFunction 17)
    (by intro i; rw [eq,brandt17_row_sum (by decide),degree_level (by decide)]) (by
    rw [eq,hv,brandt17_mulVec_LFunction17_0])
  have h0 := h 0
  have ht : E17Q.LFunction 17 = 1 := by
    have h1 : weighted classList17 psi17_0 0 = 3 := rfl
    have h2 : weighted classList17 psi17_0 1 = -1 := rfl
    rw [h1] at h0
    generalize alPerm classList17 0 = k at h0
    fin_cases k
    · change (3 : ℤ) = _ at h0; omega
    · change (-1 : ℤ) = _ at h0; omega
  simp [h,ht]

open TauTrack.TernarySplit.Q73 TauTrack.MassFormula.Level73 in
theorem positive73 : Positive classList73 psi73_0 E73Q := by
  refine ⟨fun hl hn => eigen73 hl hn,?_⟩
  have eq : brandtMatrix classList73 73 = brandt73 73 := by
    ext i j
    simp only [brandtMatrix,brandt73,classList73,qglueAll73_L]
  have hv : (fun j => (weighted classList73 psi73_0 j : ℚ)) = phi73_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  have h := ramified classList73 psi73_0 (E73Q.LFunction 73)
    (by intro i; rw [eq,brandt73_row_sum (by decide),degree_level (by decide)]) (by
    rw [eq,hv,brandt73_mulVec_LFunction73_0])
  have ht : E73Q.LFunction 73 = 1 := by
    simpa using LFunction_E73Q_seventythree_pow 1
  simp [h,ht]

open TauTrack.TernarySplit.Q89 TauTrack.MassFormula.Level89 in
theorem positive89 : Positive classList89 psi89_0 E89Q := by
  refine ⟨fun hl hn => eigen89 hl hn,?_⟩
  have eq : brandtMatrix classList89 89 = brandt89 89 := by
    ext i j
    simp only [brandtMatrix,brandt89,classList89,qglueAll89_L]
  have hv : (fun j => (weighted classList89 psi89_0 j : ℚ)) = phi89_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  have h := ramified classList89 psi89_0 (E89Q.LFunction 89)
    (by intro i; rw [eq,brandt89_row_sum (by decide),degree_level (by decide)]) (by
    have ha : lam89_0 89 = (E89Q.LFunction 89 : ℤ) := by
      have hh := (TauTrack.GrossPrime.Q89.coeff89_rat 89).symm.trans (modularity_E89Q 89).symm
      exact_mod_cast hh
    rw [eq,hv,brandt89_mulVec_phi89_0,ha])
  have ht : E89Q.LFunction 89 = 1 := by
    simpa using LFunction_E89Q_level_pow 1
  simp [h,ht]

open TauTrack.TernarySplit.Q113 TauTrack.MassFormula.Level113 in
theorem positive113 : Positive classList113 psi113_0 E113Q := by
  refine ⟨fun hl hn => eigen113 hl hn,?_⟩
  have eq : brandtMatrix classList113 113 = brandt113 113 := by
    ext i j
    simp only [brandtMatrix,brandt113,classList113,qglueAll113_L]
  have hv : (fun j => (weighted classList113 psi113_0 j : ℚ)) = phi113_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  have h := ramified classList113 psi113_0 (E113Q.LFunction 113)
    (by intro i; rw [eq,brandt113_row_sum (by decide),degree_level (by decide)]) (by
    have ha : lam113_0 113 = (E113Q.LFunction 113 : ℤ) := by
      have hh := (TauTrack.GrossPrime.Q113.coeff113_rat 113).symm.trans (modularity_E113Q 113).symm
      exact_mod_cast hh
    rw [eq,hv,brandt113_mulVec_phi113_0,ha])
  have ht : E113Q.LFunction 113 = 1 := by
    simpa using LFunction_E113Q_level_pow 1
  simp [h,ht]

variable {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]

omit [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))] in
theorem PrimeAt.coprime {d : ℕ} (h : PrimeAt E N D d l) : l.Coprime N :=
  h.prime.coprime_iff_not_dvd.mpr fun hd => h.away
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)

omit [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))] in
theorem Positive.eigen (g : Positive C ψ E) {d : ℕ} (h : PrimeAt E N D d l) :
    Eigen C ψ l (E.LFunction l) := by
  apply g.good h.prime
  intro hd
  have he := (Nat.prime_dvd_prime_iff_eq (hp_prime C) h.prime).mp hd
  exact h.prime.coprime_iff_not_dvd.mp h.coprime (dvd_of_eq he.symm)

theorem Positive.reflection (g : Positive C ψ E)
    (X : ∀ A : Cl, Cycle (point hn hf hi C A) l)
    (hs : ∀ A, (X A).u = (X 1).u ∧ (X A).v = (X 1).v)
    (hl : PrimeAt E N D p l) : Reflects X ψ p :=
  reflected X hs hl.coprime (g.eigen hl) g.fixed p

theorem Positive.singles (g : Positive C ψ E) (U : Pair hn hf hi C l r)
    (hl : PrimeAt E N D p l) (hr : PrimeAt E N D p r) (h2 : p ≠ 2) :
    single U.X ψ hl = 0 ∧ single U.Y ψ hr = 0 :=
  ⟨single_zero _ hl (g.eigen hl) h2 (g.reflection _ U.sameX hl),
    single_zero _ hr (g.eigen hr) h2 (g.reflection _ U.sameY hr)⟩

/-- The same reflection acts on the entire grid, before reduction
and before any moments are taken. -/
theorem Positive.central (g : Positive C ψ E) (U : Pair hn hf hi C l r) {d : ℕ}
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) (A : Cl) :
    let c := CW C hn hf (jacobiSym_eq_neg_one_of_chiD C hf hi)
    ∃ x y, ∀ i j, U.theta ψ (c * A⁻¹) (x-i) (y-j) = U.theta ψ A i j := by
  let c := CW C hn hf (jacobiSym_eq_neg_one_of_chiD C hf hi)
  let B := c * A⁻¹
  have flip : alAct C hf.emod_four_eq_zero_or_one (conjEmbClass C hf.emod_four_eq_zero_or_one
      (point hn hf hi C A)) = point hn hf hi C B :=
    alAct_conjEmbClass_clKAct C hn hf (jacobiSym_eq_neg_one_of_chiD C hf hi) A
  obtain ⟨T⟩ := flip_exists flip
  obtain ⟨x,hx⟩ := T.reflected_point hl.coprime (U.X A) (U.X B)
    ((U.sameX B).1.trans (U.sameX A).1.symm) ((U.sameX B).2.trans (U.sameX A).2.symm) (g.eigen hl)
  obtain ⟨y,hy⟩ := T.reflected_point hr.coprime (U.Y A) (U.Y B)
    ((U.sameY B).1.trans (U.sameY A).1.symm) ((U.sameY B).2.trans (U.sameY A).2.symm) (g.eigen hr)
  refine ⟨x,y,fun i j => ?_⟩
  change U.theta ψ B (x-i) (y-j) = _
  unfold Pair.theta table
  conv_rhs => rw [← g.fixed,← T.label (hl.coprime.mul_left hr.coprime)]
  unfold Neighbour.label
  congr 3
  apply Subtype.ext
  change ((U.X B).pt (x-i)).J ⊓ ((U.Y B).pt (y-j)).J = _
  rw [hx,hy]
  exact (T.carry_glue _ _ U.coprime hl.coprime hr.coprime).symm

end Models

open Definite Bipartite TauTrack.Kolyvagin TauTrack.KolyvaginDeep
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {C₀ : WeierstrassCurve ℤ} [(C₀⁄ℚ).IsElliptic]
    {p q k : ℕ} [Fact p.Prime] [hq : Fact q.Prime] {P : ℤ} {ε : ℕ → ℤ}

theorem Pair.raised_of_positive (U : Pair hn hf hi C l r) {ψ : Fin h → ℤ}
    (hD : D = -(q:ℤ)) (hne : q ≠ 3)
    (hl : PrimeAt (C₀⁄ℚ) N D p l) (hr : PrimeAt (C₀⁄ℚ) N D p r)
    (g : Positive C ψ (C₀⁄ℚ))
    (M : Model K q N (C₀⁄ℚ) W (amplitude C ψ D) P)
    (h : FamilyData W (amplitude C ψ D)) (hd : NumberField.discr K = D)
    (h2 : p ≠ 2)
    (x : Above K l) (y : Above K r)
    (S : Patch (Sum.inl x.w) (Sum.inl y.w) (P : ZMod p) (single U.X ψ hl)
      (single U.Y ψ hr) (U.derived ψ hl hr) (C₀⁄ℚ) N q)
    (R : Realization K (C₀⁄ℚ) N q p k ε P)
    (he : PairedJumps p k (modified R.L ∅)) (hk : 1 < k)
    (h1 : (amplitude C ψ D/2).natAbs.factorization p = 1)
    (hu : IsUnit (U.derived ψ hl hr)) : Model.RaisedAt R 1 := by
  exact U.raised_of_unit hD hne hl hr (g.eigen hl) (g.eigen hr)
    (g.reflection _ U.sameX hl) (g.reflection _ U.sameY hr)
    M h hd h2 x y S R he hk h1 hu

end TauTrack.Corners.InertTwists.Derived
