/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedTrace

/-!
# Independence of the conductor pair from all choices of walks

Each walk exhausts the neighbour set by the Brandt row sum. For two
walks Y and X, find in Y the two vertices X(0), X(1). Their index
difference k gives a power of the step of Y. Write that power in the
integral basis 1, ω. Its coefficients are proportional modulo l to those
of the step of X. Otherwise the common source would lie in the common
target by a two-by-two determinant calculation. Their equal indices and
distinctness rule this out.

The proportionality involves only integers and persists at every other
embedding. Thus the same k works in every fibre, although the origin
can vary. Distinctness forces k to be a unit modulo l+1. Independent
choices of both families of walks therefore give associate derivatives.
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

variable {ψ : Fin h → ℤ} {t : ℤ} {e : EmbClass C hd}

theorem Neighbour.in_row (V : Neighbour C i l) (hl : 0 < l) :
    V.J ∈ neighbours C i (V.label hl) l := by
  obtain ⟨g,hg,hJ⟩ := V.normalized hl
  refine ⟨g,⟨fun y hy => V.below ?_,?_⟩,hJ⟩
  · rw [hJ]; exact mul_mem_rmul hy g
  · rw [hg,nrdScaleN]; ring

theorem Cycle.exhaust (X : Cycle e l) (he : Eigen C ψ l t) (V : Neighbour C e.1 l) :
    ∃ z, (X.pt z).J = V.J := by
  let : ∀ j, Fintype (neighbours C e.1 j l) :=
    fun j => (finite_neighbours C e.1 j l).fintype
  let s := Σ j, neighbours C e.1 j l
  let f := fun W : Neighbour C e.1 l => (⟨_, W.J, W.in_row X.prime.pos⟩ : s)
  have card : Fintype.card s = l+1 := by
    unfold s
    rw [Fintype.card_sigma]
    have eq := he.degree e.1
    simp_rw [← count_neighbours C _ _ X.prime.pos,← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card] at eq
    exact_mod_cast eq
  have inj : Function.Injective (fun z => f (X.pt z)) :=
    fun z w h => X.distinct (congrArg (fun t : s => t.2.val) h)
  have hb : Function.Bijective (fun z => f (X.pt z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨inj,(ZMod.card _).trans card.symm⟩
  obtain ⟨z,hz⟩ := hb.2 (f V)
  exact ⟨z,congrArg (fun t : s => t.2.val) hz⟩

theorem Neighbour.equal_of_le {V W : Neighbour C i l} (hl : 0 < l) (h : V.J ≤ W.J) :
    V.J = W.J := by
  have he := AddSubgroup.relIndex_mul_relIndex _ _ _ h W.below
  rw [V.index,W.index] at he
  exact le_antisymm h (AddSubgroup.relIndex_eq_one.mp
    (mul_right_cancel₀ (pow_ne_zero 2 hl.ne') (he.trans (one_mul _).symm)))

open TauCeti.QuadraticOrder
def cm (e : EmbClass C hd) (u v : ℤ) : H := u • 1 + v • omegaCM C e

theorem cm_mem (e : EmbClass C hd) (u v : ℤ) : cm e u v ∈ C.O e.1 :=
  (C.O e.1).add_mem ((C.O e.1).toAddSubgroup.zsmul_mem (C.O e.1).one_mem u)
    ((C.O e.1).toAddSubgroup.zsmul_mem (omega_mem e) v)

theorem cm_pow (C : ClassList N a b h) (hd : D % 4 = 0 ∨ D % 4 = 1) (u v : ℤ) (k : ℕ) :
    ∃ c d, ∀ e : EmbClass C hd, cm e u v ^ k = cm e c d := by
  let x := u • (1 : QuadraticAlgebra ℚ (D:ℚ) 0) + v • generator D
  have hx : x ∈ toSubalgebra D hd :=
    (mem_toSubalgebra_iff D hd _).mpr ⟨u,v,rfl⟩
  obtain ⟨c,d,hcd⟩ := (mem_toSubalgebra_iff D hd _).mp ((toSubalgebra D hd).pow_mem hx k)
  refine ⟨c,d,fun e => ?_⟩
  have hh := congrArg (embRep C hd e).1 hcd
  simp only [x,map_pow,map_add,map_zsmul,map_one] at hh
  exact hh

set_option maxHeartbeats 500000 in
theorem Cycle.steps (X : Cycle e l) (z : ZMod (l+1)) (k : ℕ) :
    (X.pt (z+k)).J =
      rmul (X.pt z).J (cm e X.u X.v ^ k) ⊔ rmul (C.I e.1) ((l:ℚ) : H) := by
  have sub (V : Neighbour C e.1 l) : rmul (C.I e.1) ((l:ℚ) : H) ≤ V.J := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_rmul.mp hy
    rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul]
    exact V.above x hx
  induction k with
  | zero => rw [Nat.cast_zero,add_zero,pow_zero,rmul_one,sup_eq_left.mpr (sub _)]
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,X.step,ih,pow_succ]
    have le : rmul (rmul (C.I e.1) ((l:ℚ) : H)) (cm e X.u X.v) ≤ rmul (C.I e.1) ((l:ℚ) : H) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_rmul.mp hy
      obtain ⟨v,hv,rfl⟩ := mem_rmul.mp hx
      rw [QuaternionAlgebra.mul_coe_eq_smul,smul_mul_assoc,
        ← QuaternionAlgebra.mul_coe_eq_smul]
      exact mul_mem_rmul (C.right_mul _ _ hv _ (cm_mem e _ _)) _
    change rmul (_ ⊔ _) (cm e X.u X.v) ⊔ _ = _
    rw [show ∀ U V : AddSubgroup H, ∀ α, rmul (U ⊔ V) α = rmul U α ⊔ rmul V α from
      fun U V α => AddSubgroup.map_sup U V (AddMonoidHom.mulRight α),rmul_rmul,sup_assoc,sup_eq_right.mpr le]


theorem Neighbour.cancel (Y : Neighbour C i l) (hl : l.Prime) {m : ℤ}
    (hm : ¬ (l:ℤ) ∣ m) {x : H} (hx : x ∈ C.I i) (hmx : m • x ∈ Y.J) : x ∈ Y.J := by
  obtain ⟨a,b,he⟩ := ((Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.mpr hm)
  have h := Y.J.add_mem (Y.J.zsmul_mem (Y.above x hx) a) (Y.J.zsmul_mem hmx b)
  rw [← natCast_zsmul,← mul_smul,← mul_smul,← add_smul,he,one_smul] at h
  exact h

theorem Cycle.nontrivial (X : Cycle e l) :
    (X.pt 0).J ≠ (X.pt 1).J := by
  have : Fact (1 < l+1) := ⟨Nat.succ_lt_succ X.prime.pos⟩
  exact fun h => zero_ne_one (X.distinct h)

theorem Cycle.moves (X : Cycle e l) (z) (x : H) (hx : x ∈ (X.pt z).J) :
    x * cm e X.u X.v ∈ (X.pt (z+1)).J := by
  rw [X.step]
  exact AddSubgroup.mem_sup_left (mul_mem_rmul hx _)

theorem Cycle.second (X : Cycle e l) : ¬ (l:ℤ) ∣ X.v := by
  rintro ⟨d,hd⟩
  apply X.nontrivial
  symm
  apply Neighbour.equal_of_le X.prime.pos
  rw [← zero_add (1 : ZMod (l+1)),X.step]
  apply sup_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_rmul.mp hz
    rw [mul_add,mul_smul_comm,mul_one,mul_smul_comm,hd,mul_smul,natCast_zsmul]
    exact (X.pt 0).J.add_mem ((X.pt 0).J.zsmul_mem hx _)
      ((X.pt 0).above _ ((C.I _).zsmul_mem
        (C.right_mul _ _ ((X.pt 0).below hx) _ (omega_mem e)) _))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_rmul.mp hz
  rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul]
  exact (X.pt 0).above _ hx

theorem Cycle.determinant (X : Cycle e l) (u v : ℤ)
    (h : ∀ x ∈ (X.pt 0).J, x * cm e u v ∈ (X.pt 1).J) :
    (l : ℤ) ∣ X.v * u - v * X.u := by
  by_contra hn
  apply X.nontrivial
  apply Neighbour.equal_of_le X.prime.pos
  intro x hx
  apply (X.pt 1).cancel X.prime hn ((X.pt 0).below hx)
  have hs := X.moves 0 x hx
  rw [zero_add] at hs
  have he := (X.pt 1).J.sub_mem ((X.pt 1).J.zsmul_mem (h x hx) X.v)
    ((X.pt 1).J.zsmul_mem hs v)
  simp only [cm,mul_add,mul_smul_comm,mul_one,smul_add,← mul_smul] at he
  rw [mul_comm X.v v,add_sub_add_right_eq_sub,← sub_smul] at he
  exact he

theorem Cycle.parallel (X : Cycle e l) (z) {u v : ℤ}
    (h : (l : ℤ) ∣ X.v * u - v * X.u) (x : H) (hx : x ∈ (X.pt z).J) :
    x * cm e u v ∈ (X.pt (z+1)).J := by
  obtain ⟨d,hd⟩ := h
  apply (X.pt (z+1)).cancel X.prime X.second
    (C.right_mul _ _ ((X.pt z).below hx) _ (cm_mem e u v))
  have h₁ := (X.pt (z+1)).J.zsmul_mem (X.moves z x hx) v
  have h₂ := (X.pt (z+1)).above _ ((C.I _).zsmul_mem ((X.pt z).below hx) d)
  suffices X.v • (x * cm e u v) - v • (x * cm e X.u X.v) = l • d • x by
    rw [← this] at h₂
    simpa using (X.pt (z+1)).J.add_mem h₂ h₁
  simp only [cm,mul_add,mul_smul_comm,mul_one,smul_add,← mul_smul]
  rw [mul_comm X.v v,add_sub_add_right_eq_sub,← sub_smul,hd,mul_smul,natCast_zsmul]


/-- An ordered pair of corresponding neighbours determines the
projective exponent at every embedding. -/
theorem Cycle.advance (X Y : Cycle e l) {k : ℕ} {u v : ℤ}
    (hp : cm e Y.u Y.v ^ k = cm e u v)
    (hd : (l : ℤ) ∣ X.v * u - v * X.u)
    {z w} (he : (X.pt z).J = (Y.pt w).J) :
    (X.pt (z+1)).J = (Y.pt (w+k)).J := by
  symm
  apply Neighbour.equal_of_le X.prime.pos
  rw [Y.steps,hp,← he]
  apply sup_le
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_rmul.mp ha
    exact X.parallel z hd x hx
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_rmul.mp ha
  rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul]
  exact (X.pt (z+1)).above _ hx

theorem Cycle.iterate (X Y : Cycle e l) {k : ℕ} {u v : ℤ}
    (hp : cm e Y.u Y.v ^ k = cm e u v)
    (hd : (l : ℤ) ∣ X.v * u - v * X.u)
    {w} (he : (X.pt 0).J = (Y.pt w).J) (z : ZMod (l+1)) :
    (X.pt z).J = (Y.pt (k*z+w)).J := by
  suffices ∀ m : ℕ, (X.pt m).J = (Y.pt (k*m+w)).J by simpa using this z.val
  intro m
  induction m with
  | zero => simpa using he
  | succ m ih =>
    push_cast
    rw [mul_add,mul_one,add_right_comm]
    exact X.advance Y hp hd ih

theorem Cycle.shift (X Y : Cycle e l) (he : Eigen C ψ l t)
    (hu : X.u = Y.u) (hv : X.v = Y.v) :
    ∃ w, ∀ z, (X.pt z).J = (Y.pt (z+w)).J := by
  obtain ⟨w,hw⟩ := Y.exhaust he (X.pt 0)
  refine ⟨w,fun z => ?_⟩
  simpa using X.iterate Y (k := 1) (u := X.u) (v := X.v)
    (by rw [hu,hv,pow_one]) (by simp) hw.symm z

set_option maxHeartbeats 500000 in
theorem common_multiplier {ι : Type*} (a : ι) (f : ι → EmbClass C hd)
    (X Y : ∀ A, Cycle (f A) l)
    (hx : ∀ A, (X A).u = (X a).u ∧ (X A).v = (X a).v)
    (hy : ∀ A, (Y A).u = (Y a).u ∧ (Y A).v = (Y a).v)
    (he : Eigen C ψ l t) :
    ∃ (q : (ZMod (l+1))ˣ) (w : ι → ZMod (l+1)), ∀ A z,
      ((X A).pt z).J = ((Y A).pt (q.val*z+w A)).J := by
  choose w hw using fun A => (Y A).exhaust he ((X A).pt 0)
  obtain ⟨b,hb⟩ := (Y a).exhaust he ((X a).pt 1)
  let k := (b - w a).val
  obtain ⟨u,v,hp⟩ := cm_pow C hd (Y a).u (Y a).v k
  have hstep : ((X a).pt 1).J = rmul ((X a).pt 0).J (cm (f a) u v) ⊔
      rmul (C.I (f a).1) ((l:ℚ):H) := by
    rw [← hw,← hp,← (Y a).steps,show w a + (k : ZMod (l+1)) = b by
      rw [show (k : ZMod (l+1)) = b - w a from ZMod.natCast_zmod_val _,add_sub_cancel],hb]
  have hd := (X a).determinant u v fun x h => by
    rw [hstep]
    exact AddSubgroup.mem_sup_left (mul_mem_rmul h _)
  have go (A : ι) (z : ZMod (l+1)) :
      ((X A).pt z).J = ((Y A).pt (k*z+w A)).J :=
    (X A).iterate (Y A) (u := u) (v := v)
      (by rw [(hy A).1,(hy A).2,hp]) (by rw [(hx A).1,(hx A).2]; exact hd)
      (hw A).symm z
  have inj : Function.Injective (fun z : ZMod (l+1) => (k:ZMod (l+1))*z) := by
    intro x y h
    apply (X a).distinct
    dsimp only
    rw [go,go,show (k:ZMod (l+1))*x = k*y from h]
  obtain ⟨m,hm⟩ := Finite.surjective_of_injective inj 1
  exact ⟨⟨k,m,hm,(mul_comm _ _).trans hm⟩,w,go⟩

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

namespace Pair
variable {hn hf hi} (P Q : Pair hn hf hi C l r) {E : WeierstrassCurve ℚ} {d : ℕ}

theorem theta_eq (A : Cl) {x x' y y'}
    (hx : ((P.X A).pt x).J = ((Q.X A).pt x').J)
    (hy : ((P.Y A).pt y).J = ((Q.Y A).pt y').J) :
    P.theta ψ A x y = Q.theta ψ A x' y' := by
  unfold theta table Neighbour.label
  congr 3
  exact Subtype.ext (congrArg₂ (· ⊓ ·) hx hy)

theorem associate (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    ∃ u : (ZMod d)ˣ, P.derived ψ hl hr * u.val = Q.derived ψ hl hr := by
  obtain ⟨u,x,hx⟩ := common_multiplier 1 (point hn hf hi C) P.X Q.X P.sameX Q.sameX el
  obtain ⟨v,y,hy⟩ := common_multiplier 1 (point hn hf hi C) P.Y Q.Y P.sameY Q.sameY er
  obtain ⟨c,hc⟩ := (u.isUnit.map (ZMod.castHom hl.order (ZMod d))).mul
    (v.isUnit.map (ZMod.castHom hr.order (ZMod d)))
  refine ⟨c,?_⟩
  have ht (A : Cl) (i j) := P.theta_eq Q (ψ := ψ) A (hx A i) (hy A j)
  rw [hc, ← Q.reindex hl hr el er u v x y]
  unfold derived
  simp_rw [ht]

theorem unit_iff (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    IsUnit (P.derived ψ hl hr) ↔ IsUnit (Q.derived ψ hl hr) := by
  obtain ⟨u,hu⟩ := P.associate Q hl hr el er
  rw [← hu,IsUnit.mul_iff]
  exact (and_iff_left u.isUnit).symm

theorem same_steps (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (xu : (P.X 1).u = (Q.X 1).u) (xv : (P.X 1).v = (Q.X 1).v)
    (yu : (P.Y 1).u = (Q.Y 1).u) (yv : (P.Y 1).v = (Q.Y 1).v) :
    P.derived ψ hl hr = Q.derived ψ hl hr := by
  choose x hx using fun A => (P.X A).shift (Q.X A) el
    ((P.sameX A).1.trans (xu.trans (Q.sameX A).1.symm))
    ((P.sameX A).2.trans (xv.trans (Q.sameX A).2.symm))
  choose y hy using fun A => (P.Y A).shift (Q.Y A) er
    ((P.sameY A).1.trans (yu.trans (Q.sameY A).1.symm))
    ((P.sameY A).2.trans (yv.trans (Q.sameY A).2.symm))
  have ht (A : Cl) (i j) := P.theta_eq Q (ψ := ψ) A (hx A i) (hy A j)
  rw [← Q.origins hl hr el er x y]
  unfold derived
  simp_rw [ht]

end Pair
end TauTrack.Corners.InertTwists.Derived
