/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedTrace

/-!
# CM walks from the arithmetic of the original class list

At an odd inert prime l away from N, choose a generator g of the
multiplicative group of the quadratic residue field extension. Its
projective period is l+1. The same g works at every oriented embedding.

The matrix presentation of the right order comes from MatrixLift.
To pass to the ideal I, polarize its scaled norm. If all norm values
vanished mod l, the expansion of one by the two opposite bimodules
would force l to divide two. Thus some u has invertible normalized
norm, and multiplication by its scaled adjugate identifies the ideal
and the right order modulo l. This also works when l divides the
norm of the chosen representative I.

Use the first column after right multiplication by g^(-z) as a quotient
map to the residue plane. Its kernel gives the z-th neighbour. Equality
of two kernels forces the intervening power of g to be a scalar by
nonsquareness of D. The kernel of the matrix reduction gives the exact
integral recurrence, including cyclic wraparound.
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

local notation "F" => ZMod l
local notation "M" => Matrix (Fin 2) (Fin 2) (ZMod l)
local notation "K" => QuadraticAlgebra (ZMod l) (D : ZMod l) 0

section
variable [hl : Fact l.Prime] [hd' : Fact (¬ IsSquare (D : ZMod l))]
local instance : Fact (∀ r : ZMod l, r^2 ≠ (D : ZMod l) + 0 * r) :=
  ⟨fun r hr => hd'.out ⟨r, by simpa [sq] using hr.symm⟩⟩

variable (D l) in
def gen : Kˣ :=
  let : Fintype K := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (D : F) 0).symm
  Classical.choose (IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ))

theorem gen_order : orderOf (gen D l) = (l+1)*(l-1) := by
  let : Fintype K := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (D : F) 0).symm
  have h := Classical.choose_spec (IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ))
  change orderOf (gen D l) = Nat.card Kˣ at h
  rw [h,Nat.card_units,Nat.card_congr (QuadraticAlgebra.equivProd (D : F) 0),
    Nat.card_prod,Nat.card_zmod]
  have := hl.out.one_lt
  rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
  omega

theorem scalar_period (n : ℕ) (h : (gen D l).val ^ n ∈ (algebraMap F K).range) :
    l+1 ∣ n := by
  obtain ⟨x,hx⟩ := h
  have hn : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n (gen D l).ne_zero (hx.symm.trans (map_zero _))
  have he : (gen D l) ^ (n*(l-1)) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,pow_mul,← hx,← map_pow,ZMod.pow_card_sub_one_eq_one hn,map_one]
    rfl
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [gen_order] at hd
  exact (Nat.mul_dvd_mul_iff_right (Nat.sub_pos_of_lt hl.out.one_lt)).mp hd

theorem gen_period : (gen D l).val ^ (l+1) ∈ (algebraMap F K).range := by
  let : CharP K l := charP_of_injective_ringHom (algebraMap F K).injective l
  have h : (gen D l).val ^ (l+1) ∈ (⊥ : Subfield K) := by
    rw [Subfield.mem_bot_iff_pow_eq_self K l]
    have he := pow_orderOf_eq_one (gen D l)
    rw [gen_order] at he
    have h' := congrArg Units.val he
    rw [Units.val_pow_eq_pow_val,pow_mul,Units.val_one] at h'
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hl.out.pos]
    rw [pow_succ,h',one_mul]
  exact (bot_le : (⊥ : Subfield K) ≤ (algebraMap F K).fieldRange) h

variable (B : Matrix (Fin 2) (Fin 2) (ZMod l)) (hb : B * B = (D : ZMod l) • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)))
def rep (hb : B * B = (D : F) • (1 : M)) : K →ₐ[F] M :=
  QuadraticAlgebra.lift ⟨B, by simp [hb]⟩

theorem rep_scalar (x : K) (h : rep B hb x 1 0 = 0) : x ∈ (algebraMap F K).range := by
  have hne : B 1 0 ≠ 0 := by
    intro he
    have hu := congrFun (congrFun hb 0) 0
    simp [Matrix.mul_apply,Fin.sum_univ_two,he] at hu
    exact hd'.out ⟨B 0 0,hu.symm⟩
  simp [rep,QuadraticAlgebra.lift_apply_apply,hne] at h
  refine ⟨x.re,?_⟩
  ext <;> simp [h]

def base (z : ZMod (l+1)) := ((gen D l).val ^ z.val)⁻¹

theorem base_ne (z : ZMod (l+1)) : base (D := D) z ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (gen D l).ne_zero)

theorem base_step (z : ZMod (l+1)) :
    ∃ u : F, u ≠ 0 ∧ (gen D l).val * base (D := D) (z+1) =
      algebraMap F K u * base (D := D) z := by
  have : Fact (1 < l+1) := ⟨Nat.succ_lt_succ hl.out.pos⟩
  have h := z.val_lt
  unfold base
  rw [ZMod.val_add,ZMod.val_one]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with he|he
  · obtain ⟨u,hu⟩ := gen_period (D := D) (l := l)
    refine ⟨u,?_,?_⟩
    · rintro rfl
      exact pow_ne_zero _ (gen D l).ne_zero (hu.symm.trans (map_zero _))
    change z.val + 1 = l+1 at he
    rw [he,Nat.mod_self,pow_zero,inv_one,mul_one,hu,congrArg (fun n => (gen D l).val ^ n) he.symm,pow_succ',mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (gen D l).ne_zero),mul_one]
  · exact ⟨1,one_ne_zero,by rw [Nat.mod_eq_of_lt he,pow_succ,mul_inv_rev,
      ← mul_assoc,mul_inv_cancel₀ (gen D l).ne_zero,map_one]⟩

end

/-- A reduction of I/lI to two-by-two matrices, compatible with both orders. -/
structure Chart (C : ClassList N a b h) (i : Fin h) (l : ℕ) where
  R : C.O i →+* Matrix (Fin 2) (Fin 2) (ZMod l)
  f : C.I i →+ Matrix (Fin 2) (Fin 2) (ZMod l)
  onto : Function.Surjective f
  kernel : ∀ x, f x = 0 → ∃ y : C.I i, x = l • y
  left : ∀ (o : C.O 0) (x : C.I i), ∃ Y,
    f ⟨o.val*x.val,C.left_mul i _ o.property _ x.property⟩ = Y * f x
  right : ∀ (x : C.I i) (o : C.O i),
    f ⟨x.val*o.val,C.right_mul i _ x.property _ o.property⟩ = f x * R o

namespace Chart
variable [hl : Fact l.Prime] [hd' : Fact (¬ IsSquare (D : ZMod l))]
local instance : Fact (∀ r : ZMod l, r^2 ≠ (D : ZMod l) + 0 * r) :=
  ⟨fun r hr => hd'.out ⟨r, by simpa [sq] using hr.symm⟩⟩
variable (T : Chart C i l) (φ : QuadraticAlgebra (ZMod l) (D : ZMod l) 0 →ₐ[ZMod l]
    Matrix (Fin 2) (Fin 2) (ZMod l))

def proj (z : ZMod (l+1)) : C.I i →+ (Fin 2 → F) where
  toFun x j := (T.f x * φ (base z)) j 0
  map_zero' := by funext; simp
  map_add' x y := by funext; simp [add_mul]

theorem proj_surj (z : ZMod (l+1)) : Function.Surjective (T.proj φ z) := by
  intro v
  let Y : M := fun j _ => v j
  obtain ⟨x,hx⟩ := T.onto (Y * φ (base z)⁻¹)
  refine ⟨x,?_⟩
  funext j
  change (T.f x * φ (base z)) j 0 = v j
  rw [hx,mul_assoc,← map_mul,inv_mul_cancel₀ (base_ne z),map_one,mul_one]

def pt (z : ZMod (l+1)) : Neighbour C i l where
  J := (T.proj φ z).ker.map (C.I i).subtype
  below := by rintro _ ⟨x,_,rfl⟩; exact x.property
  above := by
    intro y hy
    refine ⟨l • (⟨y,hy⟩ : C.I i),?_,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [map_nsmul]
    funext j
    simp
  left := by
    rintro o ho _ ⟨x,hx,rfl⟩
    obtain ⟨Y,hY⟩ := T.left ⟨o,ho⟩ x
    refine ⟨⟨o*x.val,C.left_mul i _ ho _ x.property⟩,?_,rfl⟩
    change T.proj φ z x = 0 at hx
    apply AddMonoidHom.mem_ker.mpr
    dsimp only at hY
    funext j
    change (T.f ⟨o*x.val,C.left_mul i _ ho _ x.property⟩ * φ (base z)) j 0 = 0
    rw [hY,mul_assoc,Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (congrFun hx k)
  index := by
    rw [AddSubgroup.relIndex]
    have he : ((T.proj φ z).ker.map (C.I i).subtype).addSubgroupOf (C.I i) =
        (T.proj φ z).ker := by
      ext x
      constructor
      · rintro ⟨y,hy,hxy⟩
        exact (show y = x from Subtype.ext hxy) ▸ hy
      · intro hx; exact ⟨x,hx,rfl⟩
    rw [he,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (T.proj_surj φ z)]
    simp

theorem mem (z : ZMod (l+1)) (x : C.I i) :
    x.val ∈ (T.pt φ z).J ↔ ∀ j, (T.f x * φ (base z)) j 0 = 0 := by
  constructor
  · rintro ⟨y,hy,hxy⟩
    have he : y = x := Subtype.ext hxy
    subst y
    exact fun j => congrFun (AddMonoidHom.mem_ker.mp hy) j
  · exact fun h => ⟨x,AddMonoidHom.mem_ker.mpr (funext h),rfl⟩

theorem distinct (hs : ∀ x, φ x 1 0 = 0 → x ∈ (algebraMap F K).range) :
    Function.Injective fun z => (T.pt φ z).J := by
  suffices ∀ z w, (T.pt φ z).J = (T.pt φ w).J → w.val ≤ z.val → z = w by
    intro z w h
    exact (le_total z.val w.val).elim (fun a => (this w z h.symm a).symm) (this z w h)
  intro z w he hw
  let Y : M := fun _ j => if j = 1 then 1 else 0
  obtain ⟨x,hx⟩ := T.onto (Y * φ ((gen D l).val ^ z.val))
  have hv : x.val ∈ (T.pt φ z).J := by
    rw [T.mem,hx,mul_assoc,← map_mul,base,
      mul_inv_cancel₀ (pow_ne_zero _ (gen D l).ne_zero),map_one,mul_one]
    intro j; simp [Y]
  rw [he,T.mem,hx,mul_assoc,← map_mul,base,← pow_sub₀ _ (gen D l).ne_zero hw] at hv
  have h0 := hv 0
  rw [Matrix.mul_apply,Fin.sum_univ_two] at h0
  simp only [Y,show (0:Fin 2) ≠ 1 by decide,ite_false,ite_true,zero_mul,one_mul,zero_add] at h0
  have hd := scalar_period _ (hs _ h0)
  have hlt : z.val - w.val < l+1 := lt_of_le_of_lt (Nat.sub_le _ _) z.val_lt
  exact ZMod.val_injective _ (by have := Nat.eq_zero_of_dvd_of_lt hd hlt; omega)

theorem walk (g : C.O i) (hg : T.R g = φ (gen D l).val) (z : ZMod (l+1)) :
    (T.pt φ (z+1)).J = rmul (T.pt φ z).J g.val ⊔ rmul (C.I i) ((l : ℚ) : H) := by
  have compat (x : C.I i) : x.val*g.val ∈ (T.pt φ (z+1)).J ↔ x.val ∈ (T.pt φ z).J := by
    obtain ⟨u,hu,he⟩ := base_step (D := D) z
    let y : C.I i := ⟨x.val*g.val,C.right_mul i _ x.property _ g.property⟩
    change y.val ∈ _ ↔ _
    rw [T.mem,T.mem,show T.f y = T.f x * T.R g from T.right x g,hg,mul_assoc,← map_mul,he,
      map_mul,φ.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm]
    simp [hu]
  apply le_antisymm
  · intro y hy
    let v : C.I i := ⟨y,(T.pt φ (z+1)).below hy⟩
    obtain ⟨x,hx⟩ := T.onto (T.f v * φ (gen D l).val⁻¹)
    let w : C.I i := ⟨x.val*g.val,C.right_mul i _ x.property _ g.property⟩
    have hw : T.f (v-w) = 0 := by
      rw [map_sub,show T.f w = T.f x * T.R g from T.right x g,hx,hg,mul_assoc,
        ← map_mul,inv_mul_cancel₀ (gen D l).ne_zero,map_one,mul_one,sub_self]
    obtain ⟨a,ha⟩ := T.kernel _ hw
    have he : y - x.val*g.val = l • a.val := congrArg Subtype.val ha
    have h₁ := (T.pt φ (z+1)).above _ a.property
    rw [← he] at h₁
    have h₂ : x.val ∈ (T.pt φ z).J := (compat x).mp (by
      simpa using (T.pt φ (z+1)).J.sub_mem hy h₁)
    rw [← sub_add_cancel y (x.val*g.val),he]
    exact AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_right ⟨a.val,a.property,by
        change a.val * (((l:ℚ) : _)) = _
        rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul]⟩)
      (AddSubgroup.mem_sup_left ⟨x.val,h₂,rfl⟩)
  · apply sup_le
    · rintro _ ⟨x,hx,rfl⟩
      exact (compat ⟨x,(T.pt φ z).below hx⟩).mpr hx
    rintro _ ⟨x,hx,rfl⟩
    change x * (((l:ℚ) : H)) ∈ _
    rw [QuaternionAlgebra.mul_coe_eq_smul,Nat.cast_smul_eq_nsmul]
    exact (T.pt φ (z+1)).above _ hx
end Chart

/-- The norms of an invertible bimodule are primitive at every odd
prime. Polarize the scaled norm and use the expansion of one as a
sum of products of elements from the two opposite bimodules. -/
theorem primitive (C : ClassList N a b h) (i : Fin h) (hl : l.Prime) (hl2 : l ≠ 2) :
    ∃ u ∈ bimodN C 0 i, ∃ n : ℕ, qnrd u = nrdScaleN C 0 i * n ∧ ¬ l ∣ n := by
  by_contra! hn
  let S := AddSubgroup.zmultiples (l • (1 : H))
  have h₁ (x) (hx : x ∈ bimodN C 0 i) : adjN C 0 i x * x ∈ S := by
    obtain ⟨k,hk⟩ := bimodN_nrd_nat C hx
    obtain ⟨d,hd⟩ := hn x hx k hk
    rw [adjN_mul_self_of_qnrd C hk,hd,Nat.cast_smul_eq_nsmul,mul_comm,mul_smul]
    exact S.nsmul_mem (AddSubgroup.mem_zmultiples _) d
  have h₂ : (1:H) + adjN C i i 1 ∈ S := by
    refine AddSubgroup.closure_induction (p := fun z _ => z + adjN C i i z ∈ S)
      ?_ ?_ ?_ ?_ (one_mem_bimodN_mul_symm C i 0)
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      let z := adjN C i 0 x
      have hz : z ∈ bimodN C 0 i := adjN_mem_bimodN C hx
      have hxy := S.sub_mem (S.sub_mem (h₁ (z+y) ((bimodN C 0 i).add_mem hz hy))
        (h₁ z hz)) (h₁ y hy)
      have hadd : adjN C 0 i (z+y) = x + adjN C 0 i y := by
        rw [show adjN C 0 i (z+y) = adjN C 0 i z + adjN C 0 i y by simp [adjN,smul_add]]
        exact congrArg (· + _) (adjN_invol C i 0 x)
      rw [adjN_mul_eq (j := 0)]
      rw [hadd,show adjN C 0 i z = x from adjN_invol C i 0 x,add_mul,mul_add,mul_add] at hxy
      convert hxy using 1
      dsimp [z]; abel
    · simp [adjN]
    · intro x y _ _ hx hy
      convert S.add_mem hx hy using 1
      simp only [adjN,star_add,smul_add]; abel
    · intro x _ hx
      simpa [adjN,add_comm] using S.neg_mem hx
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h₂
  have he := congrArg QuaternionAlgebra.re hk
  simp [adjN] at he
  apply hl2
  apply (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
  have hd : (l : ℤ) ∣ (2:ℤ) := by
    refine ⟨k,?_⟩
    have hq : (2:ℚ) = l * (k : ℚ) := by linarith
    exact_mod_cast hq
  exact_mod_cast hd

theorem bimod_eq_I (C : ClassList N a b h) (i : Fin h) : bimodN C 0 i = C.I i := by
  ext x
  rw [mem_bimodN_iff,C.I_zero]
  exact ⟨fun h => by simpa using h 1 (C.O 0).one_mem, fun hx o ho => C.left_mul i o ho x hx⟩

theorem exists_chart (C : ClassList N a b h) (i : Fin h) (hl : l.Prime)
    (hl2 : l ≠ 2) (hlN : l ≠ N) : Nonempty (Chart C i l) := by
  obtain ⟨U⟩ := exists_matrixUnits_of_glue (C.glue i i) (C.n_glue_diag i)
    (C.latt_glue_diag i) (C.star_mem i) hl hlN
  let R := matRepOfMatrixUnits (classList_intOrder C i) hl.pos U
  have onto : Function.Surjective R := matRepOfMatrixUnits_surjective _ _ U
  have ker (x : C.O i) : R x = 0 ↔ ∃ y : C.O i, x = l • y := by
    rw [matRepOfMatrixUnits_eq_zero_iff, toRes_eq_zero_iff]
    exact exists_congr fun y => by rw [nsmul_eq_mul]
  obtain ⟨u,hu,n,hn,hc⟩ := primitive C i hl hl2
  obtain ⟨d,c,he⟩ : IsCoprime (l:ℤ) (n:ℤ) := by exact_mod_cast hl.coprime_iff_not_dvd.mpr hc
  let v := c • adjN C 0 i u
  have hv := (bimodN C i 0).zsmul_mem (adjN_mem_bimodN C hu) c
  have hde : c * n = 1 - (l:ℤ) * d := by linarith
  have huv : u * v = (1 - (l:ℤ) * d) • (1:H) := by
    rw [← hde,mul_smul,natCast_zsmul]
    dsimp [v]
    rw [mul_smul_comm,self_mul_adjN_of_qnrd C hn,Nat.cast_smul_eq_nsmul]
  have hvu : v * u = (1 - (l:ℤ) * d) • (1:H) := by
    rw [← hde,mul_smul,natCast_zsmul]
    dsimp [v]
    rw [smul_mul_assoc,adjN_mul_self_of_qnrd C hn,Nat.cast_smul_eq_nsmul]
  rw [bimod_eq_I] at hu
  let g : C.I i →+ C.O i := {
    toFun := fun x => ⟨v*x.val,by
      change _ ∈ (C.O i).toAddSubgroup
      rw [← bimodN_self]
      exact bimodN_mul C hv ((bimod_eq_I C i).symm ▸ x.property)⟩
    map_zero' := by apply Subtype.ext; simp
    map_add' := fun _ _ => by apply Subtype.ext; simp [mul_add] }
  let lift (y : C.O i) : C.I i := ⟨u*y.val,C.right_mul i _ hu _ y.property⟩
  have section_eq (x : C.I i) : lift (g x) = x - l • (d • x) := by
    apply Subtype.ext
    change u * (v * x.val) = x.val - l • (d • x.val)
    rw [← mul_assoc,huv,smul_mul_assoc,one_mul,sub_smul,one_smul,mul_smul,natCast_zsmul]
  have reverse (y : C.O i) : R (g (lift y)) = R y := by
    apply sub_eq_zero.mp
    rw [← map_sub,ker]
    refine ⟨-(d • y),Subtype.ext ?_⟩
    change v * (u * y.val) - y.val = l • (-(d • y.val))
    rw [← mul_assoc,hvu,smul_mul_assoc,one_mul,sub_smul,one_smul,mul_smul,natCast_zsmul]
    rw [smul_neg]; abel
  let f := R.toAddMonoidHom.comp g
  have right (x : C.I i) (o : C.O i) :
      f ⟨x.val*o.val,C.right_mul i _ x.property _ o.property⟩ = f x * R o := by
    change R _ = R _ * R _
    rw [← map_mul]
    exact congrArg R (Subtype.ext (mul_assoc v x.val o.val).symm)
  refine ⟨⟨R,f,?_,?_,?_,right⟩⟩
  · intro Y
    obtain ⟨y,hy⟩ := onto Y
    exact ⟨lift y,(reverse y).trans hy⟩
  · intro x hx
    obtain ⟨y,hy⟩ := (ker (g x)).mp hx
    have hx := section_eq x
    rw [hy] at hx
    have he : lift (l • y) = l • lift y := Subtype.ext (mul_smul_comm _ _ _)
    rw [he] at hx
    exact ⟨lift y + d • x,by rw [smul_add,hx]; abel⟩
  · intro o x
    let m : C.I i →+ C.I i := {
      toFun := fun y => ⟨o.val * y.val,C.left_mul i _ o.property _ y.property⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun _ _ => by apply Subtype.ext; simp [mul_add] }
    let t : C.I i := m ⟨u,hu⟩
    refine ⟨f t,?_⟩
    change f (m x) = f t * R (g x)
    rw [← right]
    have he : (⟨t.val * (g x).val,C.right_mul i _ t.property _ (g x).property⟩ : C.I i) =
        m (lift (g x)) := Subtype.ext (mul_assoc _ _ _)
    rw [he,section_eq,map_sub,map_nsmul,map_sub,map_nsmul]
    simp [← Nat.cast_smul_eq_nsmul (R := F)]

open TauCeti.QuadraticOrder

/-- The *same* integral step works for every positive or negative
orientation, even for classes whose norm is divisible by l. -/
theorem cycles (C : ClassList N a b h) (hd : D % 4 = 0 ∨ D % 4 = 1) (hn : D < 0)
    (hl : l.Prime) (hl2 : l ≠ 2) (hlN : l ≠ N) (hin : jacobiSym D l = -1) :
    ∃ u v : ℤ, ∀ e : EmbClass C hd, ∃ X : Cycle e l, X.u = u ∧ X.v = v := by
  have : Fact l.Prime := ⟨hl⟩
  have : Fact (¬ IsSquare (D : F)) :=
    ⟨(legendreSym.eq_neg_one_iff l).mp ((jacobiSym.legendreSym.to_jacobiSym l D).trans hin)⟩
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective (gen D l).val.re
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective (gen D l).val.im
  refine ⟨x - y * D, y * 2, fun e => ?_⟩
  obtain ⟨T⟩ := exists_chart C e.1 hl hl2 hlN
  let f := embRep C hd e
  let δ : C.O e.1 := ⟨f.1 ⟨0,1⟩,(delta_mem_and_props C hn hd f).1⟩
  have hδ : δ*δ = D • (1 : C.O e.1) := by
    apply Subtype.ext
    change δ.val * δ.val = D • (1:H)
    rw [show δ.val * δ.val = ((D:ℚ) : H) from
      (delta_mem_and_props C hn hd f).2.2.2.2.1,← Int.cast_smul_eq_zsmul ℚ D]
    rw [← QuaternionAlgebra.coe_mul_eq_smul,mul_one]
  let B := T.R δ
  have hb : B*B = (D:F) • (1 : M) := by
    rw [Int.cast_smul_eq_zsmul]
    unfold B
    rw [← map_mul,hδ,map_zsmul,map_one]
  let φ := rep B hb
  let w := x • (1 : C.O e.1) + y • δ
  have hw : T.R w = φ (gen D l).val := by
    unfold w φ rep
    rw [map_add,map_zsmul,map_one,map_zsmul,QuadraticAlgebra.lift_apply_apply,
      ← hx,← hy,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
  have hw' : w.val = (x-y*D) • (1:H) + (y*2) • omegaCM C e := by
    have ht : (⟨0,1⟩ : QuadraticAlgebra ℚ (D:ℚ) 0) =
        (2:ℤ) • generator D + (-D:ℤ) • (1 : QuadraticAlgebra ℚ (D:ℚ) 0) := by
      ext <;> simp [generator]
      ring
    change x • (1:H) + y • f.1 ⟨0,1⟩ = _ + _ • f.1 (generator D)
    rw [ht,map_add,map_zsmul,map_zsmul,map_one,smul_add,← mul_smul,← mul_smul,
      mul_neg,neg_smul,sub_smul]
    abel
  exact ⟨⟨hl,T.pt φ,T.distinct φ (rep_scalar B hb),_,_,
    fun z => hw' ▸ T.walk φ w hw z⟩,rfl,rfl⟩

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

/-- The entire two-prime grid can be constructed on the original list.
No level-raising theorem or choice of neighbours is an input. -/
theorem pair_nonempty (C : ClassList N a b h) {E : WeierstrassCurve ℚ} {d : ℕ}
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) (hne : l ≠ r) :
    Nonempty (Pair hn hf hi C l r) := by
  have axis {m} (hm : PrimeAt E N D d m) :=
    cycles C hf.emod_four_eq_zero_or_one hn hm.prime
      (fun eq => hm.away (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
      (fun eq => hm.away (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) hm.inert
  obtain ⟨u,v,X⟩ := axis hl
  obtain ⟨s,t,Y⟩ := axis hr
  choose X hX using fun A => X (point hn hf hi C A)
  choose Y hY using fun A => Y (point hn hf hi C A)
  exact ⟨⟨hl.prime.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hl.prime hr.prime).mp h)),X,Y,
    fun A => ⟨(hX A).1.trans (hX 1).1.symm,(hX A).2.trans (hX 1).2.symm⟩,
    fun A => ⟨(hY A).1.trans (hY 1).1.symm,(hY A).2.trans (hY 1).2.symm⟩⟩⟩

end TauTrack.Corners.InertTwists.Derived
