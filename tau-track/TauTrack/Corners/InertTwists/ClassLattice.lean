/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ClassInflation

/-!
# The actual lattice d E(H) inside geometric points

A continuous cyclic character cuts out H. Take d congruent to 1 modulo
p killing the torsion in E(H). Mordell–Weil and the absence of rational
p-torsion over H supply such a d. Only torsion is allowed over K.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauTrack.Kolyvagin
noncomputable section
namespace TauTrack.Corners.InertTwists.Capitulation

variable {K : Type} [Field K] {p : ℕ} {V : WeierstrassCurve K}

structure Cover (V : WeierstrassCurve K) (p : ℕ) where
  χ : AbsoluteGaloisGroup K →* Multiplicative (ZMod p)
  cont : Continuous (fun g => (χ g).toAdd.val)
  gen : AbsoluteGaloisGroup K
  generator : (χ gen).toAdd = 1
  k : ℕ
  annihilate : ∀ T : V.PointCoeff, (∀ g ∈ χ.ker, g • T = T) →
    (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → (1+k*p) • T = 0
  base : ∀ T : V.PointCoeff, (∀ g : AbsoluteGaloisGroup K, g • T = T) →
    ∃ n : ℕ, n ≠ 0 ∧ n • T = 0

namespace Cover
variable (H : Cover V p)

def points : AddSubgroup V.PointCoeff where
  carrier := {T | ∀ g ∈ H.χ.ker, g • T = T}
  add_mem' := by
    intro x y hx hy g hg
    rw [smul_add, hx g hg, hy g hg]
  zero_mem' := fun _ _ => smul_zero _
  neg_mem' := by
    intro x hx g hg
    rw [smul_neg, hx g hg]

def lattice : AddSubgroup V.PointCoeff :=
  H.points.map (nsmulAddMonoidHom (α := V.PointCoeff) (1+H.k*p))

theorem stable (g : AbsoluteGaloisGroup K) (x : H.lattice) :
    g • x.val ∈ H.lattice := by
  obtain ⟨y,hy,he⟩ := x.property
  refine ⟨g • y,smul_smul_eq_of_normal (inferInstance : H.χ.ker.Normal) hy g,?_⟩
  change (1+H.k*p) • (g • y) = _
  rw [← he, nsmulAddMonoidHom_apply, smul_comm]

def step : Module.End ℤ H.lattice :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => ⟨H.gen • x.val,H.stable H.gen x⟩
      map_zero' := Subtype.ext (smul_zero H.gen)
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _) }

theorem step_pow (n : ℕ) (x : H.lattice) :
    ((H.step ^ n) x).val = H.gen ^ n • x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' H.gen,mul_apply_eq_comp,mul_smul,← ih]
    rfl

private theorem fixed_kernel (x : H.lattice) (g) (hg : g ∈ H.χ.ker) :
    g • x.val = x.val := by
  obtain ⟨y,hy,he⟩ := x.property
  rw [← he,nsmulAddMonoidHom_apply,smul_comm,hy g hg]

variable [hp : Fact p.Prime]

theorem acts (g : AbsoluteGaloisGroup K) (x : H.lattice) :
    g • x.val = ((H.step ^ (H.χ g).toAdd.val) x).val := by
  rw [H.step_pow]
  apply inv_smul_eq_iff.mp
  rw [← mul_smul]
  apply H.fixed_kernel
  rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,inv_mul_eq_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,H.generator,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem periodic : H.step ^ p = 1 := by
  ext x
  rw [H.step_pow]
  apply H.fixed_kernel
  rw [MonoidHom.mem_ker,map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,H.generator,nsmul_eq_mul,mul_one,ZMod.natCast_self,toAdd_one]

theorem no_fixed (x : H.lattice) (hx : H.step x = x) : x = 0 := by
  have he (g : AbsoluteGaloisGroup K) : g • x.val = x.val := by
    rw [H.acts]
    suffices ∀ n : ℕ, (H.step^n) x = x from congrArg Subtype.val (this _)
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,hx]
  obtain ⟨n,hn,hz⟩ := H.base x.val he
  obtain ⟨y,hy,eq⟩ := x.property
  change (1+H.k*p) • y = x.val at eq
  apply Subtype.ext
  rw [← eq]
  exact H.annihilate y hy ⟨n*(1+H.k*p),Nat.mul_ne_zero hn (by omega),by rw [mul_smul,eq,hz]⟩

def chart : Chart V p H.lattice where
  χ := H.χ
  cont := H.cont
  gen := H.gen
  generator := H.generator
  s := H.step
  period := H.periodic
  fixed := H.no_fixed
  point := H.lattice.subtype
  inj := Subtype.val_injective
  action := H.acts
  clear T ht := ⟨H.k, ⟨(1+H.k*p) • T, T, ht, rfl⟩, rfl⟩

end Cover
end TauTrack.Corners.InertTwists.Capitulation
