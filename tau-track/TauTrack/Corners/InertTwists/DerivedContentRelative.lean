/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedContent

/-!
# The first relative augmentation term

Let π : H → G project a conductor group onto the base class group.
For steps x,y in its kernel, the two Hecke margins place the full
theta element in J², where J is the kernel on group rings. Its
image modulo J³ is any lift of the class-valued leading coefficient
times ([x]−1)([y]−1). The section need only be a map of sets.

This computation works before identifying H with a ring class group.
-/

open Finset
noncomputable section
namespace TauTrack.Corners.InertTwists.Derived.Content

variable {R : Type*} [CommRing R]

theorem linear_power {J : Ideal R} {x : R} (hx : x-1 ∈ J) (n : ℕ) :
    x^n - 1 - (n : R) * (x-1) ∈ J^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Ideal.mul_mem_mul hx hx
    rw [sq] at ih ⊢
    convert (J * J).add_mem (Ideal.mul_mem_left _ x ih) (Ideal.mul_mem_left _ (n:R) h) using 1
    rw [pow_succ,Nat.cast_succ]; ring

theorem step {J : Ideal R} {x y : R} (hx : x-1 ∈ J) (hy : y-1 ∈ J) (i j : ℕ) :
    (x^i-1)*(y^j-1) - ((i:R)*j) * ((x-1)*(y-1)) ∈ J^3 := by
  have ha : y^j-1 ∈ J := by
    have le : J^2 ≤ J := (Ideal.pow_le_pow_right (by decide : 1 ≤ 2)).trans (pow_one J).le
    simpa using J.add_mem (le (linear_power hy j)) (J.mul_mem_left (j:R) hy)
  have l := Ideal.mul_mem_mul (linear_power hx i) ha
  have r := Ideal.mul_mem_mul (J.mul_mem_left (i:R) hx) (linear_power hy j)
  rw [mul_comm J (J^2)] at r
  rw [pow_succ]
  convert (J^2 * J).add_mem l r using 1
  ring

variable {d m n : ℕ} [NeZero m] [NeZero n]

def fibre (x y : R) (f : ZMod m → ZMod n → R) :=
  ∑ i, ∑ j, f i j * (x^i.val * y^j.val)

theorem fibre_lead {J : Ideal R} {x y : R} (hx : x-1 ∈ J) (hy : y-1 ∈ J)
    (f : ZMod m → ZMod n → R) (hr : ∀ i, ∑ j, f i j = 0) (hc : ∀ j, ∑ i, f i j = 0) :
    fibre x y f - (∑ i, ∑ j, (i.val:R) * j.val * f i j) * ((x-1)*(y-1)) ∈ J^3 := by
  have h : fibre x y f = ∑ i, ∑ j, f i j * ((x^i.val - 1) * (y^j.val - 1)) := by
    have u : ∑ i, ∑ j, f i j * y^j.val = 0 := by
      rw [sum_comm]
      simp only [← sum_mul,hc,zero_mul,sum_const_zero]
    have v (i) : ∑ j, f i j * (x^i.val - 1) = 0 := by rw [← sum_mul,hr,zero_mul]
    have he (i j) : f i j * ((x^i.val - 1) * (y^j.val - 1)) =
        f i j * (x^i.val * y^j.val) - f i j * y^j.val - f i j * (x^i.val-1) := by ring
    simp only [he,sum_sub_distrib,v,u,sub_zero,fibre]
  rw [h]
  simp only [sum_mul,← sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
  convert Ideal.mul_mem_left _ (f i j) (step hx hy i.val j.val) using 1
  ring

theorem mapped_lead {J : Ideal R} {x y : R} (hx : x-1 ∈ J) (hy : y-1 ∈ J)
    (a : d ∣ m) (b : d ∣ n) (c : ZMod d →+* R)
    (f : ZMod m → ZMod n → ZMod d) (hr : ∀ i, ∑ j, f i j = 0) (hc : ∀ j, ∑ i, f i j = 0) :
    fibre x y (fun i j => c (f i j)) - c (moment a b f) * ((x-1)*(y-1)) ∈ J^3 := by
  have cast {r : ℕ} [NeZero r] (h : d ∣ r) (i : ZMod r) :
      ZMod.castHom h (ZMod d) i = i.val :=
    (congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val i)).symm.trans (map_natCast _ _)
  simp only [moment,map_sum,map_mul,cast,map_natCast]
  apply fibre_lead hx hy
  · intro i; rw [← map_sum,hr,map_zero]
  · intro j; rw [← map_sum,hc,map_zero]

variable {H G : Type*} [CommGroup H] [CommGroup G] [Fintype G] (π : H →* G)

def rel (d : ℕ) (π : H →* G) := RingHom.ker (MonoidAlgebra.mapDomainRingHom (ZMod d) π)

local notation "U" => MonoidAlgebra.of (ZMod d) H


omit [Fintype G] in
theorem rel_step {x : H} (hx : π x = 1) : U x - 1 ∈ rel d π := by
  rw [rel,RingHom.mem_ker,map_sub,map_one,MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.mapDomain_single,hx]
  exact sub_self _

omit [Fintype G] in
/-- Any preimage of the class element gives the same answer modulo J³. -/
theorem lift_unique {x y : H} (hx : π x = 1) (hy : π y = 1)
    {a b : MonoidAlgebra (ZMod d) H}
    (he : MonoidAlgebra.mapDomainRingHom (ZMod d) π a =
      MonoidAlgebra.mapDomainRingHom (ZMod d) π b) :
    a*((U x-1)*(U y-1)) - b*((U x-1)*(U y-1)) ∈ rel d π ^ 3 := by
  have hab : a - b ∈ rel d π := by rw [rel,RingHom.mem_ker,map_sub,sub_eq_zero]; exact he
  rw [← sub_mul,pow_succ',sq]
  exact Ideal.mul_mem_mul hab (Ideal.mul_mem_mul (rel_step π hx) (rel_step π hy))

/-- Expand each lift only to its linear coordinate on each kernel axis.
Here s is a set-theoretic section and x,y are kernel elements. -/
theorem relative_lead (a : d ∣ m) (b : d ∣ n)
    {x y : H} (hx : π x = 1) (hy : π y = 1)
    (s : G → H) (hs : ∀ g, π (s g) = g)
    (f : G → ZMod m → ZMod n → ZMod d)
    (hr : ∀ g i, ∑ j, f g i j = 0) (hc : ∀ g j, ∑ i, f g i j = 0)
    {L : MonoidAlgebra (ZMod d) H}
    (hl : MonoidAlgebra.mapDomainRingHom (ZMod d) π L = pack (fun g => moment a b (f g))) :
    (∑ g, U (s g) * fibre (U x) (U y) (fun i j =>
      algebraMap (ZMod d) (MonoidAlgebra (ZMod d) H) (f g i j))) -
      L*((U x-1)*(U y-1)) ∈ rel d π ^ 3 := by
  let c := algebraMap (ZMod d) (MonoidAlgebra (ZMod d) H)
  let B := ∑ g, U (s g) * c (moment a b (f g))
  have eq : MonoidAlgebra.mapDomainRingHom (ZMod d) π B =
      MonoidAlgebra.mapDomainRingHom (ZMod d) π L := by
    rw [hl,pack]
    unfold B
    rw [map_sum]
    refine sum_congr rfl fun g _ => ?_
    change MonoidAlgebra.mapDomainRingHom (ZMod d) π
      (MonoidAlgebra.single (s g) 1 * MonoidAlgebra.single 1 _) = _
    rw [MonoidAlgebra.single_mul_single,mul_one,one_mul,MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single,hs]
    rfl
  rw [← sub_add_sub_cancel _ (B*((U x-1)*(U y-1))) _]
  refine (rel d π ^ 3).add_mem ?_ (lift_unique π hx hy eq)
  unfold B
  rw [sum_mul,← sum_sub_distrib]
  refine Ideal.sum_mem _ fun g _ => ?_
  rw [mul_assoc,← mul_sub]
  exact Ideal.mul_mem_left _ _ (mapped_lead (rel_step π hx) (rel_step π hy) a b c (f g) (hr g) (hc g))

end TauTrack.Corners.InertTwists.Derived.Content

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

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

namespace Pair

variable {hn hf hi} (P : Pair hn hf hi C l r) {E : WeierstrassCurve ℚ}
    {ψ : Fin h → ℤ} {d : ℕ}

open Content

variable {H : Type*} [CommGroup H]

/-- Keep the full conductor parameter. The group coordinate of (A,i,j)
is s A times the ith and jth powers of the two steps. -/
def fullTheta (ψ : Fin h → ℤ) (d : ℕ) (s : Cl → H) (x y : H) :
    MonoidAlgebra (ZMod d) H :=
  ∑ A : Cl, ∑ i, ∑ j, MonoidAlgebra.single (s A * (x^i.val * y^j.val))
    (P.theta ψ A i j : ZMod d)

local notation "U" => MonoidAlgebra.of (ZMod d) H

/-- The coefficient in J²/J³ is the class theta lifted along π and
multiplied by the two augmentation differences. This statement uses
an arbitrary lift L and does not assume a group splitting. -/
theorem relative (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (π : H →* Cl) {x y : H} (hx : π x = 1) (hy : π y = 1)
    (s : Cl → H) (hs : ∀ A, π (s A) = A)
    {L : MonoidAlgebra (ZMod d) H}
    (hL : MonoidAlgebra.mapDomainRingHom (ZMod d) π L = P.classTheta ψ hl hr) :
    P.fullTheta ψ d s x y ∈ rel d π ^ 2 ∧
      P.fullTheta ψ d s x y - L*((U x-1)*(U y-1)) ∈ rel d π ^ 3 := by
  let f := fun (A : Cl) i j => (P.theta ψ A i j : ZMod d)
  have h₀ (A : Cl) := margins (P.X A) (P.Y A) P.coprime hl hr el er
  have he := relative_lead π hl.order hr.order hx hy s hs f
    (fun A => (h₀ A).1) (fun A => (h₀ A).2) hL
  have eq : (∑ A : Cl, U (s A) * fibre (U x) (U y) (fun i j =>
      algebraMap (ZMod d) (MonoidAlgebra (ZMod d) H) (f A i j))) = P.fullTheta ψ d s x y := by
    unfold fullTheta fibre
    simp only [mul_sum]
    refine sum_congr rfl fun A _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← map_pow,← map_pow,← map_mul,mul_left_comm,← map_mul,MonoidAlgebra.of_apply]
    change MonoidAlgebra.single (1:H) (f A i j) * MonoidAlgebra.single _ (1:ZMod d) = _
    rw [MonoidAlgebra.single_mul_single,one_mul,mul_one]
  rw [eq] at he
  refine ⟨?_,he⟩
  have hxy := Ideal.mul_mem_mul (rel_step (d := d) π hx) (rel_step (d := d) π hy)
  rw [← sq] at hxy
  simpa using (rel d π ^ 2).add_mem (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) he)
    (Ideal.mul_mem_left _ L hxy)

/-- No lift hypothesis is necessary. Use the same section to lift
each coefficient of the class element to the conductor group. -/
def liftTheta (ψ : Fin h → ℤ) (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (s : Cl → H) : MonoidAlgebra (ZMod d) H :=
  ∑ A : Cl, MonoidAlgebra.single (s A) (P.fibreMoment ψ hl hr A)

theorem liftTheta_map (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (π : H →* Cl) (s : Cl → H) (hs : ∀ A, π (s A) = A) :
    MonoidAlgebra.mapDomainRingHom (ZMod d) π (P.liftTheta ψ hl hr s) =
      P.classTheta ψ hl hr := by
  rw [liftTheta,classTheta,pack,map_sum]
  exact sum_congr rfl fun A _ => by
    rw [MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.mapDomain_single,hs]

theorem relative_section (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (π : H →* Cl) {x y : H} (hx : π x = 1) (hy : π y = 1)
    (s t : Cl → H) (hs : ∀ A, π (s A) = A) (ht : ∀ A, π (t A) = A) :
    P.fullTheta ψ d s x y ∈ rel d π ^ 2 ∧
      Ideal.Quotient.mk (rel d π ^ 3) (P.fullTheta ψ d s x y) =
      Ideal.Quotient.mk (rel d π ^ 3) (P.fullTheta ψ d t x y) := by
  have lift := P.liftTheta_map (ψ := ψ) hl hr π s hs
  obtain ⟨mem,h⟩ := P.relative hl hr el er π hx hy s hs lift
  have k := (P.relative hl hr el er π hx hy t ht lift).2
  exact ⟨mem,(Ideal.Quotient.eq.mpr h).trans (Ideal.Quotient.eq.mpr k).symm⟩

end Pair
end TauTrack.Corners.InertTwists.Derived
