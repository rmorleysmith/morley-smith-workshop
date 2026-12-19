/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedJet
import TauTrack.Corners.InertTwists.DerivedWalkReflect

/-!
# What reflection does to the next coefficient on the definite side

For two reflected fibres the sum of the coefficients of X²Y is
the mixed moment multiplied by (first reflection offset − 1).
Offsets may vary with the CM class. They must stay inside the trace.
-/

open Finset MvPolynomial
noncomputable section
namespace TauTrack.Corners.InertTwists.Derived.Jet

variable {m n d : ℕ} [NeZero m] [NeZero n]

def twoOne : Bool →₀ ℕ := Finsupp.single true 2 + Finsupp.single false 1

theorem twice_choose (i : ℕ) :
    2 * (i.choose 2 : ZMod d) = (i : ZMod d) * (i - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ,mul_add,ih]
    ring

theorem cubic (a : d ∣ m) (b : d ∣ n) (f : ZMod m → ZMod n → ZMod d) :
    2 * (pair f).coeff twoOne =
      ∑ i, ∑ j, (ZMod.castHom a (ZMod d) i * (ZMod.castHom a (ZMod d) i - 1)) *
        ZMod.castHom b (ZMod d) j * f i j := by
  have cast {r : ℕ} [NeZero r] (h : d ∣ r) (i : ZMod r) :
      ZMod.castHom h (ZMod d) i = i.val := by
    exact (congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val i)).symm.trans (map_natCast _ _)
  rw [pair,coeff_series,Fintype.sum_prod_type]
  have e : twoOne true = 2 := by simp [twoOne]
  have e' : twoOne false = 1 := by simp [twoOne]
  simp only [Fintype.prod_bool,ite_true,Bool.false_eq_true,ite_false,Finset.mul_sum,
    cast,e,e',Nat.choose_one_right]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← twice_choose]
  ring

set_option maxHeartbeats 800000 in
theorem reflected_cubic (a : d ∣ m) (b : d ∣ n) (h2 : IsUnit (2 : ZMod d))
    (f g : ZMod m → ZMod n → ZMod d)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0)
    (x : ZMod m) (y : ZMod n) (ref : ∀ i j, g (x-i) (y-j) = f i j) :
    (pair f).coeff twoOne + (pair g).coeff twoOne =
      (ZMod.castHom a (ZMod d) x - 1) * moment a b f := by
  let A := ZMod.castHom a (ZMod d)
  let B := ZMod.castHom b (ZMod d)
  apply h2.mul_left_cancel
  rw [mul_add,cubic a b,cubic a b]
  let z := fun i j => A i * (A i - 1) * B j * g i j
  have rev : (∑ i, ∑ j, z i j) = ∑ i, ∑ j, z (x-i) (y-j) := by
    symm
    apply Fintype.sum_equiv (Equiv.subLeft x)
    intro i
    exact Fintype.sum_equiv (Equiv.subLeft y) _ _ fun _ => rfl
  rw [rev]
  have hz : ∑ i, ∑ j, A x * (A x - 1) * B j * f i j = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,cols,mul_zero,Finset.sum_const_zero]
  let w := fun i => A (x-i) * (A (x-i) - 1) * B y
  have hw : ∑ i, ∑ j, w i * f i j = 0 := by
    simp only [← Finset.mul_sum,rows,mul_zero,Finset.sum_const_zero]
  conv_rhs => rw [← sub_zero (2 * _),← hz,← add_zero (_ - _),← hw]
  simp only [moment,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [z,w,ref,A,B,map_sub]
  ring

theorem translated_cubic (a : d ∣ m) (b : d ∣ n) (h2 : IsUnit (2 : ZMod d))
    (f : ZMod m → ZMod n → ZMod d)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0)
    (t : ZMod m) :
    (pair (fun i j => f (i+t) j)).coeff twoOne =
      (pair f).coeff twoOne - ZMod.castHom a (ZMod d) t * moment a b f := by
  let g := fun i j => f (-i) (-j)
  have eq := reflected_cubic a b h2 f g rows cols 0 0 (by simp [g])
  have col (j) : ∑ i, f (i+t) j = 0 :=
    (Equiv.sum_comp (Equiv.addRight t) (fun i => f i j)).trans (cols j)
  have tr := reflected_cubic a b h2 (fun i j => f (i+t) j) g
    (fun i => rows (i+t)) col (-t) 0 (by simp [g,sub_eq_add_neg,add_comm])
  have same := translate a b f rows cols t 0
  simp only [add_zero] at same
  rw [same,map_neg] at tr
  rw [map_zero] at eq
  linear_combination tr - eq

end TauTrack.Corners.InertTwists.Derived.Jet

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

/-- The cubic coefficient is determined by an offset-weighted trace
of the individual mixed moments. The ordinary trace alone omits the offsets. -/
theorem cubic_trace (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) :
    let c := CW C hn hf (jacobiSym_eq_neg_one_of_chiD C hf hi)
    ∃ (x : Cl → ZMod (l+1)) (y : Cl → ZMod (r+1)),
      (∀ A i j, P.theta ψ (c * A⁻¹) (x A-i) (y A-j) = P.theta ψ A i j) ∧
      2 * (P.polynomial ψ d).coeff Jet.twoOne + P.derived ψ hl hr =
        ∑ A : Cl, ZMod.castHom hl.order (ZMod d) (x A) *
          moment hl.order hr.order (fun i j => P.theta ψ A i j) := by
  intro c
  let e : Cl ≃ Cl := (Equiv.inv Cl).trans (Equiv.mulLeft c)
  choose x y hxy using fun A => g.central P hl hr A
  refine ⟨x,y,hxy,?_⟩
  let f := fun A i j => (P.theta ψ A i j : ZMod d)
  let H := fun A => (Jet.pair (f A)).coeff Jet.twoOne
  have eq : (P.polynomial ψ d).coeff Jet.twoOne = ∑ A, H A := by
    rw [polynomial,coeff_sum]
  rw [eq,two_mul]
  have twice : (∑ A, H A) + (∑ A, H A) = ∑ A, (H A + H (e A)) := by
    rw [sum_add_distrib,e.sum_comp H]
  rw [twice,derived,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  obtain ⟨u,v⟩ := margins (P.X A) (P.Y A) P.coprime hl hr (g.eigen hl) (g.eigen hr)
  have refl : ∀ i j, f (e A) (x A-i) (y A-j) = f A i j :=
    fun i j => congrArg (fun n : ℤ => (n : ZMod d)) (hxy A i j)
  have t := Jet.reflected_cubic hl.order hr.order h2 (f A) (f (e A)) u v (x A) (y A) refl
  unfold H
  rw [t,sub_mul,one_mul,sub_add_cancel]

/-- Move only the first origin, keeping the actual generators. -/
def rebase (x : Cl → ZMod (l+1)) : Pair hn hf hi C l r where
  coprime := P.coprime
  X := fun A => { P.X A with
    pt := fun i => (P.X A).pt (i + x A)
    distinct := fun _ _ he => add_right_cancel ((P.X A).distinct he)
    step := fun i => by
      rw [add_right_comm i 1 (x A)]
      exact (P.X A).step _ }
  Y := P.Y
  sameX := P.sameX
  sameY := P.sameY

theorem rebase_coeff (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) (x : Cl → ZMod (l+1)) :
    (P.rebase x).derived ψ hl hr = P.derived ψ hl hr ∧
    ((P.rebase x).polynomial ψ d).coeff Jet.twoOne =
      (P.polynomial ψ d).coeff Jet.twoOne - ∑ A : Cl,
      ZMod.castHom hl.order (ZMod d) (x A) *
        moment hl.order hr.order (fun i j => P.theta ψ A i j) := by
  have both (A : Cl) := margins (P.X A) (P.Y A) P.coprime hl hr (g.eigen hl) (g.eigen hr)
  constructor
  · apply sum_congr rfl
    intro A _
    have eq := translate hl.order hr.order (fun i j => P.theta ψ A i j)
      (both A).1 (both A).2 (x A) 0
    simp only [add_zero] at eq
    exact eq
  · rw [polynomial,polynomial,coeff_sum,coeff_sum,← sum_sub_distrib]
    exact sum_congr rfl fun A _ => Jet.translated_cubic hl.order hr.order h2
      (fun i j => P.theta ψ A i j) (both A).1 (both A).2 (x A)

/-- Keep the mixed coefficient fixed and multiply X²Y by any scalar,
including zero, using genuine changes of origins on the CM walks. -/
theorem cubic_rebase (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) (k : ZMod d) :
    ∃ t : Cl → ZMod (l+1), (P.rebase t).derived ψ hl hr = P.derived ψ hl hr ∧
      ((P.rebase t).polynomial ψ d).coeff Jet.twoOne =
        k * (P.polynomial ψ d).coeff Jet.twoOne := by
  obtain ⟨x,y,_,eq⟩ := P.cubic_trace hl hr h2 g
  let A := ZMod.castHom hl.order (ZMod d)
  obtain ⟨u,hu⟩ := h2.exists_right_inv
  choose t ht using fun a : Cl => ZMod.castHom_surjective hl.order
    ((1-k) * u * (A (x a) - 1))
  obtain ⟨same,tr⟩ := P.rebase_coeff hl hr h2 g t
  refine ⟨t,same,?_⟩
  rw [tr]
  simp_rw [ht,mul_assoc ((1-k) * u)]
  rw [← mul_sum]
  simp_rw [sub_mul (A _) 1,one_mul]
  rw [sum_sub_distrib]
  unfold A
  rw [← eq]
  unfold derived
  rw [add_sub_cancel_right]
  linear_combination -(1-k) * (P.polynomial ψ d).coeff Jet.twoOne * hu

/-- At odd modulus the attainable cubic coefficients form exactly
the ideal generated by the individual mixed moments. -/
theorem cubic_range (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) (z : ZMod d) :
    (∃ t : Cl → ZMod (l+1), ((P.rebase t).polynomial ψ d).coeff Jet.twoOne = z) ↔
    ∃ u : Cl → ZMod d, z = ∑ A : Cl, u A *
      moment hl.order hr.order (fun i j => P.theta ψ A i j) := by
  obtain ⟨s,_,hs⟩ := P.cubic_rebase hl hr h2 g 0
  rw [zero_mul, (P.rebase_coeff hl hr h2 g s).2] at hs
  have base := sub_eq_zero.mp hs
  let φ := ZMod.castHom hl.order (ZMod d)
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨fun A => φ (s A) - φ (t A),?_⟩
    rw [(P.rebase_coeff hl hr h2 g t).2,base]
    simp only [sub_mul,sum_sub_distrib,φ]
  rintro ⟨u,rfl⟩
  choose t ht using fun A : Cl => ZMod.castHom_surjective hl.order (φ (s A) - u A)
  refine ⟨t,?_⟩
  rw [(P.rebase_coeff hl hr h2 g t).2,base,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← sub_mul,ht]
  unfold φ
  rw [sub_sub_cancel]

/-- In a field there are just two cases. One nonzero fibre gives
every residue. Otherwise all origins give zero. -/
theorem cubic_dichotomy [Fact d.Prime] (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) (z : ZMod d) :
    (∃ t : Cl → ZMod (l+1), ((P.rebase t).polynomial ψ d).coeff Jet.twoOne = z) ↔
    z = 0 ∨ ∃ A : Cl, moment hl.order hr.order
      (fun i j => P.theta ψ A i j) ≠ 0 := by
  rw [P.cubic_range hl hr h2 g]
  let M := fun A => moment hl.order hr.order (fun i j => P.theta ψ A i j)
  change (∃ u : Cl → ZMod d, z = ∑ A, u A * M A) ↔ z = 0 ∨ ∃ A, M A ≠ 0
  constructor
  · rintro ⟨u,rfl⟩
    by_cases e : ∀ A, M A = 0
    · exact Or.inl (by simp [e])
    exact Or.inr (not_forall.mp e)
  rintro (rfl | ⟨a,ha⟩)
  · exact ⟨fun _ => 0,by simp⟩
  refine ⟨fun b => if a = b then z / M a else 0,?_⟩
  rw [sum_eq_single a]
  · simp [ha]
  · intro b _ h
    simp [Ne.symm h]
  · simp

end Pair
end TauTrack.Corners.InertTwists.Derived
