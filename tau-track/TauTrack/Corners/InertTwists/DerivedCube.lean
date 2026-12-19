/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedThree

/-!
# Mixed moments in arbitrary dimension

The axes may have different sizes. Vanishing of every coordinate sum
kills every term missing a variable, hence makes the top multilinear
moment invariant under independent translations. Over F₃ this moment
equals the alternating sum over the corners of any adjacent cube in
the compressed table. The argument only needs the marginal relations.
-/

namespace TauTrack.Corners.InertTwists.Derived.Cube
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {R : Type*} [CommRing R]

/-- Fix all coordinates except one, and sum over that axis. -/
def Balanced (f : (∀ i, X i) → R) : Prop :=
  ∀ i x, ∑ u : X i, f (Function.update x i u) = 0

/-- Mixed coefficient with one linear weight on every axis. -/
def mixed (A : ∀ i, X i → R) (f : (∀ i, X i) → R) :=
  ∑ x, (∏ i, A i (x i)) * f x

variable {f : (∀ i, X i) → R}

theorem Balanced.missing (h : Balanced f) (i : ι) (w : (∀ i, X i) → R)
    (hw : ∀ x u, w (Function.update x i u) = w x) :
    ∑ x, w x * f x = 0 := by
  let e := Equiv.piSplitAt i X
  rw [← e.symm.sum_comp (fun x => w x * f x), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hx : Nonempty (X i)
  · obtain ⟨b⟩ := hx
    let x := e.symm (b,a)
    have eq (u : X i) : e.symm (u,a) = Function.update x i u := by
      apply e.injective
      rw [e.apply_symm_apply]
      refine Prod.ext (by simp [e, Equiv.piSplitAt]) ?_
      funext j
      change a j = Function.update x i u j.val
      rw [Function.update_of_ne j.property]
      exact (congrFun (congrArg Prod.snd (e.apply_symm_apply (b,a))) j).symm
    simp_rw [eq, hw, ← Finset.mul_sum, h i x, mul_zero]
  · let : IsEmpty (X i) := not_nonempty_iff.mp hx
    simp

theorem Balanced.shift (h : Balanced f) (A : ∀ i, X i → R) (b : ι → R) :
    mixed (fun i u => A i u + b i) f = mixed A f := by
  unfold mixed
  simp_rw [Fintype.prod_add (fun i => A i _) b, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single (Finset.univ : Finset ι)]
  · simp
  · intro s _ hs
    obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs)
    apply h.missing i
    intro x u
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i by grind)]
  · simp

theorem Balanced.affine (h : Balanced f) (A : ∀ i, X i → R) (a b : ι → R) :
    mixed (fun i u => a i * A i u + b i) f = (∏ i, a i) * mixed A f := by
  rw [h.shift (fun i u => a i * A i u) b]
  simp only [mixed, Finset.prod_mul_distrib, mul_assoc, Finset.mul_sum]

section Compression
variable [DecidableEq R] {J : ι → Type*} [∀ i, Fintype (J i)]

/-- Bin the table by the reduced coordinates. -/
def cell (A : ∀ i, X i → R) (f : (∀ i, X i) → R) (x : ι → R) :=
  ∑ u, (∏ i, if A i (u i) = x i then (1 : R) else 0) * f u

/-- Take one linear combination of bins on each axis, then tensor them.
If the weight seen at coordinate t is t plus a constant, all lower
terms drop out. -/
theorem Balanced.read (h : Balanced f) (A : ∀ i, X i → R)
    (w v : ∀ i, J i → R) (b : ι → R)
    (hw : ∀ i t, ∑ j, w i j * (if t = v i j then (1 : R) else 0) = t + b i) :
    ∑ s : ∀ i, J i, (∏ i, w i (s i)) * cell A f (fun i => v i (s i)) = mixed A f := by
  simp only [cell, Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm, ← h.shift A b]
  unfold mixed
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i j =>
    w i j * (if A i (u i) = v i j then (1:R) else 0))]
  simp_rw [hw]

end Compression

/-- The sign for the tensor product of forward subtractions. -/
def sign (s : ι → Bool) : ZMod 3 := ∏ i, if s i then (-1 : ZMod 3) else 1

def corner (x : ι → ZMod 3) (s : ι → Bool) (i : ι) := if s i then x i + 1 else x i

/-- Every adjacent cube has the same alternating sum. The origin gets
positive sign. For two axes this is the orientation of Derived.square_eq. -/
theorem every_cube (A : ∀ i, X i → ZMod 3) {f : (∀ i, X i) → ZMod 3}
    (h : Balanced f) (x : ι → ZMod 3) :
    ∑ s : ι → Bool, sign s * cell A f (corner x s) = mixed A f := by
  apply h.read (J := fun _ => Bool) A (fun _ j => if j then -1 else 1)
    (fun i j => if j then x i + 1 else x i) (fun i => 1 - x i)
  intro i t
  rw [Fintype.sum_bool]
  simpa only [delta, sub_eq_neg_add, Bool.false_eq_true, ite_true, ite_false, neg_one_mul, one_mul] using delta_step t (x i)

/-- Sum over any finite family of fibres, including a trace over CM classes.
The origin of the adjacent cube can be different on every fibre. -/
theorem trace_cube {Y : Type*} [Fintype Y] (A : ∀ i, X i → ZMod 3)
    {F : Y → (∀ i, X i) → ZMod 3} (h : ∀ y, Balanced (F y)) (x : Y → ι → ZMod 3) :
    ∑ s : ι → Bool, sign s * (∑ y, cell A (F y) (corner (x y) s)) =
      ∑ y, mixed A (F y) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => every_cube A (h y) (x y)

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- The signed binomial row of order p−1 is constant. -/
theorem choose_top (k : ℕ) (hk : k < p) :
    (((p-1).choose k : ℕ) : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : p.choose (k+1) = (p-1).choose k + (p-1).choose (k+1) := by
      simpa [Nat.sub_add_cancel hp.out.pos] using Nat.choose_succ_succ (p-1) k
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_choose_self (Nat.succ_ne_zero k) hk)
    rw [e,Nat.cast_add,ih (by omega)] at h
    rw [pow_succ,mul_neg_one]
    exact eq_neg_of_add_eq_zero_right h

/-- One row below the constant row the signed weights are precisely
1,2,...,p−1,0. -/
theorem choose_linear (k : ℕ) (hk : k < p) :
    (-1 : ZMod p)^k * ((p-2).choose k : ℕ) = (k : ZMod p) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (p-1).choose (k+1) = (p-2).choose k + (p-2).choose (k+1) := by
      rw [← Nat.choose_succ_succ,show (p-2).succ = p-1 by omega]
    have h : (-1 : ZMod p)^(k+1) * ((p-1).choose (k+1) : ℕ) = 1 := by
      rw [choose_top _ hk, ← mul_pow]
      simp
    rw [e,Nat.cast_add,mul_add,pow_succ, mul_neg_one, neg_mul, ih (by omega)] at h
    rw [pow_succ,mul_neg_one,Nat.cast_succ]
    apply sub_eq_iff_eq_add'.mp
    simpa only [sub_eq_neg_add] using h

/-- Coefficients of the (p−2)nd finite difference with the origin
positive. The last bin in the period has weight zero. -/
def weight (j : ZMod p) := (-1 : ZMod p)^j.val * ((p-2).choose j.val : ℕ)

theorem weight_eq (j : ZMod p) : weight j = j + 1 := by
  unfold weight
  rw [choose_linear _ j.val_lt,ZMod.natCast_zmod_val]

/-- At any prime the mixed moment is recovered by differencing p−2
times on every axis of the compressed table, at any origin. -/
theorem every_prime (A : ∀ i, X i → ZMod p) {f : (∀ i, X i) → ZMod p}
    (h : Balanced f) (x : ι → ZMod p) :
    ∑ s : ι → ZMod p, (∏ i, weight (s i)) * cell A f (x+s) = mixed A f := by
  apply h.read (J := fun _ => ZMod p) A (fun _ => weight)
    (fun i j => x i + j) (fun i => 1 - x i)
  intro i t
  rw [Finset.sum_eq_single (t - x i)]
  · rw [add_sub_cancel, ite_eq_left rfl, mul_one,weight_eq]
    ring
  · intro j _ hne
    rw [ite_eq_right (show t ≠ x i + j from fun he => hne (by rw [he,add_sub_cancel_left])), mul_zero]
  · simp



variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Two axes, with their possibly different cyclic lengths. -/
def Axes (m n : ℕ) : Bool → Type
  | true => ZMod m
  | false => ZMod n

instance axesFinite (i : Bool) : Fintype (Axes m n i) := by
  cases i
  · exact inferInstanceAs (Fintype (ZMod n))
  · exact inferInstanceAs (Fintype (ZMod m))

def axisPair (a : p ∣ m) (b : p ∣ n) : ∀ i, Axes m n i → ZMod p
  | true => ZMod.castHom a (ZMod p)
  | false => ZMod.castHom b (ZMod p)

def asPair (f : ZMod m → ZMod n → ZMod p) (x : ∀ i, Axes m n i) := f (x true) (x false)

theorem pair_balanced (f : ZMod m → ZMod n → ZMod p)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0) :
    Balanced (asPair f) := by
  intro i x
  cases i
  · simp only [asPair,Function.update_self,Function.update_of_ne (by decide : true ≠ false)]
    exact rows (x true)
  · simp only [asPair,Function.update_self,Function.update_of_ne (by decide : false ≠ true)]
    exact cols (x false)

theorem pair_mixed (a : p ∣ m) (b : p ∣ n) (f : ZMod m → ZMod n → ZMod p) :
    mixed (axisPair a b) (asPair f) = moment a b f := by
  let e : (∀ i, Axes m n i) ≃ (ZMod m × ZMod n) :=
    ⟨fun u => (u true, u false),fun z i => match i with
      | true => z.1
      | false => z.2, fun u => by funext i; cases i <;> rfl, fun _ => rfl⟩
  unfold mixed
  rw [← e.symm.sum_comp (fun x => (∏ i, axisPair a b i (x i)) * asPair f x), Fintype.sum_prod_type]
  simp only [Fintype.prod_bool]
  rfl

/-- All-prime recovery of the original mixed moment.
For p = 3 this reads an adjacent square of the compressed table.
For p = 5 this takes a third difference on both axes. -/
theorem pair_difference (a : p ∣ m) (b : p ∣ n) (f : ZMod m → ZMod n → ZMod p)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0)
    (x : Bool → ZMod p) :
    (∑ s : Bool → ZMod p, (∏ i, weight (s i)) * cell (axisPair a b) (asPair f) (x+s)) =
      moment a b f :=
  (every_prime _ (pair_balanced f rows cols) x).trans (pair_mixed a b f)

end Prime
end
end TauTrack.Corners.InertTwists.Derived.Cube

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

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

namespace Pair

variable {hn hf hi} (P : Pair hn hf hi C l r) {E : WeierstrassCurve ℚ}
    {ψ : Fin h → ℤ} {d : ℕ}



open TauTrack.Corners.InertTwists.Derived.Cube

/-- Compressed CM trace at any prime. For p = 3, the bins have the
same meaning as in Pair.counts, indexed by a pair of residues. -/
def bins {p : ℕ} [Fact p.Prime] (ψ : Fin h → ℤ)
    (hl : PrimeAt E N D p l) (hr : PrimeAt E N D p r) (x : Bool → ZMod p) :=
  ∑ A : Cl, cell (axisPair hl.order hr.order) (asPair (fun i j => P.theta ψ A i j)) x

theorem difference {p : ℕ} [Fact p.Prime] (hl : PrimeAt E N D p l) (hr : PrimeAt E N D p r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) (x : Bool → ZMod p) :
    (∑ s : Bool → ZMod p, (∏ i, weight (s i)) * P.bins ψ hl hr (x+s)) =
      P.derived ψ hl hr := by
  unfold bins derived
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  obtain ⟨u,v⟩ := margins (P.X A) (P.Y A) P.coprime hl hr el er
  exact pair_difference hl.order hr.order (fun i j => (P.theta ψ A i j : ZMod p)) u v x

end Pair
end TauTrack.Corners.InertTwists.Derived
