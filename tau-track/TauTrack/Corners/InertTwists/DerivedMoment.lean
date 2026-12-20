/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteSystem

/-!
# Two cyclic derivatives on a fixed conductor fibre

The theta element is represented by its coefficient function. Its
mixed first moment is the coefficient of XY after replacing the two
generators by 1+X and 1+Y. The marginal Hecke relations make descent
independent of both origins. Changing either generator scales the
answer by a unit. Compare Sweeting, §5.3, Def. 5.3.4 (author version).
-/

open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived


variable {a b d : ℕ} [NeZero a] [NeZero b]

def moment (ha : d ∣ a) (hb : d ∣ b) (f : ZMod a → ZMod b → ZMod d) : ZMod d :=
  ∑ i, ∑ j, ZMod.castHom ha (ZMod d) i * ZMod.castHom hb (ZMod d) j * f i j

/-- An affine reindexing of the two generators. The units are the
multipliers on the old coordinates to obtain the new coordinates. -/
theorem affine (ha : d ∣ a) (hb : d ∣ b) (f : ZMod a → ZMod b → ZMod d)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0)
    (u : (ZMod a)ˣ) (v : (ZMod b)ˣ) (x : ZMod a) (y : ZMod b) :
    moment ha hb (fun i j => f (u.val*i+x) (v.val*j+y)) *
      (ZMod.castHom ha (ZMod d) u.val * ZMod.castHom hb (ZMod d) v.val) =
    moment ha hb f := by
  let A := ZMod.castHom ha (ZMod d)
  let B := ZMod.castHom hb (ZMod d)
  let e := (u.mulLeft).trans (Equiv.addRight x)
  let g := (v.mulLeft).trans (Equiv.addRight y)
  have h (i : ZMod a) (j : ZMod b) :
      A i * B j * f (e i) (g j) * (A u.val * B v.val) =
      (A (e i) - A x) * (B (g j) - B y) * f (e i) (g j) := by
    change _ = (A (u.val*i+x) - A x) * (B (v.val*j+y) - B y) * _
    rw [map_add,map_add,map_mul,map_mul]; ring
  unfold moment
  change (∑ i, ∑ j, A i * B j * f (e i) (g j)) * (A u.val * B v.val) = _
  simp_rw [Finset.sum_mul,h]
  have exch (i) := g.sum_comp (fun j => (A i - A x) * (B j - B y) * f i j)
  simp_rw [exch]
  rw [Equiv.sum_comp e (fun i => ∑ j, (A i - A x) * (B j - B y) * f i j)]
  have hz : ∑ i, ∑ j, A x * B j * f i j = 0 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,cols,mul_zero,Finset.sum_const_zero]
  have hr (i) : (∑ j, (A i - A x) * (B j - B y) * f i j) =
      (∑ j, A i * B j * f i j) - (∑ j, A x * B j * f i j) := by
    simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum,rows,mul_zero,sub_zero]
  simp_rw [hr]
  rw [Finset.sum_sub_distrib,hz,sub_zero]

theorem translate (ha : d ∣ a) (hb : d ∣ b) (f : ZMod a → ZMod b → ZMod d)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0)
    (x : ZMod a) (y : ZMod b) :
    moment ha hb (fun i j => f (i+x) (j+y)) = moment ha hb f := by
  simpa only [Units.val_one,one_mul,map_one,mul_one] using affine ha hb f rows cols 1 1 x y

theorem unit_iff (ha : d ∣ a) (hb : d ∣ b) (f : ZMod a → ZMod b → ZMod d)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0)
    (u : (ZMod a)ˣ) (v : (ZMod b)ˣ) (x : ZMod a) (y : ZMod b) :
    IsUnit (moment ha hb (fun i j => f (u.val*i+x) (v.val*j+y))) ↔
    IsUnit (moment ha hb f) := by
  rw [← affine ha hb f rows cols u v x y,IsUnit.mul_iff]
  exact (and_iff_left ((u.isUnit.map _).mul (v.isUnit.map _))).symm

end TauTrack.Corners.InertTwists.Derived
