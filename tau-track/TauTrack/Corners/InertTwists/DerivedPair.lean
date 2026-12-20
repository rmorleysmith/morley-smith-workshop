/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedCycle
import TauTrack.Corners.InertTwists.DerivedMoment
import TauTrack.Corners.InertTwists.DerivedFamilies

/-!
# The conductor pair (m,Q) = (lr,1)

Both marginal Hecke identities follow from the single-prime walks,
the neighbour count and the base Brandt eigenline. The mixed derivative
descends on each fibre. The two coordinates here both vary the conductor.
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

open GrossIntegral
variable {e : EmbClass C hd} {ψ : Fin h → ℤ} {s t : ℤ}

def table (ψ : Fin h → ℤ) (X : Cycle e l) (Y : Cycle e r) (hc : l.Coprime r)
    (x : ZMod (l+1)) (y : ZMod (r+1)) : ℤ :=
  weighted C ψ ((glue (X.pt x) (Y.pt y) hc).label (Nat.mul_pos X.prime.pos Y.prime.pos))

theorem swap (X : Cycle e l) (Y : Cycle e r) (hc : l.Coprime r) (x y) :
    table ψ X Y hc x y = table ψ Y X hc.symm y x := by
  unfold table Neighbour.label
  congr 3
  exact Subtype.ext (inf_comm _ _)

theorem row (X : Cycle e l) (Y : Cycle e r) (hc : l.Coprime r)
    (he : Eigen C ψ r t) (x) :
    ∑ y, table ψ X Y hc x y = t * weighted C ψ ((X.pt x).label X.prime.pos) := by
  refine apply_row Y.prime.pos X.prime.pos (X.pt x)
    (fun y => glue (X.pt x) (Y.pt y) hc) (fun _ => inf_le_left) ?_ he
  intro y z hz
  apply Y.distinct
  apply recover_left _ _ (X.pt x) hc.symm
  exact (inf_comm _ _).trans (hz.trans (inf_comm _ _))

theorem column (X : Cycle e l) (Y : Cycle e r) (hc : l.Coprime r)
    (he : Eigen C ψ l s) (y) :
    ∑ x, table ψ X Y hc x y = s * weighted C ψ ((Y.pt y).label Y.prime.pos) := by
  simp_rw [swap X Y hc]
  exact row Y X hc.symm he y

structure PrimeAt (E : WeierstrassCurve ℚ) (N : ℕ) (D : ℤ) (d l : ℕ) : Prop where
  prime : l.Prime
  away : ¬ l ∣ 2*N*d
  inert : jacobiSym D l = -1
  order : d ∣ l+1
  trace : (d : ℤ) ∣ E.LFunction l

variable {E : WeierstrassCurve ℚ} {d : ℕ}

theorem margins (X : Cycle e l) (Y : Cycle e r) (hc : l.Coprime r)
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    (∀ x, ∑ y, (table ψ X Y hc x y : ZMod d) = 0) ∧
    (∀ y, ∑ x, (table ψ X Y hc x y : ZMod d) = 0) := by
  constructor
  · intro x
    rw [← Int.cast_sum,row X Y hc er,Int.cast_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr.trace,zero_mul]
  · intro y
    rw [← Int.cast_sum,column X Y hc el,Int.cast_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hl.trace,zero_mul]

theorem descend (X : Cycle e l) (Y : Cycle e r) (hc : l.Coprime r)
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (x : ZMod (l+1)) (y : ZMod (r+1)) :
    moment hl.order hr.order (fun i j => table ψ X Y hc (i+x) (j+y)) =
    moment hl.order hr.order (fun i j => table ψ X Y hc i j) := by
  obtain ⟨a,b⟩ := margins X Y hc hl hr el er
  exact translate hl.order hr.order (fun i j => (table ψ X Y hc i j : ZMod d)) a b x y

end TauTrack.Corners.InertTwists.Derived
