/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedPair

/-!
# Theta coefficients and the trace of the conductor derivative

For each class of the maximal quadratic order choose one walk for each
prime. On the resulting grid the coefficient function uses the original
weighted Brandt eigenfunction. The trace sums one derivative per class,
without dividing by the order of either cyclic group.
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

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

def point (C : ClassList N a b h) (A : Cl) : EmbClass C hf.emod_four_eq_zero_or_one :=
  (clK_equiv_EmbClassPos C hn hf (jacobiSym_eq_neg_one_of_chiD C hf hi) A).1

/-- The input is one prime walk per class, at each of the two primes.
Keep the same quadratic generator along each axis as the class varies. -/
structure Pair (C : ClassList N a b h) (l r : ℕ) where
  coprime : l.Coprime r
  X : ∀ A : Cl, Cycle (point hn hf hi C A) l
  Y : ∀ A : Cl, Cycle (point hn hf hi C A) r
  sameX : ∀ A, (X A).u = (X 1).u ∧ (X A).v = (X 1).v
  sameY : ∀ A, (Y A).u = (Y 1).u ∧ (Y A).v = (Y 1).v

namespace Pair

variable {hn hf hi} (P : Pair hn hf hi C l r) {E : WeierstrassCurve ℚ}
    {ψ : Fin h → ℤ} {d : ℕ}

def theta (ψ : Fin h → ℤ) (A : Cl) :=
  table ψ (P.X A) (P.Y A) P.coprime

def derived (ψ : Fin h → ℤ) (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) : ZMod d :=
  ∑ A : Cl, moment hl.order hr.order (fun x y => P.theta ψ A x y)

theorem reindex (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (u : (ZMod (l+1))ˣ) (v : (ZMod (r+1))ˣ)
    (x : Cl → ZMod (l+1)) (y : Cl → ZMod (r+1)) :
    (∑ A : Cl, moment hl.order hr.order
      (fun i j => P.theta ψ A (u.val*i+x A) (v.val*j+y A))) *
      (ZMod.castHom hl.order (ZMod d) u.val * ZMod.castHom hr.order (ZMod d) v.val) =
      P.derived ψ hl hr := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  obtain ⟨a,b⟩ := margins (P.X A) (P.Y A) P.coprime hl hr el er
  exact affine hl.order hr.order (fun i j => (P.theta ψ A i j : ZMod d)) a b u v (x A) (y A)

theorem origins (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (x : Cl → ZMod (l+1)) (y : Cl → ZMod (r+1)) :
    (∑ A : Cl, moment hl.order hr.order (fun i j => P.theta ψ A (i+x A) (j+y A))) =
      P.derived ψ hl hr := by
  simpa only [Units.val_one,one_mul,map_one,mul_one] using P.reindex hl hr el er 1 1 x y

theorem generators (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (u : (ZMod (l+1))ˣ) (v : (ZMod (r+1))ˣ)
    (x : Cl → ZMod (l+1)) (y : Cl → ZMod (r+1)) :
    IsUnit (∑ A : Cl, moment hl.order hr.order
      (fun i j => P.theta ψ A (u.val*i+x A) (v.val*j+y A))) ↔ IsUnit (P.derived ψ hl hr) := by
  rw [← P.reindex hl hr el er u v x y, IsUnit.mul_iff]
  exact (and_iff_left ((u.isUnit.map _).mul (v.isUnit.map _))).symm

end Pair
end TauTrack.Corners.InertTwists.Derived
