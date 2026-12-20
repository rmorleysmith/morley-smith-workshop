/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedTrace

/-!
# The mixed derivative at three is visible in every adjacent square

Over F₃ the difference of two adjacent indicators is affine with slope
one. Both constant terms disappear by the Hecke identities. This holds
before and after tracing over the ideal classes.
-/

namespace TauTrack.Corners.InertTwists.Derived
noncomputable section

def delta (i x : ZMod 3) : ZMod 3 := if i = x then 1 else 0

theorem delta_step : ∀ i x : ZMod 3, delta i x - delta i (x+1) = i + (1-x) := by
  decide

variable {m n : ℕ} [NeZero m] [NeZero n]

def bin (a : 3 ∣ m) (b : 3 ∣ n) (f : ZMod m → ZMod n → ZMod 3) (x y : ZMod 3) :=
  ∑ i, ∑ j, delta (ZMod.castHom a (ZMod 3) i) x * delta (ZMod.castHom b (ZMod 3) j) y * f i j

theorem square_eq (a : 3 ∣ m) (b : 3 ∣ n) (f : ZMod m → ZMod n → ZMod 3)
    (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0) (x y : ZMod 3) :
    bin a b f x y - bin a b f (x+1) y - (bin a b f x (y+1) - bin a b f (x+1) (y+1)) =
      moment a b f := by
  let A := ZMod.castHom a (ZMod 3)
  let B := ZMod.castHom b (ZMod 3)
  have h (i j) :
      delta (A i) x * delta (B j) y * f i j - delta (A i) (x+1) * delta (B j) y * f i j -
      (delta (A i) x * delta (B j) (y+1) * f i j - delta (A i) (x+1) * delta (B j) (y+1) * f i j) =
      A i * B j * f i j + A i * (1-y) * f i j + (1-x) * (B j + (1-y)) * f i j := by
    rw [← sub_mul,← sub_mul,← sub_mul,← sub_mul,← sub_mul,← mul_sub,delta_step,delta_step]
    ring
  have zero : ∑ i, ∑ j, (1-x) * (B j + (1-y)) * f i j = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,cols,mul_zero,Finset.sum_const_zero]
  unfold bin moment
  dsimp only [A,B] at h
  simp_rw [← Finset.sum_sub_distrib,h,Finset.sum_add_distrib]
  rw [zero,add_zero]
  have row (i) : ∑ j, A i * (1-y) * f i j = 0 := by rw [← Finset.mul_sum,rows,mul_zero]
  dsimp only [A] at row
  simp_rw [row,Finset.sum_const_zero,add_zero]

end
end TauTrack.Corners.InertTwists.Derived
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


def counts (ψ : Fin h → ℤ) (hl : PrimeAt E N D 3 l) (hr : PrimeAt E N D 3 r)
    (x y : ZMod 3) :=
  ∑ A : Cl, bin hl.order hr.order (fun i j => P.theta ψ A i j) x y

theorem every_square (hl : PrimeAt E N D 3 l) (hr : PrimeAt E N D 3 r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) (x y : ZMod 3) :
    P.counts ψ hl hr x y - P.counts ψ hl hr (x+1) y -
      (P.counts ψ hl hr x (y+1) - P.counts ψ hl hr (x+1) (y+1)) = P.derived ψ hl hr := by
  unfold counts derived
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  obtain ⟨u,v⟩ := margins (P.X A) (P.Y A) P.coprime hl hr el er
  exact square_eq hl.order hr.order (fun i j => (P.theta ψ A i j : ZMod 3)) u v x y

end Pair
end TauTrack.Corners.InertTwists.Derived
