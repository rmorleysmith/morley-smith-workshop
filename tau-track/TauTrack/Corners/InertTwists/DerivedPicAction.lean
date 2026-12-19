/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedPic

/-!
# Translation and inversion of the two-prime table

An arbitrary ring-class translation permutes the base classes while
moving the origins. Inversion also negates both cyclic coordinates.
The traced mixed moment is unchanged in both cases.
-/

open WeierstrassCurve TauCeti NumberField
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived
namespace PicGrid

variable {G B : Type} [CommGroup G] [CommGroup B] {l r : ℕ}
    {ρ : G →* B} (e : Axis l × Axis r ≃* ρ.ker) (σ : Origins ρ)

def translate (t : G) : Origins ρ :=
  ⟨fun b => t * σ.val ((ρ t)⁻¹ * b), fun b => by
    rw [map_mul, σ.property _, mul_inv_cancel_left]⟩

def reflect (t : G) : Origins ρ :=
  ⟨fun b => t / σ.val (b⁻¹ * ρ t), fun b => by
    rw [map_div, σ.property _, div_eq_mul_inv]
    rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]⟩

theorem mul_chart (t : G) (b : B) (x : ZMod (l+1)) (y : ZMod (r+1)) :
    t * chart e σ (b,x,y) = chart e (translate σ t) (ρ t * b,x,y) := by
  change t * (step e x y * σ.val b) = step e x y * (t * σ.val ((ρ t)⁻¹ * (ρ t * b)))
  rw [inv_mul_cancel_left, mul_left_comm]

theorem div_chart (t : G) (b : B) (x : ZMod (l+1)) (y : ZMod (r+1)) :
    t / chart e σ (b,x,y) = chart e (reflect σ t) (ρ t * b⁻¹,-x,-y) := by
  have h : step e (-x) (-y) = (step e x y)⁻¹ :=
    congrArg Subtype.val (map_inv e (Multiplicative.ofAdd x, Multiplicative.ofAdd y))
  change t / (step e x y * σ.val b) = step e (-x) (-y) * (t / σ.val ((ρ t * b⁻¹)⁻¹ * ρ t))
  rw [h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end PicGrid

open PicGrid TauTrack.S75.TwistFricke TauTrack.TernarySplit.General
  TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit TauTrack.GrossPrime
open TauTrack.MassFormula TauTrack.MassFormula.Residue TauTrack.Siegel
open TauTrack.TernarySplit.QuatZ TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {l r d : ℕ} {E : WeierstrassCurve ℚ}
    [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    {hn : D < 0} {hf : Int.IsFundamentalDiscr D}
    {hi : chiD hf (N : ZMod D.natAbs) = -1}

local notation "QK" => QuadraticAlgebra ℚ (D : ℚ) 0
namespace Pair
variable [NeZero l] [NeZero r] (P : Pair hn hf hi C l r)
variable (e : Axis l × Axis r ≃* (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)).ker)
  (σ τ : Origins (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)))

local notation "picProj" => forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)

theorem onPic_mul_moment {ψ : Fin h → ℤ}
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (t : RC QK (l*r)) :
    (∑ A : ClassGroup (𝓞 QK), moment hl.order hr.order
      (fun x y => P.onPic e σ ψ (t * chart e τ (A,x,y)))) = P.derived ψ hl hr := by
  simp only [mul_chart]
  let F (A : ClassGroup (𝓞 QK)) := moment hl.order hr.order
    (fun x y => P.onPic e σ ψ (chart e (PicGrid.translate τ t) (A,x,y)))
  exact (Equiv.sum_comp (Equiv.mulLeft (picProj t)) F).trans
    (P.onPic_moment e σ (PicGrid.translate τ t) hl hr el er)

theorem onPic_div_moment {ψ : Fin h → ℤ}
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r))
    (t : RC QK (l*r)) :
    (∑ A : ClassGroup (𝓞 QK), moment hl.order hr.order
      (fun x y => P.onPic e σ ψ (t / chart e τ (A,x,y)))) = P.derived ψ hl hr := by
  simp only [div_chart]
  let F (A : ClassGroup (𝓞 QK)) := moment hl.order hr.order
    (fun x y => P.onPic e σ ψ (chart e (reflect τ t) (A,-x,-y)))
  refine (((Equiv.inv _).trans (Equiv.mulLeft (picProj t))).sum_comp F).trans ?_
  obtain ⟨u,v,h⟩ := change_origins e σ (reflect τ t)
  simp only [F,h,onPic_apply]
  simpa only [Units.val_neg, Units.val_one, neg_one_mul, map_neg, map_one,
    neg_mul_neg, one_mul, mul_one] using P.reindex hl hr el er (-1) (-1) u v

end Pair
end TauTrack.Corners.InertTwists.Derived
