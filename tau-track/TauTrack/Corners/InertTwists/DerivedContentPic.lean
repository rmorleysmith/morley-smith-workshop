/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedContentRelative
import TauTrack.Corners.InertTwists.DerivedPic

/-!
# Leading term of the transported Picard-group table

Use the two relative Artin coordinates on the actual Picard group.
The coefficient function is the transported table of DerivedPic.
An independent identification of that table with a geometric Gross
orbit is outside this calculation.
-/

open Finset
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

open PicGrid Content
variable [NeZero l] [NeZero r]

local notation "QK" => QuadraticAlgebra ℚ (D : ℚ) 0
local notation "π" => forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)
local notation "H" => RC QK (l*r)
local notation "U" => MonoidAlgebra.of (ZMod d) H

variable (e : Axis l × Axis r ≃* (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)).ker)
  (σ τ : Origins (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)))

def picTheta (ψ : Fin h → ℤ) (d : ℕ) : MonoidAlgebra (ZMod d) H :=
  P.fullTheta ψ d σ.val (step e 1 0) (step e 0 1)

theorem picTheta_coeff (ψ : Fin h → ℤ) (d : ℕ) (g : H) :
    (P.picTheta e σ ψ d).coeff g = (P.onPic e σ ψ g : ZMod d) := by
  let α := Cl × ZMod (l+1) × ZMod (r+1)
  have h : P.picTheta e σ ψ d =
      ∑ a : α, MonoidAlgebra.single (chart e σ a)
        (P.onPic e σ ψ (chart e σ a) : ZMod d) := by
    unfold α
    rw [Fintype.sum_prod_type]
    unfold picTheta fullTheta
    refine sum_congr rfl fun A _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [onPic_apply,chart_eq,mul_comm (σ.val A)]
  rw [h,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    sum_eq_single ((chart e σ).symm g)]
  · simp
  · intro a _ hn
    have ha : chart e σ a ≠ g := fun he => hn ((chart e σ).eq_symm_apply.mpr he)
    simp [MonoidAlgebra.coeff_single,ha]
  · simp

theorem picTheta_relative (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (g : Positive C ψ E) :
    P.picTheta e σ ψ d ∈ rel d π ^ 2 ∧
    P.picTheta e σ ψ d - P.liftTheta ψ hl hr τ.val *
      ((U (step e 1 0)-1)*(U (step e 0 1)-1)) ∈ rel d π ^ 3 :=
  P.relative hl hr (g.eigen hl) (g.eigen hr) π (forget_step e 1 0)
    (forget_step e 0 1) σ.val σ.property (P.liftTheta_map hl hr π τ.val τ.property)

theorem picTheta_intrinsic (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (g : Positive C ψ E) :
    Ideal.Quotient.mk (rel d π ^ 3) (P.picTheta e σ ψ d) =
      Ideal.Quotient.mk (rel d π ^ 3) (P.picTheta e τ ψ d) :=
  (P.relative_section hl hr (g.eigen hl) (g.eigen hr) π (forget_step e 1 0)
    (forget_step e 0 1) σ.val τ.val σ.property τ.property).2

/-- Specialize to the actual two prime restriction isomorphisms.
Only the exceptional unit discriminants are excluded. -/
theorem picTheta_actual (hd : D ≠ -4 ∧ D ≠ -3)
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) (g : Positive C ψ E) :
    let e₀ := P.picAxes hd hl hr
    P.picTheta e₀ σ ψ d ∈ rel d π ^ 2 ∧
      Ideal.Quotient.mk (rel d π ^ 3) (P.picTheta e₀ σ ψ d) =
      Ideal.Quotient.mk (rel d π ^ 3) (P.liftTheta ψ hl hr τ.val *
        ((U (step e₀ 1 0)-1)*(U (step e₀ 0 1)-1))) := by
  obtain ⟨a,b⟩ := P.picTheta_relative (P.picAxes hd hl hr) σ τ hl hr g
  exact ⟨a,Ideal.Quotient.eq.mpr b⟩

end Pair
end TauTrack.Corners.InertTwists.Derived
