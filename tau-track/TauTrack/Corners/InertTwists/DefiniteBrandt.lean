/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefinitePlaces
import TauTrack.Corners.InertTwists.GrossIntegral

/-!
# The definite arithmetic required at a raised level

The existing ClassList contains a proof that its level is prime.
Use its ideal, norm and class action conventions without that field.
Both the Hecke matrices and the CM orbit refer to the same ideals.
-/

open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

/-- Ideal representatives for a definite algebra of finite discriminant M.
Anisotropy at every finite prime fixes the ramification set. The norm
forms are tied to the actual inverse-ideal products. -/
structure Orders (M : ℕ) where
  a : ℚ
  b : ℚ
  neg : a < 0 ∧ b < 0
  ramified : ∀ (l : ℕ) [Fact l.Prime], l ∣ M ↔
    ∀ x : ℍ[ℚ_[l], (a : ℚ_[l]), 0, (b : ℚ_[l])], qnrd x = 0 → x = 0
  h : ℕ
  [nonzero : NeZero h]
  O : Fin h → Subring ℍ[ℚ,a,0,b]
  integral : ∀ i, IntOrder (O i)
  maximal : ∀ i R, IntOrder R → O i ≤ R → O i = R
  I : Fin h → AddSubgroup ℍ[ℚ,a,0,b]
  base : I 0 = (O 0).toAddSubgroup
  inside : ∀ i, I i ≤ (O 0).toAddSubgroup
  left : ∀ i, ∀ x ∈ O 0, ∀ y ∈ I i, x*y ∈ I i
  right : ∀ i x, x ∈ O i ↔ ∀ y ∈ I i, y*x ∈ I i
  classes : ∀ J : AddSubgroup ℍ[ℚ,a,0,b], J ≠ ⊥ → J ≤ (O 0).toAddSubgroup →
    (∀ x ∈ O 0, ∀ y ∈ J, x*y ∈ J) → ∃! i, ∃ g, qnrd g ≠ 0 ∧ J = rmul (I i) g
  n : Fin h → ℕ
  pos : ∀ i, 0 < n i
  index : ∀ i, (I i).relIndex (O 0).toAddSubgroup = n i ^ 2
  θ : ThetaBrandtData M (Fin h)
  units : ∀ i, Nat.card (O i)ˣ = 2 * θ.w i
  basis : Fin h → Fin h → Fin 4 → ℍ[ℚ,a,0,b]
  lattice : ∀ i j, latt (basis i j) = prodLatt (n i : ℚ)⁻¹ (I i) (I j)
  gram : ∀ i j r t, (((θ.L i j).G r t : ℤ) : ℚ) =
    2 * qpolar (basis i j r) (basis i j t) * n i / n j

attribute [instance] Orders.nonzero

/-- One conductor-one Gross orbit. The underlying ideal class of each
translate is certified by ideal multiplication followed by a principal
right translate, as in BimoduleSplit.exists_embIdealMulOK_rep_eq_rmul. -/
structure Orbit {M : ℕ} (C : Orders M) (K : Type) [Field K] [NumberField K] where
  i : Fin C.h
  φ : K →ₐ[ℚ] ℍ[ℚ,C.a,0,C.b]
  optimal : ∀ z, φ z ∈ C.O i ↔ IsIntegral ℤ z
  ord : ClassGroup (𝓞 K) → Fin C.h
  action : ∀ J : nonZeroDivisors (Ideal (𝓞 K)), ∃ g, qnrd g ≠ 0 ∧
    AddSubgroup.closure {z | ∃ y ∈ C.I i, ∃ x ∈ J.val, z = y * φ (algebraMap (𝓞 K) K x)} =
      rmul (C.I (ord (ClassGroup.mk0 J))) g

variable {E : WeierstrassCurve ℚ} {N q p k : ℕ} {ε : ℕ → ℤ}

/-- A p-primitive integral lift of an eigenfunction modulo the given
precision, with chosen U signs. Division at −3 needs extra precision. -/
structure Raised (K : Type) [Field K] [NumberField K] (s : Finset (Site E N q p k ε)) where
  C : Orders (level s)
  orbit : Orbit C K
  F : Fin C.h → ℤ
  primitive : ∃ i, ¬ (p : ℤ) ∣ F i
  eigen : ∀ l : ℕ, l.Prime → ¬ l ∣ level s → ∀ i,
    (p : ℤ)^(k + if p = 3 ∧ q = 3 then 1 else 0) ∣
      (∑ j, C.θ.bZ l i j * F j) - E.LFunction l * F i
  signs : ∀ l ∈ s, ∀ i, (p : ℤ)^(k + if p = 3 ∧ q = 3 then 1 else 0) ∣
    (∑ j, C.θ.bZ l.val i j * F j) - ε l.val * F i
  exact_units : GrossIntegral.unitIndex q ∣ ∑ A, F (orbit.ord A)

variable {K : Type} [Field K] [NumberField K] {s : Finset (Site E N q p k ε)}

def Raised.period (B : Raised K s) := ∑ A, B.F (B.orbit.ord A)

def Raised.scalar (B : Raised K s) := B.period / GrossIntegral.unitIndex q

theorem Raised.period_eq (B : Raised K s) :
    B.period = GrossIntegral.unitIndex q * B.scalar :=
  (Int.mul_ediv_cancel' B.exact_units).symm

end TauTrack.Corners.InertTwists.Definite
