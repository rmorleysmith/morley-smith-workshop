/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TracePrimes
import all Mathlib.Basic.Finite.Defs
import all Mathlib.SetTheory.ZFC.PSet
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.Order.Interval.Finite
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.TensorProduct.MvPolynomial
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint

/-!
# The Frobenius trace modulo four on the Neumann–Setzer families

The doubling map has two-element kernel and odd image. The tangent
calculation is the finite-field version of TwistTorsion, adapted from
Silverman III.2 and the short models in NeumannSetzer/Descent.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauTrack.NeumannSetzer TauTrack.CongruentDescent
open TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

noncomputable section

namespace TauTrack.Corners.InertTwists

private theorem card_mod_four_of_doubling {G : Type} [AddCommGroup G] [Finite G]
    (T : G) (hT : T ≠ 0) (h2 : 2 • T = 0)
    (hu : ∀ P : G, 2 • P = 0 → P = 0 ∨ P = T)
    (hd : ∀ Q : G, 2 • Q ≠ T) : Nat.card G % 4 = 2 := by
  classical
  let f : G →+ G := nsmulAddMonoidHom 2
  have ht : T ∈ f.ker := AddMonoidHom.mem_ker.mpr h2
  let e : Bool ≃ f.ker :=
    { toFun := fun b ↦ if b then ⟨T, ht⟩ else 0
      invFun := fun P ↦ decide (P.1 = T)
      left_inv := fun b ↦ by
        cases b
        · simp [hT.symm]
        · simp
      right_inv := fun P ↦ by
        rcases hu P.1 (AddMonoidHom.mem_ker.mp P.2) with h0 | hT'
        · apply Subtype.ext; simp [h0, hT.symm]
        · apply Subtype.ext; simp [hT'] }
  have hk : Nat.card f.ker = 2 := by rw [← Nat.card_congr e]; simp
  have ho : ¬ 2 ∣ Nat.card f.range := by
    let := Fintype.ofFinite f.range
    rw [Nat.card_eq_fintype_card]
    intro h
    obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card 2 h
    have he : (2 : ℕ) • P = 0 := by rw [← hP, addOrderOf_nsmul_eq_zero]
    rcases hu P.1 (congrArg Subtype.val he) with hz | hT'
    · have : P = 0 := Subtype.ext hz
      rw [this, addOrderOf_zero] at hP
      contradiction
    obtain ⟨Q,hQ⟩ := AddMonoidHom.mem_range.mp P.2
    exact hd Q (hQ.trans hT')
  rw [← AddSubgroup.card_ker_mul_card_range f, hk]
  omega

private def shortNS {F : Type} [Field F] (u : F) : WeierstrassCurve F :=
  ⟨0, -2*u, 0, u^2+64, 0⟩

variable {q : ℕ} [hq : Fact q.Prime]

private theorem shortNS_card (h4 : q % 4 = 3) (u : ZMod q) (hi : ¬ IsSquare (u^2+64)) :
    Nat.card (shortNS u).toAffine.Point % 4 = 2 := by
  have h2 := two_ne_zero_zmod (p := q) (by omega)
  have hb : u^2+64 ≠ 0 := by intro h; exact hi ⟨0, by simpa using h⟩
  have hT : (shortNS u).toAffine.Nonsingular 0 0 := by
    simp [Affine.nonsingular_iff', Affine.equation_iff, shortNS]
    intro h
    apply hb
    linear_combination -h
  let T : (shortNS u).toAffine.Point := .some 0 0 hT
  have ht : T ≠ 0 := Affine.Point.some_ne_zero hT
  apply card_mod_four_of_doubling T ht
  · rw [two_nsmul]
    exact Affine.Point.add_of_Y_eq rfl (by simp [shortNS, Affine.negY])
  · intro P hp
    cases P with
    | zero => exact Or.inl rfl
    | some x y hns =>
      right
      rw [two_nsmul, Affine.Point.some_add_self_eq_zero_iff] at hp
      have hy : y = 0 := by
        simp only [Affine.evalEval_polynomialY, shortNS, zero_mul, add_zero] at hp
        exact (mul_eq_zero.mp hp).resolve_left h2
      have he := hns.1
      rw [Affine.equation_iff] at he
      have hf : x * ((x-u)^2+64) = 0 := by
        simp only [shortNS, hy] at he
        linear_combination -he
      rcases mul_eq_zero.mp hf with hx | hx
      · subst x; subst y; rfl
      exfalso
      apply not_isSquare_mul_sq (not_isSquare_neg_one_of_mod_four h4) (pow_ne_zero 3 h2)
      refine ⟨x-u, ?_⟩
      linear_combination -hx
  intro Q hQ
  cases Q with
  | zero => exact ht (by rw [← hQ, ← Affine.Point.zero_def, nsmul_zero])
  | some x y hns =>
    rw [two_nsmul] at hQ
    have hy : y ≠ (shortNS u).toAffine.negY x y := by
      intro h
      rw [Affine.Point.add_of_Y_eq rfl h] at hQ
      exact ht hQ.symm
    rw [Affine.Point.add_self_of_Y_ne hy, show T = .some 0 0 hT from rfl,
      Affine.Point.some.injEq] at hQ
    let m := (shortNS u).toAffine.slope x x y y
    obtain ⟨hx,hy'⟩ := hQ
    rw [Affine.addY, Affine.negAddY, hx] at hy'
    change m^2 + _ * m - _ - x - x = 0 at hx
    simp only [Affine.negY, shortNS, zero_mul, add_zero, sub_zero] at hx hy' hy
    have hm : m^2 = 2*x - 2*u := by linear_combination hx
    have hmy : y = m*x := by
      rw [zero_sub] at hy'
      change -(m * -x + y) = 0 at hy'
      linear_combination -hy'
    have hx0 : x ≠ 0 := by
      intro hx0
      apply hy
      rw [hmy, hx0]
      simp
    have he := hns.1
    rw [Affine.equation_iff] at he
    simp only [shortNS, hmy, mul_pow, hm] at he
    apply hi
    refine ⟨x, ?_⟩
    apply mul_left_cancel₀ hx0
    linear_combination -he

/-- The trace congruence holds for the entire Neumann–Setzer polynomial
family, with only the two quadratic nonresidue conditions. -/
theorem frobeniusTrace_mod_four_ns (k : ℤ) (h4 : q % 4 = 3)
    (hi : ¬ IsSquare ((4*(k : ZMod q)+1)^2+64)) :
    ((nsCurve1 k).map (Int.castRingHom (ZMod q))).frobeniusTrace % 4 = 2 := by
  let V := (nsCurve1 k).map (Int.castRingHom (ZMod q))
  let u := 4*(k : ZMod q)+1
  have hb : u^2+64 ≠ 0 := by intro h; exact hi ⟨0, by simpa using h⟩
  have h2 := two_ne_zero_zmod (p := q) (by omega)
  have h4' : (4 : ZMod q) ≠ 0 := by convert pow_ne_zero 2 h2 using 1; ring
  have h8' : (8 : ZMod q) ≠ 0 := by convert pow_ne_zero 3 h2 using 1; ring
  let C : VariableChange (ZMod q) :=
    ⟨Units.mk0 (1/2) (div_ne_zero one_ne_zero h2), -u/4, -1/2, u/8⟩
  have hC : C • V = shortNS u := by
    ext <;> simp only [C, V, WeierstrassCurve.map, shortNS, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆,
      Units.val_inv_eq_inv_val, Units.val_mk0, map_zero, map_one, eq_intCast,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, one_div, inv_inv, u] <;>
      field_simp <;> ring
  have hcard : Nat.card V.toAffine.Point % 4 = 2 := by
    rw [← Nat.card_congr (Affine.Point.equivVariableChange V C), hC]
    exact shortNS_card h4 u hi
  have : V.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    change ((nsCurve1 k).map _).Δ ≠ 0
    rw [map_Δ, Δ_nsCurve1_poly, eq_intCast]
    push_cast
    exact neg_ne_zero.mpr (pow_ne_zero _ hb)
  change V.frobeniusTrace % 4 = 2
  rw [frobeniusTrace_eq_card_point, Nat.card_zmod]
  omega

theorem frobeniusTrace_mod_four73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q)) :
    (curve73a1.map (Int.castRingHom (ZMod q))).frobeniusTrace % 4 = 2 := by
  apply frobeniusTrace_mod_four_ns (-1) h4
  push_cast
  convert hi using 2
  ring

theorem frobeniusTrace_mod_four89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q)) :
    (curve89.map (Int.castRingHom (ZMod q))).frobeniusTrace % 4 = 2 := by
  apply frobeniusTrace_mod_four_ns (1) h4
  push_cast
  convert hi using 2
  ring

theorem frobeniusTrace_mod_four113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q)) :
    (curve113.map (Int.castRingHom (ZMod q))).frobeniusTrace % 4 = 2 := by
  apply frobeniusTrace_mod_four_ns (-2) h4
  push_cast
  convert hi using 2
  ring

end TauTrack.Corners.InertTwists
