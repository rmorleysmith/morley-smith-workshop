/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistMap
public import TauTrack.Kolyvagin.FiniteSingular
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Frobenius on a reduced twist

Over a field of odd characteristic r, the r-power map sends a root of −q to
(r/q) times itself. The same sign intertwines the two point Frobenius maps.
This is the residue-field counterpart of TwistTransport.pointIso_map.
-/

@[expose] public section

open WeierstrassCurve TauTrack.Kolyvagin

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {q r : ℕ} [hq : Fact q.Prime] [hr : Fact r.Prime]

/-- For q ≡ 3 mod 4, the supplementary sign at −1 cancels the reciprocity sign. -/
theorem legendre_neg_prime (h4 : q % 4 = 3) (hr2 : r ≠ 2) :
    legendreSym r (-(q : ℤ)) = legendreSym q (r : ℤ) := by
  rw [legendreSym.at_neg hr2]
  have hro := Nat.odd_iff.mp (hr.out.odd_of_ne_two hr2)
  rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul, ← legendreSym.quadratic_reciprocity_one_mod_four h1
      (show q ≠ 2 by omega)]
  · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul,
      ← legendreSym.quadratic_reciprocity_three_mod_four h3 h4]

/-- Euler's criterion applied in any residue field, including extensions of the prime field. -/
theorem root_pow_neg_prime {k : Type*} [Field k] [CharP k r]
    (h4 : q % 4 = 3) (hr2 : r ≠ 2) {α : k} (ha : α^2 = -(q : k)) :
    α^r = (legendreSym q (r : ℤ) : k) * α := by
  have he := congrArg (ZMod.castHom (dvd_refl r) k) (legendreSym.eq_pow r (-(q : ℤ)))
  rw [map_intCast, map_pow, map_intCast, Int.cast_neg, Int.cast_natCast, legendre_neg_prime h4 hr2] at he
  have hro := Nat.odd_iff.mp (hr.out.odd_of_ne_two hr2)
  rw [he, ← ha, ← pow_mul, ← pow_succ, show 2 * (r / 2) + 1 = r by omega]

namespace ReducedTwist

variable {F k : Type*} [Field F] [Field k] [Algebra F k]
    (V : WeierstrassCurve F) {t n : F} {α : kˣ}

def change (t : F) (α : kˣ) : VariableChange k :=
  (V⁄k).quadraticTwistOfVariableChange 1 0 α ((algebraMap F k t - α) / 2)

theorem untwist (h2 : (2 : k) ≠ 0) (h : (α : k)^2 = algebraMap F k (t^2 - 4*n)) :
    change V t α • ((V.quadraticTwistOf t n)⁄k) = (V⁄k) := by
  rw [baseChange_quadraticTwistOf, change]
  have hu := (V⁄k).quadraticTwistOfVariableChange_smul 1 0 α ((algebraMap F k t - α) / 2)
  rw [show (α : k)*1 + 2*((algebraMap F k t - α)/2) = algebraMap F k t by field_simp; ring,
      show ((algebraMap F k t - α)/2)^2 + (α : k)*((algebraMap F k t - α)/2)*1 +
        (α : k)^2 * 0 = algebraMap F k n by
          rw [map_sub, map_pow, map_mul, map_ofNat] at h
          field_simp
          linear_combination -h, quadraticTwistOf_one_zero] at hu
  exact hu

variable [DecidableEq k]

/-- The untwisting variable change, acting contravariantly on residue-field points. -/
def pointIso (h2 : (2 : k) ≠ 0) (h : (α : k)^2 = algebraMap F k (t^2 - 4*n)) :
    (V⁄k).toAffine.Point ≃+ ((V.quadraticTwistOf t n)⁄k).toAffine.Point :=
  (AddEquiv.cast (M := fun C : WeierstrassCurve k ↦ C.toAffine.Point)
      (untwist V h2 h).symm).trans
    (Affine.Point.addEquivVariableChange ((V.quadraticTwistOf t n)⁄k) (change V t α))

variable [Fintype F] [CharP k r]

/-- Frobenius on the twist picks up the same sign as the root. -/
theorem pointIso_quadFrob (h4 : q % 4 = 3) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hc : Fintype.card F = r) (h2 : (2 : k) ≠ 0)
    (h : (α : k)^2 = algebraMap F k (t^2 - 4*n)) (ha : (α : k)^2 = -(q : k))
    (P : (V⁄k).toAffine.Point) :
    pointIso V h2 h (quadFrob V P) =
      legendreSym q (r : ℤ) • quadFrob (V.quadraticTwistOf t n) (pointIso V h2 h P) := by
  rcases P with _ | ⟨x, y, hx⟩
  · simp [← Affine.Point.zero_def]
  · let σ := FiniteField.frobeniusAlgHom F k
    have hs : σ (α : k) = (legendreSym q (r : ℤ) : k) * α := by
      rw [FiniteField.frobeniusAlgHom_apply, hc, root_pow_neg_prime h4 hr2 ha]
    unfold σ at hs
    have hn : ((r : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq.out hr.out]
      exact Ne.symm hrq
    simp only [quadFrob, pointIso, AddEquiv.trans_apply, AddEquiv.cast_apply, Affine.Point.map_some]
    rw [Affine.Point.cast_some (untwist V h2 h).symm,
      Affine.Point.cast_some (untwist V h2 h).symm, Affine.Point.coe_addEquivVariableChange,
      Affine.Point.equivVariableChange_some, Affine.Point.equivVariableChange_some]
    rcases legendreSym.eq_one_or_neg_one q hn with he | he
    · rw [he, one_zsmul, Affine.Point.map_some, Affine.Point.some.injEq]
      rw [he, Int.cast_one, one_mul] at hs
      simp [-FiniteField.frobeniusAlgHom_apply, change, map_ofNat, WeierstrassCurve.baseChange, WeierstrassCurve.map, (FiniteField.frobeniusAlgHom F k).commutes, hs]
    · rw [he, neg_one_zsmul, Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
      rw [he, Int.cast_neg, Int.cast_one, neg_one_mul] at hs
      simp [-FiniteField.frobeniusAlgHom_apply, change, map_ofNat, hs, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        (FiniteField.frobeniusAlgHom F k).commutes]
      simp [map_ofNat] at h
      rw [← h]
      field_simp
      ring

end ReducedTwist

end TauTrack.Corners.InertTwists
