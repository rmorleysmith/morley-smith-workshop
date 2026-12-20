/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistFrobenius
public import TauTrack.Hub.FrobeniusPencil
public import TauTrack.Hub.RelativePencil
public import TauTrack.S75.WeilPencil

/-!
# Proper classes and reciprocity of the Frobenius pencil

The degree form of Hasse and Weil is a binary Siegel index (Hub/FrobeniusPencil).
A quadratic twist away from its discriminant changes the integral coordinates
by a shear of determinant one. In the Weil polynomial the sign is retained
by substitution. In the point-count matrix the same sign acts on both axes.
The reciprocal symmetry uses the real Weil polynomial in Hub/RelativePencil.
-/

@[expose] public section

open WeierstrassCurve TauCeti.Isogeny TauCeti.Isogeny.Hom
open TauTrack.Hub TauTrack.Siegel TauTrack.S75 TauTrack.Corners.ShaAmplitude
open Polynomial

namespace TauTrack.Corners.InertTwists

/-- Reciprocal symmetry for the real Weil polynomial construction in every genus. -/
theorem weilOf_reciprocal {g : ℕ} {q : ℝ} (hq : q ≠ 0) {P : ℂ[X]} (hP : P.natDegree ≤ g)
    {z : ℂ} (hz : z ≠ 0) :
    z ^ (2*g) * (weilOf g q P).eval ((q : ℂ) / z) =
      (q : ℂ) ^ g * (weilOf g q P).eval z := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [weilOf_eval hP (div_ne_zero hq' hz), weilOf_eval hP hz,
    div_div_cancel₀ hq', add_comm ((q : ℂ) / z), div_pow, two_mul, pow_add]
  field_simp

/-- The shear (r,s) ↦ (r,s+b r). -/
theorem shear_det (b : ℤ) : (!![1,0; b,1]).det = 1 := by simp [Matrix.det_fin_two]

variable (V : WeierstrassCurve ℤ) {D t n : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h : t^2 - 4*n = D) (ho : D % 4 = 1) {p : ℕ} [hp : Fact p.Prime] (hd : ¬ (p : ℤ) ∣ D)

local notation "red" => Int.castRingHom (ZMod p)
local notation "W" => V.quadraticTwistOf t n

include hD h ho hd in
theorem twist_pencil_shear :
    ∃ b : ℤ, (!![1,0; b,1]).det = 1 ∧
      ∀ r s : ℤ, linT (frobIndex ((W).map red)) ((s + b*r)^2) (r^2) (r * (s + b*r)) =
        linT (frobIndex (V.map red)) (s^2) (r^2) (r*s) := by
  have ht := frobeniusTrace_twist V hD h ho p
  rcases sq_eq_one_iff.mp (chiZ_sq hD hp.out hd) with he | he
  · refine ⟨0, shear_det _, fun r s ↦ ?_⟩
    simp only [linT, frobIndex, ht, he, zero_mul, add_zero, one_mul]
  · refine ⟨-(V.map red).frobeniusTrace, shear_det _, fun r s ↦ ?_⟩
    simp only [linT, frobIndex, ht, he]
    ring

include hD h ho hd in
theorem twist_degree_shear (K : Type*) [Field K] [Algebra (ZMod p) K] [IsSepClosed K]
    [((V.map red).toAffine).IsElliptic] [(((W).map red).toAffine).IsElliptic] :
    ∃ b : ℤ, (!![1,0; b,1]).det = 1 ∧ ∀ r s : ℤ,
      ((r • ofIsogeny (baseChangeFrobenius K ((W).map red).toAffine) -
        (s+b*r) • Hom.id ((((W).map red).toAffine)⁄K).toAffine).degree : ℤ) =
      ((r • ofIsogeny (baseChangeFrobenius K (V.map red).toAffine) -
        s • Hom.id (((V.map red).toAffine)⁄K).toAffine).degree : ℤ) := by
  obtain ⟨b, hb, he⟩ := twist_pencil_shear V hD h ho hd
  refine ⟨b,hb,fun r s ↦ ?_⟩
  rw [degree_frobPencil_eq_linT, degree_frobPencil_eq_linT]
  exact he r s

include hD h ho hd in
theorem twist_pencil_disc :
    discT (frobIndex ((W).map red)) = discT (frobIndex (V.map red)) := by
  rw [discT_frobIndex, discT_frobIndex, frobeniusTrace_twist V hD h ho p, mul_pow,
    chiZ_sq hD hp.out hd, one_mul]

/-- Evaluation of the real Weil construction in genus one. -/
noncomputable def pencilWeil (E : WeierstrassCurve ℤ) (r : ℕ) : ℂ[X] :=
  weilOf 1 r (X - C (modelTrace E r : ℂ))

theorem pencilWeil_eval (z : ℂ) (r : ℕ) :
    (pencilWeil V r).eval z = z^2 - modelTrace V r * z + r := by
  unfold pencilWeil
  generalize (modelTrace V r : ℂ) = b
  simp [weilOf, Finset.sum_range_succ, coeff_C]
  ring

/-- The genus-one specialization uses the actual trace on the reduction of V. -/
theorem pencilWeil_reciprocal (p : ℕ) [hp : Fact p.Prime] {z : ℂ} (hz : z ≠ 0) :
    z^2 * (pencilWeil V p).eval ((p : ℂ) / z) = (p : ℂ) * (pencilWeil V p).eval z := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hg : (X - C (modelTrace V p : ℂ)).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (by simp)
  simpa only [pencilWeil, mul_one, pow_one, Complex.ofReal_natCast] using
    weilOf_reciprocal hp0 hg hz

include hD h ho hd in
theorem pencilWeil_twist (z : ℂ) :
    (pencilWeil W p).eval z = (pencilWeil V p).eval ((chiZ hD p : ℂ) * z) := by
  have hc : (chiZ hD p : ℂ)^2 = 1 := by exact_mod_cast chiZ_sq hD hp.out hd
  rw [pencilWeil_eval, pencilWeil_eval, modelTrace_eq, modelTrace_eq,
    frobeniusTrace_twist V hD h ho p, Int.cast_mul, mul_pow, hc]
  ring

/-- Simultaneous shift along both axes restores the entire point-count matrix
up to a power of p. This identity needs no good reduction hypothesis. -/
theorem countToeplitz_shift (p : ℕ) [Fact p.Prime] (i j k : ℕ) :
    countToeplitz V p (i+k) (j+k) = (p : ℂ)^k * countToeplitz V p i j := by
  unfold countToeplitz
  rw [Nat.dist_add_add_right, min_add_add_right, pow_add]
  ring

/-- Reverse both indices in any finite square. The powers of p undo the
weight of the shift, so the normalized point counts have a palindrome. -/
theorem countToeplitz_reverse (p : ℕ) [Fact p.Prime] {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (p : ℂ)^(i+j) * countToeplitz V p (k-i) (k-j) = (p : ℂ)^k * countToeplitz V p i j := by
  have hd' : Nat.dist (k-i) (k-j) = Nat.dist i j := by unfold Nat.dist; omega
  have hm : i+j+min (k-i) (k-j) = k+min i j := by omega
  unfold countToeplitz
  rw [hd', ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hm]

include hD h ho hd in
theorem countToeplitz_twist (hg : ¬ (p : ℤ) ∣ V.Δ) (i j : ℕ) :
    countToeplitz W p i j = (chiZ hD p : ℂ)^Nat.dist i j * countToeplitz V p i j := by
  have hg' : ¬ (p : ℤ) ∣ (W).Δ := by
    rw [Δ_quadraticTwistOf, h]
    have pp := Nat.prime_iff_prime_int.mp hp.out
    exact pp.not_dvd_mul (fun h6 ↦ hd (pp.dvd_of_dvd_pow h6)) hg
  obtain ⟨α,β,hs,hm⟩ := exists_add_mul_eq_of_complex (modelTrace V p) (p : ℂ)
  let e := (chiZ hD p : ℂ)
  have es : e ^ 2 = 1 := by unfold e; exact_mod_cast chiZ_sq hD hp.out hd
  have hs' : e * α + e * β = modelTrace W p := by
    rw [← mul_add, hs, modelTrace_eq, modelTrace_eq,
      frobeniusTrace_twist V hD h ho p, Int.cast_mul]
  have hm' : e * α * (e * β) = p := by
    rw [mul_mul_mul_comm, ← pow_two, es, one_mul, hm]
  unfold countToeplitz
  by_cases hz : Nat.dist i j = 0
  · simp only [hz, pow_zero, one_mul, ↓reduceIte]
  have hdet : α * β = modelDet V p := by simp [modelDet, hg, hm]
  have hdet' : e * α * (e * β) = modelDet W p := by
    rw [modelDet, ite_eq_right hg', Int.cast_natCast, hm']
  rw [ite_eq_right hz, ite_eq_right hz, ← ghost_ofSeries_modelPoly W p hz,
    ← ghost_ofSeries_modelPoly V p hz, ghost_modelPoly_eq_pow_add_pow W p hs' hdet' hz,
    ghost_modelPoly_eq_pow_add_pow V p hs hdet hz, mul_pow, mul_pow]
  unfold e
  ring

end TauTrack.Corners.InertTwists
