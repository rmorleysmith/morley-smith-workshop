/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistedOrbit
public import TauTrack.Corners.InertTwists.CommonTower

/-!
# The half orbit at the twisting conductor

An index-two split of the orbit replaces division of a point by an
integral sum. Subtract half the even Hecke coefficient times the lower
trace. The result is anti-invariant and its double is the genus sum.
Complex conjugation detects the missing half of the Fricke translation.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

namespace HalfOrbit

variable {G M : Type*} [CommGroup G] [Fintype G] [AddCommMonoid M]
  (F : G → Prop) [DecidablePred F]
  (hm : ∀ a b, F (a*b) ↔ (F a ↔ F b))
  (X : G → M)

def part := ∑ i, if F i then X i else 0
def other := ∑ i, if F i then 0 else X i

omit [CommGroup G] in
theorem total : part F X + other F X = ∑ i, X i := by
  rw [part, other, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

omit [CommGroup G] in
theorem signed {M : Type*} [AddCommGroup M] (X : G → M) : part F X - other F X = ∑ i, if F i then X i else -X i := by
  rw [part, other, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

include hm in
theorem translate {a : G} (Y : G → M) (hy : ∀ i, Y i = X (a*i)) :
    part F Y = if F a then part F X else other F X := by
  by_cases h : F a
  · rw [ite_eq_left h, part, part]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun i => by
      simp [hm, h, hy]
  · rw [ite_eq_right h, part, other]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun i => by
      simp [hm, h, hy]

include hm in
theorem count {a : G} (ha : ¬ F a) :
    2 * part F (fun _ => (1 : ℕ)) = Fintype.card G := by
  let Y := fun _ : G => (1 : ℕ)
  have he := translate F hm Y (a := a) Y (fun _ => rfl)
  rw [ite_eq_right ha] at he
  rw [two_mul, show (fun _ : G => (1 : ℕ)) = Y from rfl]
  conv_lhs => rhs; rw [he]
  rw [total]
  simp [Y]

include hm in
theorem reflect {M : Type*} [AddCommGroup M] (X : G → M) (c : M →+ M) {a : G} (ha : ¬ F a) {T : M}
    (hc : ∀ i, c (X i) = -X (i⁻¹ * a) + T) :
    c (part F X) = -(other F X) + part F (fun _ => (1 : ℕ)) • T := by
  have h1 : F 1 := by simpa using (hm 1 1).mpr Iff.rfl
  have hi (i : G) : F i⁻¹ ↔ F i := (hm _ _).mp (by rwa [inv_mul_cancel])
  have hh : other F X = ∑ i, if F i then X (i⁻¹ * a) else 0 := by
    symm
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight a)) _ _ fun i => by
      simp [hm, hi, ha]
  rw [hh, part, part, map_sum, ← Finset.sum_neg_distrib, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp [hc]

theorem defect {M : Type*} [AddCommGroup M] (c : M →+ M) (R S P T : M) (k n h : ℤ)
    (ht : R + S = (2*k) • P) (hr : c R = -S + n • T)
    (hp : c P = -P + h • T) :
    c (R - k • P) - (R - k • P) = (n-k*h) • T := by
  rw [map_sub, map_zsmul, hr, hp, smul_add, smul_neg, sub_smul, mul_smul]
  rw [mul_smul, two_zsmul] at ht
  rw [show S = k • P + k • P - R by rw [← ht]; abel]
  abel

end HalfOrbit

end TauTrack.Corners.InertTwists
