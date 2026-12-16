/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m67.DescentModel
import TauTrack.Index11.Descent.Obstruction

/-!
# The 2-descent for `E = 109a1 ⊗ χ₋₆₇`: the local condition at 2

In the algebra `A = ℚ[T]⧸(f)` of `W : Y² = f(X) = X³ + 201X² − 574592X + 134741824`, put
`t = (3T² + 1675T − 1077360)/35912` (`tA`): `t³ + t − 4 = 0` and `T = −201t² − 268t − 201`
(`tA_eq`, `T_eq_tA`), and `t` maps to the generator `θ` of the field factor (`projFactor_tA`).
Over any field `L ⊇ ℚ` the same holds in `A ⊗ L` (`tL`), and `1, t, t²` is a basis.

For `α = π = θ² + θ + 2` and `α = πη = θ² + 3θ − 6` and `s = U + Vt + Wt²`,
`α s² = B₀ + B₁t + B₂t²` with the quadratic forms `piForm0/1/2` and `piEtaForm0/1/2` of
`Level109.ShaTwo109`. The Kummer image of a point of `W` over `L` is the class of `1` (the origin),
of `x − T` (when `f(x) ≠ 0`), or of `x − T + fCofactor x` (when `f(x) = 0`). In coordinates:

* `α s² = 1` says `B₁ = B₂ = 0`, `B₀ = 1`;
* `α s² = x − T` says `B₁ = 268`, `B₂ = 201`;
* `α s² = x − T + fCofactor x` says `B₁ = 108004 − 268x`, `B₂ = 72025 − 201x`, and over a field
  with a valuation ring reducing modulo 8 the root `x` is integral with `x ≡ 0, 4` or `7 (mod 8)`
  (`exists_root_mod_eight`), so `(B₁, B₂) ≡ (4, 1), (4, 5)` or `(0, 2) (mod 8)`.

Scaling to integral coordinates with one of them a unit and reducing modulo 8 contradicts every
one of these systems (`pi_mod8_one`, `pi_mod8_41`, …, by `decide`). Hence
`false_of_localCondition_two_of_projFactor_eq_pi` and `…_piEta`: **the classes `π` and `πη` do not
satisfy the local condition at 2.** Unlike `109a1` itself (`Level109.ShaTwo109`), the class `η`
passes this test for the twist (`−67 ≡ 5 (mod 8)` is not a 2-adic square); it is excluded at 67
(`Descent67`). The argument is that of `Level109.ShaTwo109` and `Index11.Descent.Obstruction`; the
numbers are recomputed by `scripts/numerics/rank_two_twist/level_numbers.py two:109m67`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open TauTrack.Index11.Descent (no_local_of_mod_pow)
open TauTrack.Level109 (placeTwo109 reductionModEight109)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P109m67.Descent

/-! ### 1. The quadratic forms and the systems modulo 8 -/

section Forms

variable {R : Type*} [CommRing R]

/-- `B0` for `π = θ² + θ + 2`. -/
def piForm0 (u v w : R) : R :=
  2 * u ^ 2 + 8 * u * v + 8 * u * w + 4 * v ^ 2 + 8 * v * w + 12 * w ^ 2

theorem piForm0_smul (u v w c : R) :
    piForm0 (u * c) (v * c) (w * c) = c ^ 2 * piForm0 u v w := by
  unfold piForm0; ring

theorem map_piForm0 {S : Type*} [CommRing S] (φ : R →+* S) (u v w : R) :
    φ (piForm0 u v w) = piForm0 (φ u) (φ v) (φ w) := by
  simp only [piForm0, map_add, map_mul, map_pow, map_ofNat]

/-- `B1` for `π = θ² + θ + 2`. -/
def piForm1 (u v w : R) : R :=
  u ^ 2 + 2 * u * v + 6 * u * w + 3 * v ^ 2 + 6 * v * w + w ^ 2

theorem piForm1_smul (u v w c : R) :
    piForm1 (u * c) (v * c) (w * c) = c ^ 2 * piForm1 u v w := by
  unfold piForm1; ring

theorem map_piForm1 {S : Type*} [CommRing S] (φ : R →+* S) (u v w : R) :
    φ (piForm1 u v w) = piForm1 (φ u) (φ v) (φ w) := by
  simp only [piForm1, map_add, map_mul, map_pow, map_ofNat]

/-- `B2` for `π = θ² + θ + 2`. -/
def piForm2 (u v w : R) : R :=
  u ^ 2 + 2 * u * v + 2 * u * w + v ^ 2 + 6 * v * w + 3 * w ^ 2

theorem piForm2_smul (u v w c : R) :
    piForm2 (u * c) (v * c) (w * c) = c ^ 2 * piForm2 u v w := by
  unfold piForm2; ring

theorem map_piForm2 {S : Type*} [CommRing S] (φ : R →+* S) (u v w : R) :
    φ (piForm2 u v w) = piForm2 (φ u) (φ v) (φ w) := by
  simp only [piForm2, map_add, map_mul, map_pow, map_ofNat]

/-- `B0` for `πη = θ² + 3θ − 6`. -/
def piEtaForm0 (u v w : R) : R :=
  -6 * u ^ 2 + 8 * u * v + 24 * u * w + 12 * v ^ 2 - 56 * v * w + 4 * w ^ 2

theorem piEtaForm0_smul (u v w c : R) :
    piEtaForm0 (u * c) (v * c) (w * c) = c ^ 2 * piEtaForm0 u v w := by
  unfold piEtaForm0; ring

theorem map_piEtaForm0 {S : Type*} [CommRing S] (φ : R →+* S) (u v w : R) :
    φ (piEtaForm0 u v w) = piEtaForm0 (φ u) (φ v) (φ w) := by
  simp only [piEtaForm0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

/-- `B1` for `πη = θ² + 3θ − 6`. -/
def piEtaForm1 (u v w : R) : R :=
  3 * u ^ 2 - 14 * u * v + 2 * u * w + v ^ 2 + 38 * v * w - 29 * w ^ 2

theorem piEtaForm1_smul (u v w c : R) :
    piEtaForm1 (u * c) (v * c) (w * c) = c ^ 2 * piEtaForm1 u v w := by
  unfold piEtaForm1; ring

theorem map_piEtaForm1 {S : Type*} [CommRing S] (φ : R →+* S) (u v w : R) :
    φ (piEtaForm1 u v w) = piEtaForm1 (φ u) (φ v) (φ w) := by
  simp only [piEtaForm1, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- `B2` for `πη = θ² + 3θ − 6`. -/
def piEtaForm2 (u v w : R) : R :=
  u ^ 2 + 6 * u * v - 14 * u * w - 7 * v ^ 2 + 2 * v * w + 19 * w ^ 2

theorem piEtaForm2_smul (u v w c : R) :
    piEtaForm2 (u * c) (v * c) (w * c) = c ^ 2 * piEtaForm2 u v w := by
  unfold piEtaForm2; ring

theorem map_piEtaForm2 {S : Type*} [CommRing S] (φ : R →+* S) (u v w : R) :
    φ (piEtaForm2 u v w) = piEtaForm2 (φ u) (φ v) (φ w) := by
  simp only [piEtaForm2, map_add, map_sub, map_mul, map_pow, map_ofNat]

end Forms

theorem zmod8_sq_cases (d : ZMod 8) : d ^ 2 = 1 ∨ (4 * d = 0 ∧ (d ^ 2 = 0 ∨ d ^ 2 = 4)) := by
  revert d; decide

/-- A point system modulo 8: `B₁ = R₁ d²`, `B₂ = R₂ d²` forces `a, b, c, d` even when it has no
solution with `d` odd and only even solutions with `d` even. -/
theorem mod8_sys {g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8} {R1 R2 : ZMod 8}
    (h : (∀ a b c, g1 a b c = R1 → g2 a b c = R2 → False) ∧
      (∀ a b c, (g1 a b c = 0 ∧ g2 a b c = 0) ∨ (g1 a b c = R1 * 4 ∧ g2 a b c = R2 * 4) →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0))
    (a b c d : ZMod 8) (h1 : g1 a b c = R1 * d ^ 2) (h2 : g2 a b c = R2 * d ^ 2) :
    4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0 ∧ 4 * d = 0 := by
  rcases zmod8_sq_cases d with hd | ⟨hd4, hd0 | hd4'⟩
  · rw [hd, mul_one] at h1 h2
    exact (h.1 a b c h1 h2).elim
  · rw [hd0, mul_zero] at h1 h2
    obtain ⟨ha, hb, hc⟩ := h.2 a b c (Or.inl ⟨h1, h2⟩)
    exact ⟨ha, hb, hc, hd4⟩
  · rw [hd4'] at h1 h2
    obtain ⟨ha, hb, hc⟩ := h.2 a b c (Or.inr ⟨h1, h2⟩)
    exact ⟨ha, hb, hc, hd4⟩

/-- The system of `1` modulo 8: `B₀ = d²`, `B₁ = B₂ = 0`. -/
theorem mod8_one {g0 g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8}
    (h : (∀ a b c, g0 a b c = 1 → g1 a b c = 0 → g2 a b c = 0 → False) ∧
      (∀ a b c, (g0 a b c = 0 ∨ g0 a b c = 4) → g1 a b c = 0 → g2 a b c = 0 →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0))
    (a b c d : ZMod 8) (h0 : g0 a b c = d ^ 2) (h1 : g1 a b c = 0) (h2 : g2 a b c = 0) :
    4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0 ∧ 4 * d = 0 := by
  rcases zmod8_sq_cases d with hd | ⟨hd4, hd0 | hd4'⟩
  · rw [hd] at h0
    exact (h.1 a b c h0 h1 h2).elim
  · rw [hd0] at h0
    obtain ⟨ha, hb, hc⟩ := h.2 a b c (Or.inl h0) h1 h2
    exact ⟨ha, hb, hc, hd4⟩
  · rw [hd4'] at h0
    obtain ⟨ha, hb, hc⟩ := h.2 a b c (Or.inr h0) h1 h2
    exact ⟨ha, hb, hc, hd4⟩

theorem pi_mod8_one :
    (∀ a b c : ZMod 8, piForm0 a b c = 1 → piForm1 a b c = 0 → piForm2 a b c = 0 →
      False) ∧
    (∀ a b c : ZMod 8, (piForm0 a b c = 0 ∨ piForm0 a b c = 4) → piForm1 a b c = 0 →
      piForm2 a b c = 0 → 4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piForm0 piForm1 piForm2
  constructor <;> decide

theorem pi_mod8_41 :
    (∀ a b c : ZMod 8, piForm1 a b c = 4 → piForm2 a b c = 1 → False) ∧
    (∀ a b c : ZMod 8, (piForm1 a b c = 0 ∧ piForm2 a b c = 0) ∨
      (piForm1 a b c = 4 * 4 ∧ piForm2 a b c = 1 * 4) →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piForm1 piForm2
  constructor <;> decide

theorem pi_mod8_45 :
    (∀ a b c : ZMod 8, piForm1 a b c = 4 → piForm2 a b c = 5 → False) ∧
    (∀ a b c : ZMod 8, (piForm1 a b c = 0 ∧ piForm2 a b c = 0) ∨
      (piForm1 a b c = 4 * 4 ∧ piForm2 a b c = 5 * 4) →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piForm1 piForm2
  constructor <;> decide

theorem pi_mod8_02 :
    (∀ a b c : ZMod 8, piForm1 a b c = 0 → piForm2 a b c = 2 → False) ∧
    (∀ a b c : ZMod 8, (piForm1 a b c = 0 ∧ piForm2 a b c = 0) ∨
      (piForm1 a b c = 0 * 4 ∧ piForm2 a b c = 2 * 4) →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piForm1 piForm2
  constructor <;> decide

theorem piEta_mod8_one :
    (∀ a b c : ZMod 8, piEtaForm0 a b c = 1 → piEtaForm1 a b c = 0 → piEtaForm2 a b c = 0 →
      False) ∧
    (∀ a b c : ZMod 8, (piEtaForm0 a b c = 0 ∨ piEtaForm0 a b c = 4) → piEtaForm1 a b c = 0 →
      piEtaForm2 a b c = 0 → 4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piEtaForm0 piEtaForm1 piEtaForm2
  constructor <;> decide

theorem piEta_mod8_41 :
    (∀ a b c : ZMod 8, piEtaForm1 a b c = 4 → piEtaForm2 a b c = 1 → False) ∧
    (∀ a b c : ZMod 8, (piEtaForm1 a b c = 0 ∧ piEtaForm2 a b c = 0) ∨
      (piEtaForm1 a b c = 4 * 4 ∧ piEtaForm2 a b c = 1 * 4) →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piEtaForm1 piEtaForm2
  constructor <;> decide

theorem piEta_mod8_45 :
    (∀ a b c : ZMod 8, piEtaForm1 a b c = 4 → piEtaForm2 a b c = 5 → False) ∧
    (∀ a b c : ZMod 8, (piEtaForm1 a b c = 0 ∧ piEtaForm2 a b c = 0) ∨
      (piEtaForm1 a b c = 4 * 4 ∧ piEtaForm2 a b c = 5 * 4) →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piEtaForm1 piEtaForm2
  constructor <;> decide

theorem piEta_mod8_02 :
    (∀ a b c : ZMod 8, piEtaForm1 a b c = 0 → piEtaForm2 a b c = 2 → False) ∧
    (∀ a b c : ZMod 8, (piEtaForm1 a b c = 0 ∧ piEtaForm2 a b c = 0) ∨
      (piEtaForm1 a b c = 0 * 4 ∧ piEtaForm2 a b c = 2 * 4) →
        4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  unfold piEtaForm1 piEtaForm2
  constructor <;> decide

/-! ### 2. The local obstructions over a field with a valuation ring reducing modulo 8 -/

section Local

variable {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 8)

include ρ

/-- **No local solution of `π s² = 1`.** -/
theorem no_local_pi_one {U V W : L} (h0 : piForm0 U V W = 1) (h1 : piForm1 U V W = 0)
    (h2 : piForm2 U V W = 0) : False := by
  refine no_local_of_mod_pow O ρ 4 (by decide) (U := U) (V := V) (W := W) (D := 1) one_ne_zero
    (fun a b c d ↦ piForm0 a b c = d ^ 2 ∧ piForm1 a b c = 0 ∧ piForm2 a b c = 0)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩) ?_
  · change O.subtype (piForm0 _ _ _) = O.subtype (_ ^ 2)
    rw [map_piForm0, map_pow]
    change piForm0 (U * t) (V * t) (W * t) = (1 * t) ^ 2
    rw [piForm0_smul, h0]; ring
  · change O.subtype (piForm1 _ _ _) = O.subtype 0
    rw [map_piForm1, map_zero]
    change piForm1 (U * t) (V * t) (W * t) = 0
    rw [piForm1_smul, h1, mul_zero]
  · change O.subtype (piForm2 _ _ _) = O.subtype 0
    rw [map_piForm2, map_zero]
    change piForm2 (U * t) (V * t) (W * t) = 0
    rw [piForm2_smul, h2, mul_zero]
  · rintro a b c d ⟨e0, e1, e2⟩
    have m0 := congrArg ρ e0
    have m1 := congrArg ρ e1
    have m2 := congrArg ρ e2
    rw [map_piForm0, map_pow] at m0
    rw [map_piForm1, map_zero] at m1
    rw [map_piForm2, map_zero] at m2
    exact mod8_one pi_mod8_one _ _ _ _ m0 m1 m2

/-- **No local solution of `π s² = r₁ t + r₂ t² + (const)`** when `(r₁, r₂)` reduces to a
contradictory system modulo 8. -/
theorem no_local_pi_sys {U V W : L} (r1 r2 : O) {R1 R2 : ZMod 8} (hr1 : ρ r1 = R1)
    (hr2 : ρ r2 = R2)
    (hsys : (∀ a b c : ZMod 8, piForm1 a b c = R1 → piForm2 a b c = R2 → False) ∧
      (∀ a b c : ZMod 8, (piForm1 a b c = 0 ∧ piForm2 a b c = 0) ∨
        (piForm1 a b c = R1 * 4 ∧ piForm2 a b c = R2 * 4) →
          4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0))
    (h1 : piForm1 U V W = r1) (h2 : piForm2 U V W = r2) : False := by
  refine no_local_of_mod_pow O ρ 4 (by decide) (U := U) (V := V) (W := W) (D := 1) one_ne_zero
    (fun a b c d ↦ piForm1 a b c = r1 * d ^ 2 ∧ piForm2 a b c = r2 * d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩) ?_
  · change O.subtype (piForm1 _ _ _) = O.subtype (r1 * _ ^ 2)
    rw [map_piForm1, map_mul, map_pow]
    change piForm1 (U * t) (V * t) (W * t) = (r1 : L) * (1 * t) ^ 2
    rw [piForm1_smul, h1]; ring
  · change O.subtype (piForm2 _ _ _) = O.subtype (r2 * _ ^ 2)
    rw [map_piForm2, map_mul, map_pow]
    change piForm2 (U * t) (V * t) (W * t) = (r2 : L) * (1 * t) ^ 2
    rw [piForm2_smul, h2]; ring
  · rintro a b c d ⟨e1, e2⟩
    have m1 := congrArg ρ e1
    have m2 := congrArg ρ e2
    rw [map_piForm1, map_mul, map_pow, hr1] at m1
    rw [map_piForm2, map_mul, map_pow, hr2] at m2
    exact mod8_sys hsys _ _ _ _ m1 m2

/-- **No local solution of `πη s² = 1`.** -/
theorem no_local_piEta_one {U V W : L} (h0 : piEtaForm0 U V W = 1) (h1 : piEtaForm1 U V W = 0)
    (h2 : piEtaForm2 U V W = 0) : False := by
  refine no_local_of_mod_pow O ρ 4 (by decide) (U := U) (V := V) (W := W) (D := 1) one_ne_zero
    (fun a b c d ↦ piEtaForm0 a b c = d ^ 2 ∧ piEtaForm1 a b c = 0 ∧ piEtaForm2 a b c = 0)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩) ?_
  · change O.subtype (piEtaForm0 _ _ _) = O.subtype (_ ^ 2)
    rw [map_piEtaForm0, map_pow]
    change piEtaForm0 (U * t) (V * t) (W * t) = (1 * t) ^ 2
    rw [piEtaForm0_smul, h0]; ring
  · change O.subtype (piEtaForm1 _ _ _) = O.subtype 0
    rw [map_piEtaForm1, map_zero]
    change piEtaForm1 (U * t) (V * t) (W * t) = 0
    rw [piEtaForm1_smul, h1, mul_zero]
  · change O.subtype (piEtaForm2 _ _ _) = O.subtype 0
    rw [map_piEtaForm2, map_zero]
    change piEtaForm2 (U * t) (V * t) (W * t) = 0
    rw [piEtaForm2_smul, h2, mul_zero]
  · rintro a b c d ⟨e0, e1, e2⟩
    have m0 := congrArg ρ e0
    have m1 := congrArg ρ e1
    have m2 := congrArg ρ e2
    rw [map_piEtaForm0, map_pow] at m0
    rw [map_piEtaForm1, map_zero] at m1
    rw [map_piEtaForm2, map_zero] at m2
    exact mod8_one piEta_mod8_one _ _ _ _ m0 m1 m2

/-- **No local solution of `πη s² = r₁ t + r₂ t² + (const)`** when `(r₁, r₂)` reduces to a
contradictory system modulo 8. -/
theorem no_local_piEta_sys {U V W : L} (r1 r2 : O) {R1 R2 : ZMod 8} (hr1 : ρ r1 = R1)
    (hr2 : ρ r2 = R2)
    (hsys : (∀ a b c : ZMod 8, piEtaForm1 a b c = R1 → piEtaForm2 a b c = R2 → False) ∧
      (∀ a b c : ZMod 8, (piEtaForm1 a b c = 0 ∧ piEtaForm2 a b c = 0) ∨
        (piEtaForm1 a b c = R1 * 4 ∧ piEtaForm2 a b c = R2 * 4) →
          4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0))
    (h1 : piEtaForm1 U V W = r1) (h2 : piEtaForm2 U V W = r2) : False := by
  refine no_local_of_mod_pow O ρ 4 (by decide) (U := U) (V := V) (W := W) (D := 1) one_ne_zero
    (fun a b c d ↦ piEtaForm1 a b c = r1 * d ^ 2 ∧ piEtaForm2 a b c = r2 * d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩) ?_
  · change O.subtype (piEtaForm1 _ _ _) = O.subtype (r1 * _ ^ 2)
    rw [map_piEtaForm1, map_mul, map_pow]
    change piEtaForm1 (U * t) (V * t) (W * t) = (r1 : L) * (1 * t) ^ 2
    rw [piEtaForm1_smul, h1]; ring
  · change O.subtype (piEtaForm2 _ _ _) = O.subtype (r2 * _ ^ 2)
    rw [map_piEtaForm2, map_mul, map_pow]
    change piEtaForm2 (U * t) (V * t) (W * t) = (r2 : L) * (1 * t) ^ 2
    rw [piEtaForm2_smul, h2]; ring
  · rintro a b c d ⟨e1, e2⟩
    have m1 := congrArg ρ e1
    have m2 := congrArg ρ e2
    rw [map_piEtaForm1, map_mul, map_pow, hr1] at m1
    rw [map_piEtaForm2, map_mul, map_pow, hr2] at m2
    exact mod8_sys hsys _ _ _ _ m1 m2

end Local

/-! ### 3. `t = q(T)` in the algebra `A` -/

section Global

local notation "𝐀" => modelW.toAffine.A
local notation "𝐓" => AdjoinRoot.root modelW.toAffine.f

theorem root_A_eq : 𝐓 ^ 3 + 201 * 𝐓 ^ 2 - 574592 * 𝐓 + 134741824 = 0 := by
  have h : aeval 𝐓 modelW.toAffine.f = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  rw [f_modelW] at h
  simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
  linear_combination h

/-- `1/35912` in `A`. -/
noncomputable def cA : 𝐀 := algebraMap ℚ 𝐀 (1 / 35912)

theorem cA_mul : cA * 35912 = 1 := by
  rw [cA, ← map_ofNat (algebraMap ℚ 𝐀), ← map_mul]
  norm_num

/-- `t = q(T) = (3T² + 1675T − 1077360)/35912` in `A`. -/
noncomputable def tA : 𝐀 := cA * (3 * 𝐓 ^ 2 + 1675 * 𝐓 - 1077360)

/-- `t³ + t − 4 = 0` in `A`. -/
theorem tA_eq : tA ^ 3 + tA - 4 = 0 := by
  unfold tA
  linear_combination cA ^ 3 * (27 * 𝐓 ^ 3 + 39798 * 𝐓 ^ 2 + 3676491 * 𝐓 - 9292373648) *
      root_A_eq +
    (-(cA * (3 * 𝐓 ^ 2 + 1675 * 𝐓 - 1077360) * (1 + 35912 * cA)) +
      4 * ((35912 * cA) ^ 2 + 35912 * cA + 1)) * cA_mul

/-- `T = −201t² − 268t − 201` in `A`. -/
theorem T_eq_tA : 𝐓 = -201 * tA ^ 2 - 268 * tA - 201 := by
  unfold tA
  linear_combination (cA ^ 2 * (1809 * 𝐓 + 1656441)) * root_A_eq -
    (𝐓 * (1 + 35912 * cA) + 201 * (1 + 35912 * cA) +
      268 * cA * (3 * 𝐓 ^ 2 + 1675 * 𝐓 - 1077360)) * cA_mul

/-- `t` is the generator `θ` of the field factor. -/
theorem projFactor_tA :
    AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default tA =
      (thetaW default : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) := by
  have hroot := AdjoinRoot.projFactor_mk modelW.toAffine.f_ne_zero
    modelW.toAffine.squarefree_f X (default : modelW.toAffine.f.Factors)
  simp only [AdjoinRoot.mk_X] at hroot
  have hc : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default
      cA = (35912 : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))⁻¹ := by
    rw [cA, AlgHom.commutes, one_div, map_inv₀, map_ofNat]
  rw [coe_thetaW, tA, map_mul, hc, div_eq_inv_mul]
  congr 1

/-- `projFactor` is injective: `f` is irreducible, so `A` is its only field factor. -/
theorem projFactor_injective :
    Function.Injective (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f (default : modelW.toAffine.f.Factors)) := by
  intro a b hab
  apply (AdjoinRoot.equivPiFactors modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f).injective
  funext p
  obtain rfl : p = default := Subsingleton.elim _ _
  exact hab

end Global

/-! ### 4. Base change of `W` to an extension field `L/ℚ` -/

section BaseChange

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (modelW.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (modelW.baseChange L).toAffine.f

/-- `t = q(T)` in `(W⁄L).A`. -/
noncomputable def tL : 𝐀 :=
  algebraMap L 𝐀 (algebraMap ℚ L (1 / 35912)) * (3 * 𝐓 ^ 2 + 1675 * 𝐓 - 1077360)

theorem mapA_root_W : modelW.toAffine.mapA L (AdjoinRoot.root modelW.toAffine.f) = 𝐓 := by
  rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]

theorem mapA_algebraMap_W (q : ℚ) :
    modelW.toAffine.mapA L (algebraMap ℚ modelW.toAffine.A q) =
      algebraMap L 𝐀 (algebraMap ℚ L q) := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, mapA_mk, Polynomial.map_C, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

theorem mapA_tA : modelW.toAffine.mapA L tA = tL L := by
  unfold tA cA tL
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, mapA_algebraMap_W, mapA_root_W]

theorem tL_eq : tL L ^ 3 + tL L - 4 = 0 := by
  have h := congrArg (modelW.toAffine.mapA L) tA_eq
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, mapA_tA] using h

theorem T_eq_tL : 𝐓 = -201 * tL L ^ 2 - 268 * tL L - 201 := by
  have h := congrArg (modelW.toAffine.mapA L) T_eq_tA
  simpa only [map_sub, map_mul, map_pow, map_ofNat, map_neg, mapA_root_W, mapA_tA] using h

theorem T_sq_eq_tL : 𝐓 ^ 2 = 471345 + 161604 * tL L + 112225 * tL L ^ 2 := by
  rw [T_eq_tL]
  linear_combination (40401 * tL L + 107736) * tL_eq L

/-- Every element of `(W⁄L).A` has coordinates `U + Vt + Wt²` over `L`. -/
theorem exists_coords_baseChange (s : 𝐀) : ∃ U V W : L,
    s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL L + algebraMap L 𝐀 W * tL L ^ 2 := by
  have hmonic := (modelW.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (modelW.baseChange L).toAffine.f
        (p %ₘ (modelW.baseChange L).toAffine.f) =
      AdjoinRoot.mk (modelW.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (modelW.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (modelW.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (modelW.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (modelW.baseChange L).toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ (modelW.baseChange L).toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (modelW.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0 - 201 * c1 + 471345 * c2, -268 * c1 + 161604 * c2, -201 * c1 + 112225 * c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  rw [T_sq_eq_tL, T_eq_tL]
  ring

private theorem T_coords_eq_zero_baseChange (a0 a1 a2 : L)
    (h : algebraMap L 𝐀 a0 + algebraMap L 𝐀 a1 * 𝐓 + algebraMap L 𝐀 a2 * 𝐓 ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have hpoly : AdjoinRoot.mk (modelW.baseChange L).toAffine.f
      (C a2 * X ^ 2 + C a1 * X + C a0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- `1`, `t`, `t²` are linearly independent over `L` in `(W⁄L).A`. -/
theorem coords_eq_zero_baseChange (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * tL L + algebraMap L 𝐀 c2 * tL L ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have hb1 : (35912 : 𝐀) * tL L = -1077360 + 1675 * 𝐓 + 3 * 𝐓 ^ 2 := by
    linear_combination (-1675) * T_eq_tL L - 3 * T_sq_eq_tL L
  have hb2 : (35912 : 𝐀) * tL L ^ 2 = 1400568 - 2412 * 𝐓 - 4 * 𝐓 ^ 2 := by
    linear_combination 2412 * T_eq_tL L + 4 * T_sq_eq_tL L
  have hT : algebraMap L 𝐀 (35912 * c0 - 1077360 * c1 + 1400568 * c2) +
      algebraMap L 𝐀 (1675 * c1 - 2412 * c2) * 𝐓 +
      algebraMap L 𝐀 (3 * c1 - 4 * c2) * 𝐓 ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_ofNat]
    linear_combination 35912 * h - algebraMap L 𝐀 c1 * hb1 - algebraMap L 𝐀 c2 * hb2
  obtain ⟨h0, h1, h2⟩ := T_coords_eq_zero_baseChange L _ _ _ hT
  have hc2 : c2 = 0 := by
    have hmul : (536 : L) * c2 = 0 := by linear_combination 1675 * h2 - 3 * h1
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hc1 : c1 = 0 := by
    rw [hc2] at h2
    have hmul : (3 : L) * c1 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hc0 : c0 = 0 := by
    rw [hc1, hc2] at h0
    have hmul : (35912 : L) * c0 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact ⟨hc0, hc1, hc2⟩

theorem eval_f_baseChange (x : L) :
    (modelW.baseChange L).toAffine.f.eval x =
      x ^ 3 + 201 * x ^ 2 - 574592 * x + 134741824 := by
  rw [eval_f]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
    map_neg, map_ofNat]
  ring

/-- At a root `x` of `f`, the corrected representative `x − T + fCofactor x` in coordinates. -/
theorem sub_add_fCofactor_coords (x : L) :
    algebraMap L 𝐀 x - 𝐓 + AdjoinRoot.mk (modelW.baseChange L).toAffine.f
        ((modelW.baseChange L).toAffine.fCofactor x) =
      algebraMap L 𝐀 (x ^ 2 + x - 143447) + algebraMap L 𝐀 (108004 - 268 * x) * tL L +
        algebraMap L 𝐀 (72025 - 201 * x) * tL L ^ 2 := by
  have ha₂ : (modelW.baseChange L).toAffine.a₂ = 201 := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have ha₄ : (modelW.baseChange L).toAffine.a₄ = -574592 := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  rw [fCofactor, ha₂, ha₄]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X]
  rw [← AdjoinRoot.algebraMap_eq]
  linear_combination (algebraMap L 𝐀 x + 200) * T_eq_tL L + T_sq_eq_tL L

/-- `π s²` in the basis `1, t, t²`. -/
theorem pi_mul_sq_coords (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL L + algebraMap L 𝐀 W * tL L ^ 2) :
    (tL L ^ 2 + tL L + 2) * s ^ 2 =
      algebraMap L 𝐀 (piForm0 U V W) + algebraMap L 𝐀 (piForm1 U V W) * tL L +
      algebraMap L 𝐀 (piForm2 U V W) * tL L ^ 2 := by
  rw [hs]
  simp only [piForm0, piForm1, piForm2, map_add, map_mul, map_pow, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL L
  linear_combination
    ((2 * u * v + 2 * u * w + v ^ 2 + 2 * v * w + 3 * w ^ 2) +
     (2 * u * w + v ^ 2 + 2 * v * w + w ^ 2) * t +
     (2 * v * w + w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * tL_eq L

/-- `πη s²` in the basis `1, t, t²`. -/
theorem piEta_mul_sq_coords (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL L + algebraMap L 𝐀 W * tL L ^ 2) :
    (tL L ^ 2 + 3 * tL L - 6) * s ^ 2 =
      algebraMap L 𝐀 (piEtaForm0 U V W) + algebraMap L 𝐀 (piEtaForm1 U V W) * tL L +
      algebraMap L 𝐀 (piEtaForm2 U V W) * tL L ^ 2 := by
  rw [hs]
  simp only [piEtaForm0, piEtaForm1, piEtaForm2, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL L
  linear_combination
    ((2 * u * v + 6 * u * w + 3 * v ^ 2 - 14 * v * w + w ^ 2) +
     (2 * u * w + v ^ 2 + 6 * v * w - 7 * w ^ 2) * t +
     (2 * v * w + 3 * w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * tL_eq L

/-! ### 5. The exclusions modulo 8 -/

section ModEight

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 8)

include ρ

/-- A root of `f` over `L` is integral, and `≡ 0, 4` or `7 (mod 8)`. -/
theorem exists_root_mod_eight {x : L} (hx : (modelW.baseChange L).toAffine.f.eval x = 0) :
    ∃ x0 : O, (x0 : L) = x ∧ (ρ x0 = 0 ∨ ρ x0 = 4 ∨ ρ x0 = 7) := by
  have : CharZero L := algebraRat.charZero L
  rw [eval_f_baseChange] at hx
  have hmem : x ∈ O := by
    rcases O.mem_or_inv_mem x with hm | hinv
    · exact hm
    · have hne : x ≠ 0 := by
        rintro rfl
        norm_num at hx
      have heq : x = -201 + 574592 * x⁻¹ - 134741824 * x⁻¹ ^ 2 := by
        field_simp
        linear_combination hx
      rw [heq]
      exact sub_mem (add_mem (neg_mem (by exact_mod_cast natCast_mem O 201))
        (mul_mem (by exact_mod_cast natCast_mem O 574592) hinv))
        (mul_mem (by exact_mod_cast natCast_mem O 134741824) (pow_mem hinv 2))
  refine ⟨⟨x, hmem⟩, rfl, ?_⟩
  have hO : (⟨x, hmem⟩ : O) ^ 3 + 201 * ⟨x, hmem⟩ ^ 2 - 574592 * ⟨x, hmem⟩ + 134741824 = 0 :=
    Subtype.ext (by push_cast; exact hx)
  have h := congrArg ρ hO
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
  generalize ρ ⟨x, hmem⟩ = z at h ⊢
  revert z
  decide

theorem pi_mul_sq_ne_one (s : 𝐀) : (tL L ^ 2 + tL L + 2) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := pi_mul_sq_coords L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (piForm0 U V W - 1) + algebraMap L 𝐀 (piForm1 U V W) * tL L +
      algebraMap L 𝐀 (piForm2 U V W) * tL L ^ 2 = 0 := by
    simp only [map_sub, map_one]
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  exact no_local_pi_one O ρ (by linear_combination h0) h1 h2

theorem pi_mul_sq_ne_point (s : 𝐀) (x : L) :
    (tL L ^ 2 + tL L + 2) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := pi_mul_sq_coords L U V W s hs
  rw [h, T_eq_tL] at hk
  have hz : algebraMap L 𝐀 (piForm0 U V W - (x + 201)) +
      algebraMap L 𝐀 (piForm1 U V W - 268) * tL L +
      algebraMap L 𝐀 (piForm2 U V W - 201) * tL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_ofNat]
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  exact no_local_pi_sys O ρ 268 201 (by simp only [map_ofNat]; decide)
    (by simp only [map_ofNat]; decide) pi_mod8_41
    (by change _ = O.subtype 268; rw [map_ofNat]; linear_combination h1)
    (by change _ = O.subtype 201; rw [map_ofNat]; linear_combination h2)

theorem pi_mul_sq_ne_root (s : 𝐀) {x : L} (hx : (modelW.baseChange L).toAffine.f.eval x = 0) :
    (tL L ^ 2 + tL L + 2) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 +
      AdjoinRoot.mk (modelW.baseChange L).toAffine.f
        ((modelW.baseChange L).toAffine.fCofactor x) := by
  intro h
  obtain ⟨x0, rfl, hx0⟩ := exists_root_mod_eight O ρ hx
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := pi_mul_sq_coords L U V W s hs
  rw [h, sub_add_fCofactor_coords] at hk
  have hz : algebraMap L 𝐀 (piForm0 U V W - ((x0 : L) ^ 2 + x0 - 143447)) +
      algebraMap L 𝐀 (piForm1 U V W - (108004 - 268 * x0)) * tL L +
      algebraMap L 𝐀 (piForm2 U V W - (72025 - 201 * x0)) * tL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  have e1 : piForm1 U V W = ((108004 - 268 * x0 : O) : L) := by
    change _ = O.subtype (108004 - 268 * x0)
    simp only [map_sub, map_mul, map_ofNat, ValuationSubring.coe_subtype]
    linear_combination h1
  have e2 : piForm2 U V W = ((72025 - 201 * x0 : O) : L) := by
    change _ = O.subtype (72025 - 201 * x0)
    simp only [map_sub, map_mul, map_ofNat, ValuationSubring.coe_subtype]
    linear_combination h2
  rcases hx0 with h0 | h4 | h7
  · exact no_local_pi_sys O ρ _ _ (R1 := 4) (R2 := 1)
      (by simp only [map_sub, map_mul, map_ofNat, h0]; decide)
      (by simp only [map_sub, map_mul, map_ofNat, h0]; decide) pi_mod8_41 e1 e2
  · exact no_local_pi_sys O ρ _ _ (R1 := 4) (R2 := 5)
      (by simp only [map_sub, map_mul, map_ofNat, h4]; decide)
      (by simp only [map_sub, map_mul, map_ofNat, h4]; decide) pi_mod8_45 e1 e2
  · exact no_local_pi_sys O ρ _ _ (R1 := 0) (R2 := 2)
      (by simp only [map_sub, map_mul, map_ofNat, h7]; decide)
      (by simp only [map_sub, map_mul, map_ofNat, h7]; decide) pi_mod8_02 e1 e2

theorem piEta_mul_sq_ne_one (s : 𝐀) : (tL L ^ 2 + 3 * tL L - 6) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := piEta_mul_sq_coords L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (piEtaForm0 U V W - 1) + algebraMap L 𝐀 (piEtaForm1 U V W) * tL L +
      algebraMap L 𝐀 (piEtaForm2 U V W) * tL L ^ 2 = 0 := by
    simp only [map_sub, map_one]
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  exact no_local_piEta_one O ρ (by linear_combination h0) h1 h2

theorem piEta_mul_sq_ne_point (s : 𝐀) (x : L) :
    (tL L ^ 2 + 3 * tL L - 6) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := piEta_mul_sq_coords L U V W s hs
  rw [h, T_eq_tL] at hk
  have hz : algebraMap L 𝐀 (piEtaForm0 U V W - (x + 201)) +
      algebraMap L 𝐀 (piEtaForm1 U V W - 268) * tL L +
      algebraMap L 𝐀 (piEtaForm2 U V W - 201) * tL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_ofNat]
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  exact no_local_piEta_sys O ρ 268 201 (by simp only [map_ofNat]; decide)
    (by simp only [map_ofNat]; decide) piEta_mod8_41
    (by change _ = O.subtype 268; rw [map_ofNat]; linear_combination h1)
    (by change _ = O.subtype 201; rw [map_ofNat]; linear_combination h2)

theorem piEta_mul_sq_ne_root (s : 𝐀) {x : L} (hx : (modelW.baseChange L).toAffine.f.eval x = 0) :
    (tL L ^ 2 + 3 * tL L - 6) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 +
      AdjoinRoot.mk (modelW.baseChange L).toAffine.f
        ((modelW.baseChange L).toAffine.fCofactor x) := by
  intro h
  obtain ⟨x0, rfl, hx0⟩ := exists_root_mod_eight O ρ hx
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := piEta_mul_sq_coords L U V W s hs
  rw [h, sub_add_fCofactor_coords] at hk
  have hz : algebraMap L 𝐀 (piEtaForm0 U V W - ((x0 : L) ^ 2 + x0 - 143447)) +
      algebraMap L 𝐀 (piEtaForm1 U V W - (108004 - 268 * x0)) * tL L +
      algebraMap L 𝐀 (piEtaForm2 U V W - (72025 - 201 * x0)) * tL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  have e1 : piEtaForm1 U V W = ((108004 - 268 * x0 : O) : L) := by
    change _ = O.subtype (108004 - 268 * x0)
    simp only [map_sub, map_mul, map_ofNat, ValuationSubring.coe_subtype]
    linear_combination h1
  have e2 : piEtaForm2 U V W = ((72025 - 201 * x0 : O) : L) := by
    change _ = O.subtype (72025 - 201 * x0)
    simp only [map_sub, map_mul, map_ofNat, ValuationSubring.coe_subtype]
    linear_combination h2
  rcases hx0 with h0 | h4 | h7
  · exact no_local_piEta_sys O ρ _ _ (R1 := 4) (R2 := 1)
      (by simp only [map_sub, map_mul, map_ofNat, h0]; decide)
      (by simp only [map_sub, map_mul, map_ofNat, h0]; decide) piEta_mod8_41 e1 e2
  · exact no_local_piEta_sys O ρ _ _ (R1 := 4) (R2 := 5)
      (by simp only [map_sub, map_mul, map_ofNat, h4]; decide)
      (by simp only [map_sub, map_mul, map_ofNat, h4]; decide) piEta_mod8_45 e1 e2
  · exact no_local_piEta_sys O ρ _ _ (R1 := 0) (R2 := 2)
      (by simp only [map_sub, map_mul, map_ofNat, h7]; decide)
      (by simp only [map_sub, map_mul, map_ofNat, h7]; decide) piEta_mod8_02 e1 e2

omit ρ in
open scoped Classical in
/-- **A class `α z²` fails the local condition at `L`** when neither `1`, nor `x − T`, nor (at a
root of `f`) `x − T + fCofactor x` is `α` times a square over `L`. -/
theorem notMem_localCondition_of_eq_mul_sq (αA : modelW.toAffine.A)
    (hne1 : ∀ s : 𝐀, modelW.toAffine.mapA L αA * s ^ 2 ≠ 1)
    (hneP : ∀ (s : 𝐀) (x : L), modelW.toAffine.mapA L αA * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓)
    (hneR : ∀ (s : 𝐀) {x : L}, (modelW.baseChange L).toAffine.f.eval x = 0 →
      modelW.toAffine.mapA L αA * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 +
        AdjoinRoot.mk (modelW.baseChange L).toAffine.f ((modelW.baseChange L).toAffine.fCofactor x))
    {u : modelW.toAffine.Aˣ} (z : modelW.toAffine.A) (hu : (u : modelW.toAffine.A) = αA * z ^ 2) :
    (u : modelW.toAffine.M) ∉ modelW.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  set uL : 𝐀ˣ := Units.map (modelW.toAffine.mapA L).toMonoidHom u with huL
  have hval : (uL : 𝐀) = modelW.toAffine.mapA L αA * modelW.toAffine.mapA L z ^ 2 := by
    change modelW.toAffine.mapA L (u : modelW.toAffine.A) = _
    rw [hu, map_mul, map_pow]
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (modelW.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (modelW.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (modelW.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨w, hw⟩ := h1
    have key : (uL : 𝐀) * (w * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hw]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact hne1 (modelW.toAffine.mapA L z * (w * ((uL⁻¹ : 𝐀ˣ) : 𝐀))) (by linear_combination key)
  · rw [hPt, μ₀_some] at hP'
    by_cases hx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hx] at hP'
      obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hP'
      have hu' : uL = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit * w ^ 2 := by
        have hw' : w ^ 2 =
            ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit)⁻¹ * uL := hw
        rw [hw', mul_inv_cancel_left]
      have hv := congrArg Units.val hu'
      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_add, map_sub,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
      refine hneR (modelW.toAffine.mapA L z * ((w⁻¹ : 𝐀ˣ) : 𝐀)) hx ?_
      rw [mul_pow, ← mul_assoc, hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one,
        AdjoinRoot.algebraMap_eq]
    · rw [μX_of_eval_f_ne_zero hx] at hP'
      obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hP'
      have hu' : uL = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit * w ^ 2 := by
        have hw' : w ^ 2 = ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit)⁻¹ * uL := hw
        rw [hw', mul_inv_cancel_left]
      have hv := congrArg Units.val hu'
      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
      refine hneP (modelW.toAffine.mapA L z * ((w⁻¹ : 𝐀ˣ) : 𝐀)) x ?_
      rw [mul_pow, ← mul_assoc, hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one,
        AdjoinRoot.algebraMap_eq]

end ModEight

end BaseChange

/-! ### 6. The completion at 2 -/

section Local2

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

local notation "θK" => (thetaW default : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))

open scoped Classical in
/-- **The class `π` of `θ² + θ + 2` fails the local condition at 2**: a unit of `A`
whose component is `(θ² + θ + 2) z²` is `α z'²` in `A` (`projFactor_injective`), and its
image over `ℚ₂` is neither `1`, nor `x − T`, nor `x − T + fCofactor x` modulo squares. -/
theorem false_of_localCondition_two_of_projFactor_eq_pi {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeTwo109.adicCompletion ℚ))
    {z : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])}
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default
      (u : modelW.toAffine.A) = (θK ^ 2 + θK + 2) * z ^ 2) : False := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  have hz := AdjoinRoot.projFactor_mk modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f q
    (default : modelW.toAffine.f.Factors)
  have hu' : (u : modelW.toAffine.A) =
      (tA ^ 2 + tA + 2) * AdjoinRoot.mk modelW.toAffine.f q ^ 2 := projFactor_injective (by
    rw [h]
    simp only [map_mul, map_add, map_pow, map_ofNat, projFactor_tA, hz])
  refine @notMem_localCondition_of_eq_mul_sq (placeTwo109.adicCompletion ℚ) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo109) (tA ^ 2 + tA + 2)
    (fun s ↦ ?_) (fun s x ↦ ?_) (fun s x hx ↦ ?_) u _ hu' hu
  · simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA] using
      pi_mul_sq_ne_one (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 s
  · simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA] using
      pi_mul_sq_ne_point (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 s x
  · simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA] using
      pi_mul_sq_ne_root (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 s hx

open scoped Classical in
/-- **The class `πη` of `θ² + 3θ − 6` fails the local condition at 2**: a unit of `A`
whose component is `(θ² + 3θ − 6) z²` is `α z'²` in `A` (`projFactor_injective`), and its
image over `ℚ₂` is neither `1`, nor `x − T`, nor `x − T + fCofactor x` modulo squares. -/
theorem false_of_localCondition_two_of_projFactor_eq_piEta {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeTwo109.adicCompletion ℚ))
    {z : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])}
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default
      (u : modelW.toAffine.A) = (θK ^ 2 + 3 * θK - 6) * z ^ 2) : False := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  have hz := AdjoinRoot.projFactor_mk modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f q
    (default : modelW.toAffine.f.Factors)
  have hu' : (u : modelW.toAffine.A) =
      (tA ^ 2 + 3 * tA - 6) * AdjoinRoot.mk modelW.toAffine.f q ^ 2 := projFactor_injective (by
    rw [h]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, projFactor_tA, hz])
  refine @notMem_localCondition_of_eq_mul_sq (placeTwo109.adicCompletion ℚ) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo109) (tA ^ 2 + 3 * tA - 6)
    (fun s ↦ ?_) (fun s x ↦ ?_) (fun s x hx ↦ ?_) u _ hu' hu
  · simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA] using
      piEta_mul_sq_ne_one (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 s
  · simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA] using
      piEta_mul_sq_ne_point (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 s x
  · simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA] using
      piEta_mul_sq_ne_root (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 s hx

end Local2

end TauTrack.RankTwoTwist.P109m67.Descent
