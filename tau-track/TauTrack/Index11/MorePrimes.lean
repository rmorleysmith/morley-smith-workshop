module

public import TauTrack.Index11.Saturation
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.BSDLadder.Theta61

/-!
# (h5) for 11a1 over `ℚ(√−7)` at `p = 13, 17, 19`

`heegnerPoint_ne_nsmul_add_of` (`Saturation.lean`) reduces (h5) at `p` to
`(36, −484) ∉ pE^{(−7)}(ℚ)`. Certificates `(p; ℓ, #E^{(−7)}(𝔽_ℓ), m)`, with
`m·(36, −484) ≢ 0 mod ℓ`: `(13; 31, 39, 3)`, `(17; 41, 34, 2)`, `(19; 131, 114, 6)`. The three
primes are inert in `ℚ(√−7)`, as K1's (h1) asks. Found by `~/Math/.venv/bin/python`
(8 Dec 2026); the counts and multiples are evaluated by the kernel over `ZMod ℓ`. The count at
`ℓ = 131` (17161 pairs) dominates: this file peaks at 9.7 GB resident and 21 s, against 6.2 GB
for `Saturation.lean`.

S79 stage K3, lane A.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauTrack.S48

namespace TauTrack.Index11

theorem fact_prime_31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

theorem fact_prime_41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩

theorem fact_prime_131 : Fact (Nat.Prime 131) := ⟨by norm_num⟩

attribute [local instance] fact_prime_31 fact_prime_41 fact_prime_131

theorem isElliptic_twistModel_neg7_zmod_31 :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 31))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_twistModel_neg7_zmod_41 :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 41))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#E^{(−7)}(𝔽₃₁) = 39 = 13·3`. -/
theorem card_twistModel_neg7_zmod_31 :
    Nat.card ((twistModel (-7)).map (Int.castRingHom (ZMod 31))).toAffine.Point = 39 := by
  have := isElliptic_twistModel_neg7_zmod_31
  rw [card_point_zmod]; decide +kernel

/-- `#E^{(−7)}(𝔽₄₁) = 34 = 17·2`. -/
theorem card_twistModel_neg7_zmod_41 :
    Nat.card ((twistModel (-7)).map (Int.castRingHom (ZMod 41))).toAffine.Point = 34 := by
  have := isElliptic_twistModel_neg7_zmod_41
  rw [card_point_zmod]; decide +kernel

theorem nonsingular_twistPoint_neg7_zmod_31 :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 31))).toAffine.Nonsingular ((36 : ℤ) : ZMod 31)
      ((-484 : ℤ) : ZMod 31) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

theorem nonsingular_twistPoint_neg7_zmod_41 :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 41))).toAffine.Nonsingular ((36 : ℤ) : ZMod 41)
      ((-484 : ℤ) : ZMod 41) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

theorem three_nsmul_twistPoint_neg7_zmod_31_ne_zero :
    3 • (Point.some _ _ nonsingular_twistPoint_neg7_zmod_31) ≠ 0 := by
  decide +kernel

theorem two_nsmul_twistPoint_neg7_zmod_41_ne_zero :
    2 • (Point.some _ _ nonsingular_twistPoint_neg7_zmod_41) ≠ 0 := by
  decide +kernel

/-- `(36, −484) ∉ 13E^{(−7)}(ℚ)`: `#E^{(−7)}(𝔽₃₁) = 13·3` and `3·(36, −484) ≢ 0 mod 31`. -/
theorem thirteen_nsmul_ne_twistPointNeg7 (R : ((twistModel (-7)).baseChange ℚ).toAffine.Point) :
    13 • R ≠ twistPointNeg7 :=
  nsmul_ne_some_of_card (twistModel (-7)) 31 (by rw [Δ_twistModel]; norm_num)
    nonsingular_twistPoint_neg7' nonsingular_twistPoint_neg7_zmod_31 (p := 13) (m := 3)
    (by rw [card_twistModel_neg7_zmod_31]) three_nsmul_twistPoint_neg7_zmod_31_ne_zero R

/-- `(36, −484) ∉ 17E^{(−7)}(ℚ)`: `#E^{(−7)}(𝔽₄₁) = 17·2` and `2·(36, −484) ≢ 0 mod 41`. -/
theorem seventeen_nsmul_ne_twistPointNeg7 (R : ((twistModel (-7)).baseChange ℚ).toAffine.Point) :
    17 • R ≠ twistPointNeg7 :=
  nsmul_ne_some_of_card (twistModel (-7)) 41 (by rw [Δ_twistModel]; norm_num)
    nonsingular_twistPoint_neg7' nonsingular_twistPoint_neg7_zmod_41 (p := 17) (m := 2)
    (by rw [card_twistModel_neg7_zmod_41]) two_nsmul_twistPoint_neg7_zmod_41_ne_zero R

theorem isElliptic_twistModel_neg7_zmod_131 :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 131))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#E^{(−7)}(𝔽₁₃₁) = 114 = 19·6` (17161 pairs, counted by the kernel). -/
theorem card_twistModel_neg7_zmod_131 :
    Nat.card ((twistModel (-7)).map (Int.castRingHom (ZMod 131))).toAffine.Point = 114 := by
  have := isElliptic_twistModel_neg7_zmod_131
  rw [card_point_zmod]; decide +kernel

theorem nonsingular_twistPoint_neg7_zmod_131 :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 131))).toAffine.Nonsingular
      ((36 : ℤ) : ZMod 131) ((-484 : ℤ) : ZMod 131) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

theorem six_nsmul_twistPoint_neg7_zmod_131_ne_zero :
    6 • (Point.some _ _ nonsingular_twistPoint_neg7_zmod_131) ≠ 0 := by
  decide +kernel

/-- `(36, −484) ∉ 19E^{(−7)}(ℚ)`: `#E^{(−7)}(𝔽₁₃₁) = 19·6` and `6·(36, −484) ≢ 0 mod 131`. -/
theorem nineteen_nsmul_ne_twistPointNeg7 (R : ((twistModel (-7)).baseChange ℚ).toAffine.Point) :
    19 • R ≠ twistPointNeg7 :=
  nsmul_ne_some_of_card (twistModel (-7)) 131 (by rw [Δ_twistModel]; norm_num)
    nonsingular_twistPoint_neg7' nonsingular_twistPoint_neg7_zmod_131 (p := 19) (m := 6)
    (by rw [card_twistModel_neg7_zmod_131]) six_nsmul_twistPoint_neg7_zmod_131_ne_zero R

/-- **(h5) at `p = 13`, `17`, `19`** (all inert in `ℚ(√−7)`): `y_K ∉ pE(K) + E(K)_tors`. -/
theorem heegnerPoint_ne_nsmul_add_13_17_19 {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 2)
    (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) :
    13 • Q + T ≠ heegnerPoint hω ∧ 17 • Q + T ≠ heegnerPoint hω ∧
      19 • Q + T ≠ heegnerPoint hω :=
  ⟨heegnerPoint_ne_nsmul_add_of hω thirteen_nsmul_ne_twistPointNeg7 Q T hT,
    heegnerPoint_ne_nsmul_add_of hω seventeen_nsmul_ne_twistPointNeg7 Q T hT,
    heegnerPoint_ne_nsmul_add_of hω nineteen_nsmul_ne_twistPointNeg7 Q T hT⟩

end TauTrack.Index11
