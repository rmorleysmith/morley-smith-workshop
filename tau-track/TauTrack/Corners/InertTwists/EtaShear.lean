/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PencilTwists
public import TauTrack.Tones.EtaCharacter
public import TauTrack.LevelEleven.EtaSq

/-!
# The η² multiplier of the twist shear

The proper class of the degree pencil is invariant under twisting.
For a negative twist sign there is a unique lower unipotent shear matching
the two pencils. Its η² multiplier recovers the original trace modulo twelve.
The choice of a lower unipotent matrix matters here.
-/

@[expose] public section

open Complex ModularGroup Matrix.SpecialLinearGroup
open scoped ModularForm MatrixGroups Real
open TauTrack.Tones
open WeierstrassCurve TauCeti.Isogeny TauCeti.Isogeny.Hom
open TauTrack.Hub TauTrack.Siegel TauTrack.Corners.ShaAmplitude

namespace TauTrack.Corners.InertTwists

/-- The integral shear sending (r,s) to (r,s−ar). -/
def pencilShear (a : ℤ) : SL(2, ℤ) := ⟨!![1,0; -a,1], shear_det (-a)⟩

theorem pencilShear_eq (a : ℤ) : pencilShear a = S * T ^ a * S⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, coe_S]
  simp [pencilShear]

/-- The same shear in the explicit exponent formula used by the level-eleven computations. -/
theorem etaSqExp_pencilShear (a : ℤ) : etaSqExp (pencilShear a) = (a : ZMod 12) := by
  change etaSqExponent (↑(1 : ℤ)) (↑(0 : ℤ)) (↑(-a)) (↑(1 : ℤ)) = _
  simp only [etaSqExponent, Int.cast_one, Int.cast_zero, Int.cast_neg]
  split <;> ring

/-- Every abelian character reads the exponent of the translation. -/
theorem char_pencilShear {G : Type*} [CommGroup G] (χ : SL(2, ℤ) →* G) (a : ℤ) :
    χ (pencilShear a) = χ T ^ a := by
  rw [pencilShear_eq, map_mul, map_mul, map_zpow, map_inv, mul_comm (χ S),
    mul_assoc, mul_inv_cancel, mul_one]

theorem etaChar_pencilShear (a : ℤ) :
    etaChar (pencilShear a) = cexp (2 * π * I / 12) ^ a := by
  rw [← coe_etaCharUnits, char_pencilShear, Units.val_zpow_eq_zpow_val,
    coe_etaCharUnits, etaChar_T]

theorem etaSq_slash_pencilShear (a : ℤ) :
    TauTrack.Tones.etaSq ∣[(1 : ℤ)] (pencilShear a) = cexp (2 * π * I / 12) ^ a • TauTrack.Tones.etaSq := by
  rw [TauTrack.Tones.etaSq_slash, etaChar_pencilShear]

theorem etaChar_pencilShear_eq_iff (a b : ℤ) :
    etaChar (pencilShear a) = etaChar (pencilShear b) ↔ a ≡ b [ZMOD 12] := by
  have hp : IsPrimitiveRoot (etaCharUnits T) 12 :=
    IsPrimitiveRoot.coe_units_iff.mp isPrimitiveRoot_etaChar_T
  rw [← coe_etaCharUnits, ← coe_etaCharUnits, Units.val_inj, char_pencilShear,
    char_pencilShear, zpow_eq_zpow_iff_modEq, ← hp.eq_orderOf]
  norm_num

/-- Equality of the weight-one translates is exactly equality of residues. -/
theorem etaSq_slash_pencilShear_eq_iff (a b : ℤ) :
    TauTrack.Tones.etaSq ∣[(1 : ℤ)] (pencilShear a) = TauTrack.Tones.etaSq ∣[(1 : ℤ)] (pencilShear b) ↔
      a ≡ b [ZMOD 12] := by
  rw [TauTrack.Tones.etaSq_slash, TauTrack.Tones.etaSq_slash, ← etaChar_pencilShear_eq_iff]
  exact ⟨smul_etaSq_inj, fun h => by rw [h]⟩

variable (V : WeierstrassCurve ℤ) {D t n : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h : t^2 - 4*n = D) (ho : D % 4 = 1) {p : ℕ} [Fact p.Prime]
    (hs : chiZ hD p = -1)

local notation "red" => Int.castRingHom (ZMod p)
local notation "W" => V.quadraticTwistOf t n

include hD h ho hs in
theorem twist_pencil_shear_iff (a : ℤ) :
    (∀ r s : ℤ, linT (frobIndex ((W).map red)) ((s-a*r)^2) (r^2) (r*(s-a*r)) =
      linT (frobIndex (V.map red)) (s^2) (r^2) (r*s)) ↔
      a = (V.map red).frobeniusTrace := by
  simp only [linT, frobIndex, frobeniusTrace_twist V hD h ho p, hs]
  constructor
  · intro he
    have hz := he 1 0
    have hu := he 1 1
    nlinarith
  · rintro rfl r s
    ring

include hD h ho hs in
theorem twist_degree_shear_iff (K : Type*) [Field K] [Algebra (ZMod p) K] [IsSepClosed K]
    [((V.map red).toAffine).IsElliptic] [(((W).map red).toAffine).IsElliptic] (a : ℤ) :
    (∀ r s : ℤ,
      ((r • ofIsogeny (baseChangeFrobenius K ((W).map red).toAffine) -
        (s-a*r) • Hom.id ((((W).map red).toAffine)⁄K).toAffine).degree : ℤ) =
      ((r • ofIsogeny (baseChangeFrobenius K (V.map red).toAffine) -
        s • Hom.id (((V.map red).toAffine)⁄K).toAffine).degree : ℤ)) ↔
      a = (V.map red).frobeniusTrace := by
  simp only [degree_frobPencil_eq_linT]
  exact twist_pencil_shear_iff V hD h ho hs a

include hD h ho hs in
/-- A matching lower shear reads out the trace in both η² conventions. -/
theorem twist_pencil_eta (a : ℤ)
    (ha : ∀ r s : ℤ, linT (frobIndex ((W).map red)) ((s-a*r)^2) (r^2) (r*(s-a*r)) =
      linT (frobIndex (V.map red)) (s^2) (r^2) (r*s)) :
    etaSqExp (pencilShear a) = ((V.map red).frobeniusTrace : ZMod 12) ∧
      etaChar (pencilShear a) = cexp (2 * π * I / 12) ^ (V.map red).frobeniusTrace := by
  rw [(twist_pencil_shear_iff V hD h ho hs a).mp ha]
  exact ⟨etaSqExp_pencilShear _, etaChar_pencilShear _⟩

include hD h ho hs in
/-- Reversing the twist changes the sign of the trace. The two shear phases
agree exactly when that trace is divisible by six. -/
theorem twist_shear_phases_eq_iff :
    etaChar (pencilShear ((W).map red).frobeniusTrace) =
      etaChar (pencilShear (V.map red).frobeniusTrace) ↔ 6 ∣ (V.map red).frobeniusTrace := by
  rw [etaChar_pencilShear_eq_iff, frobeniusTrace_twist V hD h ho p, hs, neg_one_mul,
    Int.modEq_iff_dvd]
  omega

end TauTrack.Corners.InertTwists
