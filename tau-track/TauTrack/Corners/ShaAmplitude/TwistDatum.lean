/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.EveryD11
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# The Siegel–metaplectic datum of `11a1 ⊗ χ_D`, from `twistChiD`, up to its tower witness

`RankinSelbergOne.twistChiD N hD f` is a cusp form on `Γ₁(N D²)`. A
`SiegelMetaplecticBSDDatum` asks for a form on `Γ₀`. Since `χ_D² = 1` on `(ℤ/D)^×`, the twist has
trivial nebentypus (TauCeti's `CuspForm.twist_mem_cuspFormCharSpace`), so it is a form on
`Γ₀(N D²)` with the same function on `ℍ` (TauCeti's `cuspFormCharSpaceOneEquiv`):

* `twistChiD_mem_cuspFormCharSpace_one`, `twistChiD0`, `coe_twistChiD0`,
  `qExpansion_twistChiD0`: **`f ⊗ χ_D ∈ S₂(Γ₀(N D²))`**, with the same `q`-expansion.
* `twistDatum11`: **the `SiegelMetaplecticBSDDatum` of `E^D = 11a1 ⊗ χ_D`** (odd `D`,
  `χ_D(11) = −1`, `m₁₁(D) ≠ 0`) with `f = twistChiD0`, `r_aut = 0`,
  `Q_aut = Ω(E^D) · m₁₁(D)²/4`: every field is proved (modularity from `hcoeff_twist11`, the order
  and the leading coefficient from `four_mul_L_twist_eta11_odd`) except the tower witness, which
  is the argument `w : RankZeroSiegelMetaplecticBSD (11 D²) (twistChiD0 …)`.
* `matchesTateBSD_twistDatum11_iff`: its `MatchesTateBSD` is `rank = 0`, `Ш` finite and
  `#Ш · ∏ c_p / #tors² = m₁₁(D)²/4`.

The tower witness is a genus-two lift of `f₁₁ ⊗ χ_D` at level `11 D²` with Böcherer's identity
for its twists `L(f₁₁ ⊗ χ_D ⊗ χ_{D'}, 1)`; the corpus constructs such packages only at levels
`11`, `32` and `37`, so `w` is left as an argument. `MatchesTateBSD` does not depend on it.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauCeti.Multiquadratic
open ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Corners.Twists (AnalyticRankZeroTwist)

namespace TauTrack.Corners.ShaAmplitude

section Gamma0

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]

instance neZero_twistLevel : NeZero (N * D.natAbs ^ 2) :=
  ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 (NeZero.ne _))⟩

/-- **`f ⊗ χ_D` has trivial nebentypus**: `χ_D² = 1` on units. -/
theorem twistChiD_mem_cuspFormCharSpace_one (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    twistChiD N hD f ∈ cuspFormCharSpace 2 (1 : (ZMod (N * D.natAbs ^ 2))ˣ →* ℂˣ) := by
  have h1 := restrict_mem_cuspFormCharSpace_one f
  have h := CuspForm.twist_mem_cuspFormCharSpace (chiD hD) (L := N * D.natAbs ^ 2)
    (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _) (by rw [sq]; exact dvd_mul_left _ _) h1
  convert h using 2
  · symm
    ext u
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.one_apply, one_mul,
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom]
    set x := ((ZMod.unitsMap (dvd_of_mul_left_dvd (by rw [sq]; exact dvd_mul_left _ _)) u :
      (ZMod D.natAbs)ˣ) : ZMod D.natAbs)
    have hu : IsUnit x := Units.isUnit _
    have hsq := Int.isUnit_sq (hu.map (fundamentalDiscriminantChar D hD))
    rw [fundamentalDiscriminantCharCast_apply]
    exact_mod_cast hsq
  · rfl

/-- **`f ⊗ χ_D` as a cusp form on `Γ₀(N D²)`.** -/
noncomputable def twistChiD0 (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    CuspForm ((Gamma0 (N * D.natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  cuspFormCharSpaceOneEquiv (N * D.natAbs ^ 2) 2
    ⟨twistChiD N hD f, twistChiD_mem_cuspFormCharSpace_one hD f⟩

theorem coe_twistChiD0 (hD : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    ⇑(twistChiD0 hD f) = ⇑(twistChiD N hD f) :=
  coe_cuspFormCharSpaceOneEquiv_apply _

theorem qExpansion_twistChiD0 (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    qExpansion 1 (twistChiD0 hD f) = qExpansion 1 (twistChiD N hD f) := by
  rw [coe_twistChiD0]

end Gamma0

namespace Level11

/-- `L(twistChiD0, s) = L(twistChiD, s)`: both are the entire continuation of the same series. -/
theorem L_twistChiD0_eq (C : AnalyticRankZeroTwist) :
    ModularForm.L two_pos (twistChiD0 C.hD C.f) = ModularForm.L two_pos C.F := by
  obtain ⟨G, hG⟩ := C.exists_isContinuationOn_univ
  have h1 : Set.EqOn G (ModularForm.L two_pos (twistChiD0 C.hD C.f)) Set.univ := by
    refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hG
      (CuspForm.differentiable_L two_pos _) (c := 2) fun {s} hs ↦ ?_
    have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos (twistChiD0 C.hD C.f) (s := s)
      (by norm_num; linarith)
    rw [strictWidthInfty_Gamma0] at hL
    have hL' : ModularForm.L two_pos (twistChiD0 C.hD C.f) s =
        LSeries (fun m ↦ (qExpansion 1 (twistChiD0 C.hD C.f)).coeff m) s := by
      simpa using hL.symm
    rw [hL', qExpansion_twistChiD0]
    congr 1
    funext m
    exact (C.coeff_F m).symm
  have h2 := C.continuation_eq_L hG
  funext s
  exact (h1 (Set.mem_univ s)).symm.trans (h2 (Set.mem_univ s))

/-- **The Siegel–metaplectic datum of `11a1 ⊗ χ_D`**, built from `twistChiD`, given the tower
witness `w` at level `11 D²`. -/
noncomputable def twistDatum11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (hm : grossM11 D ≠ 0)
    (w : RankZeroSiegelMetaplecticBSD (11 * D.natAbs ^ 2) (twistChiD0 hD_fund TauTrack.eta11Form)) :
    SiegelMetaplecticBSDDatum (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) where
  N := 11 * D.natAbs ^ 2
  neZero_N := inferInstance
  f := twistChiD0 hD_fund TauTrack.eta11Form
  modularity m := by
    rw [qExpansion_twistChiD0]
    exact (analytic11 hD_neg hD_fund hodd hχ11 htn hm).coeff_F m
  r_aut := 0
  Q_aut := (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod * (grossM11 D : ℝ) ^ 2 / 4
  Q_aut_pos := by
    have h1 := (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos
    have h2 : (grossM11 D : ℝ) ≠ 0 := by exact_mod_cast hm
    have h3 : (0 : ℝ) < (grossM11 D : ℝ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h2).symm
    positivity
  analyticOrderAt_eq := by
    have hL : ModularForm.L two_pos (twistChiD0 hD_fund TauTrack.eta11Form) =
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) :=
      L_twistChiD0_eq (analytic11 hD_neg hD_fund hodd hχ11 htn hm)
    rw [hL, Nat.cast_zero,
      ((CuspForm.differentiable_L two_pos _).analyticAt 1).analyticOrderAt_eq_zero]
    exact (analytic11 hD_neg hD_fund hodd hχ11 htn hm).hL
  leadingCoeff_eq := by
    have hL : ModularForm.L two_pos (twistChiD0 hD_fund TauTrack.eta11Form) =
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) :=
      L_twistChiD0_eq (analytic11 hD_neg hD_fund hodd hχ11 htn hm)
    rw [hL, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    have h := four_mul_L_twist_eta11_odd hD_neg hD_fund hodd hχ11 htn
    push_cast
    linear_combination h / 4
  towerWitness := w

/-- **`MatchesTateBSD` for the datum of `11a1 ⊗ χ_D`.** -/
theorem matchesTateBSD_twistDatum11_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (hm : grossM11 D ≠ 0)
    (w : RankZeroSiegelMetaplecticBSD (11 * D.natAbs ^ 2) (twistChiD0 hD_fund TauTrack.eta11Form)) :
    (twistDatum11 hD_neg hD_fund hodd hχ11 htn hm w).MatchesTateBSD ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (grossM11 D : ℝ) ^ 2 / 4 :=
  matchesTateBSD_twist11_iff hD_neg hD_fund hodd hχ11 htn hm _

end Level11

end TauTrack.Corners.ShaAmplitude
