/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.TwistOdd
public import TauTrack.Corners.ShaAmplitude.Siegel
public import TauTrack.Szpiro.EichlerShimura11
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic

/-!
# `11a1 ⊗ χ_D` for every odd `D`: Tate's side with no datum hypotheses

For every odd negative fundamental discriminant `D` with `χ_D(11) = −1`, every `t, n ∈ ℤ` with
`t² − 4n = D`, and the twist `E^D = E.quadraticTwistOf t n` of `E = 11a1`:

* `LFunction_twist11`, `hcoeff_twist11`: **`aₙ(E^D) = χ_D(n) aₙ(f₁₁)` for every `n`**
  (`LFunction_twist_odd` with `11a1`'s modularity `Szpiro.EichlerShimura.modularity_E11Q`; the
  trace relation at `2` is two kernel checks).
* `analytic11`: the rank-zero twist datum of `E^D` when `m₁₁(D) ≠ 0`
  (`L(f₁₁ ⊗ χ_D, 1) ≠ 0` from `four_mul_L_twist_eta11_odd`).
* `birchSwinnertonDyer_twist11_iff`: **TauCeti's `BirchSwinnertonDyer` for `E^D` with `Ш`
  finite holds exactly when `rank E^D(ℚ) = 0`, `Ш(E^D)` is finite and
  `#Ш · ∏ c_p / #tors² = m₁₁(D)²/4`.** The analytic side, the twisted modularity, the
  minimality of the model and the periods are all proved; the right side is Tate's arithmetic.
* `matchesTateBSD_twist11_iff`: **for every `SiegelMetaplecticBSDDatum d` of `E^D`,
  `d.MatchesTateBSD` is the same condition**, with no hypothesis on `d` (it goes through
  `matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha`).

Instances: `D = −67` (`#Ш · ∏ c_p / #tors² = 9`) and `D = −3` (`= 1`).

The datum itself is not constructed: its `towerWitness` field asks for a
`RankZeroSiegelMetaplecticBSD (11·D²)` package of `f₁₁ ⊗ χ_D` (a genus-two lift at level
`11 D²` and Böcherer's identity for the twists of `f₁₁ ⊗ χ_D`), which the corpus does not have.
The statements above hold for every datum, so none is needed for them.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauCeti.Multiquadratic
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Corners.Twists (AnalyticRankZeroTwist)
open TauTrack.RankTwoTwist.Rule (frobeniusTrace_map_eq_card)

namespace TauTrack.Corners.ShaAmplitude.Level11

theorem Δ_curve11a2_eq : curve11a2.Δ = -((11 ^ 5 : ℕ) : ℤ) := by
  rw [Δ_curve11a2]; norm_num

theorem not_dvd_Δ_curve11a2 (p : ℕ) (hp : p.Prime) (h11 : p ≠ 11) : ¬ (p : ℤ) ∣ curve11a2.Δ := by
  rw [Δ_curve11a2_eq, dvd_neg, Int.natCast_dvd_natCast]
  intro h
  exact h11 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist11_zero :
    ((curve11a2.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve11a2.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist11_one :
    ((curve11a2.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve11a2.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `t` is odd when `t² − 4n` is `1` modulo `4`. -/
theorem odd_t_of_mod_four {D t n : ℤ} (htn : t ^ 2 - 4 * n = D) (hodd : D % 4 = 1) :
    t % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
    have : D = 4 * (k ^ 2 - n) := by rw [← htn]; ring
    omega
  · exact h

/-- `11 ∤ D` when `χ_D(11) = −1`. -/
theorem not_dvd_of_chiD_eleven {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD (11 : ZMod D.natAbs) = -1) : ¬ ((11 : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := 11) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ11
  have e : ((11 : ℕ) : ZMod D.natAbs) = 11 := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ11
  norm_num at hχ11

/-- **`aₙ(E^D) = χ_D(n) aₙ(11a1)` for every odd fundamental `D` prime to `11`.** -/
theorem LFunction_twist11 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (h11 : ¬ ((11 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((curve11a2.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve11a2.baseChange ℚ).LFunction m :=
  LFunction_twist_odd curve11a2 hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := 11)
    (by norm_num) h11 htn not_dvd_Δ_curve11a2
    (by rw [Δ_curve11a2_eq]; norm_num) (by rw [Δ_curve11a2_eq]; norm_num)
    (frobeniusTrace_two_twist curve11a2 hD htn (odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist11_zero frobeniusTrace_two_twist11_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f₁₁)`**: the coefficients of `f₁₁ ⊗ χ_D`. -/
theorem hcoeff_twist11 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (h11 : ¬ ((11 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (qExpansion 1 TauTrack.eta11Form).coeff m := by
  rw [← baseChange_twist11]
  refine hcoeff_twist_odd hD (fun k ↦ ?_) (LFunction_twist11 hD hodd h11 htn) m
  rw [show curve11a2.baseChange ℚ = E11Q from rfl, Szpiro.EichlerShimura.modularity_E11Q,
    TauTrack.newform11_spec]

theorem isElliptic_twist11 {t n : ℤ} (h : t ^ 2 - 4 * n ≠ 0) :
    (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  E11Q.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-- **The rank-zero twist datum of `11a1 ⊗ χ_D`** for odd `D` with `m₁₁(D) ≠ 0`. -/
noncomputable def analytic11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (hm : grossM11 D ≠ 0) :
    AnalyticRankZeroTwist where
  N := 11
  f := TauTrack.eta11Form
  D := D
  hD := hD_fund
  hL := by
    intro h0
    have h := four_mul_L_twist_eta11_odd hD_neg hD_fund hodd hχ11 htn
    rw [h0, mul_zero] at h
    have hΩ : ((E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod : ℂ) ≠ 0 := by
      exact_mod_cast (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    exact mul_ne_zero hΩ (pow_ne_zero 2 (by exact_mod_cast hm)) h.symm
  E := E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist11 hD_fund hodd (not_dvd_of_chiD_eleven hD_fund hχ11) htn

/-- The package of `11a1 ⊗ χ_D` with the minimal model `C = 1`: `κ_E t_D² λ(D) = m₁₁(D)²/4`. -/
theorem kappa_t_sq_lambda_inputs11_odd {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E11Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs11 hD_neg hD_fund hχ11 (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (grossM11 D : ℝ) ^ 2 / 4 := by
  simp only [inputs11, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **Tate's side of `11a1 ⊗ χ_D`, for every odd `D`.** For every odd negative fundamental `D`
with `χ_D(11) = −1` and `m₁₁(D) ≠ 0`, and every `t, n ∈ ℤ` with `t² − 4n = D`: TauCeti's
Birch–Swinnerton-Dyer statement for `E^D` together with finiteness of `Ш(E^D)` holds exactly when
`rank E^D(ℚ) = 0`, `Ш(E^D)` is finite and `#Ш · ∏ c_p / #tors² = m₁₁(D)²/4`. -/
theorem birchSwinnertonDyer_twist11_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (hm : grossM11 D ≠ 0) :
    (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (grossM11 D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist11 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs11 hD_neg hD_fund hχ11 (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (grossM11 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs11_odd hD_neg hD_fund hχ11 htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic11 hD_neg hD_fund hodd hχ11 htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

/-- **Every Siegel–metaplectic datum of `11a1 ⊗ χ_D`, odd `D`**: `MatchesTateBSD` is
`rank = 0`, `Ш` finite and `#Ш · ∏ c_p / #tors² = m₁₁(D)²/4`, with no hypothesis on the datum. -/
theorem matchesTateBSD_twist11_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (hm : grossM11 D ≠ 0)
    (d : SiegelMetaplecticBSDDatum (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    d.MatchesTateBSD ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (grossM11 D : ℝ) ^ 2 / 4 :=
  d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.trans
    (birchSwinnertonDyer_twist11_iff hD_neg hD_fund hodd hχ11 htn hm)

/-! ### `D = −67` and `D = −3` -/

theorem twist_cast (t n : ℤ) (t' n' : ℚ) (ht : (t : ℚ) = t') (hn : (n : ℚ) = n') :
    E11Q.quadraticTwistOf (t : ℚ) (n : ℚ) = E11Q.quadraticTwistOf t' n' := by
  rw [ht, hn]

set_option linter.concreteInstances false in
/-- **`11a1 ⊗ χ₋₆₇`, unconditional on the analytic side**: BSD for `E^{−67}` with finite `Ш`
holds exactly when `rank E^{−67}(ℚ) = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = 9`. -/
theorem birchSwinnertonDyer_m67_iff :
    (E11Q.quadraticTwistOf 1 17).BirchSwinnertonDyer ∧ Finite (E11Q.quadraticTwistOf 1 17).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 1 17).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 1 17).sha,
          shaQuotient (E11Q.quadraticTwistOf 1 17) = 9 := by
  have hχ : chiD GrossPrime.Q11.fund_m67 (11 : ZMod (-67 : ℤ).natAbs) = -1 := by
    simpa using GrossPrime.Q11.chi11_m67
  have := isElliptic_twist11 (t := 1) (n := 17) (by norm_num)
  have h := birchSwinnertonDyer_twist11_iff (D := -67) (by norm_num) GrossPrime.Q11.fund_m67
    (by norm_num) hχ (t := 1) (n := 17) (by norm_num) (by rw [grossM11_m67]; norm_num)
  rw [grossM11_m67] at h
  norm_num at h
  simpa using h

set_option linter.concreteInstances false in
/-- **`11a1 ⊗ χ₋₃`**: BSD for `E^{−3}` with finite `Ш` holds exactly when `rank E^{−3}(ℚ) = 0`,
`Ш` is finite and `#Ш · ∏ c_p / #tors² = 1`. -/
theorem birchSwinnertonDyer_m3_iff :
    (E11Q.quadraticTwistOf 1 1).BirchSwinnertonDyer ∧ Finite (E11Q.quadraticTwistOf 1 1).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 1 1).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 1 1).sha,
          shaQuotient (E11Q.quadraticTwistOf 1 1) = 1 := by
  have := isElliptic_twist11 (t := 1) (n := 1) (by norm_num)
  have h := birchSwinnertonDyer_twist11_iff (D := -(3 : ℤ)) (by norm_num)
    isFundamentalDiscr_neg_three (by norm_num) chiD_11_neg_three (t := 1) (n := 1) (by norm_num)
    (by rw [grossM11_neg_three]; norm_num)
  rw [grossM11_neg_three] at h
  norm_num at h
  simpa using h

/-- **Every datum of `11a1 ⊗ χ₋₆₇`**: `MatchesTateBSD` is `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 9`. -/
theorem matchesTateBSD_m67_iff' (d : SiegelMetaplecticBSDDatum (E11Q.quadraticTwistOf 1 17)) :
    d.MatchesTateBSD ↔ Module.finrank ℤ (E11Q.quadraticTwistOf 1 17).toAffine.Point = 0 ∧
      ∃ _ : Finite (E11Q.quadraticTwistOf 1 17).sha,
        shaQuotient (E11Q.quadraticTwistOf 1 17) = 9 :=
  d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.trans birchSwinnertonDyer_m67_iff

/-- **Every datum of `11a1 ⊗ χ₋₃`**: `MatchesTateBSD` is `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1`. -/
theorem matchesTateBSD_m3_iff (d : SiegelMetaplecticBSDDatum (E11Q.quadraticTwistOf 1 1)) :
    d.MatchesTateBSD ↔ Module.finrank ℤ (E11Q.quadraticTwistOf 1 1).toAffine.Point = 0 ∧
      ∃ _ : Finite (E11Q.quadraticTwistOf 1 1).sha,
        shaQuotient (E11Q.quadraticTwistOf 1 1) = 1 :=
  d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.trans birchSwinnertonDyer_m3_iff

end TauTrack.Corners.ShaAmplitude.Level11
