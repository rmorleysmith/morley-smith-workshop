/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.KolyvaginDeep.BasePoint37a
import TauTrack.KolyvaginDeep.Local37a
import TauTrack.KolyvaginDeep.Main
import TauTrack.LargeImage.TorsionCoeffBridge

/-!
# Unconditional Stage-4 instance: `37a1` over `ℚ(√−67)` at `p = 3`, `m = 1`

Thin assembly combining:
* `BasePoint37a.lean`: unconditional depth-`n` Heegner system `ringClassHeegnerPointsDeep37a` for
  `E37aQ = 37a1 = [0, 0, 1, -1, 0]` (`Δ = 37`) over `Kneg67 = ℚ(√−67)` with `ε = +1` and
  explicit base point `yK37a = (6, −15)`;
* `Local37a.lean`:
  - `yK37a_loc_eq_three_nsmul`: `(6, −15) = 3 • (1, −1)` (witnessing `3 ∣ I_K`, so depth-two K1
    fails at `p = 3`);
  - `not_dvd_nine_yK37a_loc`: `(6, −15) ∉ 9 • E37aQ(Kneg67)` (`m = 1`);
  - `goodOrVanishingAtPow_E37aQ_three`: `GoodOrVanishingAtPow E37aQ 3 w` at every place `w` of
    `Kneg67`;
* `LargeImage.TorsionCoeffBridge`: `torsionCoeff_surjective_37a1` (`ρ̄_{37a1, 3}` surjective);
* `Main.lean`: `kolyvagin_deep_over_K` and `kolyvagin_deep_over_rat_of_sign_one`.

## Main results (zero hypotheses)

* `kolyvagin_deep_37a1_over_Kneg67`:
  - `Module.finrank ℤ (E37aQ⁄Kneg67).toAffine.Point = 1`;
  - `∀ n, Nat.card ((E37aQ⁄Kneg67).selmerGroup (placeEmb (K := Kneg67)) (3 ^ n)) = 3 ^ n * Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha (3 ^ n))`;
  - `∀ n, Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha (3 ^ n)) ∣ 9`.
* `kolyvagin_deep_37a1_over_rat`:
  - `Module.finrank ℤ E37aQ.toAffine.Point = 1`;
  - `∀ n, Nat.card (AddSubgroup.torsionBy E37aQ.sha (3 ^ n)) ∣ 9`.

Combined with `#Ш(37a1/ℚ)_an = 1` and `#Ш(37a1^{(-67)}/ℚ)_an = 9`, this meets the analytic order
`#Ш(37a1/Kneg67)_an = 9` on the nose.
-/

open WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.LargeImage
open scoped NumberField

noncomputable section

namespace TauTrack.KolyvaginDeep

/-- Model check by `rfl`: `curve37a1` is `[0, 0, 1, -1, 0]`. -/
theorem curve37a1_model :
    TauCeti.WorkedExamples.curve37a1 = { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := -1, a₆ := 0 } := rfl

/-- Witness that `3 ∣ I_K` (so depth-two K1 fails at `p = 3`): `yK37a = 3 • (1, −1)`. -/
theorem yK37a_eq_three_nsmul : 3 • P2_37a = yK37a := yK37a_loc_eq_three_nsmul

/-- Exact `3`-adic non-divisibility (`m = 1`): `yK37a ∉ 9 • E37aQ(Kneg67)`. -/
theorem not_dvd_nine_yK37a :
    ∀ Q : (E37aQ⁄Kneg67).toAffine.Point, 3 ^ 2 • Q ≠ yK37a := not_dvd_nine_yK37a_loc

/-- Surjectivity of `ρ̄_{37a1, 3}` from `LargeImage.TorsionCoeffBridge`. -/
theorem rhoBarSurjective_E37aQ_three : RhoBarSurjective E37aQ 3 :=
  torsionCoeff_surjective_37a1 (p := 3) (by decide)

/-- **Unconditional depth-`n` Kolyvagin theorem for `37a1 = [0, 0, 1, -1, 0]` over
`Kneg67 = ℚ(√−67)` at `p = 3`, `m = 1`** (zero hypotheses):
* `rank E(K) = 1`;
* `Sel_{3^∞}(E/K)` has corank `1`;
* `#Ш(E/K)[3^n] ∣ 9` for every `n : ℕ`. -/
theorem kolyvagin_deep_37a1_over_Kneg67 :
    Module.finrank ℤ (E37aQ⁄Kneg67).toAffine.Point = 1 ∧
      (∀ n : ℕ, Nat.card ((E37aQ⁄Kneg67).selmerGroup (placeEmb (K := Kneg67)) (3 ^ n)) =
        3 ^ n * Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha ((3 : ℤ) ^ n))) ∧
      (∀ n : ℕ, Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha ((3 : ℤ) ^ n)) ∣ 9) := by
  let σ₀ : Kneg67 →ₐ[ℚ] SeparableClosure ℚ :=
    IsAlgClosed.lift (M := SeparableClosure ℚ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, show (3 : ℕ) ^ (2 * 1) = 9 by norm_num] using
    kolyvagin_deep_over_K finrank_Kneg67 hdiscr_Kneg67 σ₀ E37aQ (p := 3) (by decide)
      goodOrVanishingAtPow_E37aQ_three rhoBarSurjective_E37aQ_three
      finite_badPrimes37aDeep (by norm_num : (1 : ℤ) * 1 = 1)
      (ringClassHeegnerPointsDeep37a σ₀ 3) (m := 1) not_dvd_nine_yK37a

/-- **Unconditional depth-`n` Kolyvagin theorem descended to `ℚ` for `37a1 = [0, 0, 1, -1, 0]`
at `p = 3`, `m = 1`** (zero hypotheses): `rank E(ℚ) = 1` and `#Ш(E/ℚ)[3^n] ∣ 9` for all `n`. -/
theorem kolyvagin_deep_37a1_over_rat :
    Module.finrank ℤ E37aQ.toAffine.Point = 1 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy E37aQ.sha ((3 : ℤ) ^ n)) ∣ 9 := by
  let σ₀ : Kneg67 →ₐ[ℚ] SeparableClosure ℚ :=
    IsAlgClosed.lift (M := SeparableClosure ℚ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, show (3 : ℕ) ^ (2 * 1) = 9 by norm_num] using
    kolyvagin_deep_over_rat_of_sign_one finrank_Kneg67 hdiscr_Kneg67 σ₀ E37aQ (p := 3) (by decide)
      goodOrVanishingAtPow_E37aQ_three rhoBarSurjective_E37aQ_three
      finite_badPrimes37aDeep (ringClassHeegnerPointsDeep37a σ₀ 3) (m := 1) not_dvd_nine_yK37a

end TauTrack.KolyvaginDeep
