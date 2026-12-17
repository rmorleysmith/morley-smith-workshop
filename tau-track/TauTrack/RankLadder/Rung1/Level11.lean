/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Heegner.Level11HeegnerFields
import TauTrack.Index11.ShaAllPrimes
import TauTrack.Index11.ShaInertFields
import TauTrack.Index11.MinusPartFields
import TauTrack.TwistFamily.Descent
import TauTrack.Zeta12.RankTwistSum

/-!
# Rung `1` at level `11`: Heegner systems over `ℚ(√−19)` and `ℚ(√−43)`

Let `E = 11a1` and `K` an imaginary quadratic field (`D_K ≠ −3, −4`) in which `11` splits, with a
level-11 Heegner datum `B : HeegnerBase11 K` (`Heegner.Level11HeegnerSystem`): an ideal of norm
`11`, the point `τ₁` and the Heegner point `y_K ∈ E(K)`. The sign is `ε = −1`, so Kolyvagin's
theorem (`Kolyvagin.MainGood`, good-reduction local condition `Index11.localCondition_curve11a2`,
residual surjectivity `LargeImage.torsionCoeff_surjective_11a1`) gives, at every prime
`p ≠ 2, 5, 11` with `y_K ∉ p E(K)`,

  `rank E(K) = 1`, `Ш(E/K)[p] = 0`, `rank E(ℚ) = 0`, `Ш(E/ℚ)[p] = 0`,

and the rank sum `rank E(K) = rank E(ℚ) + rank E^K(ℚ)` (`Zeta12.RankTwistSum`) gives
`rank E^K(ℚ) = 1` for the quadratic twist `E^K` (`rung1_level11`).

The corpus builds `B` at `ℚ(√−19)` and `ℚ(√−43)` (`Heegner.Level11HeegnerFields`:
`heegnerBase_Kneg19`, `heegnerBase_Kneg43`, with `y_K = (4ω − 9, 4ω + 35)` and
`y_K = (8ω + 49, −88ω − 303)`), and `y_K ∉ nE(K)` for every `n ≥ 3`
(`Index11.heegnerPointNeg19_not_mem_nsmul`, `Index11.heegnerPointNeg43_not_mem_nsmul`). With the
twist model `E^{(D)} : V² = U³ − 4DU² − 160D²U − 1264D³` (`S48.twistModel`), isomorphic to `E` over
`K` (`Index11.twistChange_smul`), torsion-free over `ℚ` with the point `G_D`
(`Index11.twistGenNeg19 = (−171, −3971)`, `Index11.twistGenNeg43 = (−2967/4, −20339/8)`), the
restriction argument of `TwistFamily.Descent` gives the twist its own `Ш[p] = 0`:

* `rung1_level11`: **the rung-`1` rule at level `11`** for any `HeegnerBase11 K`.
* `finrank_point_K_neg19`, `finrank_point_K_neg43`: **`rank 11a1(ℚ(√−19)) = rank 11a1(ℚ(√−43)) = 1`**.
* `sha_K_neg19_eq_bot`, `sha_K_neg43_eq_bot`: **`Ш(11a1/K)[p] = 0` for every prime `p ≠ 2, 5, 11`**.
* `finrank_point_twist_neg19`, `finrank_point_twist_neg43`: **`rank (11a1 ⊗ χ_D)(ℚ) = 1`** for
  TauCeti's abstract twist `E^K`.
* `twistModel_neg19_rank_and_sha`, `twistModel_neg43_rank_and_sha`: **`rank E^{(D)}(ℚ) = 1`,
  `Ш(E^{(D)}/ℚ)[p] = 0` and `E^{(D)}(ℚ)[p] = 0`** for `p ≠ 2, 5, 11`, `D = −19, −43`.

The analytic side (`ord_{s=1} L(E^{(D)}, s) = 1`, weak BSD for the twists) needs
`L′(f₁₁ ⊗ χ_D, 1) ≠ 0` at conductors `11·19² = 3971` and `11·43² = 20339`; it is not done here
(see `docs/RANK-LADDER-LEAN-3.md`).

Sources: V. A. Kolyvagin, *Euler systems*, The Grothendieck Festschrift II, Progr. Math. 87
(1990), 435–483; B. Gross, *Kolyvagin's work on modular elliptic curves*, L-functions and
Arithmetic (Durham, 1989), LMS Lecture Note Ser. 153 (1991), 235–256 (all used through the
corpus's formal proof in `Kolyvagin/`).
-/

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples Module NumberField

namespace TauTrack.RankLadder.Rung1.Level11

open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.S48
open TauTrack.Heegner.Level11HeegnerSystem

attribute [local instance] TauTrack.LargeImage.isElliptic_curve11a2

/-! ### The rule -/

/-- **The rung-`1` rule at level `11`.** For an imaginary quadratic field `K` with a level-11
Heegner datum `B` (`11` splits in `K`) and a prime `p ≠ 2, 5, 11` with `y_K ∉ p · 11a1(K)`:
`rank 11a1(K) = 1`, `Ш(11a1/K)[p] = 0`, `rank 11a1(ℚ) = 0`, `Ш(11a1/ℚ)[p] = 0` and
`rank (11a1)^K(ℚ) = 1` for the quadratic twist by `K`. -/
theorem rung1_level11 {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {hK : finrank ℚ K = 2} (B : HeegnerBase11 K hK)
    (h11 : jacobiSym (NumberField.discr K) 11 = 1) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) (hp11 : p ≠ 11) (h5 : ∀ Q : ((curve11a2⁄ℚ)⁄K).toAffine.Point, p • Q ≠ B.yK) :
    finrank ℤ ((curve11a2⁄ℚ)⁄K).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy ((curve11a2⁄ℚ)⁄K).sha p = ⊥ ∧
      finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ ∧
      finrank ℤ (((curve11a2⁄ℚ).quadraticTwist K)⁄ℚ).toAffine.Point = 1 := by
  let σ₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have hK' := kolyvagin_rank_and_sha_over_K_of_good hK B.hdiscr σ₀ (curve11a2⁄ℚ) hp2
    (TauTrack.LargeImage.torsionCoeff_surjective_11a1 hp2 hp5)
    (localCondition_curve11a2 hK h11 hp2 hp5 hp11) finite_badPrimes11 (by norm_num)
    (mkRingClassHeegnerPoints B σ₀ p) h5
  have hQ := kolyvagin_11a1_of_heegnerPoints_of_ne_eleven hK B.hdiscr h11 σ₀ hp2 hp5 hp11
    finite_badPrimes11 (mkRingClassHeegnerPoints B σ₀ p) h5
  have hsum := TauTrack.Zeta12.finrank_point_eq_add_finrank_quadraticTwist_of_numberField
    (K := ℚ) (L := K) (E := curve11a2⁄ℚ)
  rw [TauTrack.Zeta12.rts_baseChange_self, hK'.1, hQ.1, zero_add] at hsum
  exact ⟨hK'.1, hK'.2, hQ.1, hQ.2, hsum.symm⟩

/-! ### `ℚ(√−19)` and `ℚ(√−43)` -/

section Fields

attribute [local instance] TauTrack.Index11.fact_neg19 TauTrack.Index11.fact_neg43
attribute [local instance] isGalois_Kneg19 isTotallyComplex_Kneg19
attribute [local instance] isGalois_Kneg43 isTotallyComplex_Kneg43

theorem jacobiSym_discr_Kneg19 : jacobiSym (NumberField.discr Kneg19) 11 = 1 := by
  rw [discr_Kneg19]; norm_num

theorem jacobiSym_discr_Kneg43 : jacobiSym (NumberField.discr Kneg43) 11 = 1 := by
  rw [discr_Kneg43]; norm_num

/-- The rule at `ℚ(√−19)`, for every prime `p ≠ 2, 5, 11`. -/
theorem rung1_neg19 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    finrank ℤ ((curve11a2⁄ℚ)⁄Kneg19).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy ((curve11a2⁄ℚ)⁄Kneg19).sha p = ⊥ ∧
      finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ ∧
      finrank ℤ (((curve11a2⁄ℚ).quadraticTwist Kneg19)⁄ℚ).toAffine.Point = 1 :=
  rung1_level11 heegnerBase_Kneg19 jacobiSym_discr_Kneg19 hp2 hp5 hp11
    (heegnerPointNeg19_not_mem_nsmul omega_sq_neg19
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)))

/-- The rule at `ℚ(√−43)`, for every prime `p ≠ 2, 5, 11`. -/
theorem rung1_neg43 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    finrank ℤ ((curve11a2⁄ℚ)⁄Kneg43).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy ((curve11a2⁄ℚ)⁄Kneg43).sha p = ⊥ ∧
      finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ ∧
      finrank ℤ (((curve11a2⁄ℚ).quadraticTwist Kneg43)⁄ℚ).toAffine.Point = 1 :=
  rung1_level11 heegnerBase_Kneg43 jacobiSym_discr_Kneg43 hp2 hp5 hp11
    (heegnerPointNeg43_not_mem_nsmul omega_sq_neg43
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)))

private theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- **`rank 11a1(ℚ(√−19)) = 1`.** -/
theorem finrank_point_K_neg19 : finrank ℤ ((curve11a2⁄ℚ)⁄Kneg19).toAffine.Point = 1 :=
  haveI := fact_prime_seven
  (rung1_neg19 (p := 7) (by norm_num) (by norm_num) (by norm_num)).1

/-- **`rank 11a1(ℚ(√−43)) = 1`.** -/
theorem finrank_point_K_neg43 : finrank ℤ ((curve11a2⁄ℚ)⁄Kneg43).toAffine.Point = 1 :=
  haveI := fact_prime_seven
  (rung1_neg43 (p := 7) (by norm_num) (by norm_num) (by norm_num)).1

/-- **`Ш(11a1/ℚ(√−19))[p] = 0`** for every prime `p ≠ 2, 5, 11`. -/
theorem sha_K_neg19_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    AddSubgroup.torsionBy ((curve11a2⁄ℚ)⁄Kneg19).sha p = ⊥ :=
  (rung1_neg19 hp2 hp5 hp11).2.1

/-- **`Ш(11a1/ℚ(√−43))[p] = 0`** for every prime `p ≠ 2, 5, 11`. -/
theorem sha_K_neg43_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    AddSubgroup.torsionBy ((curve11a2⁄ℚ)⁄Kneg43).sha p = ⊥ :=
  (rung1_neg43 hp2 hp5 hp11).2.1

/-- **`rank (11a1 ⊗ χ₋₁₉)(ℚ) = 1`**, for TauCeti's quadratic twist by `ℚ(√−19)`. -/
theorem finrank_point_twist_neg19 :
    finrank ℤ (((curve11a2⁄ℚ).quadraticTwist Kneg19)⁄ℚ).toAffine.Point = 1 :=
  haveI := fact_prime_seven
  (rung1_neg19 (p := 7) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2

/-- **`rank (11a1 ⊗ χ₋₄₃)(ℚ) = 1`**, for TauCeti's quadratic twist by `ℚ(√−43)`. -/
theorem finrank_point_twist_neg43 :
    finrank ℤ (((curve11a2⁄ℚ).quadraticTwist Kneg43)⁄ℚ).toAffine.Point = 1 :=
  haveI := fact_prime_seven
  (rung1_neg43 (p := 7) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2

/-! ### The explicit twist models -/

theorem twistChange_smul_neg19 :
    twistChange (D := -19) (by norm_num) (sq_two_mul_sub_one_neg19 omega_sq_neg19) •
      (((twistModel (-19))⁄ℚ)⁄Kneg19) = (curve11a2⁄ℚ)⁄Kneg19 :=
  twistChange_smul _ _

theorem twistChange_smul_neg43 :
    twistChange (D := -43) (by norm_num) (sq_two_mul_sub_one_neg43 omega_sq_neg43) •
      (((twistModel (-43))⁄ℚ)⁄Kneg43) = (curve11a2⁄ℚ)⁄Kneg43 :=
  twistChange_smul _ _

theorem not_isOfFinAddOrder_twistGenNeg19 : ¬ IsOfFinAddOrder twistGenNeg19 := by
  intro h
  have h0 : twistGenNeg19 ∈ AddCommGroup.torsion ((twistModel (-19))⁄ℚ).toAffine.Point := h
  rw [torsion_twistModel_neg19_eq_bot] at h0
  exact Affine.Point.some_ne_zero _ (AddSubgroup.mem_bot.mp h0)

theorem not_isOfFinAddOrder_twistGenNeg43 : ¬ IsOfFinAddOrder twistGenNeg43 := by
  intro h
  have h0 : twistGenNeg43 ∈ AddCommGroup.torsion ((twistModel (-43))⁄ℚ).toAffine.Point := h
  rw [torsion_twistModel_neg43_eq_bot] at h0
  exact Affine.Point.some_ne_zero _ (AddSubgroup.mem_bot.mp h0)

/-- **`E^{(−19)} : V² = U³ + 76U² − 57760U + 8669776`: rank one, `Ш[p] = 0`, `E^{(−19)}(ℚ)[p] = 0`**
for every prime `p ≠ 2, 5, 11`. -/
theorem twistModel_neg19_rank_and_sha {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) :
    finrank ℤ ((twistModel (-19))⁄ℚ).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy ((twistModel (-19))⁄ℚ).sha p = ⊥ ∧
      ∀ Q : ((twistModel (-19))⁄ℚ).toAffine.Point, p • Q = 0 → Q = 0 :=
  haveI := isElliptic_twistModel (D := -19) (by norm_num)
  TauTrack.TwistFamily.finrank_eq_one_and_sha_eq_bot_of_twist finrank_Kneg19 IsSepClosed.lift
    _ twistChange_smul_neg19 hp2 (rung1_neg19 hp2 hp5 hp11).1
    (torsion_over_K_eq_zero finrank_Kneg19 hp2
      (TauTrack.LargeImage.torsionCoeff_surjective_11a1 hp2 hp5))
    (rung1_neg19 hp2 hp5 hp11).2.1 not_isOfFinAddOrder_twistGenNeg19

/-- **`E^{(−43)} : V² = U³ + 172U² − 295840U + 100496848`: rank one, `Ш[p] = 0`,
`E^{(−43)}(ℚ)[p] = 0`** for every prime `p ≠ 2, 5, 11`. -/
theorem twistModel_neg43_rank_and_sha {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) :
    finrank ℤ ((twistModel (-43))⁄ℚ).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy ((twistModel (-43))⁄ℚ).sha p = ⊥ ∧
      ∀ Q : ((twistModel (-43))⁄ℚ).toAffine.Point, p • Q = 0 → Q = 0 :=
  haveI := isElliptic_twistModel (D := -43) (by norm_num)
  TauTrack.TwistFamily.finrank_eq_one_and_sha_eq_bot_of_twist finrank_Kneg43 IsSepClosed.lift
    _ twistChange_smul_neg43 hp2 (rung1_neg43 hp2 hp5 hp11).1
    (torsion_over_K_eq_zero finrank_Kneg43 hp2
      (TauTrack.LargeImage.torsionCoeff_surjective_11a1 hp2 hp5))
    (rung1_neg43 hp2 hp5 hp11).2.1 not_isOfFinAddOrder_twistGenNeg43

end Fields

end TauTrack.RankLadder.Rung1.Level11
