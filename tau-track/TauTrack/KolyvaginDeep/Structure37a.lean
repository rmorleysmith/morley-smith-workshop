/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.KolyvaginDeep.Instance37a
import TauTrack.KolyvaginDeep.StructureDescent

/-!
# Unconditional `Ш[3^∞]` exponent and structure corollaries for `37a1` over `ℚ(√−67)` and `ℚ`

Applies `KolyvaginDeep/StructureDescent.lean` to the Stage-4 curve `E37aQ = 37a1 = [0, 0, 1, -1, 0]`
over `Kneg67 = ℚ(√−67)` at `p = 3`, `m = 1` (zero hypotheses):

* `sha_exponent_three_37a1_over_Kneg67`: every element of `Ш(37a1/Kneg67)[3^∞]` is killed by `3`
  (unconditionally ruling out `ℤ/9` — so `Ш(37a1/Kneg67)[3^∞] = Ш(37a1/Kneg67)[3]` has order
  dividing `9` and exponent dividing `3`).
* `sha_exponent_three_37a1_over_rat`: every element of `Ш(37a1/ℚ)[3^∞]` is killed by `3`.
* `sha_equiv_zmod3_sq_37a1_of_card_nine`: if `#Ш(37a1/Kneg67)[3] = 9` (the analytic order
  `#Ш(37a1^{(-67)}/ℚ)_an = 9`), then `Ш(37a1/Kneg67)[3] ≃+ ZMod 3 × ZMod 3`.
-/

open WeierstrassCurve TauCeti TauCeti.AddCommGroup
open scoped NumberField

noncomputable section

namespace TauTrack.KolyvaginDeep

/-- **Unconditional exponent `3` for `Ш(37a1/Kneg67)[3^∞]`** (zero hypotheses):
rules out `ℤ/9` unconditionally; combined with `kolyvagin_deep_37a1_over_Kneg67`,
`Ш(37a1/Kneg67)[3^∞] = Ш(37a1/Kneg67)[3]` is isomorphic to `0`, `ℤ/3`, or `(ℤ/3)²`. -/
theorem sha_exponent_three_37a1_over_Kneg67 :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha ((3 : ℤ) ^ n)), 3 • x = 0 := by
  let σ₀ : Kneg67 →ₐ[ℚ] SeparableClosure ℚ :=
    IsAlgClosed.lift (M := SeparableClosure ℚ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_one] using
    kolyvagin_deep_sha_exponent_over_K finrank_Kneg67 hdiscr_Kneg67 σ₀ E37aQ (p := 3) (by decide)
      goodOrVanishingAtPow_E37aQ_three rhoBarSurjective_E37aQ_three
      finite_badPrimes37aDeep (by norm_num : (1 : ℤ) * 1 = 1)
      (ringClassHeegnerPointsDeep37a σ₀ 3) (m := 1) not_dvd_nine_yK37a

/-- **Unconditional exponent `3` for `Ш(37a1/ℚ)[3^∞]`** (zero hypotheses). -/
theorem sha_exponent_three_37a1_over_rat :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy E37aQ.sha ((3 : ℤ) ^ n)), 3 • x = 0 := by
  let σ₀ : Kneg67 →ₐ[ℚ] SeparableClosure ℚ :=
    IsAlgClosed.lift (M := SeparableClosure ℚ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_one] using
    kolyvagin_deep_sha_exponent_over_rat_of_sign_one finrank_Kneg67 hdiscr_Kneg67 σ₀ E37aQ
      (p := 3) (by decide) goodOrVanishingAtPow_E37aQ_three rhoBarSurjective_E37aQ_three
      finite_badPrimes37aDeep (ringClassHeegnerPointsDeep37a σ₀ 3) (m := 1) not_dvd_nine_yK37a

/-- If `#Ш(37a1/Kneg67)[3] = 9` (the analytic order `#Ш(37a1^{(-67)}/ℚ)_an = 9`), then
`Ш(37a1/Kneg67)[3] ≃+ ZMod 3 × ZMod 3`. -/
theorem sha_equiv_zmod3_sq_37a1_of_card_nine
    (hcard : Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3) = 9) :
    Nonempty (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3 ≃+ ZMod 3 × ZMod 3) := by
  have hfin : Finite (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hkill : ∀ x : AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3, 3 ^ 1 • x = 0 := fun x ↦ by
    have h0 := sha_exponent_three_37a1_over_Kneg67 1 ⟨x.1, by simpa only [pow_one] using x.2⟩
    have hval : 3 • x.1 = 0 := congrArg Subtype.val h0
    rw [pow_one]; exact Subtype.ext hval
  have hinv_eq : invariantFactors (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3) = [3, 3] := by
    have hall : ∀ d ∈ invariantFactors (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3), d = 3 := by
      intro d hd
      obtain ⟨hpow, hge, hle⟩ := mem_invariantFactors_eq_pow (p := 3) (N := 1) hkill hd
      have h1 : d.factorization 3 = 1 := by omega
      rw [hpow, h1, pow_one]
    have hprod : (invariantFactors (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3)).prod = 9 := by
      rw [prod_invariantFactors, hcard]
    have hlen : (invariantFactors (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3)).length = 2 := by
      have hrep : invariantFactors (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3) =
          List.replicate (invariantFactors (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3)).length 3 :=
        List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      rw [hrep, List.prod_replicate] at hprod
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (hprod.trans (by norm_num : 9 = 3 ^ 2))
    rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩, hlen]
    rfl
  rw [nonempty_addEquiv_iff_invariantFactors_eq, hinv_eq,
    invariantFactors_zmod_prod (by decide : (3 : ℕ) ≠ 1) dvd_rfl]

end TauTrack.KolyvaginDeep
