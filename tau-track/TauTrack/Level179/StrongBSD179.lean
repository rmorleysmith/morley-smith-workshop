/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.HeckePackaging
import TauTrack.IsogenyBSD.Transfer
import TauTrack.Level179.Saturation179
import TauTrack.Level179.ShaTwo179

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `179a1 = [0, 0, 1, -1, -1]`

Assembles unconditional `FormalConjectures.StrongBSD E179Q.toAffine` with no hypotheses via
`HeegnerDenom.strongBSD_of_prime_level_hecke_trivial_torsion`.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.GlobalNumberFields
open TauTrack.GenusOneBSD TauTrack.BSDBridge TauTrack.IsogenyBSD TauTrack.HeegnerDenom
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level179

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
private theorem fact_prime_179_bsd : Fact (Nat.Prime 179) := ⟨prime_179⟩
attribute [local instance] fact_prime_179_bsd

theorem c₄_curve179 : curve179.c₄ = 48 := by decide

theorem isCoprime_c₄_Δ_curve179 : IsCoprime curve179.c₄ curve179.Δ := by
  rw [c₄_curve179, Δ_curve179, Int.isCoprime_iff_gcd_eq_one]
  decide

theorem tamagawaProduct_E179Q : E179Q.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve179 (N := 179) prime_179
    (by rw [Δ_curve179]; norm_num) ⟨1, 66, 0, 89⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve179, Δ, b₂, b₄, b₆, b₈]
      norm_num)

private theorem curve179_zmod_eq_iff (p : ℕ) (x y : ZMod p) :
    (curve179.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 - x - 1 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_curve179_zmod_p1 :
    Nat.card (curve179.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have hcount : Nat.card (curve179.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 - 1} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve179.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve179_zmod_eq_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide +kernel

private theorem card_point_curve179_zmod_p2 :
    Nat.card (curve179.map (Int.castRingHom (ZMod 5))).toAffine.Point = 3 := by
  have hcount : Nat.card (curve179.map (Int.castRingHom (ZMod 5))).toAffine.Point =
      Fintype.card {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 - 1} + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : (curve179.map (Int.castRingHom (ZMod 5))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 5 × ZMod 5 ↦
        curve179_zmod_eq_iff 5 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide +kernel

theorem card_torsion_E179Q : Nat.card (AddCommGroup.torsion E179Q.toAffine.Point) = 1 := by
  have hd1 : Nat.card (AddCommGroup.torsion E179Q.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve179_zmod_p1]
    exact card_torsion_dvd_card_zmod curve179 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_curve179]; norm_num)
  have hd2 : Nat.card (AddCommGroup.torsion E179Q.toAffine.Point) ∣ 3 := by
    rw [← card_point_curve179_zmod_p2]
    exact card_torsion_dvd_card_zmod curve179 (q := 5) (by norm_num) (by norm_num)
      (by rw [Δ_curve179]; norm_num)
  have h1 : Nat.card (AddCommGroup.torsion E179Q.toAffine.Point) ∣ 1 := by
    simpa using Nat.dvd_gcd hd1 hd2
  exact Nat.eq_one_of_dvd_one h1

private theorem frobeniusTrace_curve179_two :
    (curve179.baseChange (ZMod 2)).frobeniusTrace = 2 := by
  have h := traces179 2
  have ha : an179.getD 2 0 = 2 := by decide
  rw [qExpansion_cusp179_coeff_eq 2 (by norm_num), ha] at h
  have hZ : (curve179.map (Int.castRingHom (ZMod 2))).frobeniusTrace = (2 : ℤ) := by
    exact_mod_cast h
  simpa [WeierstrassCurve.baseChange, eq_intCast] using hZ

theorem strongBSD_curve179a1_full :
    Module.finrank ℤ E179Q.toAffine.Point = 0 ∧
      E179Q.sha = ⊥ ∧
      E179Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E179Q.toAffine :=
  strongBSD_of_prime_level_hecke_trivial_torsion curve179 (N := 179) (ℓ := 2)
    (by norm_num) Δ_curve179 isCoprime_c₄_Δ_curve179
    (fun {p} hp _ ↦ by
      rw [frobeniusTrace_curve179_two]
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      intro h
      have h1 : (2 : ZMod p) = 3 := by simpa using h
      have h0 : (1 : ZMod p) = 0 := by linear_combination -h1
      exact one_ne_zero h0)
    66 89 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E179Q card_torsion_E179Q
    denom179 fricke179_fd fricke179_fd_T₀ heckeBezout179
    (fun {p} hp hp2 ↦ by
      rw [heckeBezout179_a2]
      intro h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h2)))
    (fun {q} _ hq _ ↦ heckeT_cusp179_prime hq)
    (fun {q} _ _ ↦ traces179 q)
    L179_re_pos L179_re_lt_two_minimalRealPeriod
    sha_torsionBy_two_E179Q
    finrank_Kneg2 heckeBaseOne179
    (fun {p} hp hp2 ↦ yK179_not_mem_nsmul hp hp2)

theorem sha_E179Q_eq_bot : E179Q.sha = ⊥ := strongBSD_curve179a1_full.2.1
theorem birchSwinnertonDyer_E179Q : E179Q.BirchSwinnertonDyer := strongBSD_curve179a1_full.2.2.1

/-- **Unconditional `FormalConjectures.StrongBSD` for `179a1 = [0, 0, 1, -1, -1]`**,
with no hypotheses. -/
theorem strongBSD_curve179a1 : FormalConjectures.StrongBSD E179Q.toAffine :=
  strongBSD_curve179a1_full.2.2.2

end TauTrack.Level179
