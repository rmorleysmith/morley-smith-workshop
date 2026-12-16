/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.HeckePackaging
import TauTrack.IsogenyBSD.Transfer
import TauTrack.Level139.Saturation139
import TauTrack.Level139.ShaTwo139

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `139a1 = [1, 1, 0, -3, -4]`

Assembles unconditional `FormalConjectures.StrongBSD E139Q.toAffine` with no hypotheses via
`HeegnerDenom.strongBSD_of_prime_level_hecke_trivial_torsion`.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.GlobalNumberFields
open TauTrack.GenusOneBSD TauTrack.BSDBridge TauTrack.IsogenyBSD TauTrack.HeegnerDenom
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level139

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
private theorem fact_prime_139_bsd : Fact (Nat.Prime 139) := ⟨prime_139⟩
attribute [local instance] fact_prime_139_bsd

theorem c₄_curve139 : curve139.c₄ = 169 := by decide

theorem isCoprime_c₄_Δ_curve139 : IsCoprime curve139.c₄ curve139.Δ := by
  rw [c₄_curve139, Δ_curve139, Int.isCoprime_iff_gcd_eq_one]
  decide

theorem tamagawaProduct_E139Q : E139Q.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve139 (N := 139) prime_139
    (by rw [Δ_curve139]; norm_num) ⟨1, 47, 0, 46⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve139, Δ, b₂, b₄, b₆, b₈]
      norm_num)

private theorem curve139_zmod_eq_iff (p : ℕ) (x y : ZMod p) :
    (curve139.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 + x ^ 2 - 3 * x - 4 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_curve139_zmod_p1 :
    Nat.card (curve139.map (Int.castRingHom (ZMod 3))).toAffine.Point = 2 := by
  have hcount : Nat.card (curve139.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 3 * xy.1 - 4} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve139.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve139_zmod_eq_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide +kernel

private theorem card_point_curve139_zmod_p2 :
    Nat.card (curve139.map (Int.castRingHom (ZMod 5))).toAffine.Point = 7 := by
  have hcount : Nat.card (curve139.map (Int.castRingHom (ZMod 5))).toAffine.Point =
      Fintype.card {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 3 * xy.1 - 4} + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : (curve139.map (Int.castRingHom (ZMod 5))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 5 × ZMod 5 ↦
        curve139_zmod_eq_iff 5 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]; clear hcount; decide +kernel

theorem card_torsion_E139Q : Nat.card (AddCommGroup.torsion E139Q.toAffine.Point) = 1 := by
  have hd1 : Nat.card (AddCommGroup.torsion E139Q.toAffine.Point) ∣ 2 := by
    rw [← card_point_curve139_zmod_p1]
    exact card_torsion_dvd_card_zmod curve139 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_curve139]; norm_num)
  have hd2 : Nat.card (AddCommGroup.torsion E139Q.toAffine.Point) ∣ 7 := by
    rw [← card_point_curve139_zmod_p2]
    exact card_torsion_dvd_card_zmod curve139 (q := 5) (by norm_num) (by norm_num)
      (by rw [Δ_curve139]; norm_num)
  have h1 : Nat.card (AddCommGroup.torsion E139Q.toAffine.Point) ∣ 1 := by
    simpa using Nat.dvd_gcd hd1 hd2
  exact Nat.eq_one_of_dvd_one h1

private theorem frobeniusTrace_curve139_two :
    (curve139.baseChange (ZMod 2)).frobeniusTrace = 1 := by
  have h := traces139 2
  have ha : an139.getD 2 0 = 1 := by decide
  rw [qExpansion_cusp139_coeff_eq 2 (by norm_num), ha] at h
  have hZ : (curve139.map (Int.castRingHom (ZMod 2))).frobeniusTrace = (1 : ℤ) := by
    exact_mod_cast h
  simpa [WeierstrassCurve.baseChange, eq_intCast] using hZ

theorem strongBSD_curve139a1_full :
    Module.finrank ℤ E139Q.toAffine.Point = 0 ∧
      E139Q.sha = ⊥ ∧
      E139Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E139Q.toAffine :=
  strongBSD_of_prime_level_hecke_trivial_torsion curve139 (N := 139) (ℓ := 2)
    (by norm_num) Δ_curve139 isCoprime_c₄_Δ_curve139
    (fun {p} hp hp2 ↦ by
      rw [frobeniusTrace_curve139_two]
      intro h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        have h1 : (1 : ZMod p) = 3 := by simpa using h
        have h0 : (2 : ZMod p) = 0 := by linear_combination -h1
        simpa using h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h2)))
    47 46 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E139Q card_torsion_E139Q
    denom139 fricke139_fd fricke139_fd_T₀ heckeBezout139
    (fun {p} hp _ ↦ by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      simp [heckeBezout139_a2])
    (fun {q} _ hq _ ↦ heckeT_cusp139_prime hq)
    (fun {q} _ _ ↦ traces139 q)
    L139_re_pos L139_re_lt_two_minimalRealPeriod
    sha_torsionBy_two_E139Q
    finrank_Kneg2 heckeBaseOne139
    (fun {p} hp hp2 ↦ yK139_not_mem_nsmul hp hp2)

theorem sha_E139Q_eq_bot : E139Q.sha = ⊥ := strongBSD_curve139a1_full.2.1
theorem birchSwinnertonDyer_E139Q : E139Q.BirchSwinnertonDyer := strongBSD_curve139a1_full.2.2.1

/-- **Unconditional `FormalConjectures.StrongBSD` for `139a1 = [1, 1, 0, -3, -4]`**,
with no hypotheses. -/
theorem strongBSD_curve139a1 : FormalConjectures.StrongBSD E139Q.toAffine :=
  strongBSD_curve139a1_full.2.2.2

end TauTrack.Level139
