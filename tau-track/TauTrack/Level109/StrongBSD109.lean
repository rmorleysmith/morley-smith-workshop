/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.HeckePackaging
import TauTrack.IsogenyBSD.Transfer
import TauTrack.Level109.Saturation109
import TauTrack.Level109.ShaTwo109

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `109a1 = [1, −1, 0, −8, −7]`

Assembles the unconditional strong Birch–Swinnerton-Dyer conjecture (in both Tau Ceti's
`BirchSwinnertonDyer` and `formal-conjectures`'s `StrongBSD` formulations) for
`109a1 = [1, −1, 0, −8, −7]` (`Δ = −109`, `c₁₀₉ = 1`, `#E(ℚ)_tors = 1`, `L(E, 1) = Ω`, `T₀ = O`)
via the unified Hecke-chart packaging theorem `HeegnerDenom.strongBSD_of_prime_level_hecke_trivial_torsion`:

1. `denom109`, `fricke109`, `fricke109_T₀ : fricke109.T₀ = 0`, `heckeBezout109` (`ℓ = 2`, `a₂ = 1`);
2. `heckeBaseOne109 : HeckeBaseOne denom109 fricke109 Kneg7 finrank_Kneg7` over `Kneg7 = ℚ(√−7)`
   via `HeckeBaseOne.ofPolyJ` (`j(τ₁) = −3375`, `D₁₀₉(−3375) = −290871 ≠ 0`);
3. `heckeT_cusp109_prime` and `traces109` (`Instance109.lean`, `Modularity109.lean`);
4. `L109_re_pos` and `L109_re_lt_two_minimalRealPeriod` (`Bridge109.lean`);
5. `yK109_not_mem_nsmul` for every odd prime `p` (`Saturation109.lean`);
6. `sha_torsionBy_two_E109Q` (`ShaTwo109.lean`, cubic-field 2-descent over `Cubic436`);
7. finite invariants (`Δ = −109`, `IsCoprime c₄ Δ`, split `I₁` node `(61, 24)` with slope `13`,
   `∏ c_v = #E(ℚ)_tors = 1`, `a₂ = 1 ≢ 3 (mod p)`).

## Main results (no hypotheses)

* `strongBSD_curve109a1_full`, `sha_E109Q_eq_bot`, `birchSwinnertonDyer_E109Q`,
  **`strongBSD_curve109a1 : FormalConjectures.StrongBSD E109Q.toAffine`**.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.GlobalNumberFields
open TauTrack.GenusOneBSD TauTrack.BSDBridge TauTrack.IsogenyBSD TauTrack.HeegnerDenom
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level109

attribute [local instance] TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

private theorem fact_prime_109_bsd : Fact (Nat.Prime 109) := ⟨prime_109⟩
attribute [local instance] fact_prime_109_bsd

/-! ### 1. Conductor-1 Hecke-chart CM base data `heckeBaseOne109` -/

/-- **The conductor-1 Hecke-chart CM base data `heckeBaseOne109`** over `Kneg7 = ℚ(√−7)`,
built via `HeckeBaseOne.ofPolyJ` with `j(τ₁) = −3375` and `D₁₀₉(−3375) = −290871 ≠ 0`. -/
noncomputable def heckeBaseOne109 : HeckeBaseOne denom109 fricke109 Kneg7 finrank_Kneg7 :=
  HeckeBaseOne.ofPolyJ polyD109 (fun _ ↦ rfl) finrank_Kneg7 hdiscr_Kneg7' hCl_Kneg7'
    H109Neg7 H109Neg7_mul H109Neg7_ne ιKneg7 tau109Neg7 yK109 mapPointKToC_yK109
    hlat_top_109 hlat_bot_109 hconj_tau109Neg7 (-3375) j_tau109Neg7 (by norm_num [polyD109])

@[simp] theorem heckeBaseOne109_yK : heckeBaseOne109.yK = yK109 := rfl

/-! ### 2. Finite invariants of `109a1 = [1, −1, 0, −8, −7]` -/

theorem c₄_curve109a1 : curve109a1.c₄ = 393 := by decide

theorem isCoprime_c₄_Δ_curve109a1 : IsCoprime curve109a1.c₄ curve109a1.Δ := by
  rw [c₄_curve109a1, Δ_curve109a1, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **`∏_v c_v(109a1) = 1`**: good reduction away from `109`, type `I₁` at `109` via `(1, 61, 0, 24)`. -/
theorem tamagawaProduct_E109Q : E109Q.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve109a1 (N := 109) prime_109
    (by rw [Δ_curve109a1]; norm_num) ⟨1, 61, 0, 24⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve109a1, Δ, b₂, b₄, b₆, b₈]
      norm_num)

private theorem card_point_curve109a1_zmod_three :
    Nat.card (curve109a1.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have hcount : Nat.card (curve109a1.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 8 * xy.1 - 7} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve109a1.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve109a1_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

private theorem card_point_curve109a1_zmod_five :
    Nat.card (curve109a1.map (Int.castRingHom (ZMod 5))).toAffine.Point = 3 := by
  have hcount : Nat.card (curve109a1.map (Int.castRingHom (ZMod 5))).toAffine.Point =
      Fintype.card {xy : ZMod 5 × ZMod 5 //
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 8 * xy.1 - 7} + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : (curve109a1.map (Int.castRingHom (ZMod 5))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 5 × ZMod 5 ↦
        curve109a1_equation_iff 5 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

/-- **`#109a1(ℚ)_tors = 1`**: `#109a1(𝔽₃) = 4` and `#109a1(𝔽₅) = 3` (`gcd(4, 3) = 1`). -/
theorem card_torsion_E109Q : Nat.card (AddCommGroup.torsion E109Q.toAffine.Point) = 1 := by
  have hdvd3 : Nat.card (AddCommGroup.torsion E109Q.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve109a1_zmod_three]
    exact card_torsion_dvd_card_zmod curve109a1 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_curve109a1]; norm_num)
  have hdvd5 : Nat.card (AddCommGroup.torsion E109Q.toAffine.Point) ∣ 3 := by
    rw [← card_point_curve109a1_zmod_five]
    exact card_torsion_dvd_card_zmod curve109a1 (q := 5) (by norm_num) (by norm_num)
      (by rw [Δ_curve109a1]; norm_num)
  have hdvd1 : Nat.card (AddCommGroup.torsion E109Q.toAffine.Point) ∣ 1 := by
    have h := Nat.dvd_gcd hdvd3 hdvd5
    simpa using h
  exact Nat.eq_one_of_dvd_one hdvd1

/-! ### 3. Unconditional Strong BSD for `109a1 = [1, −1, 0, −8, −7]` -/

/-- **Full unconditional BSD package for `109a1 = [1, −1, 0, −8, −7]`**:
`rank 109a1(ℚ) = 0`, `Ш(109a1) = ⊥`, `E109Q.BirchSwinnertonDyer`, and
`FormalConjectures.StrongBSD E109Q.toAffine`, with no hypotheses. -/
theorem strongBSD_curve109a1_full :
    Module.finrank ℤ E109Q.toAffine.Point = 0 ∧
      E109Q.sha = ⊥ ∧
      E109Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E109Q.toAffine :=
  strongBSD_of_prime_level_hecke_trivial_torsion curve109a1 (N := 109) (ℓ := 2)
    (by norm_num) Δ_curve109a1 isCoprime_c₄_Δ_curve109a1
    (fun {p} hp hp2 ↦ by
      have ha2 : (curve109a1.baseChange (ZMod 2)).frobeniusTrace = 1 :=
        frobeniusTrace_curve109a1_two
      rw [ha2]
      intro h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        have h1 : (1 : ZMod p) = 3 := by simpa using h
        have h0 : (2 : ZMod p) = 0 := by linear_combination -h1
        simpa using h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h2)))
    61 24 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E109Q card_torsion_E109Q
    denom109 fricke109 fricke109_T₀ heckeBezout109
    (fun {p} hp _ ↦ by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      simp [heckeBezout109_a2])
    (fun {q} _ hq _ ↦ heckeT_cusp109_prime hq)
    (fun {q} _ _ ↦ traces109 q)
    L109_re_pos L109_re_lt_two_minimalRealPeriod
    sha_torsionBy_two_E109Q
    finrank_Kneg7 heckeBaseOne109
    (fun {p} hp hp2 ↦ yK109_not_mem_nsmul hp hp2)

/-- **`Ш(109a1) = ⊥`**, unconditionally. -/
theorem sha_E109Q_eq_bot : E109Q.sha = ⊥ :=
  strongBSD_curve109a1_full.2.1

instance finite_sha_E109Q : Finite E109Q.sha := by rw [sha_E109Q_eq_bot]; infer_instance

theorem tateShafarevich_E109Q_eq_bot : FormalConjectures.tateShafarevich E109Q.toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_E109Q_eq_bot

/-- **Tau Ceti's `BirchSwinnertonDyer` for `109a1`**, unconditionally. -/
theorem birchSwinnertonDyer_E109Q : E109Q.BirchSwinnertonDyer :=
  strongBSD_curve109a1_full.2.2.1

/-- **Unconditional `FormalConjectures.StrongBSD` for `109a1 = [1, −1, 0, −8, −7]`**,
with no hypotheses. -/
theorem strongBSD_curve109a1 : FormalConjectures.StrongBSD E109Q.toAffine :=
  strongBSD_curve109a1_full.2.2.2

end TauTrack.Level109
