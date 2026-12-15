/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.HeckePackaging
import TauTrack.IsogenyBSD.Transfer
import TauTrack.Level67.Saturation67
import TauTrack.Level67.ShaTwo67

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `67a1 = [0, 1, 1, −12, −21]`

Assembles the unconditional strong Birch–Swinnerton-Dyer conjecture (in both Tau Ceti's
`BirchSwinnertonDyer` and `formal-conjectures`'s `StrongBSD` formulations) for
`67a1 = [0, 1, 1, −12, −21]` (`Δ = −67`, `c₆₇ = 1`, `#E(ℚ)_tors = 1`, `L(E, 1) = Ω`, `T₀ = O`)
via the unified Hecke-chart packaging theorem `HeegnerDenom.strongBSD_of_prime_level_hecke_trivial_torsion`:

1. `denom67`, `fricke67`, `fricke67_T₀ : fricke67.T₀ = 0`, `heckeBezout67` (`ℓ = 2`, `a₂ = 2`);
2. `heckeBaseOne67 : HeckeBaseOne denom67 fricke67 Kneg2 finrank_Kneg2` over `Kneg2 = ℚ(√−2)`
   via `HeckeBaseOne.ofPolyJ` (`j(τ₁) = 8000`, `D₆₇(8000) ≠ 0`);
3. `heckeT_cusp67_prime` and `traces67` (`Instance67.lean`, `Modularity67.lean`);
4. `L67_re_pos` and `L67_re_lt_two_minimalRealPeriod` (`Bridge67.lean`);
5. `yK67_not_mem_nsmul` for every odd prime `p` (`Saturation67.lean`);
6. `sha_torsionBy_two_E67Q` (`ShaTwo67.lean`, cubic-field 2-descent over `Cubic268`);
7. finite invariants (`Δ = −67`, `IsCoprime c₄ Δ`, split `I₁` node `(54, 33)` with slope `30`,
   `∏ c_v = #E(ℚ)_tors = 1`, `a₂ = 2 ≢ 3 (mod p)` and `a₂ = 2 ≢ 0 (mod p)` for every odd prime `p`).

## Main results (no hypotheses)

* `strongBSD_curve67a1_full`, `sha_E67Q_eq_bot`, `birchSwinnertonDyer_E67Q`,
  **`strongBSD_curve67a1 : FormalConjectures.StrongBSD E67Q.toAffine`**.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.GlobalNumberFields
open TauTrack.GenusOneBSD TauTrack.BSDBridge TauTrack.IsogenyBSD TauTrack.HeegnerDenom
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level67

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

private theorem fact_prime_67_bsd : Fact (Nat.Prime 67) := ⟨prime_67⟩
attribute [local instance] fact_prime_67_bsd

/-! ### 1. Conductor-1 Hecke-chart CM base data `heckeBaseOne67` -/

/-- **The conductor-1 Hecke-chart CM base data `heckeBaseOne67`** over `Kneg2 = ℚ(√−2)`,
built via `HeckeBaseOne.ofPolyJ` with `j(τ₁) = 8000` and `D₆₇(8000) ≠ 0`. -/
noncomputable def heckeBaseOne67 : HeckeBaseOne denom67 fricke67 Kneg2 finrank_Kneg2 :=
  HeckeBaseOne.ofPolyJ polyD67 (fun _ ↦ rfl) finrank_Kneg2 hdiscr_Kneg2 hCl_Kneg2
    H67Neg2 H67Neg2_mul H67Neg2_ne ιKneg2 tau67Neg2 yK67 mapPointKToC_yK67
    hlat_top_67 hlat_bot_67 hconj_tau67Neg2 8000 j_tau67Neg2 (by norm_num [polyD67])

@[simp] theorem heckeBaseOne67_yK : heckeBaseOne67.yK = yK67 := rfl

/-! ### 2. Finite invariants of `67a1 = [0, 1, 1, −12, −21]` -/

theorem c₄_curve67a1 : curve67a1.c₄ = 592 := by decide

theorem isCoprime_c₄_Δ_curve67a1 : IsCoprime curve67a1.c₄ curve67a1.Δ := by
  rw [c₄_curve67a1, Δ_curve67a1, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **`∏_v c_v(67a1) = 1`**: good reduction away from `67`, type `I₁` at `67` via `(1, 54, 0, 33)`. -/
theorem tamagawaProduct_E67Q : E67Q.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve67a1 (N := 67) prime_67
    (by rw [Δ_curve67a1]; norm_num) ⟨1, 54, 0, 33⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve67a1, Δ, b₂, b₄, b₆, b₈]
      norm_num)

private theorem card_point_curve67a1_zmod_five :
    Nat.card (curve67a1.map (Int.castRingHom (ZMod 5))).toAffine.Point = 4 := by
  have hcount : Nat.card (curve67a1.map (Int.castRingHom (ZMod 5))).toAffine.Point =
      Fintype.card {xy : ZMod 5 × ZMod 5 //
        xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 12 * xy.1 - 21} + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : (curve67a1.map (Int.castRingHom (ZMod 5))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 5 × ZMod 5 ↦
        curve67a1_equation_iff 5 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

private theorem card_point_curve67a1_zmod_seventeen :
    Nat.card (curve67a1.map (Int.castRingHom (ZMod 17))).toAffine.Point = 15 := by
  have hcount : Nat.card (curve67a1.map (Int.castRingHom (ZMod 17))).toAffine.Point =
      Fintype.card {xy : ZMod 17 × ZMod 17 //
        xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 12 * xy.1 - 21} + 1 := by
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    have : (curve67a1.map (Int.castRingHom (ZMod 17))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 17 × ZMod 17 ↦
        curve67a1_equation_iff 17 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide +kernel

/-- **`#67a1(ℚ)_tors = 1`**: `#67a1(𝔽₅) = 4` and `#67a1(𝔽₁₇) = 15` (`gcd(4, 15) = 1`). -/
theorem card_torsion_E67Q : Nat.card (AddCommGroup.torsion E67Q.toAffine.Point) = 1 := by
  have hdvd5 : Nat.card (AddCommGroup.torsion E67Q.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve67a1_zmod_five]
    exact card_torsion_dvd_card_zmod curve67a1 (q := 5) (by norm_num) (by norm_num)
      (by rw [Δ_curve67a1]; norm_num)
  have hdvd17 : Nat.card (AddCommGroup.torsion E67Q.toAffine.Point) ∣ 15 := by
    rw [← card_point_curve67a1_zmod_seventeen]
    exact card_torsion_dvd_card_zmod curve67a1 (q := 17) (by norm_num) (by norm_num)
      (by rw [Δ_curve67a1]; norm_num)
  have hdvd1 : Nat.card (AddCommGroup.torsion E67Q.toAffine.Point) ∣ 1 := by
    have h := Nat.dvd_gcd hdvd5 hdvd17
    simpa using h
  exact Nat.eq_one_of_dvd_one hdvd1

/-! ### 3. Unconditional Strong BSD for `67a1 = [0, 1, 1, −12, −21]` -/

/-- **Full unconditional BSD package for `67a1 = [0, 1, 1, −12, −21]`**:
`rank 67a1(ℚ) = 0`, `Ш(67a1) = ⊥`, `E67Q.BirchSwinnertonDyer`, and
`FormalConjectures.StrongBSD E67Q.toAffine`, with no hypotheses. -/
theorem strongBSD_curve67a1_full :
    Module.finrank ℤ E67Q.toAffine.Point = 0 ∧
      E67Q.sha = ⊥ ∧
      E67Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E67Q.toAffine :=
  strongBSD_of_prime_level_hecke_trivial_torsion curve67a1 (N := 67) (ℓ := 2)
    (by norm_num) Δ_curve67a1 isCoprime_c₄_Δ_curve67a1
    (fun {p} hp _ ↦ by
      have ha2 : (curve67a1.baseChange (ZMod 2)).frobeniusTrace = 2 :=
        frobeniusTrace_curve67a1_two
      rw [ha2]
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      intro h
      have h1 : (2 : ZMod p) = 3 := by simpa using h
      have h0 : (1 : ZMod p) = 0 := by linear_combination -h1
      exact one_ne_zero h0)
    54 33 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E67Q card_torsion_E67Q
    denom67 fricke67 fricke67_T₀ heckeBezout67
    (fun {p} hp hp2 ↦ by
      rw [heckeBezout67_a2]
      intro h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h2)))
    (fun {q} _ hq _ ↦ heckeT_cusp67_prime hq)
    (fun {q} _ _ ↦ traces67 q)
    L67_re_pos L67_re_lt_two_minimalRealPeriod
    sha_torsionBy_two_E67Q
    finrank_Kneg2 heckeBaseOne67
    (fun {p} hp hp2 ↦ yK67_not_mem_nsmul hp hp2)

/-- **`Ш(67a1) = ⊥`**, unconditionally. -/
theorem sha_E67Q_eq_bot : E67Q.sha = ⊥ :=
  strongBSD_curve67a1_full.2.1

instance finite_sha_E67Q : Finite E67Q.sha := by rw [sha_E67Q_eq_bot]; infer_instance

theorem tateShafarevich_E67Q_eq_bot : FormalConjectures.tateShafarevich E67Q.toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_E67Q_eq_bot

/-- **Tau Ceti's `BirchSwinnertonDyer` for `67a1`**, unconditionally. -/
theorem birchSwinnertonDyer_E67Q : E67Q.BirchSwinnertonDyer :=
  strongBSD_curve67a1_full.2.2.1

/-- **Unconditional `FormalConjectures.StrongBSD` for `67a1 = [0, 1, 1, −12, −21]`**,
with no hypotheses. -/
theorem strongBSD_curve67a1 : FormalConjectures.StrongBSD E67Q.toAffine :=
  strongBSD_curve67a1_full.2.2.2

end TauTrack.Level67
