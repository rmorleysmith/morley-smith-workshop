/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.Packaging
public import TauTrack.Level73.System73
public import TauTrack.Level73.Saturation73
public import TauTrack.Level73.ShaTwo73

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for the isogeny class `73a` (`73a1` and `73a2`)

Assembles the unconditional strong Birch–Swinnerton-Dyer conjecture (in both Tau Ceti's
`BirchSwinnertonDyer` and `formal-conjectures`'s `StrongBSD` formulations) for the complete
conductor-73 isogeny class `73a`:

* **`73a1`** (`E73Q`, `[1, −1, 0, 4, −3]`, `Δ = −73²`, `c₇₃ = 2`, `#E(ℚ)_tors = 2`,
  `L(E, 1) = Ω/2`): assembled directly via the general two-chart packaging theorem
  `HeegnerDenom.strongBSD_of_prime_level_denom` from:
  1. `denom73`, `fricke73`, `T₀73_ne_zero : fricke73.T₀ ≠ 0`, `frickeBezout73` (`ofEtaUnitPoly`);
  2. `denomBaseOne73` over `Kneg2 = ℚ(√−2)` (`BasePoint73.lean`, `System73.lean`);
  3. `heckeT_cusp73_prime` and `traces73` (`Modularity73.lean`, `System73.lean`);
  4. `yK73_not_mem_nsmul` for every odd prime `p` (`Saturation73.lean`);
  5. `sha_torsionBy_two_E73Q` (`ShaTwo73.lean`);
  6. the finite curve invariants (`|Δ| = 73²`, `IsCoprime c₄ Δ`, split node `(19, 27)` with
     tangent slope `7`, `∏ c_v = #E(ℚ)_tors = 2`, `a₂ = 1 ≢ 3 (mod p)`).
* **`73a2`** (`E73a2Q`, `[1, −1, 0, −1, 0]`, `Δ = 73`, `c₇₃ = 1`, `#E(ℚ)_tors = 2`):
  transferred along the 2-isogeny `isogeny73a1_73a2 : 73a1 → 73a2` (`|c| = 2`, `r_ℝ = 1`,
  `#Sel_{φ̂₇₃} ≤ 2 = [73a1(ℚ) : φ̂₇₃(73a2(ℚ))]`) via
  `IsogenyBSD.strongBSD_target_of_isogeny_of_dual_selmer_le`.

## Main results (no hypotheses)

* `strongBSD_curve73a1_full`, `sha_E73Q_eq_bot`, `birchSwinnertonDyer_E73Q`,
  **`strongBSD_curve73a1 : FormalConjectures.StrongBSD E73Q.toAffine`**.
* `strongBSD_curve73a2_full`, `sha_E73a2Q_eq_bot`, `birchSwinnertonDyer_E73a2Q`,
  **`strongBSD_curve73a2 : FormalConjectures.StrongBSD E73a2Q.toAffine`**.
* **`strongBSD_isogenyClass_73a`**: unconditional `StrongBSD` for both curves of class `73a`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauTrack.GenusOneBSD TauTrack.BSDBridge TauTrack.IsogenyBSD TauTrack.HeegnerDenom
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level73

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

private theorem fact_prime_73_bsd : Fact (Nat.Prime 73) := ⟨prime_73⟩
attribute [local instance] fact_prime_73_bsd

/-! ### 1. Finite invariants and Strong BSD for `73a1 = [1, −1, 0, 4, −3]` -/

theorem c₄_curve73a1 : curve73a1.c₄ = -183 := by decide

theorem isCoprime_c₄_Δ_curve73a1 : IsCoprime curve73a1.c₄ curve73a1.Δ := by
  rw [c₄_curve73a1, Δ_curve73a1, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **`∏_v c_v(73a1) = 2`**: good reduction away from `73`, split multiplicative type `I₂` at `73`
via the shift `(1, 19, 0, 27)` and tangent root `7`. -/
theorem tamagawaProduct_E73Q : E73Q.tamagawaProduct (R := ℤ) = 2 :=
  tamagawaProduct_of_split_Ik_abs curve73a1 (N := 73) (k := 2) prime_73 (by norm_num)
    (by rw [Δ_curve73a1]; norm_num) ⟨1, 19, 0, 27⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve73a1, Δ, b₂, b₄, b₆, b₈]
      norm_num)
    (by
      rw [hasTateTangentRoot_def]
      refine ⟨7, ?_⟩
      simp only [variableChange_def, curve73a1]
      norm_num)

private theorem card_point_curve73a1_zmod_three :
    Nat.card (curve73a1.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have hcount : Nat.card (curve73a1.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 + 4 * xy.1 - 3} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve73a1.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve73a1_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

private theorem card_point_curve73a1_zmod_seven :
    Nat.card (curve73a1.map (Int.castRingHom (ZMod 7))).toAffine.Point = 6 := by
  have hcount : Nat.card (curve73a1.map (Int.castRingHom (ZMod 7))).toAffine.Point =
      Fintype.card {xy : ZMod 7 × ZMod 7 //
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 + 4 * xy.1 - 3} + 1 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have : (curve73a1.map (Int.castRingHom (ZMod 7))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 7 × ZMod 7 ↦
        curve73a1_equation_iff 7 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

/-- **`#73a1(ℚ)_tors = 2`**: `T₀73 = (3/4, −3/8)` has order `2`, while `#73a1(𝔽₃) = 4` and
`#73a1(𝔽₇) = 6` (`gcd(4, 6) = 2`). -/
theorem card_torsion_E73Q : Nat.card (AddCommGroup.torsion E73Q.toAffine.Point) = 2 := by
  have hdvd3 : Nat.card (AddCommGroup.torsion E73Q.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve73a1_zmod_three]
    exact card_torsion_dvd_card_zmod curve73a1 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_curve73a1]; norm_num)
  have hdvd7 : Nat.card (AddCommGroup.torsion E73Q.toAffine.Point) ∣ 6 := by
    rw [← card_point_curve73a1_zmod_seven]
    exact card_torsion_dvd_card_zmod curve73a1 (q := 7) (by norm_num) (by norm_num)
      (by rw [Δ_curve73a1]; norm_num)
  have hdvd2 : Nat.card (AddCommGroup.torsion E73Q.toAffine.Point) ∣ 2 := by
    have h := Nat.dvd_gcd hdvd3 hdvd7
    simpa using h
  have hmem : T₀73 ∈ AddCommGroup.torsion E73Q.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr (addOrderOf_pos_iff.mp (by rw [addOrderOf_T₀73]; norm_num))
  have h2dvd : 2 ∣ Nat.card (AddCommGroup.torsion E73Q.toAffine.Point) := by
    have h := addOrderOf_dvd_natCard (⟨T₀73, hmem⟩ : AddCommGroup.torsion E73Q.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_T₀73] at h
  exact Nat.dvd_antisymm hdvd2 h2dvd

/-- **Full unconditional BSD package for `73a1 = [1, −1, 0, 4, −3]`**:
`rank 73a1(ℚ) = 0`, `Ш(73a1) = ⊥`, `E73Q.BirchSwinnertonDyer`, and
`FormalConjectures.StrongBSD E73Q.toAffine`, with no hypotheses. Assembled through the general
two-chart packaging theorem `HeegnerDenom.strongBSD_of_prime_level_denom`. -/
theorem strongBSD_curve73a1_full :
    Module.finrank ℤ E73Q.toAffine.Point = 0 ∧
      E73Q.sha = ⊥ ∧
      E73Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E73Q.toAffine :=
  strongBSD_of_prime_level_denom curve73a1 (N := 73) (m := 2) (r := 3)
    (by norm_num) Nat.prime_two
    (by rw [Δ_curve73a1]; norm_num) (by rw [Δ_curve73a1]; norm_num) isCoprime_c₄_Δ_curve73a1
    (fun {p} hp hndvd ↦ by
      have hp2 : p ≠ 2 := fun h ↦ hndvd (h ▸ by norm_num)
      have ha2 : (curve73a1.baseChange (ZMod 2)).frobeniusTrace = 1 :=
        frobeniusTrace_curve73a1_two
      rw [ha2]
      intro h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        have h1 : (1 : ZMod p) = 3 := by simpa using h
        have h0 : (2 : ZMod p) = 0 := by linear_combination -h1
        simpa using h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h2)))
    19 27 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E73Q card_torsion_E73Q
    denom73 fricke73 T₀73_ne_zero frickeBezout73
    (fun {ℓ} _ hℓ _ ↦ heckeT_cusp73_prime hℓ)
    (fun {ℓ} _ _ ↦ traces73 ℓ)
    L73_re_pos
    (fun k hk hcop ↦ by
      have hne2 : k ≠ 2 := by rintro rfl; rw [Nat.coprime_self] at hcop; omega
      omega)
    (by
      rw [minimalRealPeriod_E73Q_eq]
      have h1 := L73_re_lt
      have h2 := omega73_ge
      change (2 : ℝ) * L73.re < 3 * ω73
      linarith)
    (fun {p} hp hdvd ↦ by
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 2)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
      subst hp2
      exact sha_torsionBy_two_E73Q)
    finrank_Kneg2 denomBaseOne73
    (fun {p} hp hndvd ↦ yK73_not_mem_nsmul hp (fun h ↦ hndvd (h ▸ by norm_num)))

theorem finrank_point_E73Q : Module.finrank ℤ E73Q.toAffine.Point = 0 :=
  strongBSD_curve73a1_full.1

/-- **`Ш(73a1) = ⊥`**, unconditionally. -/
theorem sha_E73Q_eq_bot : E73Q.sha = ⊥ :=
  strongBSD_curve73a1_full.2.1

instance finite_sha_E73Q : Finite E73Q.sha := by rw [sha_E73Q_eq_bot]; infer_instance

theorem tateShafarevich_E73Q_eq_bot : FormalConjectures.tateShafarevich E73Q.toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_E73Q_eq_bot

/-- **Tau Ceti's `BirchSwinnertonDyer` for `73a1`**, unconditionally. -/
theorem birchSwinnertonDyer_E73Q : E73Q.BirchSwinnertonDyer :=
  strongBSD_curve73a1_full.2.2.1

/-- **Unconditional `FormalConjectures.StrongBSD` for `73a1 = [1, −1, 0, 4, −3]`**,
with no hypotheses. -/
theorem strongBSD_curve73a1 : FormalConjectures.StrongBSD E73Q.toAffine :=
  strongBSD_curve73a1_full.2.2.2

/-! ### 2. Finite invariants and Strong BSD for `73a2 = [1, −1, 0, −1, 0]` via 2-isogeny transfer -/

/-- `73a2` is globally minimal over `ℤ`: `c₄ = 57` and `Δ = 73` are coprime. -/
theorem isGlobalMinimal_E73a2Q : IsGlobalMinimal ℤ E73a2Q := by
  refine isGlobalMinimal_of_coprime_c4_Δ curve73a2 ?_
  rw [c₄_curve73a2, Δ_curve73a2, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **`∏_v c_v(73a2) = 1`**: good reduction away from `73`, type `I₁` at `73` via `(1, 46, 0, 50)`. -/
theorem tamagawaProduct_E73a2Q : E73a2Q.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve73a2 (N := 73) prime_73
    (by rw [Δ_curve73a2]; norm_num) ⟨1, 46, 0, 50⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve73a2, Δ, b₂, b₄, b₆, b₈]
      norm_num)

private theorem curve73a2_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve73a2.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 - x ^ 2 - x := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_curve73a2_zmod_three :
    Nat.card (curve73a2.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have hcount : Nat.card (curve73a2.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - xy.1} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve73a2.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve73a2_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

private theorem card_point_curve73a2_zmod_seven :
    Nat.card (curve73a2.map (Int.castRingHom (ZMod 7))).toAffine.Point = 6 := by
  have hcount : Nat.card (curve73a2.map (Int.castRingHom (ZMod 7))).toAffine.Point =
      Fintype.card {xy : ZMod 7 × ZMod 7 //
        xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - xy.1} + 1 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have : (curve73a2.map (Int.castRingHom (ZMod 7))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 7 × ZMod 7 ↦
        curve73a2_equation_iff 7 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

private theorem nonsingular_T73a2 : E73a2Q.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp [E73a2Q, curve73a2, WeierstrassCurve.baseChange]

/-- The rational 2-torsion point `(0, 0)` on `73a2`. -/
private noncomputable def T73a2 : E73a2Q.toAffine.Point := .some 0 0 nonsingular_T73a2

private theorem two_nsmul_T73a2 : 2 • T73a2 = 0 := by
  rw [two_nsmul, T73a2, Affine.Point.some_add_self_eq_zero_iff]
  simp [Affine.evalEval_polynomialY, E73a2Q, curve73a2, WeierstrassCurve.baseChange]

private theorem addOrderOf_T73a2 : addOrderOf T73a2 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact addOrderOf_eq_prime two_nsmul_T73a2 (Affine.Point.some_ne_zero _)

/-- **`#73a2(ℚ)_tors = 2`**: `(0, 0)` has order `2`, while `#73a2(𝔽₃) = 4` and `#73a2(𝔽₇) = 6`. -/
theorem card_torsion_E73a2Q : Nat.card (AddCommGroup.torsion E73a2Q.toAffine.Point) = 2 := by
  have hdvd3 : Nat.card (AddCommGroup.torsion E73a2Q.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve73a2_zmod_three]
    exact card_torsion_dvd_card_zmod curve73a2 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_curve73a2]; norm_num)
  have hdvd7 : Nat.card (AddCommGroup.torsion E73a2Q.toAffine.Point) ∣ 6 := by
    rw [← card_point_curve73a2_zmod_seven]
    exact card_torsion_dvd_card_zmod curve73a2 (q := 7) (by norm_num) (by norm_num)
      (by rw [Δ_curve73a2]; norm_num)
  have hdvd2 : Nat.card (AddCommGroup.torsion E73a2Q.toAffine.Point) ∣ 2 := by
    have h := Nat.dvd_gcd hdvd3 hdvd7
    simpa using h
  have hmem : T73a2 ∈ AddCommGroup.torsion E73a2Q.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr (addOrderOf_pos_iff.mp (by rw [addOrderOf_T73a2]; norm_num))
  have h2dvd : 2 ∣ Nat.card (AddCommGroup.torsion E73a2Q.toAffine.Point) := by
    have h := addOrderOf_dvd_natCard (⟨T73a2, hmem⟩ : AddCommGroup.torsion E73a2Q.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_T73a2] at h
  exact Nat.dvd_antisymm hdvd2 h2dvd

theorem index_range_dual_isogeny73a1_73a2 :
    (Hom.ofIsogeny isogeny73a1_73a2.dual).pointMapHom.range.index = 2 := by
  have h := index_range_dual_mul_card_torsion_of_deg_two isogeny73a1_73a2
    degree_isogeny73a1_73a2 finrank_point_E73Q
  rw [card_torsion_E73Q, card_torsion_E73a2Q] at h
  omega

/-- **Full unconditional BSD package for `73a2 = [1, −1, 0, −1, 0]`**, transferred from `73a1`
along the 2-isogeny `isogeny73a1_73a2`. -/
theorem strongBSD_curve73a2_full :
    Module.finrank ℤ E73a2Q.toAffine.Point = 0 ∧
      E73a2Q.sha = ⊥ ∧
      E73a2Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E73a2Q.toAffine := by
  refine strongBSD_target_of_isogeny_of_dual_selmer_le isogeny73a1_73a2
    isGlobalMinimal_E73Q isGlobalMinimal_E73a2Q
    finrank_point_E73Q sha_E73Q_eq_bot
    birchSwinnertonDyer_E73Q exists_isContinuationOn_univ_E73Q
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [index_range_dual_isogeny73a1_73a2]; exact card_selmerGroup_dual_isogeny73a1_73a2_le _)
    pullbackDifferential_isogeny73a1_73a2 ?_
  rw [realKummerRatio_isogeny73a1_73a2, tamagawaProduct_E73Q, tamagawaProduct_E73a2Q,
    card_torsion_E73Q, card_torsion_E73a2Q]
  norm_num

theorem finrank_point_E73a2Q : Module.finrank ℤ E73a2Q.toAffine.Point = 0 :=
  strongBSD_curve73a2_full.1

/-- **`Ш(73a2) = ⊥`**, unconditionally. -/
theorem sha_E73a2Q_eq_bot : E73a2Q.sha = ⊥ :=
  strongBSD_curve73a2_full.2.1

instance finite_sha_E73a2Q : Finite E73a2Q.sha := by rw [sha_E73a2Q_eq_bot]; infer_instance

theorem tateShafarevich_E73a2Q_eq_bot : FormalConjectures.tateShafarevich E73a2Q.toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_E73a2Q_eq_bot

/-- **Tau Ceti's `BirchSwinnertonDyer` for `73a2`**, unconditionally. -/
theorem birchSwinnertonDyer_E73a2Q : E73a2Q.BirchSwinnertonDyer :=
  strongBSD_curve73a2_full.2.2.1

theorem exists_isContinuationOn_univ_E73a2Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E73a2Q.LFunction) F Set.univ :=
  (exists_isContinuationOn_univ_iff_of_isogeny isogeny73a1_73a2).mp
    exists_isContinuationOn_univ_E73Q

/-- **Unconditional `FormalConjectures.StrongBSD` for `73a2 = [1, −1, 0, −1, 0]`**,
with no hypotheses. -/
theorem strongBSD_curve73a2 : FormalConjectures.StrongBSD E73a2Q.toAffine :=
  strongBSD_curve73a2_full.2.2.2

/-- **Unconditional Strong Birch–Swinnerton-Dyer for the complete isogeny class `73a`**
(`73a1 = [1, −1, 0, 4, −3]` and `73a2 = [1, −1, 0, −1, 0]`). -/
theorem strongBSD_isogenyClass_73a :
    FormalConjectures.StrongBSD E73Q.toAffine ∧ FormalConjectures.StrongBSD E73a2Q.toAffine :=
  ⟨strongBSD_curve73a1, strongBSD_curve73a2⟩

end TauTrack.Level73
