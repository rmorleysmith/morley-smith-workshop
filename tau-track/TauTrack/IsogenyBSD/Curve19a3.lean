/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.IsogenyBSD.Transfer
import TauTrack.BSDBridge.StrongBSDCurves

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `19a3`

Cremona's elliptic curve **`19a3`** (`y² + y = x³ + x² + x`, `Δ = −19`, `c₄ = −32`) is connected to
`19a1 = X₀(19)` (`Level19.E19Q`) by Vélu's 3-isogeny `isogeny19 : 19a3 → 19a1`
(`GenusOneBSD.Velu19.isogeny19`) with kernel `Φ19 = ⟨(0, 0)⟩ ≅ ℤ/3` and differential pullback
`φ^* ω₁ = ω₃` (`GenusOneBSD.ShaThree19.pullbackDifferential_isogeny19_eq_one_smul`).

Applying the general rank-0 BSD transfer theorem (`IsogenyBSD.strongBSD_of_isogeny_of_selmer_le`)
to `isogeny19` gives unconditional strong BSD for `19a3`:

* `isGlobalMinimal_curve19a3`: `19a3` is globally minimal over `ℤ` (`gcd(−32, −19) = 1`).
* `tamagawaProduct_curve19a3`: `∏_v c_v(19a3) = 1` (good reduction away from `19`, type `I₁` at `19`).
* `card_torsion_curve19a3` & `card_point_curve19a3`: `#19a3(ℚ)_tors = #19a3(ℚ) = 3`
  (lower bound from `A19 = (0, 0)` of order `3`, upper bound from `#19a3(𝔽₅) = 3` and rank `0`).
* `index_range_isogeny19`: `[19a1(ℚ) : φ(19a3(ℚ))] = 3` (`φ(19a3(ℚ)) = 0` and `#19a1(ℚ) = 3`).
* `realKummerRatio_isogeny19`: `φ.realKummerRatio = 1 / 3` (via
  `realKummerRatio_of_odd_prime_rational_ker`, since `deg φ = 3` is odd and `#ker φ_ℚ = 3`).
* `sha_curve19a3_eq_bot` & `tateShafarevich_curve19a3_eq_bot`: **`Ш(19a3/ℚ) = 0`**
  (from `#Sel_φ(19a3) ≤ 3 = [19a1(ℚ) : φ(19a3(ℚ))]` and `Ш(19a1/ℚ) = 0`).
* `birchSwinnertonDyer_curve19a3`: **`(curve19a3.baseChange ℚ).BirchSwinnertonDyer`**.
* **`strongBSD_curve19a3`**: unconditional `FormalConjectures.StrongBSD` for `19a3`.
-/

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
open TauTrack.BSDLadder TauTrack.GenusOneBSD TauTrack.GenusOneBSD.ShaThree19
open TauTrack.BSDBridge

namespace TauTrack.IsogenyBSD

/-! ### 1. Global minimality and Tamagawa product -/

theorem c₄_curve19a3 : curve19a3.c₄ = -32 := by
  decide

/-- `19a3` (`y² + y = x³ + x² + x`) is globally minimal over `ℤ`: `c₄ = −32` and `Δ = −19` are
coprime. -/
theorem isGlobalMinimal_curve19a3 : IsGlobalMinimal ℤ (curve19a3.baseChange ℚ) := by
  refine isGlobalMinimal_of_coprime_c4_Δ curve19a3 ?_
  rw [c₄_curve19a3, Δ_curve19a3, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **The Tamagawa product of `19a3` is `1`**: good reduction outside `19`, type `I₁` at `19`. -/
theorem tamagawaProduct_curve19a3 : (curve19a3.baseChange ℚ).tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve19a3 (N := 19) (by norm_num) (by rw [Δ_curve19a3]; norm_num)
    ⟨1, 8, 0, 9⟩ (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve19a3, Δ, b₂, b₄, b₆, b₈]
      norm_num)

/-! ### 2. Rational torsion and full Mordell–Weil group of `19a3` -/

private theorem curve19a3_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve19a3.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 + x := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_curve19a3_zmod_five :
    Nat.card (curve19a3.map (Int.castRingHom (ZMod 5))).toAffine.Point = 3 := by
  have hcount : Nat.card (curve19a3.map (Int.castRingHom (ZMod 5))).toAffine.Point =
      Fintype.card {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + xy.1} + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : (curve19a3.map (Int.castRingHom (ZMod 5))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 5 × ZMod 5 ↦
        curve19a3_equation_iff 5 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

/-- The rational point `A19₀ = (0, 0)` on `19a3` has exact additive order `3`. -/
theorem addOrderOf_A19₀ : addOrderOf A19₀ = 3 := by
  have h3 : 3 • A19₀ = 0 := by
    rw [A19₀, ← map_nsmul, three_nsmul_A19, map_zero]
  have hdvd : addOrderOf A19₀ ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3'
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) A19₀_ne_zero
  · exact h3'

/-- **`#19a3(ℚ)_tors = 3`**: `A19₀ = (0, 0)` has order `3` and `#19a3(𝔽₅) = 3`. -/
theorem card_torsion_curve19a3 :
    Nat.card (AddCommGroup.torsion (curve19a3.baseChange ℚ).toAffine.Point) = 3 := by
  have hdvd : Nat.card (AddCommGroup.torsion (curve19a3.baseChange ℚ).toAffine.Point) ∣ 3 := by
    rw [← card_point_curve19a3_zmod_five]
    exact card_torsion_dvd_card_zmod curve19a3 (q := 5) (by norm_num) (by norm_num)
      (by rw [Δ_curve19a3]; norm_num)
  have hfin : IsOfFinAddOrder A19₀ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, by
      rw [A19₀, ← map_nsmul, three_nsmul_A19, map_zero]⟩
  have hmem : A19₀ ∈ AddCommGroup.torsion (curve19a3.baseChange ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have h3dvd : 3 ∣ Nat.card (AddCommGroup.torsion (curve19a3.baseChange ℚ).toAffine.Point) := by
    have h := addOrderOf_dvd_natCard
      (⟨A19₀, hmem⟩ : AddCommGroup.torsion (curve19a3.baseChange ℚ).toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_A19₀] at h
  exact Nat.dvd_antisymm hdvd h3dvd

/-- **`#19a3(ℚ) = 3`**: rank `0` and torsion order `3`. -/
theorem card_point_curve19a3 : Nat.card (curve19a3.baseChange ℚ).toAffine.Point = 3 := by
  rw [card_point_eq_card_torsion_of_finrank_eq_zero _ finrank_point_curve19a3,
    card_torsion_curve19a3]

/-! ### 3. Image index and real Kummer ratio of `isogeny19 : 19a3 → 19a1` -/

/-- **`φ(19a3(ℚ)) = 0`**: `19a3(ℚ) = ⟨A19₀⟩` has prime order `3` and `A19₀ ∈ ker φ`. -/
theorem range_pointMapHom_isogeny19_eq_bot :
    (Hom.ofIsogeny isogeny19).pointMapHom.range = ⊥ := by
  have hc : Nat.card W19a3.Point = 3 := card_point_curve19a3
  have : Fact (Nat.card W19a3.Point).Prime := ⟨by rw [hc]; exact Nat.prime_three⟩
  have htop : AddSubgroup.zmultiples A19₀ = ⊤ :=
    (AddSubgroup.zmultiples A19₀).eq_bot_or_eq_top_of_prime_card.resolve_left
      fun h ↦ A19₀_ne_zero (AddSubgroup.zmultiples_eq_bot.1 h)
  have hker : A19₀ ∈ (Hom.ofIsogeny isogeny19).pointMapHom.ker :=
    (Hom.mem_ker_pointMapHom_iff _ _).2 pointMap_isogeny19_A19₀
  rw [eq_bot_iff]
  rintro _ ⟨P, rfl⟩
  have hP : P ∈ AddSubgroup.zmultiples A19₀ := htop ▸ AddSubgroup.mem_top P
  exact (AddSubgroup.zmultiples_le_of_mem hker hP : P ∈ _)

/-- **`ker(φ_ℚ) = 19a3(ℚ)`**. -/
theorem ker_pointMapHom_isogeny19_eq_top :
    (Hom.ofIsogeny isogeny19).pointMapHom.ker = ⊤ := by
  rw [eq_top_iff]
  intro P _
  have h : (Hom.ofIsogeny isogeny19).pointMapHom P ∈
      (Hom.ofIsogeny isogeny19).pointMapHom.range := ⟨P, rfl⟩
  rwa [range_pointMapHom_isogeny19_eq_bot, AddSubgroup.mem_bot] at h

/-- **`[19a1(ℚ) : φ(19a3(ℚ))] = 3`**: `φ(19a3(ℚ)) = 0` and `#19a1(ℚ) = 3`. -/
theorem index_range_isogeny19 :
    (Hom.ofIsogeny isogeny19).pointMapHom.range.index = 3 := by
  rw [range_pointMapHom_isogeny19_eq_bot, AddSubgroup.index_bot]
  exact card_point_E19Q

/-- **The real Kummer ratio of `isogeny19` is `1 / 3`**: `deg φ = 3` is odd and `#ker φ_ℚ = 3`. -/
theorem realKummerRatio_isogeny19 : isogeny19.realKummerRatio = 1 / 3 := by
  have h := realKummerRatio_of_odd_prime_rational_ker isogeny19 (p := 3)
    degree_isogeny19 (by decide) (by
      rw [ker_pointMapHom_isogeny19_eq_top, AddSubgroup.card_top]
      exact card_point_curve19a3)
  simpa [one_div] using h

/-! ### 4. `Ш(19a3/ℚ) = 0`, `BirchSwinnertonDyer`, and unconditional `StrongBSD` -/

private theorem transfer_19a3 :
    Module.finrank ℤ (curve19a3.baseChange ℚ).toAffine.Point = 0 ∧
      (curve19a3.baseChange ℚ).sha = ⊥ ∧
      (curve19a3.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (curve19a3.baseChange ℚ).toAffine := by
  refine strongBSD_of_isogeny_of_selmer_le isogeny19
    isGlobalMinimal_curve19a3 isGlobalMinimal_E19Q
    finrank_point_E19Q sha_E19Q_eq_bot
    birchSwinnertonDyer_E19Q Level19.exists_isContinuationOn_univ_E19Q
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [index_range_isogeny19]; exact natCard_selmerGroup_isogeny19_le _)
    pullbackDifferential_isogeny19_eq_one_smul ?_
  rw [realKummerRatio_isogeny19, tamagawaProduct_curve19a3, tamagawaProduct_E19Q,
    card_torsion_curve19a3, card_torsion_E19Q]
  norm_num

/-- **`Ш(19a3/ℚ) = 0`**, unconditionally. -/
theorem sha_curve19a3_eq_bot : (curve19a3.baseChange ℚ).sha = ⊥ :=
  transfer_19a3.2.1

/-- **`Ш(19a3/ℚ)` is finite**, unconditionally. -/
instance finite_sha_curve19a3 : Finite (curve19a3.baseChange ℚ).sha := by
  rw [sha_curve19a3_eq_bot]
  infer_instance

/-- **`tateShafarevich (19a3/ℚ) = ⊥`** in the vocabulary of `formal-conjectures`. -/
theorem tateShafarevich_curve19a3_eq_bot :
    FormalConjectures.tateShafarevich (curve19a3.baseChange ℚ).toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_curve19a3_eq_bot

/-- **Unconditional `BirchSwinnertonDyer` for `19a3`** (Tau Ceti formulation). -/
theorem birchSwinnertonDyer_curve19a3 : (curve19a3.baseChange ℚ).BirchSwinnertonDyer :=
  transfer_19a3.2.2.1

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `19a3`**
(`y² + y = x³ + x² + x`, conductor `19`) in the formulation of
`google-deepmind/formal-conjectures`, with no hypotheses. -/
theorem strongBSD_curve19a3 :
    FormalConjectures.StrongBSD (curve19a3.baseChange ℚ).toAffine :=
  transfer_19a3.2.2.2

end TauTrack.IsogenyBSD
