/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.Modularity73
public import TauTrack.IsogenyBSD.Class17a
public import TauTrack.CongruentDescent.ShaDescent
public import TauTrack.S56.ShaTransfer
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# `Ш(73a1)[2] = 0` and the 2-isogeny `73a1 → 73a2`

This module proves **`AddSubgroup.torsionBy E73Q.sha 2 = ⊥`** (`Ш(73a1)[2] = 0`) and prepares the
2-isogeny `φ₇₃ : 73a1 → 73a2` with its sharp dual Selmer bound `#Sel_{φ̂₇₃} ≤ 2` for Stage 6.

## Mathematical outline

1. **Short 2-torsion models and the 2-isogeny `73a1 → 73a2`**:
   * `73a1 = [1, −1, 0, 4, −3]` (`E73Q`, `Δ = −73²`) carries the rational 2-torsion point
     `T₀ = (3/4, −3/8)`. The variable change `⟨1/2, 3/4, −1/2, −3/8⟩` maps `E73Q` to
     `E_{6, 73} : y² = x(x² + 6x + 73)` (`a² − 4b = −256`).
   * `73a2 = [1, −1, 0, −1, 0]` (`E73a2Q`, `Δ = 73`) carries the rational 2-torsion point `(0, 0)`.
     The variable change `⟨4, 0, 2, 0⟩` maps `twoIsogenyTarget 6 73 = E_{-12, -256}` to `E73a2Q`,
     giving the conjugated 2-isogeny `isogeny73a1_73a2 : E73Q → E73a2Q` with pullback factor `2` and
     real Kummer ratio `1`.
   * Symmetrically, `twoIsogenyTarget (-3) (-16) = E_{6, 73}`, so
     `ψ := twoIsogeny (-3) (-16) : E_{-3, -16} → E_{6, 73}` and its dual
     `ψ.dual : E_{6, 73} → E_{-3, -16}` are a dual pair of 2-isogenies on the short models.
2. **Local obstructions on the two quartic families**:
   * On `E_{6, 73}` (`b = 73`, `a² − 4b = −256 < 0`), the squarefree divisors of `73` are
     `{1, −1, 73, −73}`, and `not_exists_quartic_real_of_neg_of_disc_neg` excludes `−1` and `−73`,
     leaving `S₁ = {1, 73}` (`#S₁ = 2`). This immediately yields
     `card_selmerGroup_dual_isogeny73a1_73a2_le : #Sel_{φ̂₇₃} ≤ 2`.
   * On `E_{-3, -16}` (`a = −3 ≡ 1 (mod 4)`, `b = −16 = 16·(−1)`), the squarefree divisors of
     `−16` are `{1, −1, 2, −2}`, and `not_exists_quartic_padic2_of_v2_one_and_a_mod_four` excludes
     `2` and `−2`, leaving `S₂ = {1, −1}` (`#S₂ = 2`).
3. **`Ш(73a1)[2] = 0` without assuming rank 0**:
   * Because neither `b = −16` nor `b' = 73` is a rational square, `(0, 0)` has nontrivial Kummer
     image on both `E_{-3, -16}` and `E_{6, 73}`, giving `[E : ψ̂(E')] ≥ 2` and
     `[E' : ψ(E)] ≥ 2` unconditionally (`two_le_index_range_dual_of_not_isSquare`).
   * Applying `CongruentDescent.shafarevichTateGroupKer_dual_eq_bot` to both `ψ` and `ψ.dual`
     gives `Ш(E_{6,73})[ψ̂] = 0` and `Ш(E_{-3,-16})[ψ] = 0`; since `ψ ∘ ψ̂ = [2]`,
     `eq_zero_of_two_nsmul_of_shafarevichTateGroupKer` yields `Ш(E_{6,73})[2] = 0`, which
     transports to `E73Q` via `ShaTransfer.torsionBy_sha_eq_bot_of_variableChange`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauTrack.IsogenyBSD TauTrack.CongruentDescent

namespace TauTrack.Level73

/-! ### 1. The isogenous curve `73a2 = [1, −1, 0, −1, 0]` and the 2-isogeny `73a1 → 73a2` -/

/-- Minimal Weierstrass model for **`73a2`**: `y² + xy = x³ − x² − x`. -/
abbrev curve73a2 : WeierstrassCurve ℤ := ⟨1, -1, 0, -1, 0⟩

/-- The rational elliptic curve **`73a2`** over `ℚ`. -/
noncomputable abbrev E73a2Q : WeierstrassCurve ℚ := curve73a2.baseChange ℚ

theorem Δ_curve73a2 : curve73a2.Δ = 73 := by decide

theorem c₄_curve73a2 : curve73a2.c₄ = 57 := by decide

instance isElliptic_E73a2Q : E73a2Q.IsElliptic :=
  LargeImage.isElliptic_Q curve73a2 (by rw [Δ_curve73a2]; norm_num)

/-- Variable change `73a1 → E_{6, 73}` moving the 2-torsion point `(3/4, −3/8)` to `(0, 0)`. -/
def vc73a1_to_short : VariableChange ℚ :=
  toTwoTorsionVarChange E73Q (Units.mk0 (1 / 2) (by norm_num)) (3 / 4) (-3 / 8)

/-- Variable change `twoIsogenyTarget 6 73 = E_{-12, -256} → 73a2`. -/
def vc_short_to_73a2 : VariableChange ℚ :=
  ⟨Units.mk0 4 (by norm_num), 0, 2, 0⟩

theorem vc73a1_to_short_smul : vc73a1_to_short • E73Q = twoTorsionCurveQ 6 73 := by
  refine toTwoTorsionVarChange_smul_eq E73Q _ ?_ ?_ ?_ ?_
  · rw [Affine.equation_iff]
    simp only [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_zero, map_one, map_neg, map_ofNat]
    norm_num
  · simp only [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_one]
    norm_num
  · simp only [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, map_one, map_neg]
    norm_num
  · simp only [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_zero, map_one, map_neg, map_ofNat]
    norm_num

theorem vc_short_to_73a2_smul : vc_short_to_73a2 • twoIsogenyTarget 6 73 = E73a2Q := by
  ext <;> simp only [vc_short_to_73a2, twoIsogenyTarget, twoTorsionCurveQ, E73a2Q,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_zero, map_one, map_neg, eq_intCast, Int.cast_ofNat,
    Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_pow] <;> norm_num

/-- **The 2-isogeny `73a1 → 73a2`** obtained by conjugating `twoIsogeny 6 73`. -/
noncomputable def isogeny73a1_73a2 : Isogeny E73Q.toAffine E73a2Q.toAffine :=
  conjugatedTwoIsogeny (a := 6) (b := 73) (by norm_num) (by norm_num)
    vc73a1_to_short vc_short_to_73a2 vc73a1_to_short_smul vc_short_to_73a2_smul

theorem degree_isogeny73a1_73a2 : isogeny73a1_73a2.degree = 2 :=
  degree_conjugatedTwoIsogeny _ _ _ _ _ _

theorem pullbackDifferential_isogeny73a1_73a2 :
    isogeny73a1_73a2.pullbackDifferential (invariantDifferential E73a2Q.toAffine) =
      (2 : ℚ) • invariantDifferential E73Q.toAffine := by
  have h := pullbackDifferential_conjugatedTwoIsogeny (a := 6) (b := 73) (by norm_num)
    (by norm_num) vc73a1_to_short vc_short_to_73a2 vc73a1_to_short_smul vc_short_to_73a2_smul
  have hval : ((vc73a1_to_short.u : ℚ) * (vc_short_to_73a2.u : ℚ)) = 2 := by
    simp [vc73a1_to_short, toTwoTorsionVarChange, vc_short_to_73a2]
    norm_num
  rwa [hval] at h

theorem realKummerRatio_isogeny73a1_73a2 : isogeny73a1_73a2.realKummerRatio = 1 := by
  refine (realKummerRatio_deg_two_of_Δ_source_neg isogeny73a1_73a2 degree_isogeny73a1_73a2 ?_).1
  have hΔ : E73Q.Δ = (-(73 ^ 2) : ℚ) := by
    change (curve73a1.map (algebraMap ℤ ℚ)).Δ = _
    rw [map_Δ, Δ_curve73a1]
    norm_num
  rw [hΔ]
  norm_num

/-! ### 2. Local quartic bounds for `E_{6, 73}` and `E_{-3, -16}` -/

private theorem mem_sqf_73 {d : ℤ} (hdvd : d ∣ 73) :
    d = 1 ∨ d = -1 ∨ d = 73 ∨ d = -73 := by
  have hnat : d.natAbs ∣ 73 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 73)).mp hnat with heq | heq
  · rcases Int.natAbs_eq d with h | h <;> omega
  · rcases Int.natAbs_eq d with h | h <;> omega

private theorem mem_sqf_neg16 {d : ℤ} (hsq : Squarefree d) (hdvd : d ∣ -16) :
    d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by
  have hnat : d.natAbs ∣ 2 ^ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hnat with ⟨k, hk, heq⟩
  interval_cases k
  · rcases Int.natAbs_eq d with h | h <;> omega
  · rcases Int.natAbs_eq d with h | h <;> omega
  · exfalso
    have h4 : (2 : ℤ) * 2 ∣ d := by
      have : (4 : ℤ) ∣ d := by rw [← Int.natAbs_dvd_natAbs]; simp [heq]
      simpa using this
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 h4)
  · exfalso
    have h4 : (2 : ℤ) * 2 ∣ d := by
      have : (4 : ℤ) ∣ d := by
        rw [← Int.natAbs_dvd_natAbs]; rw [heq]; norm_num
      simpa using this
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 h4)
  · exfalso
    have h4 : (2 : ℤ) * 2 ∣ d := by
      have : (4 : ℤ) ∣ d := by
        rw [← Int.natAbs_dvd_natAbs]; rw [heq]; norm_num
      simpa using this
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 h4)

private theorem quartic_S1_73 :
    ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ 73 →
      (∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + ((6 : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((73 : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ ({1, 73} : Finset ℤ) := by
  intro d _ _ hdvd hloc
  rcases mem_sqf_73 hdvd with rfl | rfl | rfl | rfl
  · simp
  · exfalso
    exact not_exists_quartic_real_of_neg_of_disc_neg (a := 6) (b := 73) (d := -1)
      (by norm_num) (by norm_num)
      (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace)))
  · simp
  · exfalso
    exact not_exists_quartic_real_of_neg_of_disc_neg (a := 6) (b := 73) (d := -73)
      (by norm_num) (by norm_num)
      (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace)))

private theorem quartic_S2_73 :
    ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ -16 →
      (∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + ((-3 : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((-16 : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ ({1, -1} : Finset ℤ) := by
  intro d hsq _ hdvd hloc
  rcases mem_sqf_neg16 hsq hdvd with rfl | rfl | rfl | rfl
  · simp
  · simp
  · exfalso
    exact not_exists_quartic_padic2_of_v2_one_and_a_mod_four
      (a := -3) (b := -16) (b₀ := -1) (d := 2) (d₀ := 1)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide)
      (hloc (Sum.inl placeTwo))
  · exfalso
    exact not_exists_quartic_padic2_of_v2_one_and_a_mod_four
      (a := -3) (b := -16) (b₀ := -1) (d := -2) (d₀ := -1)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide)
      (hloc (Sum.inl placeTwo))

/-- **`#Sel_{φ̂₇₃}(73a2) ≤ 2`** via `card_selmerGroup_twoIsogeny_le` (`a = 6, b = 73`,
`a² - 4b = -256 < 0`, real obstruction kills `d < 0`, leaving `S₁ = {1, 73}`). -/
theorem card_selmerGroup_dual_isogeny73a1_73a2_le
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card (isogeny73a1_73a2.dual.selmerGroup τ) ≤ 2 := by
  rw [isogeny73a1_73a2, card_selmerGroup_dual_conjugatedTwoIsogeny]
  have h := card_selmerGroup_twoIsogeny_le 6 73 (by norm_num) (by norm_num) τ
    ({1, 73} : Finset ℤ) quartic_S1_73
  simpa using h

/-! ### 3. Unconditional lower bound `2 ≤ [E_{a,b}(ℚ) : ψ̂(W(ℚ))]` when `b` is non-square -/

private theorem two_le_index_range_dual_of_not_isSquare
    {a b : ℤ} {W : WeierstrassCurve ℚ} [W.IsElliptic] [(twoTorsionCurveQ a b).IsElliptic]
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (hnsq : ¬ IsSquare (b : ℚ))
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (S : Finset ℤ)
    (hS : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S) :
    2 ≤ (Hom.ofIsogeny ψ.dual).pointMapHom.range.index := by
  classical
  have hdeg' : ψ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdeg]
  have _ : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (ψ.dual.isSeparable_dual_and_self_iff.mpr (by rw [hdeg']; norm_num)).2
  obtain ⟨hpos, -⟩ := natCard_range_kummerMap_dual_le hb hd hdeg hker S hS
  have _ : Finite ψ.dual.kummerMap.range := Nat.finite_of_card_ne_zero hpos.ne'
  rw [(Isogeny.natCard_range_kummerMap ψ.dual).symm]
  have hk_ne : ψ.dual.kummerMap (T0 a b hb) ≠ 0 := by
    intro h0
    have hT : (twoTorsionCurveQ a b).toAffine.Nonsingular 0 0 := nonsingular_T0 a b hb
    have hψY : (twoTorsionCurveQ a b).toAffine.polynomialY.evalEval 0 0 = 0 := by
      simp [Affine.evalEval_polynomialY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have hmap := degTwoKummerEquiv_dual_kummerMap
      (isUnit_iff_ne_zero.mpr (by norm_num : ((2 : ℕ) : ℚ) ≠ 0)) ψ hdeg hdeg' hT hψY hker
      (T0 a b hb)
    rw [h0, map_zero] at hmap
    have hq : QuotientGroup.mk ((twoTorsionCurveQ a b).twoDescentUnit hT hψY (T0 a b hb)) =
        (1 : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :=
      (Additive.ofMul.injective hmap).symm
    rw [QuotientGroup.eq_one_iff] at hq
    obtain ⟨u, hu⟩ := hq
    have hbval : (((twoTorsionCurveQ a b).twoDescentUnit hT hψY (T0 a b hb) : ℚˣ) : ℚ) =
        (b : ℚ) := by
      rw [T0, WeierstrassCurve.coe_twoDescentUnit_some_of_eq _ _ _ hT rfl]
      simp [Affine.evalEval_polynomialX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have hsq : (u : ℚ) ^ 2 = (b : ℚ) := by
      have := congrArg Units.val hu
      simpa [powMonoidHom_apply, hbval] using this
    exact hnsq ⟨(u : ℚ), by rw [← sq, hsq]⟩
  let f : Fin 2 → ψ.dual.kummerMap.range := ![0, ⟨ψ.dual.kummerMap (T0 a b hb), ⟨_, rfl⟩⟩]
  have hf : Function.Injective f := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hval.symm hk_ne
    · exact absurd hval hk_ne
    · rfl
  simpa using Nat.card_le_card_of_injective f hf

private theorem not_isSquare_neg16 : ¬ IsSquare ((-16 : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have h := mul_self_nonneg r
  norm_num at hr
  linarith

private theorem not_isSquare_73 : ¬ IsSquare ((73 : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have h1 : (r.num : ℤ) ^ 2 = 73 * (r.den : ℤ) ^ 2 := by
    have hq : (r.num : ℚ) ^ 2 = 73 * (r.den : ℚ) ^ 2 := by
      have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hrr : r * r = (73 : ℚ) := by simpa using hr.symm
      rw [← Rat.num_div_den r] at hrr
      field_simp at hrr
      linear_combination hrr
    exact_mod_cast hq
  have h73 : (73 : ℤ) ∣ r.num ^ 2 := ⟨(r.den : ℤ) ^ 2, h1⟩
  have hp : Prime (73 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have hdvd : (73 : ℤ) ∣ r.num := hp.dvd_of_dvd_pow h73
  obtain ⟨k, hk⟩ := hdvd
  have h2 : 73 * k ^ 2 = (r.den : ℤ) ^ 2 := by
    have : 73 * (73 * k ^ 2) = 73 * (r.den : ℤ) ^ 2 := by rw [← h1, hk]; ring
    exact mul_left_cancel₀ (by norm_num) this
  have hden_dvd : (73 : ℤ) ∣ (r.den : ℤ) := hp.dvd_of_dvd_pow ⟨k ^ 2, h2.symm⟩
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h1' : 73 ∣ r.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩; simpa using this
  have h2' : 73 ∣ r.den := by
    have := Int.natAbs_dvd_natAbs.mpr hden_dvd; simpa using this
  have hle : 73 ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h1' h2'
  norm_num at hle

/-! ### 4. `Ш(73a1)[2] = 0` -/

/-- **`Ш(E_{6,73})[2] = 0`**: both isogeny kernels `Ш(E_{6,73})[ψ̂]` and `Ш(E_{-3,-16})[ψ]` vanish
for `ψ = twoIsogeny (-3) (-16) : E_{-3,-16} → E_{6,73}`. -/
theorem sha_torsionBy_two_twoTorsionCurveQ_6_73 :
    letI := isElliptic_twoTorsionCurveQ (a := 6) (b := 73) (by norm_num) (by norm_num)
    AddSubgroup.torsionBy (twoTorsionCurveQ 6 73).sha 2 = ⊥ := by
  have _ := isElliptic_twoTorsionCurveQ (a := -3) (b := -16) (by norm_num) (by norm_num)
  have _ := isElliptic_twoIsogenyTarget (a := -3) (b := -16) (by norm_num) (by norm_num)
  have _ := isElliptic_twoTorsionCurveQ (a := 6) (b := 73) (by norm_num) (by norm_num)
  set ψ := twoIsogeny (-3) (-16) (by norm_num) (by norm_num)
  have hdeg : ψ.degree = 2 := degree_twoIsogeny (-3) (-16) (by norm_num) (by norm_num)
  have hdeg' : ψ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdeg]
  have hker_ψ : (Hom.ofIsogeny ψ).pointMap (T0 (-3) (-16) (by norm_num)) = 0 :=
    pointMap_twoIsogeny_T0 (-3) (-16) (by norm_num) (by norm_num)
  have hker_ψ' : (Hom.ofIsogeny ψ.dual).pointMap (T0 6 73 (by norm_num)) = 0 :=
    pointMap_dual_twoIsogeny_T0 (-3) (-16) (by norm_num) (by norm_num) not_isSquare_neg16
  let τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have hidx₁ : 2 ≤ (Hom.ofIsogeny ψ.dual).pointMapHom.range.index :=
    two_le_index_range_dual_of_not_isSquare (a := -3) (b := -16) (by norm_num) (by norm_num)
      not_isSquare_neg16 hdeg hker_ψ ({1, -1} : Finset ℤ) quartic_S2_73
  have hidx₂ : 2 ≤ (Hom.ofIsogeny ψ.dual.dual).pointMapHom.range.index :=
    two_le_index_range_dual_of_not_isSquare (a := 6) (b := 73) (by norm_num) (by norm_num)
      not_isSquare_73 hdeg' hker_ψ' ({1, 73} : Finset ℤ) quartic_S1_73
  have hbot₁ : ψ.dual.shafarevichTateGroupKer τ = ⊥ :=
    shafarevichTateGroupKer_dual_eq_bot (a := -3) (b := -16) (by norm_num) (by norm_num)
      hdeg hker_ψ τ ({1, -1} : Finset ℤ) quartic_S2_73 (by simpa using hidx₁)
  have hbot₂ : ψ.dual.dual.shafarevichTateGroupKer τ = ⊥ :=
    shafarevichTateGroupKer_dual_eq_bot (a := 6) (b := 73) (by norm_num) (by norm_num)
      hdeg' hker_ψ' τ ({1, 73} : Finset ℤ) quartic_S1_73 (by simpa using hidx₂)
  rw [AddSubgroup.eq_bot_iff_forall]
  intro c hc
  have hc2 : 2 • c = 0 := hc
  let c' : (twoTorsionCurveQ 6 73).shafarevichTateGroup τ :=
    ⟨c.1, ((twoTorsionCurveQ 6 73).sha_eq_shafarevichTateGroup τ) ▸ c.2⟩
  have key := eq_zero_of_two_nsmul_of_shafarevichTateGroupKer ψ.dual hdeg' τ hbot₁ hbot₂ c'
    (Subtype.ext (congrArg Subtype.val hc2))
  exact Subtype.ext (congrArg Subtype.val key)

/-- **`Ш(73a1)[2] = 0`**, unconditionally: transported from `E_{6, 73}` along `vc73a1_to_short`. -/
theorem sha_torsionBy_two_E73Q : AddSubgroup.torsionBy E73Q.sha 2 = ⊥ :=
  letI := isElliptic_twoTorsionCurveQ (a := 6) (b := 73) (by norm_num) (by norm_num)
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange vc73a1_to_short
    vc73a1_to_short_smul 2 sha_torsionBy_two_twoTorsionCurveQ_6_73

end TauTrack.Level73
