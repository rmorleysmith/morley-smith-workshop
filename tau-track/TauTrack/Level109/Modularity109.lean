/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level109.X0OneHundredNine
public import TauTrack.BSDLadder.PrimeLevelCurve

/-!
# Eichler–Shimura and modularity for `109a1 = [1, −1, 0, −8, −7]`

Proves that `E109Q : y² + xy = x³ − x² − 8x − 7` (`Δ = −109`, conductor `109`) is modular with
attached newform `cusp109` / `newform109`:

* `traces109`: **`a_p(E) = a_p(f₁₀₉)` at every prime `p`** (at `p = 2` and `p = 109` both are `1`;
  at odd `p ≠ 109` directly from `rel109` and `HondaParam.frobeniusTrace_eq_of_rel`, with no
  `X`-shift needed because `F₁₀₉ = 4q² + ⋯` and `G₁₀₉ = 4 − 4q + ⋯`).
* `modularity_E109Q`: **`(E109Q.LFunction n : ℂ) = (qExpansion 1 cusp109).coeff n`** for every `n`.
* `heckeT_cusp109_prime`: Hecke eigenform relation at every prime `ℓ ≠ 109`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2

noncomputable section

namespace TauTrack.Level109

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam

/-! ## The curve `109a1` -/

/-- The integral minimal Weierstrass model of `109a1`: `y² + xy = x³ − x² − 8x − 7`. -/
abbrev curve109a1 : WeierstrassCurve ℤ := ⟨1, -1, 0, -8, -7⟩

/-- `Δ(109a1) = −109`. -/
theorem Δ_curve109a1 : curve109a1.Δ = -109 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **`109a1` over `ℚ`**: `y² + xy = x³ − x² − 8x − 7`. -/
abbrev E109Q : WeierstrassCurve ℚ := curve109a1.baseChange ℚ

instance isElliptic_E109Q : E109Q.IsElliptic := by
  unfold E109Q
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve109a1]
  norm_num

theorem not_dvd_Δ_curve109a1 {p : ℕ} (hp : p.Prime) (h109 : p ≠ 109) :
    ¬ (p : ℤ) ∣ curve109a1.Δ := by
  rw [Δ_curve109a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp prime_109 h109 (by norm_num)

theorem isElliptic_curve109a1_map {p : ℕ} [hp : Fact p.Prime] (h109 : p ≠ 109) :
    (curve109a1.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve109a1 hp.out h109

theorem curve109a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve109a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 - x ^ 2 - 8 * x - 7 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `a_p(109a1) = p − #{(x, y) ∈ 𝔽_p² : y² + xy = x³ − x² − 8x − 7}`. -/
theorem frobeniusTrace_curve109a1 (p : ℕ) [Fact p.Prime] :
    (curve109a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 - 8 * q.1 - 7} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve109a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card_curve109a1_two : Nat.card
    {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 - 8 * q.1 - 7} = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

instance fact_prime_109 : Fact (Nat.Prime 109) := ⟨prime_109⟩

theorem card_curve109a1_level : Nat.card
    {q : ZMod 109 × ZMod 109 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 - 8 * q.1 - 7} = 108 := by
  have hfactor : ∀ x y : ZMod 109,
      (y ^ 2 + x * y = x ^ 3 - x ^ 2 - 8 * x - 7) ↔
        ((y - 24) - 13 * (x - 61)) * ((y - 24) + 14 * (x - 61)) = (x - 61) ^ 3 := by
    intro x y
    have hid : ((y - 24) - 13 * (x - 61)) * ((y - 24) + 14 * (x - 61)) - (x - 61) ^ 3 =
        (y ^ 2 + x * y) - (x ^ 3 - x ^ 2 - 8 * x - 7) := by
      have h1 : (109 : ZMod 109) = 0 := by decide
      calc ((y - 24) - 13 * (x - 61)) * ((y - 24) + 14 * (x - 61)) - (x - 61) ^ 3
          = (y ^ 2 + x * y) - (x ^ 3 - x ^ 2 - 8 * x - 7) +
              109 * (-y + 101 * x - 4112) := by ring
        _ = (y ^ 2 + x * y) - (x ^ 3 - x ^ 2 - 8 * x - 7) := by rw [h1, zero_mul, add_zero]
    constructor
    · intro h; linear_combination h + hid
    · intro h; linear_combination h - hid
  let e : {t : ZMod 109 // t ≠ 82} ≃
      {q : ZMod 109 × ZMod 109 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 - 8 * q.1 - 7} :=
    { toFun := fun ⟨t, _⟩ ↦
        ⟨(t * (t - 82) + 61, (t + 13) * (t * (t - 82)) + 24), by
          rw [hfactor]
          have h109 : (82 : ZMod 109) = -27 := by decide
          rw [h109]; ring⟩
      invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        ⟨if x = 61 then 0 else (y - 24) / (x - 61) - 13, by
          split_ifs with hx
          · decide
          · intro h82
            have hu : x - 61 ≠ 0 := sub_ne_zero.mpr hx
            have hfac := (hfactor x y).mp hxy
            have h1 : (y - 24) + 14 * (x - 61) = 0 := by
              have hdiv : (y - 24) / (x - 61) = -14 := by
                have h27 : (82 : ZMod 109) + 13 = -14 := by decide
                linear_combination h82 + h27
              have hmul := congrArg (· * (x - 61)) hdiv
              rw [div_mul_cancel₀ _ hu] at hmul
              linear_combination hmul
            rw [h1, mul_zero] at hfac
            exact hu (eq_zero_of_pow_eq_zero hfac.symm)⟩
      left_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext
        dsimp only
        by_cases h0 : t = 0
        · subst h0; simp
        · have hu : t * (t - 82) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr ht)
          have hne : t * (t - 82) + 61 ≠ 61 := by intro h; exact hu (by linear_combination h)
          rw [ite_eq_right hne, add_sub_cancel_right, add_sub_cancel_right, mul_div_cancel_right₀ _ hu]
          ring
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        apply Subtype.ext
        dsimp only
        by_cases hx : x = 61
        · subst hx
          have hfac := (hfactor 61 y).mp hxy
          simp only [sub_self, mul_zero, sub_zero, add_zero, zero_pow (by norm_num : 3 ≠ 0)] at hfac
          have hy : y = 24 := by
            have := mul_self_eq_zero.mp hfac
            linear_combination this
          subst hy; simp
        · rw [ite_eq_right hx]
          have hu : x - 61 ≠ 0 := sub_ne_zero.mpr hx
          have hfac := (hfactor x y).mp hxy
          have h82 : (82 : ZMod 109) = -27 := by decide
          have hprod : ((y - 24) / (x - 61) - 13) * (((y - 24) / (x - 61) - 13) - 82) = x - 61 := by
            rw [h82]
            field_simp [hu]
            linear_combination hfac
          ext
          · dsimp only; rw [hprod]; ring
          · dsimp only; rw [hprod, sub_add_cancel, div_mul_cancel₀ _ hu]; ring }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  have hc : Fintype.card {t : ZMod 109 // t ≠ 82} = Fintype.card (ZMod 109) - 1 := by
    simp
  rw [hc, ZMod.card]

/-- **`a₂(109a1) = 1`.** -/
theorem frobeniusTrace_curve109a1_two :
    (curve109a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve109a1, card_curve109a1_two]
  norm_num

/-- **`a₁₀₉(109a1) = 1`**: split multiplicative reduction at 109. -/
theorem frobeniusTrace_curve109a1_level :
    (curve109a1.map (Int.castRingHom (ZMod 109))).frobeniusTrace = 1 := by
  rw [frobeniusTrace_curve109a1, card_curve109a1_level]
  norm_num

/-! ## Eichler–Shimura at every prime -/

theorem coeff_phi109_eq_newform (m : ℕ) :
    ((coeff m phi109 : ℤ) : ℂ) = 2 * ac newform109 m := by
  rw [ac, coe_newform109]
  exact coeff_phi109_eq m

/-- **Eichler–Shimura for `109a1` at an odd prime `p ≠ 109`.** -/
theorem frobeniusTrace_curve109a1_of_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h109 : p ≠ 109) :
    ((curve109a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp109).coeff p := by
  have : (curve109a1.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve109a1_map h109
  obtain ⟨a, ha⟩ := even_R newform109 newform109_χ prime_109 hp.out
    (R := fun n ↦ coeff n phi109) coeff_phi109_eq_newform h109
  have ha' : coeff p phi109 = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 phi109 = 0 := by
    have := coeff_phi109_eq_newform 0
    rw [ac_zero, mul_zero] at this
    exact_mod_cast this
  have hφ_1 : coeff 1 phi109 = 2 := by
    have := coeff_phi109_eq_newform 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have hG0 : constantCoeff G109 = 4 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_G109_zero
  have hrel :
      4 * (F109 * Szpiro.Cartier.theta G109 - G109 * Szpiro.Cartier.theta F109) ^ 2 =
        phi109 ^ 2 * (F109 * (4 * G109 ^ 3 + C curve109a1.b₂ * G109 ^ 2 * F109 +
          C (2 * curve109a1.b₄) * G109 * F109 ^ 2 + C curve109a1.b₆ * F109 ^ 3)) := by
    have hb2 : curve109a1.b₂ = -3 := by norm_num [b₂]
    have hb4 : 2 * curve109a1.b₄ = -32 := by norm_num [b₄]
    have hb6 : curve109a1.b₆ = -28 := by norm_num [b₆]
    rw [hb2, hb4, hb6]
    exact rel109
  have key := frobeniusTrace_eq_of_rel hp2 curve109a1 coeff_F109_zero coeff_F109_one coeff_F109_two
    hG0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul newform109 newform109_χ prime_109 hp.out
      (R := fun n ↦ coeff n phi109) coeff_phi109_eq_newform h109)
    (fun m hm ↦ R_prime_mul newform109 hp.out (R := fun n ↦ coeff n phi109)
      coeff_phi109_eq_newform hm)
  rw [key]
  have hc := coeff_phi109_eq p
  rw [ha'] at hc
  push_cast at hc
  linear_combination hc / 2

/-- **The Eichler–Shimura relation for `109a1`**: `a_p(E) = a_p(f₁₀₉)` at every prime `p`. -/
theorem traces109 (p : ℕ) [Fact p.Prime] :
    ((curve109a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp109).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve109a1_two, qExpansion_cusp109_coeff_eq 2 (by norm_num)]
    norm_cast
  rcases eq_or_ne p 109 with rfl | h109
  · rw [frobeniusTrace_curve109a1_level, coeff_cusp109_level]
    norm_cast
  · exact frobeniusTrace_curve109a1_of_odd hp2 h109

/-! ## Modularity, Hecke eigenform relation, and `L`-function -/

theorem Δ_curve109a1_dvd : ((109 : ℕ) : ℤ) ∣ curve109a1.Δ := by
  rw [Δ_curve109a1]; norm_num

theorem Δ_curve109a1_not_dvd : ¬ ((109 : ℕ) : ℤ) ^ 12 ∣ curve109a1.Δ := by
  rw [Δ_curve109a1]; norm_num

/-- `a(109ᵉ) = 1` for `109a1`. -/
theorem LFunction_E109Q_level_pow (e : ℕ) : E109Q.LFunction (109 ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve109a1 109 Δ_curve109a1_dvd Δ_curve109a1_not_dvd e,
    frobeniusTrace_curve109a1_level, one_pow]

/-- **Modularity of `109a1`**: `(E109Q.LFunction n : ℂ) = (qExpansion 1 cusp109).coeff n` for all `n`. -/
theorem modularity_E109Q (n : ℕ) :
    (E109Q.LFunction n : ℂ) = (qExpansion 1 cusp109).coeff n := by
  rw [← coe_newform109]
  change (E109Q.LFunction n : ℂ) = ac newform109 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases h109 : p = 109
    · subst h109
      rw [LFunction_E109Q_level_pow, coeff_level_pow newform109 newform109_χ prime_109 e,
        ac, coe_newform109, coeff_cusp109_level, one_pow]
      norm_cast
    · have hap : (E109Q.LFunction p : ℂ) = ac newform109 p := by
        rw [LFunction_baseChange_prime curve109a1 p (not_dvd_Δ_curve109a1 hp h109),
          ac, coe_newform109]
        exact traces109 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E109Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve109a1 p (not_dvd_Δ_curve109a1 hp h109) e,
          coeff_prime_pow_add_two newform109 newform109_χ prime_109 hp h109 e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve109a1 p (not_dvd_Δ_curve109a1 hp h109)]
        push_cast
        ring
  | zero => simp [ac_zero]
  | one => simp [E109Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E109Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform109 hab,
      ← iha, ← ihb]
    push_cast
    ring

end TauTrack.Level109
