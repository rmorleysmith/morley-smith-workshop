/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.X0179
import TauTrack.BSDLadder.PrimeLevelCurve
import TauTrack.HeegnerDenom.HondaUnit
import TauTrack.Manin.LevelN

/-!
# Eichler–Shimura and modularity for `179a1` (working model `[0, 0, 1, -1, -1]`)
-/

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2

noncomputable section

namespace TauTrack.Level179

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam TauTrack.HeegnerDenom TauTrack.Manin.LevelN

instance fact_prime_179 : Fact (Nat.Prime 179) := ⟨prime_179⟩

/-- Integral minimal model of `179a1`: `[0, 0, 1, -1, -1]`. -/
abbrev curve179 : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, -1⟩
theorem Δ_curve179 : curve179.Δ = -179 := by simp [Δ, b₂, b₄, b₆, b₈]
abbrev E179Q : WeierstrassCurve ℚ := curve179.baseChange ℚ
instance isElliptic_E179Q : E179Q.IsElliptic := by
  unfold E179Q; rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve179]; norm_num

theorem not_dvd_Δ_curve179 {p : ℕ} (hp : p.Prime) (hN : p ≠ 179) :
    ¬ (p : ℤ) ∣ curve179.Δ := by
  rw [Δ_curve179]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp prime_179 hN (by norm_num)

theorem isElliptic_curve179_map {p : ℕ} [hp : Fact p.Prime] (hN : p ≠ 179) :
    (curve179.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve179 hp.out hN

theorem curve179_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve179.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 - x - 1 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, eq_intCast]
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem frobeniusTrace_curve179 (p : ℕ) [Fact p.Prime] :
    (curve179.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1 - 1} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve179_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast; ring

theorem card_curve179_p2 : Nat.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1 - 1} = 0 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve179_p2 :
    (curve179.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve179, card_curve179_p2]; norm_num

/-- **`a_179 = 1`**: split multiplicative node `(66, 89)` with slopes `52 ≠ 127` mod `179`. -/
theorem frobeniusTrace_curve179_level :
    (curve179.map (Int.castRingHom (ZMod 179))).frobeniusTrace = 1 := by
  refine frobeniusTrace_eq_one_of_split_node curve179 66 89 52 127 (by decide) fun x y ↦ ?_
  rw [curve179_equation_iff]
  have hN0 : (179 : ZMod 179) = 0 := by decide
  have hid : ((y - 89) - 52 * (x - 66)) * ((y - 89) - 127 * (x - 66)) - (x - 66) ^ 3 =
      (y ^ 2 + y) - (x ^ 3 - x - 1) := by
    calc ((y - 89) - 52 * (x - 66)) * ((y - 89) - 127 * (x - 66)) - (x - 66) ^ 3
        = (y ^ 2 + y) - (x ^ 3 - x - 1) +
            (179 : ZMod 179) * ((-1) * x * y + 38 * x ^ 2 + 65 * y + (-4854) * x + 156486) := by ring
      _ = (y ^ 2 + y) - (x ^ 3 - x - 1) := by rw [hN0, zero_mul, add_zero]
  constructor
  · intro h; linear_combination h + hid
  · intro h; linear_combination h - hid

theorem coeff_phi179_eq_newform (m : ℕ) :
    ((coeff m phi179 : ℤ) : ℂ) = 2 * ac newform179 m := by
  rw [ac, coe_newform179]
  exact coeff_phi179_eq m

/-- **Eichler–Shimura at every odd prime `p ≠ 179` with `p ∤ 4`**. -/
theorem frobeniusTrace_curve179_of_unit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : p ≠ 179)
    (hpc : ¬ (p : ℤ) ∣ 4) :
    ((curve179.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp179).coeff p := by
  have : (curve179.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve179_map hN
  obtain ⟨a, ha⟩ := even_R newform179 newform179_χ prime_179 hp.out
    (R := fun n ↦ coeff n phi179) coeff_phi179_eq_newform hN
  have ha' : coeff p phi179 = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 phi179 = 0 := by
    have := coeff_phi179_eq_newform 0; rw [ac_zero, mul_zero] at this; exact_mod_cast this
  have hφ_1 : coeff 1 phi179 = 2 := by
    have := coeff_phi179_eq_newform 1; rw [ac_one, mul_one] at this; exact_mod_cast this
  have hG0 : constantCoeff G179 = 4 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_G179_zero
  have hrel :
      4 * (F179 * Szpiro.Cartier.theta G179 - G179 * Szpiro.Cartier.theta F179) ^ 2 =
        phi179 ^ 2 * (F179 * (4 * G179 ^ 3 + C curve179.b₂ * G179 ^ 2 * F179 +
          C (2 * curve179.b₄) * G179 * F179 ^ 2 + C curve179.b₆ * F179 ^ 3)) := by
    have hb2 : curve179.b₂ = 0 := by norm_num [b₂]
    have hb4 : 2 * curve179.b₄ = (-4) := by norm_num [b₄]
    have hb6 : curve179.b₆ = (-3) := by norm_num [b₆]
    rw [hb2, hb4, hb6]; exact rel179
  have key := frobeniusTrace_eq_of_rel_unit hp2 curve179 hpc
    coeff_F179_zero coeff_F179_one coeff_F179_two hG0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul newform179 newform179_χ prime_179 hp.out
      (R := fun n ↦ coeff n phi179) coeff_phi179_eq_newform hN)
    (fun m hm ↦ R_prime_mul newform179 hp.out (R := fun n ↦ coeff n phi179)
      coeff_phi179_eq_newform hm)
  rw [key]
  have hc := coeff_phi179_eq p
  rw [ha'] at hc; push_cast at hc; linear_combination hc / 2

/-- **Eichler–Shimura at EVERY prime `p`**: `a_p(E) = a_p(f_179)`. -/
theorem traces179 (p : ℕ) [hp : Fact p.Prime] :
    ((curve179.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp179).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve179_p2, qExpansion_cusp179_coeff_eq 2 (by norm_num)]; norm_cast
  rcases eq_or_ne p 179 with rfl | hN
  · rw [frobeniusTrace_curve179_level, coeff_cusp179_level]; norm_cast
  refine frobeniusTrace_curve179_of_unit hp2 hN fun hdvd ↦ ?_
  have hdvdN : p ∣ 4 := Int.ofNat_dvd.mp hdvd
  have hfac : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [hfac] at hdvdN
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hdvdN))

theorem Δ_curve179_dvd : ((179 : ℕ) : ℤ) ∣ curve179.Δ := by rw [Δ_curve179]; norm_num
theorem Δ_curve179_not_dvd : ¬ ((179 : ℕ) : ℤ) ^ 12 ∣ curve179.Δ := by rw [Δ_curve179]; norm_num

theorem LFunction_E179Q_level_pow (e : ℕ) : E179Q.LFunction (179 ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve179 179 Δ_curve179_dvd Δ_curve179_not_dvd e,
    frobeniusTrace_curve179_level, one_pow]

/-- **Modularity of `E179Q`**: `(E179Q.LFunction n : ℂ) = (qExpansion 1 cusp179).coeff n`. -/
theorem modularity_E179Q (n : ℕ) :
    (E179Q.LFunction n : ℂ) = (qExpansion 1 cusp179).coeff n := by
  rw [← coe_newform179]
  change (E179Q.LFunction n : ℂ) = ac newform179 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases hN : p = 179
    · subst hN
      rw [LFunction_E179Q_level_pow, coeff_level_pow newform179 newform179_χ prime_179 e,
        ac, coe_newform179, coeff_cusp179_level, one_pow]
      norm_cast
    · have hap : (E179Q.LFunction p : ℂ) = ac newform179 p := by
        rw [LFunction_baseChange_prime curve179 p (not_dvd_Δ_curve179 hp hN),
          ac, coe_newform179]
        exact traces179 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E179Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve179 p (not_dvd_Δ_curve179 hp hN) e,
          coeff_prime_pow_add_two newform179 newform179_χ prime_179 hp hN e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve179 p (not_dvd_Δ_curve179 hp hN)]
        push_cast; ring
  | zero => simp [ac_zero]
  | one => simp [E179Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E179Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform179 hab,
      ← iha, ← ihb]
    push_cast; ring

/-- Hecke eigenform relation for `cusp179` at every prime `ℓ`. -/
theorem heckeT_cusp179_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 179) 2 ℓ (res cusp179) =
      ((qExpansion 1 cusp179).coeff ℓ) • res cusp179 := by
  have hres : newform179.toCuspForm = res cusp179 := by
    ext τ; exact congrFun coe_newform179 τ
  have hT := newform179.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp179)).coeff ℓ = (qExpansion 1 cusp179).coeff ℓ := rfl
  rwa [hcoe] at hT

end TauTrack.Level179
