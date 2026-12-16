/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.X0233
import TauTrack.BSDLadder.PrimeLevelCurve
import TauTrack.HeegnerDenom.HondaUnit
import TauTrack.Manin.LevelN
import TauTrack.NeumannSetzer.Descent

/-!
# Eichler–Shimura and modularity for `233a1` (working model `[1, 3, 0, 4, 13]`)
-/

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2

noncomputable section

namespace TauTrack.Level233

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam TauTrack.HeegnerDenom TauTrack.Manin.LevelN
open TauTrack.NeumannSetzer

instance fact_prime_233 : Fact (Nat.Prime 233) := ⟨prime_233⟩

/-- Working minimal integral model `nsCurve1 (3) = [1, 3, 0, 4, 13]` for `233a1`. -/
abbrev curve233 : WeierstrassCurve ℤ := nsCurve1 (3)
abbrev E233Q : WeierstrassCurve ℚ := nsE1 (3)
theorem hN_ns_233 : (233 : ℤ) = (4 * (3) + 1) ^ 2 + 64 := by norm_num
theorem Δ_curve233 : curve233.Δ = -54289 := by simp [Δ, b₂, b₄, b₆, b₈]
instance isElliptic_E233Q : E233Q.IsElliptic := isElliptic_nsE1 (3)

theorem not_dvd_Δ_curve233 {p : ℕ} (hp : p.Prime) (hN : p ≠ 233) :
    ¬ (p : ℤ) ∣ curve233.Δ := by
  rw [Δ_curve233]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 2) hp prime_233 hN (by norm_num)

theorem isElliptic_curve233_map {p : ℕ} [hp : Fact p.Prime] (hN : p ≠ 233) :
    (curve233.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve233 hp.out hN

theorem curve233_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve233.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 + 3 * x ^ 2 + 4 * x + 13 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, eq_intCast]
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem frobeniusTrace_curve233 (p : ℕ) [Fact p.Prime] :
    (curve233.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve233_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast; ring

theorem card_curve233_p2 : Nat.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} = 1 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve233_p2 :
    (curve233.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve233, card_curve233_p2]; norm_num

theorem card_curve233_p3 : Nat.card {q : ZMod 3 × ZMod 3 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} = 5 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve233_p3 :
    (curve233.map (Int.castRingHom (ZMod 3))).frobeniusTrace = (-2) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve233, card_curve233_p3]; norm_num

theorem card_curve233_p5 : Nat.card {q : ZMod 5 × ZMod 5 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve233_p5 :
    (curve233.map (Int.castRingHom (ZMod 5))).frobeniusTrace = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve233, card_curve233_p5]; norm_num

theorem card_curve233_p7 : Nat.card {q : ZMod 7 × ZMod 7 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve233_p7 :
    (curve233.map (Int.castRingHom (ZMod 7))).frobeniusTrace = 4 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve233, card_curve233_p7]; norm_num

theorem card_curve233_p13 : Nat.card {q : ZMod 13 × ZMod 13 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve233_p13 :
    (curve233.map (Int.castRingHom (ZMod 13))).frobeniusTrace = 6 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve233, card_curve233_p13]; norm_num

theorem card_curve233_p19 : Nat.card {q : ZMod 19 × ZMod 19 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} = 23 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve233_p19 :
    (curve233.map (Int.castRingHom (ZMod 19))).frobeniusTrace = (-4) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve233, card_curve233_p19]; norm_num

theorem card_curve233_p29 : Nat.card {q : ZMod 29 × ZMod 29 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + 3 * q.1 ^ 2 + 4 * q.1 + 13} = 31 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

private theorem fact_prime_233_p29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩
attribute [local instance] fact_prime_233_p29

theorem frobeniusTrace_curve233_p29 :
    (curve233.map (Int.castRingHom (ZMod 29))).frobeniusTrace = (-2) := by
  rw [frobeniusTrace_curve233, card_curve233_p29]; norm_num

/-- **`a_233 = 1`**: split multiplicative node `(55, 89)` with slopes `92 ≠ 140` mod `233`. -/
theorem frobeniusTrace_curve233_level :
    (curve233.map (Int.castRingHom (ZMod 233))).frobeniusTrace = 1 := by
  refine frobeniusTrace_eq_one_of_split_node curve233 55 89 92 140 (by decide) fun x y ↦ ?_
  rw [curve233_equation_iff]
  have hN0 : (233 : ZMod 233) = 0 := by decide
  have hid : ((y - 89) - 92 * (x - 55)) * ((y - 89) - 140 * (x - 55)) - (x - 55) ^ 3 =
      (y ^ 2 + x * y) - (x ^ 3 + 3 * x ^ 2 + 4 * x + 13) := by
    calc ((y - 89) - 92 * (x - 55)) * ((y - 89) - 140 * (x - 55)) - (x - 55) ^ 3
        = (y ^ 2 + x * y) - (x ^ 3 + 3 * x ^ 2 + 4 * x + 13) +
            (233 : ZMod 233) * ((-1) * x * y + 56 * x ^ 2 + 54 * y + (-6031) * x + 163093) := by ring
      _ = (y ^ 2 + x * y) - (x ^ 3 + 3 * x ^ 2 + 4 * x + 13) := by rw [hN0, zero_mul, add_zero]
  constructor
  · intro h; linear_combination h + hid
  · intro h; linear_combination h - hid

theorem coeff_phi233_eq_newform (m : ℕ) :
    ((coeff m phi233 : ℤ) : ℂ) = 2 * ac newform233 m := by
  rw [ac, coe_newform233]
  exact coeff_phi233_eq m

/-- **Eichler–Shimura at every odd prime `p ≠ 233` with `p ∤ 162456840`**. -/
theorem frobeniusTrace_curve233_of_unit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : p ≠ 233)
    (hpc : ¬ (p : ℤ) ∣ 162456840) :
    ((curve233.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp233).coeff p := by
  have : (curve233.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve233_map hN
  obtain ⟨a, ha⟩ := even_R newform233 newform233_χ prime_233 hp.out
    (R := fun n ↦ coeff n phi233) coeff_phi233_eq_newform hN
  have ha' : coeff p phi233 = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 phi233 = 0 := by
    have := coeff_phi233_eq_newform 0; rw [ac_zero, mul_zero] at this; exact_mod_cast this
  have hφ_1 : coeff 1 phi233 = 2 := by
    have := coeff_phi233_eq_newform 1; rw [ac_one, mul_one] at this; exact_mod_cast this
  have hG0 : constantCoeff G233 = 162456840 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_G233_zero
  have hrel :
      4 * (F233 * Szpiro.Cartier.theta G233 - G233 * Szpiro.Cartier.theta F233) ^ 2 =
        phi233 ^ 2 * (F233 * (4 * G233 ^ 3 + C curve233.b₂ * G233 ^ 2 * F233 +
          C (2 * curve233.b₄) * G233 * F233 ^ 2 + C curve233.b₆ * F233 ^ 3)) := by
    have hb2 : curve233.b₂ = 13 := by norm_num [b₂]
    have hb4 : 2 * curve233.b₄ = 16 := by norm_num [b₄]
    have hb6 : curve233.b₆ = 52 := by norm_num [b₆]
    rw [hb2, hb4, hb6]; exact rel233
  have key := frobeniusTrace_eq_of_rel_unit hp2 curve233 hpc
    coeff_F233_zero coeff_F233_one coeff_F233_two hG0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul newform233 newform233_χ prime_233 hp.out
      (R := fun n ↦ coeff n phi233) coeff_phi233_eq_newform hN)
    (fun m hm ↦ R_prime_mul newform233 hp.out (R := fun n ↦ coeff n phi233)
      coeff_phi233_eq_newform hm)
  rw [key]
  have hc := coeff_phi233_eq p
  rw [ha'] at hc; push_cast at hc; linear_combination hc / 2

/-- **Eichler–Shimura at EVERY prime `p`**: `a_p(E) = a_p(f_233)`. -/
theorem traces233 (p : ℕ) [hp : Fact p.Prime] :
    ((curve233.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp233).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve233_p2, qExpansion_cusp233_coeff_eq 2 (by norm_num)]; norm_cast
  rcases eq_or_ne p 3 with rfl | hp3
  · rw [frobeniusTrace_curve233_p3, qExpansion_cusp233_coeff_eq 3 (by norm_num)]; norm_cast
  rcases eq_or_ne p 5 with rfl | hp5
  · rw [frobeniusTrace_curve233_p5, qExpansion_cusp233_coeff_eq 5 (by norm_num)]; norm_cast
  rcases eq_or_ne p 7 with rfl | hp7
  · rw [frobeniusTrace_curve233_p7, qExpansion_cusp233_coeff_eq 7 (by norm_num)]; norm_cast
  rcases eq_or_ne p 13 with rfl | hp13
  · rw [frobeniusTrace_curve233_p13, qExpansion_cusp233_coeff_eq 13 (by norm_num)]; norm_cast
  rcases eq_or_ne p 19 with rfl | hp19
  · rw [frobeniusTrace_curve233_p19, qExpansion_cusp233_coeff_eq 19 (by norm_num)]; norm_cast
  rcases eq_or_ne p 29 with rfl | hp29
  · rw [frobeniusTrace_curve233_p29, qExpansion_cusp233_coeff_eq 29 (by norm_num)]; norm_cast
  rcases eq_or_ne p 233 with rfl | hN
  · rw [frobeniusTrace_curve233_level, coeff_cusp233_level]; norm_cast
  refine frobeniusTrace_curve233_of_unit hp2 hN fun hdvd ↦ ?_
  have hdvdN : p ∣ 162456840 := Int.ofNat_dvd.mp hdvd
  have hfac : (162456840 : ℕ) = 2 ^ 3 * (3 ^ 4 * (5 ^ 1 * (7 ^ 1 * (13 ^ 1 * (19 ^ 1 * (29 ^ 1)))))) := by norm_num
  rw [hfac] at hdvdN
  rcases hp.out.dvd_mul.mp hdvdN with hq2 | hrem0
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq2))
  rcases hp.out.dvd_mul.mp hrem0 with hq3 | hrem1
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq3))
  rcases hp.out.dvd_mul.mp hrem1 with hq5 | hrem2
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq5))
  rcases hp.out.dvd_mul.mp hrem2 with hq7 | hrem3
  · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq7))
  rcases hp.out.dvd_mul.mp hrem3 with hq13 | hrem4
  · exact hp13 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq13))
  rcases hp.out.dvd_mul.mp hrem4 with hq19 | hrem5
  · exact hp19 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq19))
  exact hp29 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hrem5))

theorem Δ_curve233_dvd : ((233 : ℕ) : ℤ) ∣ curve233.Δ := by rw [Δ_curve233]; norm_num
theorem Δ_curve233_not_dvd : ¬ ((233 : ℕ) : ℤ) ^ 12 ∣ curve233.Δ := by rw [Δ_curve233]; norm_num

theorem LFunction_E233Q_level_pow (e : ℕ) : E233Q.LFunction (233 ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve233 233 Δ_curve233_dvd Δ_curve233_not_dvd e,
    frobeniusTrace_curve233_level, one_pow]

/-- **Modularity of `E233Q`**: `(E233Q.LFunction n : ℂ) = (qExpansion 1 cusp233).coeff n`. -/
theorem modularity_E233Q (n : ℕ) :
    (E233Q.LFunction n : ℂ) = (qExpansion 1 cusp233).coeff n := by
  rw [← coe_newform233]
  change (E233Q.LFunction n : ℂ) = ac newform233 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases hN : p = 233
    · subst hN
      rw [LFunction_E233Q_level_pow, coeff_level_pow newform233 newform233_χ prime_233 e,
        ac, coe_newform233, coeff_cusp233_level, one_pow]
      norm_cast
    · have hap : (E233Q.LFunction p : ℂ) = ac newform233 p := by
        rw [LFunction_baseChange_prime curve233 p (not_dvd_Δ_curve233 hp hN),
          ac, coe_newform233]
        exact traces233 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E233Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve233 p (not_dvd_Δ_curve233 hp hN) e,
          coeff_prime_pow_add_two newform233 newform233_χ prime_233 hp hN e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve233 p (not_dvd_Δ_curve233 hp hN)]
        push_cast; ring
  | zero => simp [ac_zero]
  | one => simp [E233Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E233Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform233 hab,
      ← iha, ← ihb]
    push_cast; ring

/-- Hecke eigenform relation for `cusp233` at every prime `ℓ`. -/
theorem heckeT_cusp233_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 233) 2 ℓ (res cusp233) =
      ((qExpansion 1 cusp233).coeff ℓ) • res cusp233 := by
  have hres : newform233.toCuspForm = res cusp233 := by
    ext τ; exact congrFun coe_newform233 τ
  have hT := newform233.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp233)).coeff ℓ = (qExpansion 1 cusp233).coeff ℓ := rfl
  rwa [hcoe] at hT

end TauTrack.Level233
