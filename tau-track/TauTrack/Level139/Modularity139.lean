/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.X0139
import TauTrack.BSDLadder.PrimeLevelCurve
import TauTrack.HeegnerDenom.HondaUnit
import TauTrack.Manin.LevelN

/-!
# Eichler–Shimura and modularity for `139a1` (working model `[1, 1, 0, -3, -4]`)
-/

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2

noncomputable section

namespace TauTrack.Level139

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam TauTrack.HeegnerDenom TauTrack.Manin.LevelN

instance fact_prime_139 : Fact (Nat.Prime 139) := ⟨prime_139⟩

/-- Integral minimal model of `139a1`: `[1, 1, 0, -3, -4]`. -/
abbrev curve139 : WeierstrassCurve ℤ := ⟨1, 1, 0, -3, -4⟩
theorem Δ_curve139 : curve139.Δ = -139 := by simp [Δ, b₂, b₄, b₆, b₈]
abbrev E139Q : WeierstrassCurve ℚ := curve139.baseChange ℚ
instance isElliptic_E139Q : E139Q.IsElliptic := by
  unfold E139Q; rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve139]; norm_num

theorem not_dvd_Δ_curve139 {p : ℕ} (hp : p.Prime) (hN : p ≠ 139) :
    ¬ (p : ℤ) ∣ curve139.Δ := by
  rw [Δ_curve139]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp prime_139 hN (by norm_num)

theorem isElliptic_curve139_map {p : ℕ} [hp : Fact p.Prime] (hN : p ≠ 139) :
    (curve139.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve139 hp.out hN

theorem curve139_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve139.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 + x ^ 2 - 3 * x - 4 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, eq_intCast]
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem frobeniusTrace_curve139 (p : ℕ) [Fact p.Prime] :
    (curve139.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 - 3 * q.1 - 4} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve139_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast; ring

theorem card_curve139_p2 : Nat.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 - 3 * q.1 - 4} = 1 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve139_p2 :
    (curve139.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve139, card_curve139_p2]; norm_num

/-- **`a_139 = 1`**: split multiplicative node `(47, 46)` with slopes `20 ≠ 118` mod `139`. -/
theorem frobeniusTrace_curve139_level :
    (curve139.map (Int.castRingHom (ZMod 139))).frobeniusTrace = 1 := by
  refine frobeniusTrace_eq_one_of_split_node curve139 47 46 20 118 (by decide) fun x y ↦ ?_
  rw [curve139_equation_iff]
  have hN0 : (139 : ZMod 139) = 0 := by decide
  have hid : ((y - 46) - 20 * (x - 47)) * ((y - 46) - 118 * (x - 47)) - (x - 47) ^ 3 =
      (y ^ 2 + x * y) - (x ^ 3 + x ^ 2 - 3 * x - 4) := by
    calc ((y - 46) - 20 * (x - 47)) * ((y - 46) - 118 * (x - 47)) - (x - 47) ^ 3
        = (y ^ 2 + x * y) - (x ^ 3 + x ^ 2 - 3 * x - 4) +
            (139 : ZMod 139) * ((-1) * x * y + 18 * x ^ 2 + 46 * y + (-1598) * x + 36121) := by ring
      _ = (y ^ 2 + x * y) - (x ^ 3 + x ^ 2 - 3 * x - 4) := by rw [hN0, zero_mul, add_zero]
  constructor
  · intro h; linear_combination h + hid
  · intro h; linear_combination h - hid

theorem coeff_phi139_eq_newform (m : ℕ) :
    ((coeff m phi139 : ℤ) : ℂ) = 2 * ac newform139 m := by
  rw [ac, coe_newform139]
  exact coeff_phi139_eq m

/-- **Eichler–Shimura at every odd prime `p ≠ 139` with `p ∤ 4`**. -/
theorem frobeniusTrace_curve139_of_unit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : p ≠ 139)
    (hpc : ¬ (p : ℤ) ∣ 4) :
    ((curve139.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp139).coeff p := by
  have : (curve139.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve139_map hN
  obtain ⟨a, ha⟩ := even_R newform139 newform139_χ prime_139 hp.out
    (R := fun n ↦ coeff n phi139) coeff_phi139_eq_newform hN
  have ha' : coeff p phi139 = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 phi139 = 0 := by
    have := coeff_phi139_eq_newform 0; rw [ac_zero, mul_zero] at this; exact_mod_cast this
  have hφ_1 : coeff 1 phi139 = 2 := by
    have := coeff_phi139_eq_newform 1; rw [ac_one, mul_one] at this; exact_mod_cast this
  have hG0 : constantCoeff G139 = 4 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_G139_zero
  have hrel :
      4 * (F139 * Szpiro.Cartier.theta G139 - G139 * Szpiro.Cartier.theta F139) ^ 2 =
        phi139 ^ 2 * (F139 * (4 * G139 ^ 3 + C curve139.b₂ * G139 ^ 2 * F139 +
          C (2 * curve139.b₄) * G139 * F139 ^ 2 + C curve139.b₆ * F139 ^ 3)) := by
    have hb2 : curve139.b₂ = 5 := by norm_num [b₂]
    have hb4 : 2 * curve139.b₄ = (-12) := by norm_num [b₄]
    have hb6 : curve139.b₆ = (-16) := by norm_num [b₆]
    rw [hb2, hb4, hb6]; exact rel139
  have key := frobeniusTrace_eq_of_rel_unit hp2 curve139 hpc
    coeff_F139_zero coeff_F139_one coeff_F139_two hG0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul newform139 newform139_χ prime_139 hp.out
      (R := fun n ↦ coeff n phi139) coeff_phi139_eq_newform hN)
    (fun m hm ↦ R_prime_mul newform139 hp.out (R := fun n ↦ coeff n phi139)
      coeff_phi139_eq_newform hm)
  rw [key]
  have hc := coeff_phi139_eq p
  rw [ha'] at hc; push_cast at hc; linear_combination hc / 2

/-- **Eichler–Shimura at EVERY prime `p`**: `a_p(E) = a_p(f_139)`. -/
theorem traces139 (p : ℕ) [hp : Fact p.Prime] :
    ((curve139.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp139).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve139_p2, qExpansion_cusp139_coeff_eq 2 (by norm_num)]; norm_cast
  rcases eq_or_ne p 139 with rfl | hN
  · rw [frobeniusTrace_curve139_level, coeff_cusp139_level]; norm_cast
  refine frobeniusTrace_curve139_of_unit hp2 hN fun hdvd ↦ ?_
  have hdvdN : p ∣ 4 := Int.ofNat_dvd.mp hdvd
  have hfac : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [hfac] at hdvdN
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hdvdN))

theorem Δ_curve139_dvd : ((139 : ℕ) : ℤ) ∣ curve139.Δ := by rw [Δ_curve139]; norm_num
theorem Δ_curve139_not_dvd : ¬ ((139 : ℕ) : ℤ) ^ 12 ∣ curve139.Δ := by rw [Δ_curve139]; norm_num

theorem LFunction_E139Q_level_pow (e : ℕ) : E139Q.LFunction (139 ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve139 139 Δ_curve139_dvd Δ_curve139_not_dvd e,
    frobeniusTrace_curve139_level, one_pow]

/-- **Modularity of `E139Q`**: `(E139Q.LFunction n : ℂ) = (qExpansion 1 cusp139).coeff n`. -/
theorem modularity_E139Q (n : ℕ) :
    (E139Q.LFunction n : ℂ) = (qExpansion 1 cusp139).coeff n := by
  rw [← coe_newform139]
  change (E139Q.LFunction n : ℂ) = ac newform139 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases hN : p = 139
    · subst hN
      rw [LFunction_E139Q_level_pow, coeff_level_pow newform139 newform139_χ prime_139 e,
        ac, coe_newform139, coeff_cusp139_level, one_pow]
      norm_cast
    · have hap : (E139Q.LFunction p : ℂ) = ac newform139 p := by
        rw [LFunction_baseChange_prime curve139 p (not_dvd_Δ_curve139 hp hN),
          ac, coe_newform139]
        exact traces139 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E139Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve139 p (not_dvd_Δ_curve139 hp hN) e,
          coeff_prime_pow_add_two newform139 newform139_χ prime_139 hp hN e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve139 p (not_dvd_Δ_curve139 hp hN)]
        push_cast; ring
  | zero => simp [ac_zero]
  | one => simp [E139Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E139Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform139 hab,
      ← iha, ← ihb]
    push_cast; ring

/-- Hecke eigenform relation for `cusp139` at every prime `ℓ`. -/
theorem heckeT_cusp139_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 139) 2 ℓ (res cusp139) =
      ((qExpansion 1 cusp139).coeff ℓ) • res cusp139 := by
  have hres : newform139.toCuspForm = res cusp139 := by
    ext τ; exact congrFun coe_newform139 τ
  have hT := newform139.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp139)).coeff ℓ = (qExpansion 1 cusp139).coeff ℓ := rfl
  rwa [hcoe] at hT

end TauTrack.Level139
