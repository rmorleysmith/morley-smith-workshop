/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.X089
public import TauTrack.BSDLadder.PrimeLevelCurve
public import TauTrack.HeegnerDenom.HondaUnit
public import TauTrack.Manin.LevelN
public import TauTrack.NeumannSetzer.Descent

/-!
# Eichler–Shimura and modularity for `89b1` (working model `[1, 1, 0, 4, 5]`)
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2

noncomputable section

namespace TauTrack.Level89

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam TauTrack.HeegnerDenom TauTrack.Manin.LevelN
open TauTrack.NeumannSetzer

instance fact_prime_89 : Fact (Nat.Prime 89) := ⟨prime_89⟩

/-- Working minimal integral model `nsCurve1 (1) = [1, 1, 0, 4, 5]` for `89b1`. -/
abbrev curve89 : WeierstrassCurve ℤ := nsCurve1 (1)
abbrev E89Q : WeierstrassCurve ℚ := nsE1 (1)
theorem hN_ns_89 : (89 : ℤ) = (4 * (1) + 1) ^ 2 + 64 := by norm_num
theorem Δ_curve89 : curve89.Δ = -7921 := by simp [Δ, b₂, b₄, b₆, b₈]
instance isElliptic_E89Q : E89Q.IsElliptic := isElliptic_nsE1 (1)

theorem not_dvd_Δ_curve89 {p : ℕ} (hp : p.Prime) (hN : p ≠ 89) :
    ¬ (p : ℤ) ∣ curve89.Δ := by
  rw [Δ_curve89]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 2) hp prime_89 hN (by norm_num)

theorem isElliptic_curve89_map {p : ℕ} [hp : Fact p.Prime] (hN : p ≠ 89) :
    (curve89.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve89 hp.out hN

theorem curve89_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve89.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 + x ^ 2 + 4 * x + 5 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, eq_intCast]
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem frobeniusTrace_curve89 (p : ℕ) [Fact p.Prime] :
    (curve89.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 + 4 * q.1 + 5} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve89_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast; ring

theorem card_curve89_p2 : Nat.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 + 4 * q.1 + 5} = 1 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve89_p2 :
    (curve89.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve89, card_curve89_p2]; norm_num

theorem card_curve89_p3 : Nat.card {q : ZMod 3 × ZMod 3 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 + 4 * q.1 + 5} = 1 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve89_p3 :
    (curve89.map (Int.castRingHom (ZMod 3))).frobeniusTrace = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve89, card_curve89_p3]; norm_num

theorem card_curve89_p5 : Nat.card {q : ZMod 5 × ZMod 5 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 + 4 * q.1 + 5} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve89_p5 :
    (curve89.map (Int.castRingHom (ZMod 5))).frobeniusTrace = (-2) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve89, card_curve89_p5]; norm_num

theorem card_curve89_p11 : Nat.card {q : ZMod 11 × ZMod 11 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 + 4 * q.1 + 5} = 15 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve89_p11 :
    (curve89.map (Int.castRingHom (ZMod 11))).frobeniusTrace = (-4) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve89, card_curve89_p11]; norm_num

theorem card_curve89_p13 : Nat.card {q : ZMod 13 × ZMod 13 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 + q.1 ^ 2 + 4 * q.1 + 5} = 11 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve89_p13 :
    (curve89.map (Int.castRingHom (ZMod 13))).frobeniusTrace = 2 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve89, card_curve89_p13]; norm_num

/-- **`a_89 = 1`**: split multiplicative node `(21, 34)` with slopes `20 ≠ 68` mod `89`. -/
theorem frobeniusTrace_curve89_level :
    (curve89.map (Int.castRingHom (ZMod 89))).frobeniusTrace = 1 := by
  refine frobeniusTrace_eq_one_of_split_node curve89 21 34 20 68 (by decide) fun x y ↦ ?_
  rw [curve89_equation_iff]
  have hN0 : (89 : ZMod 89) = 0 := by decide
  have hid : ((y - 34) - 20 * (x - 21)) * ((y - 34) - 68 * (x - 21)) - (x - 21) ^ 3 =
      (y ^ 2 + x * y) - (x ^ 3 + x ^ 2 + 4 * x + 5) := by
    calc ((y - 34) - 20 * (x - 21)) * ((y - 34) - 68 * (x - 21)) - (x - 21) ^ 3
        = (y ^ 2 + x * y) - (x ^ 3 + x ^ 2 + 4 * x + 5) +
            (89 : ZMod 89) * ((-1) * x * y + 16 * x ^ 2 + 20 * y + (-623) * x + 6150) := by ring
      _ = (y ^ 2 + x * y) - (x ^ 3 + x ^ 2 + 4 * x + 5) := by rw [hN0, zero_mul, add_zero]
  constructor
  · intro h; linear_combination h + hid
  · intro h; linear_combination h - hid

theorem coeff_phi89_eq_newform (m : ℕ) :
    ((coeff m phi89 : ℤ) : ℂ) = 2 * ac newform89 m := by
  rw [ac, coe_newform89]
  exact coeff_phi89_eq m

/-- **Eichler–Shimura at every odd prime `p ≠ 89` with `p ∤ 154440`**. -/
theorem frobeniusTrace_curve89_of_unit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : p ≠ 89)
    (hpc : ¬ (p : ℤ) ∣ 154440) :
    ((curve89.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp89).coeff p := by
  have : (curve89.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve89_map hN
  obtain ⟨a, ha⟩ := even_R newform89 newform89_χ prime_89 hp.out
    (R := fun n ↦ coeff n phi89) coeff_phi89_eq_newform hN
  have ha' : coeff p phi89 = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 phi89 = 0 := by
    have := coeff_phi89_eq_newform 0; rw [ac_zero, mul_zero] at this; exact_mod_cast this
  have hφ_1 : coeff 1 phi89 = 2 := by
    have := coeff_phi89_eq_newform 1; rw [ac_one, mul_one] at this; exact_mod_cast this
  have hG0 : constantCoeff G89 = 154440 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_G89_zero
  have hrel :
      4 * (F89 * Szpiro.Cartier.theta G89 - G89 * Szpiro.Cartier.theta F89) ^ 2 =
        phi89 ^ 2 * (F89 * (4 * G89 ^ 3 + C curve89.b₂ * G89 ^ 2 * F89 +
          C (2 * curve89.b₄) * G89 * F89 ^ 2 + C curve89.b₆ * F89 ^ 3)) := by
    have hb2 : curve89.b₂ = 5 := by norm_num [b₂]
    have hb4 : 2 * curve89.b₄ = 16 := by norm_num [b₄]
    have hb6 : curve89.b₆ = 20 := by norm_num [b₆]
    rw [hb2, hb4, hb6]; exact rel89
  have key := frobeniusTrace_eq_of_rel_unit hp2 curve89 hpc
    coeff_F89_zero coeff_F89_one coeff_F89_two hG0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul newform89 newform89_χ prime_89 hp.out
      (R := fun n ↦ coeff n phi89) coeff_phi89_eq_newform hN)
    (fun m hm ↦ R_prime_mul newform89 hp.out (R := fun n ↦ coeff n phi89)
      coeff_phi89_eq_newform hm)
  rw [key]
  have hc := coeff_phi89_eq p
  rw [ha'] at hc; push_cast at hc; linear_combination hc / 2

/-- **Eichler–Shimura at EVERY prime `p`**: `a_p(E) = a_p(f_89)`. -/
theorem traces89 (p : ℕ) [hp : Fact p.Prime] :
    ((curve89.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp89).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve89_p2, qExpansion_cusp89_coeff_eq 2 (by norm_num)]; norm_cast
  rcases eq_or_ne p 3 with rfl | hp3
  · rw [frobeniusTrace_curve89_p3, qExpansion_cusp89_coeff_eq 3 (by norm_num)]; norm_cast
  rcases eq_or_ne p 5 with rfl | hp5
  · rw [frobeniusTrace_curve89_p5, qExpansion_cusp89_coeff_eq 5 (by norm_num)]; norm_cast
  rcases eq_or_ne p 11 with rfl | hp11
  · rw [frobeniusTrace_curve89_p11, qExpansion_cusp89_coeff_eq 11 (by norm_num)]; norm_cast
  rcases eq_or_ne p 13 with rfl | hp13
  · rw [frobeniusTrace_curve89_p13, qExpansion_cusp89_coeff_eq 13 (by norm_num)]; norm_cast
  rcases eq_or_ne p 89 with rfl | hN
  · rw [frobeniusTrace_curve89_level, coeff_cusp89_level]; norm_cast
  refine frobeniusTrace_curve89_of_unit hp2 hN fun hdvd ↦ ?_
  have hdvdN : p ∣ 154440 := Int.ofNat_dvd.mp hdvd
  have hfac : (154440 : ℕ) = 2 ^ 3 * (3 ^ 3 * (5 ^ 1 * (11 ^ 1 * (13 ^ 1)))) := by norm_num
  rw [hfac] at hdvdN
  rcases hp.out.dvd_mul.mp hdvdN with hq2 | hrem0
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq2))
  rcases hp.out.dvd_mul.mp hrem0 with hq3 | hrem1
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq3))
  rcases hp.out.dvd_mul.mp hrem1 with hq5 | hrem2
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq5))
  rcases hp.out.dvd_mul.mp hrem2 with hq11 | hrem3
  · exact hp11 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq11))
  exact hp13 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hrem3))

theorem Δ_curve89_dvd : ((89 : ℕ) : ℤ) ∣ curve89.Δ := by rw [Δ_curve89]; norm_num
theorem Δ_curve89_not_dvd : ¬ ((89 : ℕ) : ℤ) ^ 12 ∣ curve89.Δ := by rw [Δ_curve89]; norm_num

theorem LFunction_E89Q_level_pow (e : ℕ) : E89Q.LFunction (89 ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve89 89 Δ_curve89_dvd Δ_curve89_not_dvd e,
    frobeniusTrace_curve89_level, one_pow]

/-- **Modularity of `E89Q`**: `(E89Q.LFunction n : ℂ) = (qExpansion 1 cusp89).coeff n`. -/
theorem modularity_E89Q (n : ℕ) :
    (E89Q.LFunction n : ℂ) = (qExpansion 1 cusp89).coeff n := by
  rw [← coe_newform89]
  change (E89Q.LFunction n : ℂ) = ac newform89 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases hN : p = 89
    · subst hN
      rw [LFunction_E89Q_level_pow, coeff_level_pow newform89 newform89_χ prime_89 e,
        ac, coe_newform89, coeff_cusp89_level, one_pow]
      norm_cast
    · have hap : (E89Q.LFunction p : ℂ) = ac newform89 p := by
        rw [LFunction_baseChange_prime curve89 p (not_dvd_Δ_curve89 hp hN),
          ac, coe_newform89]
        exact traces89 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E89Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve89 p (not_dvd_Δ_curve89 hp hN) e,
          coeff_prime_pow_add_two newform89 newform89_χ prime_89 hp hN e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve89 p (not_dvd_Δ_curve89 hp hN)]
        push_cast; ring
  | zero => simp [ac_zero]
  | one => simp [E89Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E89Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform89 hab,
      ← iha, ← ihb]
    push_cast; ring

/-- Hecke eigenform relation for `cusp89` at every prime `ℓ`. -/
theorem heckeT_cusp89_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 89) 2 ℓ (res cusp89) =
      ((qExpansion 1 cusp89).coeff ℓ) • res cusp89 := by
  have hres : newform89.toCuspForm = res cusp89 := by
    ext τ; exact congrFun coe_newform89 τ
  have hT := newform89.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp89)).coeff ℓ = (qExpansion 1 cusp89).coeff ℓ := rfl
  rwa [hcoe] at hT

end TauTrack.Level89
