/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.X0113
public import TauTrack.BSDLadder.PrimeLevelCurve
public import TauTrack.HeegnerDenom.HondaUnit
public import TauTrack.Manin.LevelN
public import TauTrack.NeumannSetzer.Descent

/-!
# Eichler–Shimura and modularity for `113a1` (working model `[1, -2, 0, 4, -7]`)
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2

noncomputable section

namespace TauTrack.Level113

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam TauTrack.HeegnerDenom TauTrack.Manin.LevelN
open TauTrack.NeumannSetzer

instance fact_prime_113 : Fact (Nat.Prime 113) := ⟨prime_113⟩

/-- Working minimal integral model `nsCurve1 (-2) = [1, -2, 0, 4, -7]` for `113a1`. -/
abbrev curve113 : WeierstrassCurve ℤ := nsCurve1 (-2)
abbrev E113Q : WeierstrassCurve ℚ := nsE1 (-2)
theorem hN_ns_113 : (113 : ℤ) = (4 * (-2) + 1) ^ 2 + 64 := by norm_num
theorem Δ_curve113 : curve113.Δ = -12769 := by simp [Δ, b₂, b₄, b₆, b₈]
instance isElliptic_E113Q : E113Q.IsElliptic := isElliptic_nsE1 (-2)

theorem not_dvd_Δ_curve113 {p : ℕ} (hp : p.Prime) (hN : p ≠ 113) :
    ¬ (p : ℤ) ∣ curve113.Δ := by
  rw [Δ_curve113]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 2) hp prime_113 hN (by norm_num)

theorem isElliptic_curve113_map {p : ℕ} [hp : Fact p.Prime] (hN : p ≠ 113) :
    (curve113.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve113 hp.out hN

theorem curve113_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve113.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 - 2 * x ^ 2 + 4 * x - 7 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, eq_intCast]
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem frobeniusTrace_curve113 (p : ℕ) [Fact p.Prime] :
    (curve113.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - 2 * q.1 ^ 2 + 4 * q.1 - 7} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve113_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast; ring

theorem card_curve113_p2 : Nat.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - 2 * q.1 ^ 2 + 4 * q.1 - 7} = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve113_p2 :
    (curve113.map (Int.castRingHom (ZMod 2))).frobeniusTrace = (-1) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve113, card_curve113_p2]; norm_num

theorem card_curve113_p3 : Nat.card {q : ZMod 3 × ZMod 3 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - 2 * q.1 ^ 2 + 4 * q.1 - 7} = 1 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve113_p3 :
    (curve113.map (Int.castRingHom (ZMod 3))).frobeniusTrace = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve113, card_curve113_p3]; norm_num

theorem card_curve113_p5 : Nat.card {q : ZMod 5 × ZMod 5 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - 2 * q.1 ^ 2 + 4 * q.1 - 7} = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve113_p5 :
    (curve113.map (Int.castRingHom (ZMod 5))).frobeniusTrace = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve113, card_curve113_p5]; norm_num

theorem card_curve113_p7 : Nat.card {q : ZMod 7 × ZMod 7 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - 2 * q.1 ^ 2 + 4 * q.1 - 7} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve113_p7 :
    (curve113.map (Int.castRingHom (ZMod 7))).frobeniusTrace = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve113, card_curve113_p7]; norm_num

theorem card_curve113_p19 : Nat.card {q : ZMod 19 × ZMod 19 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - 2 * q.1 ^ 2 + 4 * q.1 - 7} = 13 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem frobeniusTrace_curve113_p19 :
    (curve113.map (Int.castRingHom (ZMod 19))).frobeniusTrace = 6 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve113, card_curve113_p19]; norm_num

/-- **`a_113 = 1`**: split multiplicative node `(30, 98)` with slopes `31 ≠ 81` mod `113`. -/
theorem frobeniusTrace_curve113_level :
    (curve113.map (Int.castRingHom (ZMod 113))).frobeniusTrace = 1 := by
  refine frobeniusTrace_eq_one_of_split_node curve113 30 98 31 81 (by decide) fun x y ↦ ?_
  rw [curve113_equation_iff]
  have hN0 : (113 : ZMod 113) = 0 := by decide
  have hid : ((y - 98) - 31 * (x - 30)) * ((y - 98) - 81 * (x - 30)) - (x - 30) ^ 3 =
      (y ^ 2 + x * y) - (x ^ 3 - 2 * x ^ 2 + 4 * x - 7) := by
    calc ((y - 98) - 31 * (x - 30)) * ((y - 98) - 81 * (x - 30)) - (x - 30) ^ 3
        = (y ^ 2 + x * y) - (x ^ 3 - 2 * x ^ 2 + 4 * x - 7) +
            (113 : ZMod 113) * ((-1) * x * y + 23 * x ^ 2 + 28 * y + (-1260) * x + 17409) := by ring
      _ = (y ^ 2 + x * y) - (x ^ 3 - 2 * x ^ 2 + 4 * x - 7) := by rw [hN0, zero_mul, add_zero]
  constructor
  · intro h; linear_combination h + hid
  · intro h; linear_combination h - hid

theorem coeff_phi113_eq_newform (m : ℕ) :
    ((coeff m phi113 : ℤ) : ℂ) = 2 * ac newform113 m := by
  rw [ac, coe_newform113]
  exact coeff_phi113_eq m

/-- **Eichler–Shimura at every odd prime `p ≠ 113` with `p ∤ 95760`**. -/
theorem frobeniusTrace_curve113_of_unit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : p ≠ 113)
    (hpc : ¬ (p : ℤ) ∣ 95760) :
    ((curve113.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp113).coeff p := by
  have : (curve113.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve113_map hN
  obtain ⟨a, ha⟩ := even_R newform113 newform113_χ prime_113 hp.out
    (R := fun n ↦ coeff n phi113) coeff_phi113_eq_newform hN
  have ha' : coeff p phi113 = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 phi113 = 0 := by
    have := coeff_phi113_eq_newform 0; rw [ac_zero, mul_zero] at this; exact_mod_cast this
  have hφ_1 : coeff 1 phi113 = 2 := by
    have := coeff_phi113_eq_newform 1; rw [ac_one, mul_one] at this; exact_mod_cast this
  have hG0 : constantCoeff G113 = 95760 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_G113_zero
  have hrel :
      4 * (F113 * Szpiro.Cartier.theta G113 - G113 * Szpiro.Cartier.theta F113) ^ 2 =
        phi113 ^ 2 * (F113 * (4 * G113 ^ 3 + C curve113.b₂ * G113 ^ 2 * F113 +
          C (2 * curve113.b₄) * G113 * F113 ^ 2 + C curve113.b₆ * F113 ^ 3)) := by
    have hb2 : curve113.b₂ = (-7) := by norm_num [b₂]
    have hb4 : 2 * curve113.b₄ = 16 := by norm_num [b₄]
    have hb6 : curve113.b₆ = (-28) := by norm_num [b₆]
    rw [hb2, hb4, hb6]; exact rel113
  have key := frobeniusTrace_eq_of_rel_unit hp2 curve113 hpc
    coeff_F113_zero coeff_F113_one coeff_F113_two hG0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul newform113 newform113_χ prime_113 hp.out
      (R := fun n ↦ coeff n phi113) coeff_phi113_eq_newform hN)
    (fun m hm ↦ R_prime_mul newform113 hp.out (R := fun n ↦ coeff n phi113)
      coeff_phi113_eq_newform hm)
  rw [key]
  have hc := coeff_phi113_eq p
  rw [ha'] at hc; push_cast at hc; linear_combination hc / 2

/-- **Eichler–Shimura at EVERY prime `p`**: `a_p(E) = a_p(f_113)`. -/
theorem traces113 (p : ℕ) [hp : Fact p.Prime] :
    ((curve113.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp113).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve113_p2, qExpansion_cusp113_coeff_eq 2 (by norm_num)]; norm_cast
  rcases eq_or_ne p 3 with rfl | hp3
  · rw [frobeniusTrace_curve113_p3, qExpansion_cusp113_coeff_eq 3 (by norm_num)]; norm_cast
  rcases eq_or_ne p 5 with rfl | hp5
  · rw [frobeniusTrace_curve113_p5, qExpansion_cusp113_coeff_eq 5 (by norm_num)]; norm_cast
  rcases eq_or_ne p 7 with rfl | hp7
  · rw [frobeniusTrace_curve113_p7, qExpansion_cusp113_coeff_eq 7 (by norm_num)]; norm_cast
  rcases eq_or_ne p 19 with rfl | hp19
  · rw [frobeniusTrace_curve113_p19, qExpansion_cusp113_coeff_eq 19 (by norm_num)]; norm_cast
  rcases eq_or_ne p 113 with rfl | hN
  · rw [frobeniusTrace_curve113_level, coeff_cusp113_level]; norm_cast
  refine frobeniusTrace_curve113_of_unit hp2 hN fun hdvd ↦ ?_
  have hdvdN : p ∣ 95760 := Int.ofNat_dvd.mp hdvd
  have hfac : (95760 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (19 ^ 1)))) := by norm_num
  rw [hfac] at hdvdN
  rcases hp.out.dvd_mul.mp hdvdN with hq2 | hrem0
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq2))
  rcases hp.out.dvd_mul.mp hrem0 with hq3 | hrem1
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq3))
  rcases hp.out.dvd_mul.mp hrem1 with hq5 | hrem2
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq5))
  rcases hp.out.dvd_mul.mp hrem2 with hq7 | hrem3
  · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq7))
  exact hp19 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hrem3))

theorem Δ_curve113_dvd : ((113 : ℕ) : ℤ) ∣ curve113.Δ := by rw [Δ_curve113]; norm_num
theorem Δ_curve113_not_dvd : ¬ ((113 : ℕ) : ℤ) ^ 12 ∣ curve113.Δ := by rw [Δ_curve113]; norm_num

theorem LFunction_E113Q_level_pow (e : ℕ) : E113Q.LFunction (113 ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve113 113 Δ_curve113_dvd Δ_curve113_not_dvd e,
    frobeniusTrace_curve113_level, one_pow]

/-- **Modularity of `E113Q`**: `(E113Q.LFunction n : ℂ) = (qExpansion 1 cusp113).coeff n`. -/
theorem modularity_E113Q (n : ℕ) :
    (E113Q.LFunction n : ℂ) = (qExpansion 1 cusp113).coeff n := by
  rw [← coe_newform113]
  change (E113Q.LFunction n : ℂ) = ac newform113 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases hN : p = 113
    · subst hN
      rw [LFunction_E113Q_level_pow, coeff_level_pow newform113 newform113_χ prime_113 e,
        ac, coe_newform113, coeff_cusp113_level, one_pow]
      norm_cast
    · have hap : (E113Q.LFunction p : ℂ) = ac newform113 p := by
        rw [LFunction_baseChange_prime curve113 p (not_dvd_Δ_curve113 hp hN),
          ac, coe_newform113]
        exact traces113 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E113Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve113 p (not_dvd_Δ_curve113 hp hN) e,
          coeff_prime_pow_add_two newform113 newform113_χ prime_113 hp hN e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve113 p (not_dvd_Δ_curve113 hp hN)]
        push_cast; ring
  | zero => simp [ac_zero]
  | one => simp [E113Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E113Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform113 hab,
      ← iha, ← ihb]
    push_cast; ring

/-- Hecke eigenform relation for `cusp113` at every prime `ℓ`. -/
theorem heckeT_cusp113_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 113) 2 ℓ (res cusp113) =
      ((qExpansion 1 cusp113).coeff ℓ) • res cusp113 := by
  have hres : newform113.toCuspForm = res cusp113 := by
    ext τ; exact congrFun coe_newform113 τ
  have hT := newform113.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp113)).coeff ℓ = (qExpansion 1 cusp113).coeff ℓ := rfl
  rwa [hcoe] at hT

end TauTrack.Level113
