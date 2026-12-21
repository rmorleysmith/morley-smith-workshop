/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.X0SeventyThree
public import TauTrack.BSDLadder.PrimeLevelCurve
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.BSDLadder.X0ThirtySevenBShells

/-!
# Eichler–Shimura and modularity for `73a1 = [1, −1, 0, 4, −3]`

Proves that `E73Q : y² + xy = x³ − x² + 4x − 3` (`Δ = −73²`, conductor `73`) is modular with
attached newform `cusp73` / `newform73`:

* `traces73`: **`a_p(E) = a_p(f₇₃)` at every prime `p`** (at `p = 2` and `p = 73` both are `1`;
  at odd `p ≠ 73` by cancelling `X⁴` from the shifted weight-20 identity `F₇₃ = X · F'`,
  `G₇₃ = X · G'` and applying `HondaParam.frobeniusTrace_eq_of_rel`).
* `modularity_E73Q`: **`(E73Q.LFunction n : ℂ) = (qExpansion 1 cusp73).coeff n`** for every `n`.
* `eqOn_L_cusp73`, `exists_isContinuationOn_univ_E73Q`: every continuation of `L(E73Q, s)` agrees
  with `L(f₇₃, s)` on its domain, and an entire continuation exists.

Classical sources: M. Eichler (1954), G. Shimura (1958), T. Honda (1968, 1970) (recalled).
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.Level73

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam

/-! ## The curve `73a1` -/

/-- The integral minimal Weierstrass model of `73a1`: `y² + xy = x³ − x² + 4x − 3`. -/
abbrev curve73a1 : WeierstrassCurve ℤ := ⟨1, -1, 0, 4, -3⟩

/-- `Δ(73a1) = −73²`. -/
theorem Δ_curve73a1 : curve73a1.Δ = -(73 ^ 2) := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **`73a1` over `ℚ`**: `y² + xy = x³ − x² + 4x − 3`. -/
abbrev E73Q : WeierstrassCurve ℚ := curve73a1.baseChange ℚ

instance isElliptic_E73Q : E73Q.IsElliptic := by
  unfold E73Q
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve73a1]
  norm_num

theorem not_dvd_Δ_curve73a1 {p : ℕ} (hp : p.Prime) (h73 : p ≠ 73) :
    ¬ (p : ℤ) ∣ curve73a1.Δ := by
  rw [Δ_curve73a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 2) hp prime_73 h73 (by norm_num)

theorem isElliptic_curve73a1_map {p : ℕ} [hp : Fact p.Prime] (h73 : p ≠ 73) :
    (curve73a1.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve73a1 hp.out h73

theorem curve73a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve73a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 - x ^ 2 + 4 * x - 3 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `a_p(73a1) = p − #{(x, y) ∈ 𝔽_p² : y² + xy = x³ − x² + 4x − 3}`. -/
theorem frobeniusTrace_curve73a1 (p : ℕ) [Fact p.Prime] :
    (curve73a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 + 4 * q.1 - 3} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve73a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card_curve73a1_two : Nat.card
    {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 + 4 * q.1 - 3} = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem card_curve73a1_seventythree : Nat.card
    {q : ZMod 73 × ZMod 73 // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 + 4 * q.1 - 3} = 72 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

instance fact_prime_73 : Fact (Nat.Prime 73) := ⟨prime_73⟩

/-- **`a₂(73a1) = 1`.** -/
theorem frobeniusTrace_curve73a1_two :
    (curve73a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve73a1, card_curve73a1_two]
  norm_num

/-- **`a₇₃(73a1) = 1`**: split multiplicative reduction at 73. -/
theorem frobeniusTrace_curve73a1_seventythree :
    (curve73a1.map (Int.castRingHom (ZMod 73))).frobeniusTrace = 1 := by
  rw [frobeniusTrace_curve73a1, card_curve73a1_seventythree]
  norm_num

/-! ## Shifted weight-20 identity and Eichler–Shimura at every prime -/

/-- `F' = F₇₃ / q = 4q² − 7116q³ + ⋯` in `ℤ⟦q⟧`. -/
private def F73s : ℤ⟦X⟧ := mk fun n ↦ coeff (n + 1) F73

/-- `G' = G₇₃ / q = 4 − 7120q + ⋯` in `ℤ⟦q⟧`. -/
private def G73s : ℤ⟦X⟧ := mk fun n ↦ coeff (n + 1) G73

private theorem X_mul_F73s : (X : ℤ⟦X⟧) * F73s = F73 := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_F73_zero]
  · rw [coeff_succ_X_mul, F73s, coeff_mk]

private theorem X_mul_G73s : (X : ℤ⟦X⟧) * G73s = G73 := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_G73_zero]
  · rw [coeff_succ_X_mul, G73s, coeff_mk]

private theorem rel73_shifted :
    4 * (F73s * Szpiro.Cartier.theta G73s - G73s * Szpiro.Cartier.theta F73s) ^ 2 =
      phi73 ^ 2 * (F73s * (4 * G73s ^ 3 + C curve73a1.b₂ * G73s ^ 2 * F73s +
        C (2 * curve73a1.b₄) * G73s * F73s ^ 2 + C curve73a1.b₆ * F73s ^ 3)) := by
  have hrel := rel73
  have hb2 : curve73a1.b₂ = -3 := by norm_num [b₂]
  have hb4 : 2 * curve73a1.b₄ = 16 := by norm_num [b₄]
  have hb6 : curve73a1.b₆ = -12 := by norm_num [b₆]
  rw [hb2, hb4, hb6]
  rw [← X_mul_F73s, ← X_mul_G73s] at hrel
  have htX : Szpiro.Cartier.theta (X : ℤ⟦X⟧) = X := by
    have h := Szpiro.Cartier.theta_X_pow (R := ℤ) 1
    simpa using h
  have htF : Szpiro.Cartier.theta ((X : ℤ⟦X⟧) * F73s) =
      X * F73s + X * Szpiro.Cartier.theta F73s := by
    rw [Szpiro.Cartier.theta_mul, htX]
  have htG : Szpiro.Cartier.theta ((X : ℤ⟦X⟧) * G73s) =
      X * G73s + X * Szpiro.Cartier.theta G73s := by
    rw [Szpiro.Cartier.theta_mul, htX]
  rw [htF, htG] at hrel
  have hmul : (X : ℤ⟦X⟧) ^ 4 *
        (4 * (F73s * Szpiro.Cartier.theta G73s - G73s * Szpiro.Cartier.theta F73s) ^ 2) =
      X ^ 4 * (phi73 ^ 2 * (F73s * (4 * G73s ^ 3 + C (-3) * G73s ^ 2 * F73s +
        C 16 * G73s * F73s ^ 2 + C (-12) * F73s ^ 3))) := by
    linear_combination hrel
  exact mul_left_cancel₀ (pow_ne_zero 4 X_ne_zero) hmul

theorem coeff_phi73_eq_newform (m : ℕ) :
    ((coeff m phi73 : ℤ) : ℂ) = 2 * ac newform73 m := by
  rw [ac, coe_newform73]
  exact coeff_phi73_eq m

/-- **Eichler–Shimura for `73a1` at an odd prime `p ≠ 73`.** -/
theorem frobeniusTrace_curve73a1_of_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h73 : p ≠ 73) :
    ((curve73a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp73).coeff p := by
  have : (curve73a1.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve73a1_map h73
  obtain ⟨a, ha⟩ := even_R newform73 newform73_χ prime_73 hp.out
    (R := fun n ↦ coeff n phi73) coeff_phi73_eq_newform h73
  have ha' : coeff p phi73 = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 phi73 = 0 := by
    have := coeff_phi73_eq_newform 0
    rw [ac_zero, mul_zero] at this
    exact_mod_cast this
  have hφ_1 : coeff 1 phi73 = 2 := by
    have := coeff_phi73_eq_newform 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have hF0 : coeff 0 F73s = 0 := by rw [F73s, coeff_mk]; exact coeff_F73_one
  have hF1 : coeff 1 F73s = 0 := by rw [F73s, coeff_mk]; exact coeff_F73_two
  have hF2 : coeff 2 F73s = 4 := by rw [F73s, coeff_mk]; exact coeff_F73_three
  have hG0 : constantCoeff G73s = 4 := by
    rw [← coeff_zero_eq_constantCoeff_apply, G73s, coeff_mk]
    exact coeff_G73_one
  have key := frobeniusTrace_eq_of_rel hp2 curve73a1 hF0 hF1 hF2 hG0 hφ_0 hφ_1
    rel73_shifted ha'
    (R_prime_mul_prime_mul newform73 newform73_χ prime_73 hp.out
      (R := fun n ↦ coeff n phi73) coeff_phi73_eq_newform h73)
    (fun m hm ↦ R_prime_mul newform73 hp.out (R := fun n ↦ coeff n phi73) coeff_phi73_eq_newform hm)
  rw [key]
  have hc := coeff_phi73_eq p
  rw [ha'] at hc
  push_cast at hc
  linear_combination hc / 2

/-- **The Eichler–Shimura relation for `73a1`**: `a_p(E) = a_p(f₇₃)` at every prime `p`. -/
theorem traces73 (p : ℕ) [Fact p.Prime] :
    ((curve73a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp73).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve73a1_two, qExpansion_cusp73_coeff_eq 2 (by norm_num)]
    norm_cast
  rcases eq_or_ne p 73 with rfl | h73
  · rw [frobeniusTrace_curve73a1_seventythree, coeff_cusp73_seventythree]
    norm_cast
  · exact frobeniusTrace_curve73a1_of_odd hp2 h73

/-! ## Modularity and `L`-function -/

theorem Δ_curve73a1_dvd : ((73 : ℕ) : ℤ) ∣ curve73a1.Δ := by
  rw [Δ_curve73a1]; norm_num

theorem Δ_curve73a1_not_dvd : ¬ ((73 : ℕ) : ℤ) ^ 12 ∣ curve73a1.Δ := by
  rw [Δ_curve73a1]; norm_num

/-- `a(73ᵉ) = 1` for `73a1`. -/
theorem LFunction_E73Q_seventythree_pow (e : ℕ) : E73Q.LFunction (73 ^ e) = 1 := by
  have : Fact (Nat.Prime 73) := ⟨prime_73⟩
  rw [LFunction_baseChange_prime_pow_of_dvd curve73a1 73 Δ_curve73a1_dvd Δ_curve73a1_not_dvd e,
    frobeniusTrace_curve73a1_seventythree, one_pow]

/-- **Modularity of `73a1`**: `(E73Q.LFunction n : ℂ) = (qExpansion 1 cusp73).coeff n` for all `n`. -/
theorem modularity_E73Q (n : ℕ) :
    (E73Q.LFunction n : ℂ) = (qExpansion 1 cusp73).coeff n := by
  rw [← coe_newform73]
  change (E73Q.LFunction n : ℂ) = ac newform73 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases h73 : p = 73
    · subst h73
      rw [LFunction_E73Q_seventythree_pow, coeff_level_pow newform73 newform73_χ prime_73 e,
        ac, coe_newform73, coeff_cusp73_seventythree, one_pow]
      norm_cast
    · have hap : (E73Q.LFunction p : ℂ) = ac newform73 p := by
        rw [LFunction_baseChange_prime curve73a1 p (not_dvd_Δ_curve73a1 hp h73),
          ac, coe_newform73]
        exact traces73 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E73Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve73a1 p (not_dvd_Δ_curve73a1 hp h73) e,
          coeff_prime_pow_add_two newform73 newform73_χ prime_73 hp h73 e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve73a1 p (not_dvd_Δ_curve73a1 hp h73)]
        push_cast
        ring
  | zero => simp [ac_zero]
  | one => simp [E73Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E73Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform73 hab,
      ← iha, ← ihb]
    push_cast
    ring

theorem modularity_E73Q_newform (n : ℕ) : (E73Q.LFunction n : ℂ) = ac newform73 n := by
  rw [ac, coe_newform73]
  exact modularity_E73Q n

/-- Every continuation of `L(E73Q, s)` agrees with `L(f₇₃, s)` on its domain. -/
theorem eqOn_L_cusp73 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E73Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos cusp73) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos cusp73) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos cusp73 (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  rw [show ModularForm.L two_pos cusp73 s =
      LSeries (fun m ↦ (qExpansion 1 cusp73).coeff m) s from by simpa using hL.symm]
  congr 1
  funext m
  exact (modularity_E73Q m).symm

/-- Every continuation of `L(E73Q, s)` to an open set containing `1` equals `L(f₇₃, 1)` at `1`. -/
theorem eq_L_cusp73_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E73Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ModularForm.L two_pos cusp73 1 :=
  eqOn_L_cusp73 hF h₁

/-- `L(E73Q, s)` has an entire continuation to `ℂ`. -/
theorem exists_isContinuationOn_univ_E73Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E73Q.LFunction) F Set.univ :=
  exists_isContinuationOn_univ newform73 E73Q modularity_E73Q_newform

end TauTrack.Level73
