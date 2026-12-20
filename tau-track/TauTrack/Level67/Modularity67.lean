/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level67.X0SixtySeven
public import TauTrack.BSDLadder.PrimeLevelCurve

/-!
# Eichler–Shimura and modularity for `67a1 = [0, 1, 1, −12, −21]`

Proves that `E67Q : y² + y = x³ + x² − 12x − 21` (`Δ = −67`, conductor `67`) is modular with
attached newform `cusp67` / `newform67`:

* `traces67`: **`a_p(E) = a_p(f₆₇)` at every prime `p`** (at `p = 2`, `a₂ = 2`; at `p = 67`,
  split multiplicative reduction at the node `(54, 33)` with tangent slopes `±30` gives `a₆₇ = 1`;
  at odd `p ≠ 67` directly from `rel67` and `HondaParam.frobeniusTrace_eq_of_param_gen`, since
  `F₆₇ = 32 q³ + ⋯`, `G₆₇ = 32 q + ⋯`, `φ₆₇ = 4 q + ⋯` and `32 = 2⁵`, `4 = 2²` are units in `ℤ_p`).
* `modularity_E67Q`: **`(E67Q.LFunction n : ℂ) = (qExpansion 1 cusp67).coeff n`** for every `n`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2

noncomputable section

namespace TauTrack.Level67

open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam
  TauTrack.BSDLadder.EichlerShimura37

/-! ## The curve `67a1` -/

/-- The integral minimal Weierstrass model of `67a1`: `y² + y = x³ + x² − 12x − 21`. -/
abbrev curve67a1 : WeierstrassCurve ℤ := ⟨0, 1, 1, -12, -21⟩

/-- `Δ(67a1) = −67`. -/
theorem Δ_curve67a1 : curve67a1.Δ = -67 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **`67a1` over `ℚ`**: `y² + y = x³ + x² − 12x − 21`. -/
abbrev E67Q : WeierstrassCurve ℚ := curve67a1.baseChange ℚ

instance isElliptic_E67Q : E67Q.IsElliptic := by
  unfold E67Q
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve67a1]
  norm_num

theorem not_dvd_Δ_curve67a1 {p : ℕ} (hp : p.Prime) (h67 : p ≠ 67) :
    ¬ (p : ℤ) ∣ curve67a1.Δ := by
  rw [Δ_curve67a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp prime_67 h67 (by norm_num)

theorem isElliptic_curve67a1_map {p : ℕ} [hp : Fact p.Prime] (h67 : p ≠ 67) :
    (curve67a1.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve67a1 hp.out h67

theorem curve67a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve67a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 - 12 * x - 21 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `a_p(67a1) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ + x² − 12x − 21}`. -/
theorem frobeniusTrace_curve67a1 (p : ℕ) [Fact p.Prime] :
    (curve67a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 12 * q.1 - 21} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve67a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card_curve67a1_two : Nat.card
    {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 12 * q.1 - 21} = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

instance fact_prime_67 : Fact (Nat.Prime 67) := ⟨prime_67⟩

theorem card_curve67a1_level : Nat.card
    {q : ZMod 67 × ZMod 67 // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 12 * q.1 - 21} = 66 := by
  have hfactor : ∀ x y : ZMod 67,
      (y ^ 2 + y = x ^ 3 + x ^ 2 - 12 * x - 21) ↔
        ((y - 33) - 30 * (x - 54)) * ((y - 33) + 30 * (x - 54)) = (x - 54) ^ 3 := by
    intro x y
    have hid : ((y - 33) - 30 * (x - 54)) * ((y - 33) + 30 * (x - 54)) - (x - 54) ^ 3 =
        (y ^ 2 + y) - (x ^ 3 + x ^ 2 - 12 * x - 21) := by
      have h67 : (67 : ZMod 67) = 0 := by decide
      calc ((y - 33) - 30 * (x - 54)) * ((y - 33) + 30 * (x - 54)) - (x - 54) ^ 3
          = (y ^ 2 + y) - (x ^ 3 + x ^ 2 - 12 * x - 21) +
              67 * (-y - 11 * x ^ 2 + 1320 * x - 36804) := by ring
        _ = (y ^ 2 + y) - (x ^ 3 + x ^ 2 - 12 * x - 21) := by rw [h67, zero_mul, add_zero]
    constructor
    · intro h; linear_combination h + hid
    · intro h; linear_combination h - hid
  let e : {t : ZMod 67 // t ≠ 7} ≃
      {q : ZMod 67 × ZMod 67 // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 12 * q.1 - 21} :=
    { toFun := fun ⟨t, _⟩ ↦
        ⟨(t * (t - 7) + 54, (t + 30) * (t * (t - 7)) + 33), by
          rw [hfactor]
          have h7 : (7 : ZMod 67) = -60 := by decide
          rw [h7]; ring⟩
      invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        ⟨if x = 54 then 0 else (y - 33) / (x - 54) - 30, by
          split_ifs with hx
          · decide
          · intro h7
            have hu : x - 54 ≠ 0 := sub_ne_zero.mpr hx
            have hfac := (hfactor x y).mp hxy
            have h1 : (y - 33) + 30 * (x - 54) = 0 := by
              have hdiv : (y - 33) / (x - 54) = -30 := by
                have h37 : (7 : ZMod 67) + 30 = -30 := by decide
                linear_combination h7 + h37
              have hmul := congrArg (· * (x - 54)) hdiv
              rw [div_mul_cancel₀ _ hu] at hmul
              linear_combination hmul
            rw [h1, mul_zero] at hfac
            exact hu (eq_zero_of_pow_eq_zero hfac.symm)⟩
      left_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext
        dsimp only
        by_cases h0 : t = 0
        · subst h0; simp
        · have hu : t * (t - 7) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr ht)
          have hne : t * (t - 7) + 54 ≠ 54 := by intro h; exact hu (by linear_combination h)
          rw [ite_eq_right hne, add_sub_cancel_right, add_sub_cancel_right, mul_div_cancel_right₀ _ hu]
          ring
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        apply Subtype.ext
        dsimp only
        by_cases hx : x = 54
        · subst hx
          have hfac := (hfactor 54 y).mp hxy
          simp only [sub_self, mul_zero, sub_zero, add_zero, zero_pow (by norm_num : 3 ≠ 0)] at hfac
          have hy : y = 33 := by
            have := mul_self_eq_zero.mp hfac
            linear_combination this
          subst hy; simp
        · rw [ite_eq_right hx]
          have hu : x - 54 ≠ 0 := sub_ne_zero.mpr hx
          have hfac := (hfactor x y).mp hxy
          have h7 : (7 : ZMod 67) = -60 := by decide
          have hprod : ((y - 33) / (x - 54) - 30) * (((y - 33) / (x - 54) - 30) - 7) = x - 54 := by
            rw [h7]
            field_simp [hu]
            linear_combination hfac
          ext
          · dsimp only; rw [hprod]; ring
          · dsimp only; rw [hprod, sub_add_cancel, div_mul_cancel₀ _ hu]; ring }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  have hc : Fintype.card {t : ZMod 67 // t ≠ 7} = Fintype.card (ZMod 67) - 1 := by
    simp
  rw [hc, ZMod.card]

/-- **`a₂(67a1) = 2`.** -/
theorem frobeniusTrace_curve67a1_two :
    (curve67a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve67a1, card_curve67a1_two]
  norm_num

/-- **`a₆₇(67a1) = 1`**: split multiplicative reduction at 67. -/
theorem frobeniusTrace_curve67a1_level :
    (curve67a1.map (Int.castRingHom (ZMod 67))).frobeniusTrace = 1 := by
  rw [frobeniusTrace_curve67a1, card_curve67a1_level]
  norm_num

/-! ## Eichler–Shimura at every prime -/

theorem coeff_phi67_eq_newform (m : ℕ) :
    ((coeff m phi67 : ℤ) : ℂ) = 4 * ac newform67 m := by
  rw [ac, coe_newform67]
  exact coeff_phi67_eq m

private theorem R67_prime_mul {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m) :
    4 * coeff (p * m) phi67 = coeff p phi67 * coeff m phi67 := by
  have h : ((4 * coeff (p * m) phi67 : ℤ) : ℂ) = ((coeff p phi67 * coeff m phi67 : ℤ) : ℂ) := by
    push_cast
    rw [coeff_phi67_eq_newform, coeff_phi67_eq_newform, coeff_phi67_eq_newform,
      ac_prime_mul newform67 hp hm]
    ring
  exact_mod_cast h

private theorem R67_prime_mul_prime_mul {p : ℕ} (hp : p.Prime) (hp67 : p ≠ 67) (m : ℕ) :
    4 * coeff (p * (p * m)) phi67 =
      coeff p phi67 * coeff (p * m) phi67 - 4 * p * coeff m phi67 := by
  have h : ((4 * coeff (p * (p * m)) phi67 : ℤ) : ℂ) =
      ((coeff p phi67 * coeff (p * m) phi67 - 4 * p * coeff m phi67 : ℤ) : ℂ) := by
    push_cast
    rw [coeff_phi67_eq_newform, coeff_phi67_eq_newform, coeff_phi67_eq_newform,
      coeff_phi67_eq_newform, ac_prime_mul_prime_mul newform67 newform67_χ prime_67 hp hp67]
    ring
  exact_mod_cast h

/-- **`4 ∣ coeff p phi67`**, so `a_p(f₆₇) ∈ ℤ`. -/
private theorem dvd_four_coeff_phi67 {p : ℕ} (hp : p.Prime) (hp67 : p ≠ 67) :
    ∃ a : ℤ, coeff p phi67 = 4 * a := by
  have h1 : coeff 1 phi67 = 4 := by
    have := coeff_phi67_eq_newform 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have heq1 := R67_prime_mul_prime_mul hp hp67 1
  simp only [mul_one, h1] at heq1
  have hsq : Even (coeff p phi67 * coeff p phi67) :=
    ⟨2 * coeff (p * p) phi67 + 8 * p, by linear_combination -heq1⟩
  obtain ⟨s, hs⟩ := (Int.even_mul.mp hsq).elim id id
  have hs' : coeff p phi67 = 2 * s := by omega
  have hpp : coeff (p * p) phi67 = s * s - 4 * p := by
    rw [hs'] at heq1
    linarith
  have heq2 := R67_prime_mul_prime_mul hp hp67 p
  rw [hs', hpp] at heq2
  have hcube : Even (s * (s * s)) :=
    ⟨coeff (p * (p * p)) phi67 + 4 * p * s, by linarith⟩
  have hse : Even s := by
    rcases Int.even_mul.mp hcube with h | h
    · exact h
    · exact (Int.even_mul.mp h).elim id id
  obtain ⟨a, ha⟩ := hse
  exact ⟨a, by omega⟩

/-- **Eichler–Shimura for `67a1` at an odd prime `p ≠ 67`**, directly via Honda's theorem
(`frobeniusTrace_eq_of_param_gen`) from the weight-20 identity `rel67`. -/
theorem frobeniusTrace_curve67a1_of_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h67 : p ≠ 67) :
    ((curve67a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp67).coeff p := by
  have hW : (curve67a1.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve67a1_map h67
  obtain ⟨a, ha⟩ := dvd_four_coeff_phi67 hp.out h67
  have hφ_0 : coeff 0 phi67 = 0 := by
    have := coeff_phi67_eq_newform 0
    rw [ac_zero, mul_zero] at this
    exact_mod_cast this
  have hφ_1 : coeff 1 phi67 = 4 := by
    have := coeff_phi67_eq_newform 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  set ι := Int.castRingHom ℤ_[p] with hι
  set Fp := map ι F67 with hFp
  set Gp := map ι G67 with hGp
  set φp := map ι phi67 with hφp
  set F1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 3) Fp with hF1d
  set G1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 1) Gp with hG1d
  set φ1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 1) φp with hφ1d
  set qtr : ℤ_[p] := half * half with hqtr
  set h : ℤ_[p]⟦X⟧ := C qtr * φ1 with hhd
  set F1i := Ring.inverse F1 with hF1i
  set hi := Ring.inverse h with hhi
  set A := G1 * F1i with hA
  set B := (Szpiro.Cartier.theta A - 2 * A) * hi with hB
  clear_value Fp Gp φp F1 G1 φ1 qtr h F1i hi A B
  have h2 : (2 : ℤ_[p]) * half = 1 := two_mul_half hp2
  have h4q : (4 : ℤ_[p]) * qtr = 1 := by rw [hqtr]; linear_combination (2 * half + 1) * h2
  have hF1 : X ^ 3 * F1 = Fp := by
    ext n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · rw [hF1d, coeff_mk, Nat.sub_add_cancel hn]
    · interval_cases n
      · rw [hFp, coeff_map, coeff_F67_zero, map_zero]
      · rw [hFp, coeff_map, coeff_F67_one, map_zero]
      · rw [hFp, coeff_map, coeff_F67_two, map_zero]
  have hG1 : X * G1 = Gp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hGp, coeff_map, coeff_G67_zero, map_zero]
    · rw [coeff_succ_X_mul, hG1d, coeff_mk]
  have hφ1 : X * φ1 = φp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hφp, coeff_map, hφ_0, map_zero]
    · rw [coeff_succ_X_mul, hφ1d, coeff_mk]
  have F10 : constantCoeff F1 = 32 := by
    rw [hF1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hFp, coeff_map,
      coeff_F67_three, map_ofNat]
  have G10 : constantCoeff G1 = 32 := by
    rw [hG1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hGp, coeff_map,
      coeff_G67_one, map_ofNat]
  have h0 : constantCoeff h = 1 := by
    rw [hhd, map_mul, constantCoeff_C, hφ1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add, hφp, coeff_map, hφ_1, map_ofNat, mul_comm, h4q]
  have h32u : IsUnit (32 : ℤ_[p]) := by
    rw [show (32 : ℤ_[p]) = 2 ^ 5 by norm_num]
    exact (isUnit_two hp2).pow 5
  have h16u : IsUnit (16 : ℤ_[p]) := by
    rw [show (16 : ℤ_[p]) = 2 ^ 4 by norm_num]
    exact (isUnit_two hp2).pow 4
  have hF1u : F1 * F1i = 1 := by
    rw [hF1i]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [F10]; exact h32u))
  have hhu : h * hi = 1 := by
    rw [hhi]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one))
  have hGA : A * F1 = G1 := by
    rw [hA]
    linear_combination G1 * hF1u
  have hφh : φp = 4 * X * h := by
    have e : (4 : ℤ_[p]⟦X⟧) * C qtr = 1 := by rw [← map_ofNat C 4, ← map_mul, h4q, map_one]
    rw [← hφ1, hhd]
    linear_combination (-X * φ1) * e
  have hAB : Szpiro.Cartier.theta A - 2 * A = h * B := by
    rw [hB]
    linear_combination -(Szpiro.Cartier.theta A - 2 * A) * hhu
  have hA0 : constantCoeff A = 1 := by
    have e2 := congrArg constantCoeff hF1u
    rw [map_mul, F10, map_one] at e2
    rw [hA, map_mul, G10]
    linear_combination e2
  have hB0 : constantCoeff B = -2 := by
    have hi0 : constantCoeff hi = 1 := by
      have := congrArg constantCoeff hhu
      rwa [map_mul, h0, one_mul, map_one] at this
    rw [hB, map_mul, map_sub, Szpiro.Cartier.constantCoeff_theta, map_mul, hA0, hi0, map_ofNat]
    norm_num
  have hrel :
      16 * (F67 * Szpiro.Cartier.theta G67 - G67 * Szpiro.Cartier.theta F67) ^ 2 =
        phi67 ^ 2 * (F67 * (4 * G67 ^ 3 + C curve67a1.b₂ * G67 ^ 2 * F67 +
          C (2 * curve67a1.b₄) * G67 * F67 ^ 2 + C curve67a1.b₆ * F67 ^ 3)) := by
    have hb2 : curve67a1.b₂ = 4 := by norm_num [b₂]
    have hb4 : 2 * curve67a1.b₄ = -48 := by norm_num [b₄]
    have hb6 : curve67a1.b₆ = -83 := by norm_num [b₆]
    rw [hb2, hb4, hb6]
    exact rel67
  have hR := congrArg (map ι) hrel
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, Szpiro.Cartier.map_theta,
    PowerSeries.map_C, ← hFp, ← hGp, ← hφp] at hR
  rw [← hF1, ← hG1, ← hGA, hφh, Szpiro.Cartier.theta_mul X (A * F1),
    Szpiro.Cartier.theta_mul A F1, Szpiro.Cartier.theta_mul (X ^ 3) F1,
    Szpiro.Cartier.theta_X_pow] at hR
  have hthX : Szpiro.Cartier.theta (X : ℤ_[p]⟦X⟧) = X := by
    simpa using Szpiro.Cartier.theta_X_pow (R := ℤ_[p]) 1
  rw [hthX] at hR
  push_cast at hR
  have hcurve0 :
      (16 : ℤ_[p]⟦X⟧) * X ^ 8 * h ^ 2 * F1 ^ 4 * B ^ 2 =
        (16 : ℤ_[p]⟦X⟧) * X ^ 8 * h ^ 2 * F1 ^ 4 *
          (4 * A ^ 3 + C (ι curve67a1.b₂) * A ^ 2 * X ^ 2 +
            2 * C (ι curve67a1.b₄) * A * X ^ 4 + C (ι curve67a1.b₆) * X ^ 6) := by
    linear_combination hR + (-16 * X ^ 8 * F1 ^ 4 * (Szpiro.Cartier.theta A - 2 * A + h * B)) * hAB
  have h16 : (16 : ℤ_[p]⟦X⟧) ≠ 0 := fun h16 ↦ by
    have := congrArg constantCoeff h16
    rw [map_ofNat, map_zero] at this
    exact h16u.ne_zero this
  have hne : (16 : ℤ_[p]⟦X⟧) * X ^ 8 * h ^ 2 * F1 ^ 4 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ X_ne_zero)) ?_) ?_
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hhu
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hF1u
  have hcurve := mul_left_cancel₀ hne hcurve0
  set R : ℕ → ℤ := fun n ↦ coeff n phi67 with hRd
  set b : ℕ → ℤ_[p] := fun n ↦ qtr * (R n : ℤ_[p]) with hbd
  have hb (n : ℕ) : coeff n h = b (n + 1) := by
    rw [hhd, coeff_C_mul, hφ1d, coeff_mk, hφp, coeff_map, eq_intCast, hbd, hRd]
  have heck1 (m : ℕ) : b (p * (p * m)) = (a : ℤ_[p]) * b (p * m) - (p : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (R67_prime_mul_prime_mul hp.out h67 m)
    change ((4 * R (p * (p * m)) : ℤ) : ℤ_[p]) =
      ((R p * R (p * m) - 4 * p * R m : ℤ) : ℤ_[p]) at e
    have hRa : R p = 4 * a := ha
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination qtr ^ 2 * e - (qtr * (R (p * (p * m)) : ℤ_[p]) -
      (a : ℤ_[p]) * qtr * (R (p * m) : ℤ_[p]) + (p : ℤ_[p]) * qtr * (R m : ℤ_[p])) * h4q
  have heck2 (m : ℕ) (hm : ¬ p ∣ m) : b (p * m) = (a : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (R67_prime_mul hp.out hm)
    change ((4 * R (p * m) : ℤ) : ℤ_[p]) = ((R p * R m : ℤ) : ℤ_[p]) at e
    have hRa : R p = 4 * a := ha
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination qtr ^ 2 * e - (qtr * (R (p * m) : ℤ_[p]) -
      (a : ℤ_[p]) * qtr * (R m : ℤ_[p])) * h4q
  have : ((curve67a1.map ι).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_map_toZMod]
    exact hW
  have key := frobeniusTrace_eq_of_param_gen hp2 (curve67a1.map ι) hA0 hB0 hAB (by
    rw [map_b₂, map_b₄, map_b₆, hcurve]
    simp only [map_mul, map_ofNat]) hb heck1 heck2
  rw [map_map_toZMod] at key
  rw [key]
  have hc := coeff_phi67_eq p
  rw [ha] at hc
  push_cast at hc
  linear_combination hc / 4

/-- **The Eichler–Shimura relation for `67a1`**: `a_p(E) = a_p(f₆₇)` at every prime `p`. -/
theorem traces67 (p : ℕ) [Fact p.Prime] :
    ((curve67a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp67).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve67a1_two, qExpansion_cusp67_coeff_eq 2 (by norm_num)]
    norm_cast
  rcases eq_or_ne p 67 with rfl | h67
  · rw [frobeniusTrace_curve67a1_level, coeff_cusp67_level]
    norm_cast
  · exact frobeniusTrace_curve67a1_of_odd hp2 h67

/-! ## Modularity and `L`-function -/

theorem Δ_curve67a1_dvd : ((67 : ℕ) : ℤ) ∣ curve67a1.Δ := by
  rw [Δ_curve67a1]; norm_num

theorem Δ_curve67a1_not_dvd : ¬ ((67 : ℕ) : ℤ) ^ 12 ∣ curve67a1.Δ := by
  rw [Δ_curve67a1]; norm_num

/-- `a(67ᵉ) = 1` for `67a1`. -/
theorem LFunction_E67Q_level_pow (e : ℕ) : E67Q.LFunction (67 ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve67a1 67 Δ_curve67a1_dvd Δ_curve67a1_not_dvd e,
    frobeniusTrace_curve67a1_level, one_pow]

/-- **Modularity of `67a1`**: `(E67Q.LFunction n : ℂ) = (qExpansion 1 cusp67).coeff n` for all `n`. -/
theorem modularity_E67Q (n : ℕ) :
    (E67Q.LFunction n : ℂ) = (qExpansion 1 cusp67).coeff n := by
  rw [← coe_newform67]
  change (E67Q.LFunction n : ℂ) = ac newform67 n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases h67 : p = 67
    · subst h67
      rw [LFunction_E67Q_level_pow, coeff_level_pow newform67 newform67_χ prime_67 e,
        ac, coe_newform67, coeff_cusp67_level, one_pow]
      norm_cast
    · have hap : (E67Q.LFunction p : ℂ) = ac newform67 p := by
        rw [LFunction_baseChange_prime curve67a1 p (not_dvd_Δ_curve67a1 hp h67),
          ac, coe_newform67]
        exact traces67 p
      induction e using Nat.twoStepInduction with
      | zero => simp [E67Q.isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve67a1 p (not_dvd_Δ_curve67a1 hp h67) e,
          coeff_prime_pow_add_two newform67 newform67_χ prime_67 hp h67 e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve67a1 p (not_dvd_Δ_curve67a1 hp h67)]
        push_cast
        ring
  | zero => simp [ac_zero]
  | one => simp [E67Q.isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E67Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform67 hab,
      ← iha, ← ihb]
    push_cast
    ring

end TauTrack.Level67
