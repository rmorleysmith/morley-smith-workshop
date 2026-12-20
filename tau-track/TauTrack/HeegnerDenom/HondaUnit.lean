/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDLadder.HondaParamGeneral
public import TauTrack.BSDLadder.PrimeLevelCurve

/-!
# General-unit Honda trace theorem and split-node point counting

* `frobeniusTrace_eq_of_rel_unit`: generalizes `HondaParam.frobeniusTrace_eq_of_rel` from leading
  coefficient `4` to **any** integer `c : ℤ` not divisible by `p`: if `F = c q² + ⋯`,
  `G = c + ⋯`, `φ = 2 q + ⋯`, and `4(F θG − G θF)² = φ² F (4G³ + b₂G²F + 2b₄GF² + b₆F³)`, then
  for every odd prime `p ∤ c` of good reduction, `a_p(W mod p) = coeff p φ / 2`.
* `card_split_node_zmod`: for any prime `N` and Weierstrass equation over `ℤ` whose reduction
  mod `N` factors as `((y − y₀) − m₁(x − x₀))((y − y₀) − m₂(x − x₀)) = (x − x₀)³` with
  `m₁ ≠ m₂`, proves `Nat.card {(x, y) ∈ 𝔽_N² : eq(x, y)} = N − 1` (hence `frobeniusTrace = 1`).
-/

@[expose] public section

open PowerSeries WeierstrassCurve TauCeti
open TauTrack.BSDLadder.EichlerShimura37 TauTrack.BSDLadder.HondaParam

noncomputable section

namespace TauTrack.HeegnerDenom

/-- **Honda's trace theorem for arbitrary `p`-adic unit leading coefficient `c`**:
from `F = c q² + ⋯`, `G = c + ⋯`, `φ = 2 q + ⋯`, and the Weierstrass differential identity
`4 (F θG − G θF)² = φ² F (4G³ + b₂ G² F + 2 b₄ G F² + b₆ F³)`, proves
`a_p(W mod p) = a` for every odd prime `p` with `¬ (p : ℤ) ∣ c`. -/
theorem frobeniusTrace_eq_of_rel_unit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (W : WeierstrassCurve ℤ) [hW : (W.map (Int.castRingHom (ZMod p))).IsElliptic]
    {F G φ : ℤ⟦X⟧} {c : ℤ} (hpc : ¬ (p : ℤ) ∣ c)
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = c)
    (hG_0 : constantCoeff G = c) (hφ_0 : coeff 0 φ = 0) (hφ_1 : coeff 1 φ = 2)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C W.b₂ * G ^ 2 * F + C (2 * W.b₄) * G * F ^ 2 +
        C W.b₆ * F ^ 3)))
    {a : ℤ} (ha : coeff p φ = 2 * a)
    (hecke1 : ∀ m, 2 * coeff (p * (p * m)) φ = coeff p φ * coeff (p * m) φ - 2 * p * coeff m φ)
    (hecke2 : ∀ m, ¬ p ∣ m → 2 * coeff (p * m) φ = coeff p φ * coeff m φ) :
    (W.map (Int.castRingHom (ZMod p))).frobeniusTrace = a := by
  set ι := Int.castRingHom ℤ_[p] with hι
  set Fp := map ι F with hFp
  set Gp := map ι G with hGp
  set φp := map ι φ with hφp
  set F1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 2) Fp with hF1d
  set φ1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 1) φp with hφ1d
  set h : ℤ_[p]⟦X⟧ := C half * φ1 with hhd
  set F1i := Ring.inverse F1 with hF1i
  set hi := Ring.inverse h with hhi
  set A := Gp * F1i with hA
  set B := (Szpiro.Cartier.theta A - 2 * A) * hi with hB
  clear_value Fp Gp φp F1 φ1 h F1i hi A B
  have h2 : (2 : ℤ_[p]) * half = 1 := two_mul_half hp2
  have hF1 : X ^ 2 * F1 = Fp := by
    ext n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · rw [hF1d, coeff_mk, Nat.sub_add_cancel hn]
    · interval_cases n
      · rw [hFp, coeff_map, hF_0, map_zero]
      · rw [hFp, coeff_map, hF_1, map_zero]
  have hφ1 : X * φ1 = φp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hφp, coeff_map, hφ_0, map_zero]
    · rw [coeff_succ_X_mul, hφ1d, coeff_mk]
  have F10 : constantCoeff F1 = (c : ℤ_[p]) := by
    rw [hF1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hFp, coeff_map, hF_2]
    rfl
  have h0 : constantCoeff h = 1 := by
    rw [hhd, map_mul, constantCoeff_C, hφ1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add, hφp, coeff_map, hφ_1, map_ofNat, mul_comm, h2]
  have G0 : constantCoeff Gp = (c : ℤ_[p]) := by
    rw [hGp, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hG_0]
    rfl
  have hcu : IsUnit (c : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    by_contra hnorm
    have hlt : ‖(c : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hnorm
    have hdvd : (p : ℤ_[p]) ∣ (c : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd (c : ℤ_[p])).mp hlt
    have hz : PadicInt.toZMod (c : ℤ_[p]) = 0 := by
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hz' : (c : ZMod p) = 0 := by simpa using hz
    exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hz')
  have h4u : IsUnit (4 : ℤ_[p]) := by
    rw [show (4 : ℤ_[p]) = 2 * 2 by norm_num]
    exact (isUnit_two hp2).mul (isUnit_two hp2)
  have hF1u : F1 * F1i = 1 := by
    rw [hF1i]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [F10]; exact hcu))
  have hhu : h * hi = 1 := by
    rw [hhi]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one))
  have hGA : A * F1 = Gp := by
    rw [hA]
    linear_combination Gp * hF1u
  have hφh : φp = 2 * X * h := by
    have e : (2 : ℤ_[p]⟦X⟧) * C half = 1 := by rw [← map_ofNat C 2, ← map_mul, h2, map_one]
    rw [← hφ1, hhd]
    linear_combination (-X * φ1) * e
  have hAB : Szpiro.Cartier.theta A - 2 * A = h * B := by
    rw [hB]
    linear_combination -(Szpiro.Cartier.theta A - 2 * A) * hhu
  have hA0 : constantCoeff A = 1 := by
    have e2 := congrArg constantCoeff hF1u
    rw [map_mul, F10, map_one] at e2
    rw [hA, map_mul, G0]
    linear_combination e2
  have hB0 : constantCoeff B = -2 := by
    have hi0 : constantCoeff hi = 1 := by
      have := congrArg constantCoeff hhu
      rwa [map_mul, h0, one_mul, map_one] at this
    rw [hB, map_mul, map_sub, Szpiro.Cartier.constantCoeff_theta, map_mul, hA0, hi0, map_ofNat]
    norm_num
  have hR := congrArg (map ι) hrel
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, Szpiro.Cartier.map_theta,
    PowerSeries.map_C, ← hFp, ← hGp, ← hφp] at hR
  rw [← hF1, ← hGA, hφh, Szpiro.Cartier.theta_mul A F1, Szpiro.Cartier.theta_mul (X ^ 2) F1,
    Szpiro.Cartier.theta_X_pow] at hR
  push_cast at hR
  have hcurve0 := sq_B_eq_gen (X := X) (A := A) (B := B) (h := h) (F1 := F1)
    (tA := Szpiro.Cartier.theta A) (tF1 := Szpiro.Cartier.theta F1) (b2 := C (ι W.b₂))
    (c4 := 2 * C (ι W.b₄)) (b6 := C (ι W.b₆)) (by linear_combination hR) hAB
  have h4 : (4 : ℤ_[p]⟦X⟧) ≠ 0 := fun h4 ↦ by
    have := congrArg constantCoeff h4
    rw [map_ofNat, map_zero] at this
    exact h4u.ne_zero this
  have hne : (4 : ℤ_[p]⟦X⟧) * X ^ 4 * h ^ 2 * F1 ^ 4 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ X_ne_zero)) ?_) ?_
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hhu
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hF1u
  have hcurve := mul_left_cancel₀ hne hcurve0
  set R : ℕ → ℤ := fun n ↦ coeff n φ with hRd
  have hRa : R p = 2 * a := ha
  set b : ℕ → ℤ_[p] := fun n ↦ half * (R n : ℤ_[p]) with hbd
  have hb (n : ℕ) : coeff n h = b (n + 1) := by
    rw [hhd, coeff_C_mul, hφ1d, coeff_mk, hφp, coeff_map, eq_intCast]
  have heck1 (m : ℕ) : b (p * (p * m)) = (a : ℤ_[p]) * b (p * m) - (p : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (hecke1 m)
    change ((2 * R (p * (p * m)) : ℤ) : ℤ_[p]) = ((R p * R (p * m) - 2 * p * R m : ℤ) : ℤ_[p]) at e
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R (p * (p * m)) - a * half * R (p * m) +
      p * half * R m) * h2
  have heck2 (m : ℕ) (hm : ¬ p ∣ m) : b (p * m) = (a : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (hecke2 m hm)
    change ((2 * R (p * m) : ℤ) : ℤ_[p]) = ((R p * R m : ℤ) : ℤ_[p]) at e
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R (p * m) - a * half * R m) * h2
  have hmap : (W.map ι).map (PadicInt.toZMod (p := p)) = W.map (Int.castRingHom (ZMod p)) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have : ((W.map ι).map (PadicInt.toZMod (p := p))).IsElliptic := by rw [hmap]; exact hW
  have key := frobeniusTrace_eq_of_param_gen hp2 (W.map ι) hA0 hB0 hAB ?_ hb heck1 heck2
  · rwa [hmap] at key
  · rw [map_b₂, map_b₄, map_b₆, hcurve]
    simp only [map_mul, map_ofNat]

/-- **Split multiplicative nodal point count**: if a curve `W` over `ℤ` has reduction mod `N`
given by `((y − y₀) − m₁(x − x₀)) ((y − y₀) − m₂(x − x₀)) = (x − x₀)³` with `m₁ ≠ m₂`, then
`a_N(W mod N) = 1`. -/
theorem frobeniusTrace_eq_one_of_split_node {N : ℕ} [Fact N.Prime] (W : WeierstrassCurve ℤ)
    (x₀ y₀ m₁ m₂ : ZMod N) (hm : m₁ ≠ m₂)
    (hfactor : ∀ x y : ZMod N,
      (W.map (Int.castRingHom (ZMod N))).toAffine.Equation x y ↔
        ((y - y₀) - m₁ * (x - x₀)) * ((y - y₀) - m₂ * (x - x₀)) = (x - x₀) ^ 3) :
    (W.map (Int.castRingHom (ZMod N))).frobeniusTrace = 1 := by
  set d : ZMod N := m₂ - m₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hm.symm
  let e : {t : ZMod N // t ≠ d} ≃
      {q : ZMod N × ZMod N // (W.map (Int.castRingHom (ZMod N))).toAffine.Equation q.1 q.2} :=
    { toFun := fun ⟨t, _⟩ ↦
        ⟨(t * (t - d) + x₀, (t + m₁) * (t * (t - d)) + y₀), by
          rw [hfactor]
          simp only [d]
          ring⟩
      invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        ⟨if x = x₀ then 0 else (y - y₀) / (x - x₀) - m₁, by
          split_ifs with hx
          · exact hd_ne.symm
          · intro htd
            have hu : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
            have hfac := (hfactor x y).mp hxy
            have h1 : (y - y₀) - m₂ * (x - x₀) = 0 := by
              have hdiv : (y - y₀) / (x - x₀) = m₂ := by linear_combination htd
              have hmul := congrArg (· * (x - x₀)) hdiv
              rw [div_mul_cancel₀ _ hu] at hmul
              linear_combination hmul
            rw [h1, mul_zero] at hfac
            exact hu (eq_zero_of_pow_eq_zero hfac.symm)⟩
      left_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext
        dsimp only
        by_cases h0 : t = 0
        · subst h0; simp
        · have hu : t * (t - d) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr ht)
          have hne : t * (t - d) + x₀ ≠ x₀ := by intro h; exact hu (by linear_combination h)
          rw [ite_eq_right hne, add_sub_cancel_right, add_sub_cancel_right, mul_div_cancel_right₀ _ hu]
          ring
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        apply Subtype.ext
        dsimp only
        by_cases hx : x = x₀
        · rw [hx] at hxy ⊢
          have hfac := (hfactor x₀ y).mp hxy
          simp only [sub_self, mul_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0)] at hfac
          have hy : y = y₀ := sub_eq_zero.mp (mul_self_eq_zero.mp hfac)
          rw [hy]; simp
        · rw [ite_eq_right hx]
          have hu : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
          have hfac := (hfactor x y).mp hxy
          have hprod : ((y - y₀) / (x - x₀) - m₁) * (((y - y₀) / (x - x₀) - m₁) - d) = x - x₀ := by
            simp only [d]
            field_simp [hu]
            linear_combination hfac
          ext
          · dsimp only; rw [hprod]; ring
          · dsimp only; rw [hprod, sub_add_cancel, div_mul_cancel₀ _ hu]; ring }
  rw [frobeniusTrace_def, pointCount_def, ← Nat.card_congr e, Nat.card_zmod,
    Nat.card_eq_fintype_card]
  have hc : Fintype.card {t : ZMod N // t ≠ d} = Fintype.card (ZMod N) - 1 := by simp
  rw [hc, ZMod.card]
  have hN1 : 1 ≤ N := (Fact.out : N.Prime).one_lt.le
  omega

end TauTrack.HeegnerDenom
