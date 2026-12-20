/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Kolyvagin.Main
public import TauTrack.HeegnerBridge.BaseOne.SystemOne
public import TauTrack.Heegner.Level11
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers

/-!
# Lightweight `Kneg7 = ℚ(√−7)` arithmetic for prime-level CM base points

Mirrors `HeegnerBridge/Instances/SplitNeg2.lean` for `Kneg7 = QuadraticAlgebra ℚ (-2) 1 = ℚ(√−7)`
without importing level-37 certificates: provides `hdiscr_Kneg7'`, `hCl_Kneg7'`, `ιKneg7`,
`galConjKneg7`, `isIntegral_mk_int_Kneg7`, and `exists_int_coords_Kneg7`.
-/

@[expose] public section

open Complex NumberField QuadraticAlgebra
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.Level11 (s7 s7_sq)
open TauTrack.Kolyvagin
open scoped Real NumberField Polynomial

noncomputable section

namespace TauTrack.HeegnerDenom

attribute [local instance] TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

theorem hdiscr_Kneg7' : NumberField.discr Kneg7 ≠ -4 ∧ NumberField.discr Kneg7 ≠ -3 := by
  rw [discr_Kneg7]; norm_num

theorem hCl_Kneg7' : Nat.card (Pic (intAddMulOrder Kneg7 1)) = 1 := by
  rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
  exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
    finrank_Kneg7 discr_Kneg7 (by simp)

/-- Complex embedding `Kneg7 →+* ℂ` sending `ω ↦ (1 + √−7) / 2` (so `2ω − 1 ↦ √−7`). -/
def ιKneg7 : Kneg7 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((1 + s7) / 2)
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * ((1 + s7) / 2) = 1
    norm_num
  map_zero' := by simp
  map_mul' z w := by
    change ((z.re * w.re + (-2) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 1 * z.im * w.im : ℚ) : ℂ) * ((1 + s7) / 2) =
      ((z.re : ℂ) + (z.im : ℂ) * ((1 + s7) / 2)) * ((w.re : ℂ) + (w.im : ℂ) * ((1 + s7) / 2))
    push_cast
    linear_combination -(z.im : ℂ) * (w.im : ℂ) / 4 * s7_sq
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * ((1 + s7) / 2) = _
    push_cast; ring

theorem ιKneg7_mk (a b : ℚ) :
    ιKneg7 (⟨a, b⟩ : Kneg7) = (a : ℂ) + (b : ℂ) * ((1 + s7) / 2) := rfl

/-- Galois conjugation `a + bω ↦ (a + b) − bω` of `Kneg7 / ℚ`. -/
def galConjKneg7 : Kneg7 ≃ₐ[ℚ] Kneg7 where
  toFun z := ⟨z.re + z.im, -z.im⟩
  invFun z := ⟨z.re + z.im, -z.im⟩
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  map_mul' z w := by
    ext
    · change (z.re * w.re + (-2) * z.im * w.im) + (z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (w.re + w.im) + (-2) * (-z.im) * (-w.im)
      ring
    · change -(z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (-w.im) + (-z.im) * (w.re + w.im) + 1 * (-z.im) * (-w.im)
      ring
  map_add' z w := by ext <;> dsimp <;> ring
  commutes' r := by ext <;> simp

theorem isIntegral_omega_Kneg7 : _root_.IsIntegral ℤ (QuadraticAlgebra.omega : Kneg7) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 2, ?_, ?_⟩
  · have h1 : (Polynomial.X - Polynomial.C 2 : ℤ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    rw [Polynomial.Monic, show Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 : ℤ) =
      Polynomial.X ^ 2 + (-(Polynomial.X - Polynomial.C 2)) by ring]
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr h1)).trans_lt
        (by decide))]
    simp
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hω : (QuadraticAlgebra.omega : Kneg7) ^ 2 = QuadraticAlgebra.omega - 2 :=
      TauTrack.Index11.omega_sq_neg7
    change (QuadraticAlgebra.omega : Kneg7) ^ 2 - QuadraticAlgebra.omega + 2 = 0
    linear_combination hω

theorem isIntegral_mk_int_Kneg7 (m n : ℤ) :
    _root_.IsIntegral ℤ (⟨(m : ℚ), (n : ℚ)⟩ : Kneg7) := by
  have heq : (⟨(m : ℚ), (n : ℚ)⟩ : Kneg7) = (m : Kneg7) + (n : Kneg7) * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [heq]
  exact _root_.IsIntegral.add (isIntegral_intCast m)
    (_root_.IsIntegral.mul (isIntegral_intCast n) isIntegral_omega_Kneg7)

theorem exists_int_coords_Kneg7 (z : 𝓞 Kneg7) :
    ∃ m n : ℤ, (z : Kneg7) = ⟨(m : ℚ), (n : ℚ)⟩ := by
  have hz : _root_.IsIntegral ℤ (z : Kneg7) := z.2
  have htr_int : _root_.IsIntegral ℤ ((z : Kneg7) + galConjKneg7 (z : Kneg7)) :=
    hz.add (hz.map (galConjKneg7.toAlgHom.restrictScalars ℤ))
  have hnm_int : _root_.IsIntegral ℤ ((z : Kneg7) * galConjKneg7 (z : Kneg7)) :=
    hz.mul (hz.map (galConjKneg7.toAlgHom.restrictScalars ℤ))
  have htr_eq : (z : Kneg7) + galConjKneg7 (z : Kneg7) =
      algebraMap ℚ Kneg7 (2 * (z : Kneg7).re + (z : Kneg7).im) := by
    ext
    · change (z : Kneg7).re + ((z : Kneg7).re + (z : Kneg7).im) =
        2 * (z : Kneg7).re + (z : Kneg7).im; ring
    · change (z : Kneg7).im + (-(z : Kneg7).im) = 0; ring
  have hnm_eq : (z : Kneg7) * galConjKneg7 (z : Kneg7) =
      algebraMap ℚ Kneg7 ((z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
        2 * (z : Kneg7).im ^ 2) := by
    ext
    · change (z : Kneg7).re * ((z : Kneg7).re + (z : Kneg7).im) +
        (-2) * (z : Kneg7).im * (-(z : Kneg7).im) =
        (z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im + 2 * (z : Kneg7).im ^ 2; ring
    · change (z : Kneg7).re * (-(z : Kneg7).im) +
        (z : Kneg7).im * ((z : Kneg7).re + (z : Kneg7).im) +
        1 * (z : Kneg7).im * (-(z : Kneg7).im) = 0; ring
  have htr_Q : _root_.IsIntegral ℤ (2 * (z : Kneg7).re + (z : Kneg7).im) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg7)).mp (htr_eq ▸ htr_int)
  have hnm_Q : _root_.IsIntegral ℤ ((z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
      2 * (z : Kneg7).im ^ 2) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg7)).mp (hnm_eq ▸ hnm_int)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_Q
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnm_Q
  have ha' : (a : ℚ) = 2 * (z : Kneg7).re + (z : Kneg7).im := ha
  have hb' : (b : ℚ) = (z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
      2 * (z : Kneg7).im ^ 2 := hb
  have h7s : 7 * (z : Kneg7).im ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
    push_cast
    linear_combination 4 * hb'.symm - (a + (2 * (z : Kneg7).re + (z : Kneg7).im)) * ha'.symm
  let s : ℚ := (z : Kneg7).im
  have hs_den : s.den = 1 := by
    have hmul : (7 : ℤ) * s.num ^ 2 = (4 * b - a ^ 2) * (s.den : ℤ) ^ 2 := by
      have h1 : (7 : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
        simpa [s, Rat.num_div_den] using h7s
      have hd0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have h2 : (7 : ℚ) * (s.num : ℚ) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) * (s.den : ℚ) ^ 2 := by
        field_simp at h1; linarith
      exact_mod_cast h2
    have hdvdZ : (s.den : ℤ) ^ 2 ∣ 7 * s.num ^ 2 := ⟨4 * b - a ^ 2, by linarith⟩
    have hdvdN : s.den ^ 2 ∣ 7 * s.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (s.den ^ 2) (s.num.natAbs ^ 2) := s.reduced.symm.pow 2 2
    have hdvd7 : s.den ^ 2 ∣ 7 := hcop.dvd_of_dvd_mul_right hdvdN
    have hle7 : s.den ^ 2 ≤ 7 := Nat.le_of_dvd (by norm_num) hdvd7
    have hpos : 0 < s.den := s.den_pos
    have hlt3 : s.den < 3 := by nlinarith
    have : s.den = 1 ∨ s.den = 2 := by omega
    rcases this with h1 | h2
    · exact h1
    · rw [h2] at hdvd7; norm_num at hdvd7
  have hs_eq : (z : Kneg7).im = (s.num : ℚ) := by
    change s = (s.num : ℚ); rw [← Rat.num_div_den s, hs_den]; simp
  let n : ℤ := s.num
  have h4b : a ^ 2 + 7 * n ^ 2 = 4 * b := by
    have h1 : ((a ^ 2 + 7 * n ^ 2 : ℤ) : ℚ) = ((4 * b : ℤ) : ℚ) := by
      push_cast at h7s ⊢
      rw [hs_eq] at h7s
      change (a : ℚ) ^ 2 + 7 * (s.num : ℚ) ^ 2 = 4 * (b : ℚ)
      linarith
    exact_mod_cast h1
  have hpar : 2 ∣ (a - n) := by
    have hmod : (a * a + 7 * (n * n)) % 2 = 0 := by
      have hsq : a * a + 7 * (n * n) = 4 * b := by linarith
      omega
    have ha_sq := Int.mul_emod a a 2
    have hn_sq := Int.mul_emod n n 2
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
      rcases Int.emod_two_eq_zero_or_one n with hn2 | hn2
    · exact ⟨a / 2 - n / 2, by omega⟩
    · rw [ha2] at ha_sq; rw [hn2] at hn_sq; omega
    · rw [ha2] at ha_sq; rw [hn2] at hn_sq; omega
    · exact ⟨a / 2 - n / 2, by omega⟩
  obtain ⟨m, hm⟩ := hpar
  refine ⟨m, n, ?_⟩
  ext
  · change (z : Kneg7).re = (m : ℚ)
    have h1 : (2 : ℚ) * (z : Kneg7).re + (n : ℚ) = (a : ℚ) := by
      rw [← hs_eq]; exact ha'.symm
    have h2 : (a : ℚ) - (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
    linarith
  · exact hs_eq

end TauTrack.HeegnerDenom
