/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Kolyvagin.Main
public import TauTrack.HeegnerBridge.BaseOne.SystemOne
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
public import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import all TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import all TauCeti.NumberTheory.ModularForms.Order.Orbits

/-!
# Split primes `19` and `17` and CM base points in `Kneg2 = ℚ(√−2)`

Arithmetic and lattice data for the class-number-one imaginary quadratic field
`Kneg2 = QuadraticAlgebra ℚ (-2) 0 = ℚ(√−2)` (`discr = −8`, `h(Kneg2) = 1`):

* `hdiscr_Kneg2`, `hCl_Kneg2`: `discr Kneg2 ≠ -4, -3` and `|Pic(O₁)| = 1`.
* `ιKneg2 : Kneg2 →+* ℂ`, `galConjKneg2 : Kneg2 ≃ₐ[ℚ] Kneg2`, `ωIntNeg2 : 𝓞 Kneg2`,
  and the integral basis `exists_int_coords_Kneg2` (`𝓞 Kneg2 = ℤ[ω]`).
* `tau0Neg2 = i√2 ∈ ℍ`, with `E₄ tau0Neg2 ≠ 0` and `E₆ tau0Neg2 ≠ 0` via the valence formula.
* `H19Neg2 : HeegnerPrime Kneg2 19` (`𝔫 = (1 − 3ω)`, `𝔫' = (1 + 3ω)`), `tau19Neg2 = (−6 + i√2)/19`,
  with `H19Neg2_mul`, `H19Neg2_ne`, `hlat_top_19`, and `hlat_bot_19`.
* `H17Neg2 : HeegnerPrime Kneg2 17` (`𝔫 = (3 − 2ω)`, `𝔫' = (3 + 2ω)`), `tau17Neg2 = (−7 + i√2)/17`,
  with `H17Neg2_mul`, `H17Neg2_ne`, `hlat_top_17`, and `hlat_bot_17`.
-/

@[expose] public section

open Complex NumberField QuadraticAlgebra UpperHalfPlane
open ModularForm ModularGroup Matrix.SpecialLinearGroup
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Kolyvagin TauTrack.HeegnerBridge
open scoped MatrixGroups PeriodPair Real

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ## Basic invariants, complex embedding, and integral basis of `Kneg2 = ℚ(√−2)` -/

/-- `√−2 = i√2 ∈ ℂ`. -/
abbrev s2C : ℂ := Complex.I * Real.sqrt 2

theorem s2C_sq : s2C ^ 2 = -2 := by
  simp only [s2C]
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem s2C_im : s2C.im = Real.sqrt 2 := by
  simp [s2C]

theorem s2C_ne_zero : s2C ≠ 0 := by
  intro h
  have := s2C_sq
  rw [h] at this
  norm_num at this

theorem s2C_conj : starRingEnd ℂ s2C = -s2C := by
  simp [s2C]

theorem hdiscr_Kneg2 : NumberField.discr Kneg2 ≠ -4 ∧ NumberField.discr Kneg2 ≠ -3 := by
  rw [discr_Kneg2]; norm_num

theorem hCl_Kneg2 : Nat.card (Pic (intAddMulOrder Kneg2 1)) = 1 := by
  rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
  exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
    finrank_Kneg2 discr_Kneg2 (by simp)

/-- Complex embedding `ιKneg2 : ℚ(√−2) →+* ℂ` sending `ω ↦ i√2`. -/
def ιKneg2 : Kneg2 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * s2C
  map_one' := by simp
  map_zero' := by simp
  map_mul' z w := by
    change ((z.re * w.re + (-2) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 0 * z.im * w.im : ℚ) : ℂ) * s2C =
      ((z.re : ℂ) + (z.im : ℂ) * s2C) * ((w.re : ℂ) + (w.im : ℂ) * s2C)
    push_cast
    linear_combination -(z.im : ℂ) * (w.im : ℂ) * s2C_sq
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * s2C = _
    push_cast; ring

@[simp]
theorem ιKneg2_omega : ιKneg2 (QuadraticAlgebra.omega : Kneg2) = s2C := by
  change ((0 : ℚ) : ℂ) + ((1 : ℚ) : ℂ) * s2C = s2C
  simp

theorem ιKneg2_mk (a b : ℚ) : ιKneg2 (⟨a, b⟩ : Kneg2) = (a : ℂ) + (b : ℂ) * s2C := rfl

/-- The nontrivial Galois automorphism `a + bω ↦ a − bω` of `Kneg2 / ℚ`. -/
def galConjKneg2 : Kneg2 ≃ₐ[ℚ] Kneg2 where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := by
    ext
    · change z.re * w.re + (-2) * z.im * w.im = z.re * w.re + (-2) * (-z.im) * (-w.im); ring
    · change -(z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
        z.re * (-w.im) + (-z.im) * w.re + 0 * (-z.im) * (-w.im); ring
  map_add' z w := by ext <;> simp; ring
  commutes' r := by ext <;> simp

theorem ιKneg2_galConj (z : Kneg2) : ιKneg2 (galConjKneg2 z) = starRingEnd ℂ (ιKneg2 z) := by
  simp [ιKneg2, galConjKneg2, s2C]

theorem isIntegral_omega_Kneg2 : _root_.IsIntegral ℤ (QuadraticAlgebra.omega : Kneg2) := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C 2, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_C_le).trans_lt (by decide))]
    simp
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hω : (QuadraticAlgebra.omega : Kneg2) ^ 2 = -2 := TauTrack.Index11.omega_sq_neg2
    change (QuadraticAlgebra.omega : Kneg2) ^ 2 + 2 = 0
    linear_combination hω

/-- `ω = √−2` as an element of `𝓞 Kneg2`. -/
def ωIntNeg2 : 𝓞 Kneg2 := ⟨QuadraticAlgebra.omega, isIntegral_omega_Kneg2⟩

theorem coe_ωIntNeg2 : (ωIntNeg2 : Kneg2) = QuadraticAlgebra.omega := rfl

theorem ωIntNeg2_sq : ωIntNeg2 ^ 2 = (-2 : 𝓞 Kneg2) := by
  apply RingOfIntegers.ext
  change (QuadraticAlgebra.omega : Kneg2) ^ 2 = (-2 : Kneg2)
  exact TauTrack.Index11.omega_sq_neg2

theorem isIntegral_mk_int_Kneg2 (m n : ℤ) :
    _root_.IsIntegral ℤ (⟨(m : ℚ), (n : ℚ)⟩ : Kneg2) := by
  have heq : (⟨(m : ℚ), (n : ℚ)⟩ : Kneg2) = (m : Kneg2) + (n : Kneg2) * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [heq]
  exact _root_.IsIntegral.add (isIntegral_intCast m)
    (_root_.IsIntegral.mul (isIntegral_intCast n) isIntegral_omega_Kneg2)

/-- Integral basis of `𝓞 Kneg2 = ℤ[ω]`: every `z : 𝓞 Kneg2` has `(z : Kneg2) = m + n * ω` with
`m, n : ℤ`. -/
theorem exists_int_coords_Kneg2 (z : 𝓞 Kneg2) :
    ∃ m n : ℤ, (z : Kneg2) = ⟨(m : ℚ), (n : ℚ)⟩ := by
  have hz : _root_.IsIntegral ℤ (z : Kneg2) := z.2
  have htr_int : _root_.IsIntegral ℤ ((z : Kneg2) + galConjKneg2 (z : Kneg2)) :=
    hz.add (hz.map (galConjKneg2.toAlgHom.restrictScalars ℤ))
  have hnm_int : _root_.IsIntegral ℤ ((z : Kneg2) * galConjKneg2 (z : Kneg2)) :=
    hz.mul (hz.map (galConjKneg2.toAlgHom.restrictScalars ℤ))
  have htr_eq : (z : Kneg2) + galConjKneg2 (z : Kneg2) =
      algebraMap ℚ Kneg2 (2 * (z : Kneg2).re) := by
    ext
    · change (z : Kneg2).re + (z : Kneg2).re = 2 * (z : Kneg2).re; ring
    · change (z : Kneg2).im + (-(z : Kneg2).im) = 0; ring
  have hnm_eq : (z : Kneg2) * galConjKneg2 (z : Kneg2) =
      algebraMap ℚ Kneg2 ((z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2) := by
    ext
    · change (z : Kneg2).re * (z : Kneg2).re + (-2) * (z : Kneg2).im * (-(z : Kneg2).im) =
        (z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2
      ring
    · change (z : Kneg2).re * (-(z : Kneg2).im) + (z : Kneg2).im * (z : Kneg2).re +
        0 * (z : Kneg2).im * (-(z : Kneg2).im) = 0
      ring
  have htr_Q : _root_.IsIntegral ℤ (2 * (z : Kneg2).re) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg2)).mp (htr_eq ▸ htr_int)
  have hnm_Q : _root_.IsIntegral ℤ ((z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg2)).mp (hnm_eq ▸ hnm_int)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_Q
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnm_Q
  have ha' : (a : ℚ) = 2 * (z : Kneg2).re := ha
  have hb' : (b : ℚ) = (z : Kneg2).re ^ 2 + 2 * (z : Kneg2).im ^ 2 := hb
  have h2s : 2 * (2 * (z : Kneg2).im) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
    push_cast; linear_combination 4 * hb'.symm - (a + 2 * (z : Kneg2).re) * ha'.symm
  let t : ℚ := 2 * (z : Kneg2).im
  have ht_den : t.den = 1 := by
    have hmul : (2 : ℤ) * t.num ^ 2 = (4 * b - a ^ 2) * (t.den : ℤ) ^ 2 := by
      have h1 : (2 : ℚ) * ((t.num : ℚ) / (t.den : ℚ)) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
        simpa [t, Rat.num_div_den] using h2s
      have hd0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
      have h2 : (2 : ℚ) * (t.num : ℚ) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) * (t.den : ℚ) ^ 2 := by
        field_simp at h1; linarith
      exact_mod_cast h2
    have hdvdZ : (t.den : ℤ) ^ 2 ∣ 2 * t.num ^ 2 := ⟨4 * b - a ^ 2, by linarith⟩
    have hdvdN : t.den ^ 2 ∣ 2 * t.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (t.den ^ 2) (t.num.natAbs ^ 2) := t.reduced.symm.pow 2 2
    have hdvd2 : t.den ^ 2 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvdN
    have hle2 : t.den ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    have hpos : 0 < t.den := t.den_pos
    nlinarith
  let v : ℤ := t.num
  have hv_eq : 2 * (z : Kneg2).im = (v : ℚ) := by
    change t = (t.num : ℚ); rw [← Rat.num_div_den t, ht_den]; simp
  have h4b : a ^ 2 + 2 * v ^ 2 = 4 * b := by
    have h1 : ((a ^ 2 + 2 * v ^ 2 : ℤ) : ℚ) = ((4 * b : ℤ) : ℚ) := by
      push_cast at h2s ⊢
      rw [hv_eq] at h2s
      change (a : ℚ) ^ 2 + 2 * (t.num : ℚ) ^ 2 = 4 * (b : ℚ)
      linarith
    exact_mod_cast h1
  have ha_even : 2 ∣ a := by
    have ha_sq := Int.mul_emod a a 2
    have hmod : (a * a) % 2 = 0 := by
      have : a * a = 2 * (2 * b - v ^ 2) := by linarith
      omega
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
    · exact ⟨a / 2, by omega⟩
    · rw [ha2] at ha_sq; omega
  obtain ⟨m, rfl⟩ := ha_even
  have hv_even : 2 ∣ v := by
    have hv_sq := Int.mul_emod v v 2
    have hmod : (v * v) % 2 = 0 := by
      have : v * v = 2 * (b - m ^ 2) := by linarith
      omega
    rcases Int.emod_two_eq_zero_or_one v with hv0 | hv1
    · exact ⟨v / 2, by omega⟩
    · rw [hv1] at hv_sq; omega
  obtain ⟨n, hn⟩ := hv_even
  refine ⟨m, n, ?_⟩
  ext
  · change (z : Kneg2).re = (m : ℚ)
    have : (2 : ℚ) * (z : Kneg2).re = ((2 * m : ℤ) : ℚ) := ha'.symm
    push_cast at this; linarith
  · change (z : Kneg2).im = (n : ℚ)
    have : (2 : ℚ) * (z : Kneg2).im = ((2 * n : ℤ) : ℚ) := by rw [hv_eq, hn]
    push_cast at this; linarith

theorem algebraNorm_int_coords_Kneg2 (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 Kneg2) + (b : 𝓞 Kneg2) * ωIntNeg2) = a ^ 2 + 2 * b ^ 2 := by
  have hQ : ((Algebra.norm ℤ ((a : 𝓞 Kneg2) + (b : 𝓞 Kneg2) * ωIntNeg2) : ℤ) : ℚ) =
      ((a ^ 2 + 2 * b ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int]
    set z : Kneg2 := ⟨(a : ℚ), (b : ℚ)⟩
    have hz : (((a : 𝓞 Kneg2) + (b : 𝓞 Kneg2) * ωIntNeg2 : 𝓞 Kneg2) : Kneg2) = z := by
      simp only [map_add, map_mul, map_intCast, coe_ωIntNeg2]
      ext <;> simp [z]
    rw [hz, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
    simp only [z]
    push_cast
    ring
  exact_mod_cast hQ

/-! ## The CM base point `tau0Neg2 = i√2` and nonvanishing of `E₄`, `E₆` -/

/-- `τ₀ = i√2 ∈ ℍ`. -/
def tau0Neg2 : ℍ :=
  ⟨s2C, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩

@[simp]
theorem coe_tau0Neg2 : (tau0Neg2 : ℂ) = s2C := rfl

theorem im_tau0Neg2 : tau0Neg2.im = Real.sqrt 2 := by
  change s2C.im = Real.sqrt 2; exact s2C_im

private theorem im_smul_le_of_quad (γ : SL(2, ℤ)) (z : ℍ)
    (hquad : ∀ c d : ℤ, ¬ (c = 0 ∧ d = 0) → (1 : ℝ) ≤ Complex.normSq ((c : ℂ) * z + (d : ℂ))) :
    (γ • z).im ≤ z.im := by
  have h1 : (γ • z).im = z.im / Complex.normSq (denom γ z) := by
    have hsm : γ • z = Matrix.SpecialLinearGroup.mapGL ℝ γ • z := rfl
    rw [hsm, UpperHalfPlane.im_smul_eq_div_normSq]
    have hdet : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1 := by
      simp
    rw [hdet, abs_one, one_mul]
    rfl
  have hcd : ¬ (γ 1 0 = 0 ∧ γ 1 1 = 0) := by
    rintro ⟨hc, hd⟩
    have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two, hc, hd] at hdet
    norm_num at hdet
  have hge : (1 : ℝ) ≤ Complex.normSq (denom γ z) := by
    rw [ModularGroup.denom_apply]
    exact hquad (γ 1 0) (γ 1 1) hcd
  rw [h1]
  exact div_le_self z.im_pos.le hge

private theorem ellipticOrder_tau0Neg2 :
    ModularGroup.ellipticOrder (Quotient.mk'' tau0Neg2 : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = 1 := by
  apply ModularGroup.ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ
  · intro h
    obtain ⟨γ, hγ⟩ := Quotient.exact' h
    have him : (γ • UpperHalfPlane.I).im ≤ UpperHalfPlane.I.im := by
      refine im_smul_le_of_quad γ UpperHalfPlane.I fun c d hcd ↦ ?_
      have hns : Complex.normSq ((c : ℂ) * (UpperHalfPlane.I : ℂ) + (d : ℂ)) =
          (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
        simp [Complex.normSq_apply]
        ring
      rw [hns]
      have hpos : (1 : ℤ) ≤ c ^ 2 + d ^ 2 := by
        rcases eq_or_ne c 0 with rfl | hc
        · have hd : d ≠ 0 := fun hd ↦ hcd ⟨rfl, hd⟩
          nlinarith [sq_nonneg d, Int.one_le_abs hd, sq_abs d]
        · nlinarith [sq_nonneg c, sq_nonneg d, Int.one_le_abs hc, sq_abs c]
      exact_mod_cast hpos
    have heq : (γ • UpperHalfPlane.I).im = tau0Neg2.im := congrArg UpperHalfPlane.im hγ
    rw [heq, im_tau0Neg2] at him
    have hI : UpperHalfPlane.I.im = 1 := by simp
    rw [hI] at him
    have hsq : Real.sqrt 2 ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · intro h
    obtain ⟨γ, hγ⟩ := Quotient.exact' h
    have hnsρ : Complex.normSq (UpperHalfPlane.ρ : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, UpperHalfPlane.norm_ρ]; norm_num
    have hreρ : (UpperHalfPlane.ρ : ℂ).re = -(1 / 2 : ℝ) := UpperHalfPlane.re_ρ
    have him : (γ • UpperHalfPlane.ρ).im ≤ UpperHalfPlane.ρ.im := by
      refine im_smul_le_of_quad γ UpperHalfPlane.ρ fun c d hcd ↦ ?_
      have him2 : (UpperHalfPlane.ρ : ℂ).im ^ 2 = 3 / 4 := by
        have h1 : (UpperHalfPlane.ρ : ℂ).re ^ 2 + (UpperHalfPlane.ρ : ℂ).im ^ 2 = 1 := by
          simpa [Complex.normSq_apply, sq] using hnsρ
        rw [hreρ] at h1
        linarith
      have hns : Complex.normSq ((c : ℂ) * (UpperHalfPlane.ρ : ℂ) + (d : ℂ)) =
          (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, hreρ, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
        nlinarith [him2]
      rw [hns]
      have hpos : (1 : ℤ) ≤ c ^ 2 - c * d + d ^ 2 := by
        have h4 : 4 * (c ^ 2 - c * d + d ^ 2) = (2 * c - d) ^ 2 + 3 * d ^ 2 := by ring
        rcases eq_or_ne d 0 with rfl | hd
        · have hc : c ≠ 0 := fun hc ↦ hcd ⟨hc, rfl⟩
          nlinarith [sq_abs c, Int.one_le_abs hc]
        · nlinarith [sq_nonneg (2 * c - d), sq_abs d, Int.one_le_abs hd]
      exact_mod_cast hpos
    have heq : (γ • UpperHalfPlane.ρ).im = tau0Neg2.im := congrArg UpperHalfPlane.im hγ
    rw [heq, im_tau0Neg2] at him
    have hρle : UpperHalfPlane.ρ.im ≤ 1 := by
      have hle := Complex.im_le_norm (UpperHalfPlane.ρ : ℂ)
      rw [UpperHalfPlane.norm_ρ] at hle
      exact hle
    have hsq : Real.sqrt 2 ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

theorem E₄_ne_zero_fn : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := by
  intro h
  have h1 := EisensteinSeries.tendsto_E_atImInfty (k := 4)
  have h0 : Filter.Tendsto (⇑ModularForm.E₄) UpperHalfPlane.atImInfty (nhds 0) := by
    rw [h]; exact tendsto_const_nhds
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at h01

theorem E₆_ne_zero_fn : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := by
  intro h
  have h1 := EisensteinSeries.tendsto_E_atImInfty (k := 6)
  have h0 : Filter.Tendsto (⇑ModularForm.E₆) UpperHalfPlane.atImInfty (nhds 0) := by
    rw [h]; exact tendsto_const_nhds
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at h01

/-- **`E₄(i√2) ≠ 0`**, from the valence formula (`4 · 1 < 12`). -/
theorem E₄_tau0Neg2_ne_zero : ModularForm.E₄ tau0Neg2 ≠ 0 := by
  have hord := TauCeti.ModularForm.orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve
    ModularForm.E₄ (q := Quotient.mk'' tau0Neg2) (by rw [ellipticOrder_tau0Neg2]; norm_num)
  have hpt : orderOfVanishingAt (⇑ModularForm.E₄) tau0Neg2 = 0 := hord
  exact (orderOfVanishingAt_eq_zero_iff (ModularFormClass.holo ModularForm.E₄)
    E₄_ne_zero_fn).mp hpt

/-- **`E₆(i√2) ≠ 0`**, from the valence formula (`6 · 1 < 12`). -/
theorem E₆_tau0Neg2_ne_zero : ModularForm.E₆ tau0Neg2 ≠ 0 := by
  have hord := TauCeti.ModularForm.orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve
    ModularForm.E₆ (q := Quotient.mk'' tau0Neg2) (by rw [ellipticOrder_tau0Neg2]; norm_num)
  have hpt : orderOfVanishingAt (⇑ModularForm.E₆) tau0Neg2 = 0 := hord
  exact (orderOfVanishingAt_eq_zero_iff (ModularFormClass.holo ModularForm.E₆)
    E₆_ne_zero_fn).mp hpt

/-! ## Level `19` in `Kneg2`: `H19Neg2` and `tau19Neg2 = (−6 + i√2)/19` -/

/-- `π₁₉ = 1 − 3ω ∈ 𝓞 Kneg2` (norm `19`). -/
def π19Neg2 : 𝓞 Kneg2 := 1 - 3 * ωIntNeg2

/-- `π₁₉' = 1 + 3ω ∈ 𝓞 Kneg2` (norm `19`). -/
def π19Neg2' : 𝓞 Kneg2 := 1 + 3 * ωIntNeg2

theorem π19Neg2_mul : π19Neg2 * π19Neg2' = (19 : 𝓞 Kneg2) := by
  have hsq := ωIntNeg2_sq
  simp only [π19Neg2, π19Neg2']
  linear_combination -9 * hsq

theorem absNorm_π19Neg2 : Ideal.absNorm (Ideal.span {π19Neg2}) = 19 := by
  rw [Ideal.absNorm_span_singleton]
  have h : π19Neg2 = ((1 : ℤ) : 𝓞 Kneg2) + ((-3 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by
    simp [π19Neg2]; ring
  rw [h, algebraNorm_int_coords_Kneg2]
  norm_num

theorem absNorm_π19Neg2' : Ideal.absNorm (Ideal.span {π19Neg2'}) = 19 := by
  rw [Ideal.absNorm_span_singleton]
  have h : π19Neg2' = ((1 : ℤ) : 𝓞 Kneg2) + ((3 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by
    simp [π19Neg2']
  rw [h, algebraNorm_int_coords_Kneg2]
  norm_num

/-- The split Heegner prime above `19` in `Kneg2 = ℚ(√−2)`: `𝔫 = (1 − 3ω)`, `𝔫' = (1 + 3ω)`. -/
def H19Neg2 : HeegnerPrime Kneg2 19 where
  𝔫 := Ideal.span {π19Neg2}
  𝔫' := Ideal.span {π19Neg2'}
  absNorm_𝔫 := absNorm_π19Neg2
  absNorm_𝔫' := absNorm_π19Neg2'

theorem H19Neg2_mul : H19Neg2.𝔫 * H19Neg2.𝔫' = Ideal.span {(19 : 𝓞 Kneg2)} := by
  change Ideal.span {π19Neg2} * Ideal.span {π19Neg2'} = _
  rw [Ideal.span_singleton_mul_span_singleton, π19Neg2_mul]

theorem H19Neg2_ne : H19Neg2.𝔫 ≠ H19Neg2.𝔫' := by
  intro heq
  change Ideal.span {π19Neg2} = Ideal.span {π19Neg2'} at heq
  have hmem : (2 : 𝓞 Kneg2) ∈ Ideal.span {π19Neg2} := by
    have h1 : π19Neg2 ∈ Ideal.span {π19Neg2} := Ideal.subset_span rfl
    have h2 : π19Neg2' ∈ Ideal.span {π19Neg2} := heq ▸ Ideal.subset_span rfl
    have hsum : π19Neg2 + π19Neg2' = (2 : 𝓞 Kneg2) := by simp [π19Neg2, π19Neg2']; ring
    rw [← hsum]
    exact Ideal.add_mem _ h1 h2
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hnorm := congrArg (fun x : 𝓞 Kneg2 ↦ (Algebra.norm ℤ x).natAbs) hc
  rw [map_mul, Int.natAbs_mul] at hnorm
  have h2 : (Algebra.norm ℤ (2 : 𝓞 Kneg2)).natAbs = 4 := by
    have h2e : (2 : 𝓞 Kneg2) = ((2 : ℤ) : 𝓞 Kneg2) + ((0 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by simp
    rw [h2e, algebraNorm_int_coords_Kneg2]; norm_num
  have h19 : (Algebra.norm ℤ π19Neg2).natAbs = 19 := by
    rw [← Ideal.absNorm_span_singleton]; exact absNorm_π19Neg2
  rw [h2, h19] at hnorm
  have hdvd : 19 ∣ 4 := ⟨(Algebra.norm ℤ c).natAbs, hnorm⟩
  norm_num at hdvd

/-- The conductor-1 CM base point `τ₁₉ = (−6 + i√2)/19 ∈ ℍ`. -/
def tau19Neg2 : ℍ :=
  ⟨(-6 + s2C) / 19, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩

@[simp]
theorem coe_tau19Neg2 : (tau19Neg2 : ℂ) = (-6 + s2C) / 19 := rfl

theorem hlat_top_19 :
    ((scaleGL 19 • tau19Neg2).periodPair.lattice : Set ℂ) =
      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 6 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 6 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul,
      coe_tau19Neg2]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 6 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2)
    rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul,
      coe_tau19Neg2]
    push_cast; ring

theorem hlat_bot_19 :
    (((Units.mk0 (19 : ℂ) (by norm_num)) • tau19Neg2.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H19Neg2.𝔫' : Set (𝓞 Kneg2))) := by
  have hπ' : (π19Neg2' : Kneg2) = ⟨(1 : ℚ), (3 : ℚ)⟩ := by
    simp only [π19Neg2', map_add, map_one, map_mul, map_ofNat, coe_ωIntNeg2]
    ext <;> simp
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 := ⟨⟨(n : ℚ), ((m - 3 * n : ℤ) : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(π19Neg2' * c : 𝓞 Kneg2),
      ⟨π19Neg2' * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((π19Neg2' * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((19 * n - 6 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (π19Neg2' : Kneg2) * (c : Kneg2) = _
      rw [hπ']
      change (⟨1, 3⟩ : Kneg2) * ⟨(n : ℚ), ((m - 3 * n : ℤ) : ℚ)⟩ = _
      ext
      · change (1 : ℚ) * (n : ℤ) + (-2) * 3 * (m - 3 * n : ℤ) = (19 * n - 6 * m : ℤ)
        push_cast; ring
      · change (1 : ℚ) * (m - 3 * n : ℤ) + 3 * (n : ℤ) + 0 * 3 * (m - 3 * n : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg2 ((π19Neg2' * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau19Neg2]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨3 * a + b, a, ?_⟩
    have hpc : ((π19Neg2' * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((a - 6 * b : ℤ) : ℚ), ((3 * a + b : ℤ) : ℚ)⟩ := by
      change (π19Neg2' : Kneg2) * (c : Kneg2) = _
      rw [hπ', hab]
      ext
      · change (1 : ℚ) * a + (-2) * 3 * b = (a - 6 * b : ℤ); push_cast; ring
      · change (1 : ℚ) * b + 3 * a + 0 * 3 * b = (3 * a + b : ℤ); push_cast; ring
    change _ = ιKneg2 ((π19Neg2' * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau19Neg2]
    push_cast; ring

/-! ## Level `17` in `Kneg2`: `H17Neg2` and `tau17Neg2 = (−7 + i√2)/17` -/

/-- `π₁₇ = 3 − 2ω ∈ 𝓞 Kneg2` (norm `17`). -/
def π17Neg2 : 𝓞 Kneg2 := 3 - 2 * ωIntNeg2

/-- `π₁₇' = 3 + 2ω ∈ 𝓞 Kneg2` (norm `17`). -/
def π17Neg2' : 𝓞 Kneg2 := 3 + 2 * ωIntNeg2

theorem π17Neg2_mul : π17Neg2 * π17Neg2' = (17 : 𝓞 Kneg2) := by
  have hsq := ωIntNeg2_sq
  simp only [π17Neg2, π17Neg2']
  linear_combination -4 * hsq

theorem absNorm_π17Neg2 : Ideal.absNorm (Ideal.span {π17Neg2}) = 17 := by
  rw [Ideal.absNorm_span_singleton]
  have h : π17Neg2 = ((3 : ℤ) : 𝓞 Kneg2) + ((-2 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by
    simp [π17Neg2]; ring
  rw [h, algebraNorm_int_coords_Kneg2]
  norm_num

theorem absNorm_π17Neg2' : Ideal.absNorm (Ideal.span {π17Neg2'}) = 17 := by
  rw [Ideal.absNorm_span_singleton]
  have h : π17Neg2' = ((3 : ℤ) : 𝓞 Kneg2) + ((2 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by
    simp [π17Neg2']
  rw [h, algebraNorm_int_coords_Kneg2]
  norm_num

/-- The split Heegner prime above `17` in `Kneg2 = ℚ(√−2)`: `𝔫 = (3 − 2ω)`, `𝔫' = (3 + 2ω)`. -/
def H17Neg2 : HeegnerPrime Kneg2 17 where
  𝔫 := Ideal.span {π17Neg2}
  𝔫' := Ideal.span {π17Neg2'}
  absNorm_𝔫 := absNorm_π17Neg2
  absNorm_𝔫' := absNorm_π17Neg2'

theorem H17Neg2_mul : H17Neg2.𝔫 * H17Neg2.𝔫' = Ideal.span {(17 : 𝓞 Kneg2)} := by
  change Ideal.span {π17Neg2} * Ideal.span {π17Neg2'} = _
  rw [Ideal.span_singleton_mul_span_singleton, π17Neg2_mul]

theorem H17Neg2_ne : H17Neg2.𝔫 ≠ H17Neg2.𝔫' := by
  intro heq
  change Ideal.span {π17Neg2} = Ideal.span {π17Neg2'} at heq
  have hmem : (6 : 𝓞 Kneg2) ∈ Ideal.span {π17Neg2} := by
    have h1 : π17Neg2 ∈ Ideal.span {π17Neg2} := Ideal.subset_span rfl
    have h2 : π17Neg2' ∈ Ideal.span {π17Neg2} := heq ▸ Ideal.subset_span rfl
    have hsum : π17Neg2 + π17Neg2' = (6 : 𝓞 Kneg2) := by simp [π17Neg2, π17Neg2']; ring
    rw [← hsum]
    exact Ideal.add_mem _ h1 h2
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hnorm := congrArg (fun x : 𝓞 Kneg2 ↦ (Algebra.norm ℤ x).natAbs) hc
  rw [map_mul, Int.natAbs_mul] at hnorm
  have h6 : (Algebra.norm ℤ (6 : 𝓞 Kneg2)).natAbs = 36 := by
    have h6e : (6 : 𝓞 Kneg2) = ((6 : ℤ) : 𝓞 Kneg2) + ((0 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by simp
    rw [h6e, algebraNorm_int_coords_Kneg2]; norm_num
  have h17 : (Algebra.norm ℤ π17Neg2).natAbs = 17 := by
    rw [← Ideal.absNorm_span_singleton]; exact absNorm_π17Neg2
  rw [h6, h17] at hnorm
  have hdvd : 17 ∣ 36 := ⟨(Algebra.norm ℤ c).natAbs, hnorm⟩
  norm_num at hdvd

/-- The conductor-1 CM base point `τ₁₇ = (−7 + i√2)/17 ∈ ℍ`. -/
def tau17Neg2 : ℍ :=
  ⟨(-7 + s2C) / 17, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩

@[simp]
theorem coe_tau17Neg2 : (tau17Neg2 : ℂ) = (-7 + s2C) / 17 := rfl

theorem hlat_top_17 :
    ((scaleGL 17 • tau17Neg2).periodPair.lattice : Set ℂ) =
      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 7 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 7 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul,
      coe_tau17Neg2]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 7 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2)
    rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul,
      coe_tau17Neg2]
    push_cast; ring

theorem hlat_bot_17 :
    (((Units.mk0 (17 : ℂ) (by norm_num)) • tau17Neg2.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H17Neg2.𝔫' : Set (𝓞 Kneg2))) := by
  have hπ' : (π17Neg2' : Kneg2) = ⟨(3 : ℚ), (2 : ℚ)⟩ := by
    simp only [π17Neg2', map_add, map_mul, map_ofNat, coe_ωIntNeg2]
    ext <;> simp
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 :=
      ⟨⟨((3 * n - m : ℤ) : ℚ), ((m - 2 * n : ℤ) : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(π17Neg2' * c : 𝓞 Kneg2),
      ⟨π17Neg2' * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((π17Neg2' * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((17 * n - 7 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (π17Neg2' : Kneg2) * (c : Kneg2) = _
      rw [hπ']
      change (⟨3, 2⟩ : Kneg2) * ⟨((3 * n - m : ℤ) : ℚ), ((m - 2 * n : ℤ) : ℚ)⟩ = _
      ext
      · change (3 : ℚ) * (3 * n - m : ℤ) + (-2) * 2 * (m - 2 * n : ℤ) = (17 * n - 7 * m : ℤ)
        push_cast; ring
      · change (3 : ℚ) * (m - 2 * n : ℤ) + 2 * (3 * n - m : ℤ) + 0 * 2 * (m - 2 * n : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg2 ((π17Neg2' * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau17Neg2]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨2 * a + 3 * b, a + b, ?_⟩
    have hpc : ((π17Neg2' * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((3 * a - 4 * b : ℤ) : ℚ), ((2 * a + 3 * b : ℤ) : ℚ)⟩ := by
      change (π17Neg2' : Kneg2) * (c : Kneg2) = _
      rw [hπ', hab]
      ext
      · change (3 : ℚ) * a + (-2) * 2 * b = (3 * a - 4 * b : ℤ); push_cast; ring
      · change (3 : ℚ) * b + 2 * a + 0 * 2 * b = (2 * a + 3 * b : ℤ); push_cast; ring
    change _ = ιKneg2 ((π17Neg2' * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau17Neg2]
    push_cast; ring

end TauTrack.HeegnerBridge.Instances
