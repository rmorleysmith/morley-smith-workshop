/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Kolyvagin.Main
import TauTrack.HeegnerBridge.BaseOne.SystemOne
import TauTrack.Heegner.AlgebraicEndomorphism
import TauTrack.HeegnerDenom.CmIdealFourteen
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lightweight `Kneg19 = ℚ(√−19)` arithmetic and singular modulus `j((1 + √−19)/2) = −884736`

Mirrors `Kolyvagin/Main.lean` (`Kneg7`), `HeegnerDenom/SplitNeg7.lean`, `CmIdealFourteen.lean`,
and `SingularModuli.lean` for the class-number-one imaginary quadratic field
`Kneg19 = QuadraticAlgebra ℚ (-5) 1 = ℚ(√−19)` (`ω² = ω − 5`, discriminant `−19`):

* `Kneg19`, `fact_neg19`, `omega_sq_neg19`, `finrank_Kneg19`, `isGalois_Kneg19`,
  `isTotallyComplex_Kneg19`, `discr_Kneg19`, `hdiscr_Kneg19`, `hCl_Kneg19`;
* `s19`, `s19_sq`, `s19_im`, `tau0Neg19`, `coe_tau0Neg19`;
* `ιKneg19`, `ιKneg19_mk`, `galConjKneg19`, `isIntegral_omega_Kneg19`,
  `isIntegral_mk_int_Kneg19`, `exists_int_coords_Kneg19`, `intKneg19`;
* `heegnerPrime_Kneg19_of_split`, `heegnerPrime_Kneg19_mul`, `heegnerPrime_Kneg19_ne` for any
  prime `N = a² + ab + 5b²` with `b ≠ 0` and `N ≠ 19`;
* `j_tau0Neg19_eq : TauCeti.ModularForm.j tau0Neg19 = (-884736 : ℂ)`, proved via
  `hilbertClassPolynomialInt 19` (`j(τ₀) ∈ ℤ` since `h(−19) = 1`) combined with Weber's exact
  identity `(g₀(τ₀)¹² + 16)³ = j(τ₀) g₀(τ₀)¹²` and certified rational bounds on `e^{-π√19}`.
-/

open UpperHalfPlane hiding I
open Complex NumberField QuadraticAlgebra Polynomial
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.BinaryQuadraticForm
open TauTrack.Heegner.AlgebraicEndomorphism TauTrack.HeegnerBridge
open scoped Real NumberField Polynomial

noncomputable section

namespace TauTrack.PrimeLevel

/-! ## 1. Field `Kneg19 = ℚ(√−19)` and basic invariants -/

/-- `X² − X + 5` has no rational roots (discriminant `−19 < 0`). -/
theorem fact_neg19 : Fact (∀ r : ℚ, r ^ 2 ≠ -5 + 1 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg (2 * r - 1)]⟩

attribute [local instance] fact_neg19

/-- The imaginary quadratic field `ℚ(√−19)` as `QuadraticAlgebra ℚ (-5) 1` (`ω² = ω − 5`). -/
abbrev Kneg19 : Type := QuadraticAlgebra ℚ (-5) 1

theorem omega_sq_neg19 : (ω : Kneg19) ^ 2 = ω - 5 := by
  ext <;> simp [pow_two]

theorem finrank_Kneg19 : Module.finrank ℚ Kneg19 = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ Kneg19

theorem isGalois_Kneg19 : IsGalois ℚ Kneg19 := by
  have hD : ¬ IsSquare ((-19 : ℤ) : ℚ) := fun h ↦ by have := h.nonneg; norm_num at this
  have ht : ((2 * (ω : Kneg19) - 1) : Kneg19) ^ 2 = ((-19 : ℤ) : ℚ) := by
    have hω := omega_sq_neg19
    push_cast
    linear_combination 4 * hω
  obtain ⟨σ, hσ, -⟩ := TauTrack.Index11.exists_algEquiv_apply_eq_neg hD ht
  exact Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one ℚ Kneg19 hσ

theorem isTotallyComplex_Kneg19 : IsTotallyComplex Kneg19 := by
  refine NumberField.isTotallyComplex_of_sq_ratCast_of_neg
    (x := (2 * (ω : Kneg19) - 1 : Kneg19)) (r := -19) ?_ (by norm_num)
  have hω := omega_sq_neg19
  simp only [map_neg, map_ofNat]
  linear_combination 4 * hω

attribute [local instance] isGalois_Kneg19 isTotallyComplex_Kneg19

theorem discr_Kneg19 : NumberField.discr Kneg19 = -19 := by
  have : Fact (¬ IsSquare (-19 : ℤ)) :=
    ⟨fun h ↦ by have := h.nonneg; norm_num at this⟩
  have hsf : Squarefree (-19 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  let e : QuadraticAlgebra ℚ ((-19 : ℤ) : ℚ) 0 ≃ₐ[ℚ] Kneg19 :=
    { toFun := fun z ↦ ⟨z.re - z.im, 2 * z.im⟩
      invFun := fun z ↦ ⟨z.re + z.im / 2, z.im / 2⟩
      left_inv := fun z ↦ by ext <;> dsimp <;> ring
      right_inv := fun z ↦ by ext <;> dsimp <;> ring
      map_mul' := fun z w ↦ by
        ext
        · change (z.re * w.re + ((-19 : ℤ) : ℚ) * z.im * w.im) -
              (z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
            (z.re - z.im) * (w.re - w.im) + (-5) * (2 * z.im) * (2 * w.im)
          push_cast; ring
        · change 2 * (z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
            (z.re - z.im) * (2 * w.im) + (2 * z.im) * (w.re - w.im) + 1 * (2 * z.im) * (2 * w.im)
          ring
      map_add' := fun z w ↦ by
        ext
        · change (z.re + w.re) - (z.im + w.im) = (z.re - z.im) + (w.re - w.im); ring
        · change 2 * (z.im + w.im) = 2 * z.im + 2 * w.im; ring
      commutes' := fun r ↦ by
        change (⟨r - 0, 2 * 0⟩ : Kneg19) = ⟨r, 0⟩
        ext <;> simp }
  rw [← NumberField.discr_eq_discr_of_algEquiv (QuadraticAlgebra ℚ ((-19 : ℤ) : ℚ) 0) e]
  exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -19) hsf (by norm_num)

theorem hdiscr_Kneg19 : NumberField.discr Kneg19 ≠ -4 ∧ NumberField.discr Kneg19 ≠ -3 := by
  rw [discr_Kneg19]; norm_num

theorem hCl_Kneg19 : Nat.card (Pic (intAddMulOrder Kneg19 1)) = 1 := by
  rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
  exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
    finrank_Kneg19 discr_Kneg19 (by simp)

/-! ## 2. Complex embedding, Galois conjugation, and ring of integers -/

/-- `i√19 ∈ ℂ`. -/
def s19 : ℂ := Complex.I * (Real.sqrt 19 : ℝ)

theorem s19_sq : s19 ^ 2 = -19 := by
  rw [s19, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s19_im : s19.im = Real.sqrt 19 := by
  simp [s19]

/-- The conductor-1 CM base point `τ₀ = (1 + i√19) / 2 ∈ ℍ`. -/
def tau0Neg19 : ℍ :=
  ⟨(1 + s19) / 2, by simp [s19, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 19)]⟩

@[simp] theorem coe_tau0Neg19 : (tau0Neg19 : ℂ) = (1 + s19) / 2 := rfl

/-- Complex embedding `Kneg19 →+* ℂ` sending `ω ↦ (1 + i√19) / 2` (so `2ω − 1 ↦ i√19`). -/
def ιKneg19 : Kneg19 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((1 + s19) / 2)
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * ((1 + s19) / 2) = 1
    norm_num
  map_zero' := by simp
  map_mul' z w := by
    change ((z.re * w.re + (-5) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 1 * z.im * w.im : ℚ) : ℂ) * ((1 + s19) / 2) =
      ((z.re : ℂ) + (z.im : ℂ) * ((1 + s19) / 2)) * ((w.re : ℂ) + (w.im : ℂ) * ((1 + s19) / 2))
    push_cast
    linear_combination -(z.im : ℂ) * (w.im : ℂ) / 4 * s19_sq
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * ((1 + s19) / 2) = _
    push_cast; ring

theorem ιKneg19_mk (a b : ℚ) :
    ιKneg19 (⟨a, b⟩ : Kneg19) = (a : ℂ) + (b : ℂ) * ((1 + s19) / 2) := rfl

/-- Galois conjugation `a + bω ↦ (a + b) − bω` of `Kneg19 / ℚ`. -/
def galConjKneg19 : Kneg19 ≃ₐ[ℚ] Kneg19 where
  toFun z := ⟨z.re + z.im, -z.im⟩
  invFun z := ⟨z.re + z.im, -z.im⟩
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  map_mul' z w := by
    ext
    · change (z.re * w.re + (-5) * z.im * w.im) + (z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (w.re + w.im) + (-5) * (-z.im) * (-w.im)
      ring
    · change -(z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (-w.im) + (-z.im) * (w.re + w.im) + 1 * (-z.im) * (-w.im)
      ring
  map_add' z w := by ext <;> dsimp <;> ring
  commutes' r := by ext <;> simp

theorem isIntegral_omega_Kneg19 : _root_.IsIntegral ℤ (QuadraticAlgebra.omega : Kneg19) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 5, ?_, ?_⟩
  · have h1 : (Polynomial.X - Polynomial.C 5 : ℤ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    rw [Polynomial.Monic, show Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (5 : ℤ) =
      Polynomial.X ^ 2 + (-(Polynomial.X - Polynomial.C 5)) by ring]
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr h1)).trans_lt
        (by decide))]
    simp
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hω : (QuadraticAlgebra.omega : Kneg19) ^ 2 = QuadraticAlgebra.omega - 5 := omega_sq_neg19
    change (QuadraticAlgebra.omega : Kneg19) ^ 2 - QuadraticAlgebra.omega + 5 = 0
    linear_combination hω

theorem isIntegral_mk_int_Kneg19 (m n : ℤ) :
    _root_.IsIntegral ℤ (⟨(m : ℚ), (n : ℚ)⟩ : Kneg19) := by
  have heq : (⟨(m : ℚ), (n : ℚ)⟩ : Kneg19) = (m : Kneg19) + (n : Kneg19) * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [heq]
  exact _root_.IsIntegral.add (isIntegral_intCast m)
    (_root_.IsIntegral.mul (isIntegral_intCast n) isIntegral_omega_Kneg19)

theorem exists_int_coords_Kneg19 (z : 𝓞 Kneg19) :
    ∃ m n : ℤ, (z : Kneg19) = ⟨(m : ℚ), (n : ℚ)⟩ := by
  have hz : _root_.IsIntegral ℤ (z : Kneg19) := z.2
  have htr_int : _root_.IsIntegral ℤ ((z : Kneg19) + galConjKneg19 (z : Kneg19)) :=
    hz.add (hz.map (galConjKneg19.toAlgHom.restrictScalars ℤ))
  have hnm_int : _root_.IsIntegral ℤ ((z : Kneg19) * galConjKneg19 (z : Kneg19)) :=
    hz.mul (hz.map (galConjKneg19.toAlgHom.restrictScalars ℤ))
  have htr_eq : (z : Kneg19) + galConjKneg19 (z : Kneg19) =
      algebraMap ℚ Kneg19 (2 * (z : Kneg19).re + (z : Kneg19).im) := by
    ext
    · change (z : Kneg19).re + ((z : Kneg19).re + (z : Kneg19).im) =
        2 * (z : Kneg19).re + (z : Kneg19).im; ring
    · change (z : Kneg19).im + (-(z : Kneg19).im) = 0; ring
  have hnm_eq : (z : Kneg19) * galConjKneg19 (z : Kneg19) =
      algebraMap ℚ Kneg19 ((z : Kneg19).re ^ 2 + (z : Kneg19).re * (z : Kneg19).im +
        5 * (z : Kneg19).im ^ 2) := by
    ext
    · change (z : Kneg19).re * ((z : Kneg19).re + (z : Kneg19).im) +
        (-5) * (z : Kneg19).im * (-(z : Kneg19).im) =
        (z : Kneg19).re ^ 2 + (z : Kneg19).re * (z : Kneg19).im + 5 * (z : Kneg19).im ^ 2; ring
    · change (z : Kneg19).re * (-(z : Kneg19).im) +
        (z : Kneg19).im * ((z : Kneg19).re + (z : Kneg19).im) +
        1 * (z : Kneg19).im * (-(z : Kneg19).im) = 0; ring
  have htr_Q : _root_.IsIntegral ℤ (2 * (z : Kneg19).re + (z : Kneg19).im) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg19)).mp (htr_eq ▸ htr_int)
  have hnm_Q : _root_.IsIntegral ℤ ((z : Kneg19).re ^ 2 + (z : Kneg19).re * (z : Kneg19).im +
      5 * (z : Kneg19).im ^ 2) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg19)).mp (hnm_eq ▸ hnm_int)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_Q
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnm_Q
  have ha' : (a : ℚ) = 2 * (z : Kneg19).re + (z : Kneg19).im := ha
  have hb' : (b : ℚ) = (z : Kneg19).re ^ 2 + (z : Kneg19).re * (z : Kneg19).im +
      5 * (z : Kneg19).im ^ 2 := hb
  have h19s : 19 * (z : Kneg19).im ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
    push_cast
    linear_combination 4 * hb'.symm - (a + (2 * (z : Kneg19).re + (z : Kneg19).im)) * ha'.symm
  let s : ℚ := (z : Kneg19).im
  have hs_den : s.den = 1 := by
    have hmul : (19 : ℤ) * s.num ^ 2 = (4 * b - a ^ 2) * (s.den : ℤ) ^ 2 := by
      have h1 : (19 : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
        simpa [s, Rat.num_div_den] using h19s
      have hd0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have h2 : (19 : ℚ) * (s.num : ℚ) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) * (s.den : ℚ) ^ 2 := by
        field_simp at h1; linarith
      exact_mod_cast h2
    have hdvdZ : (s.den : ℤ) ^ 2 ∣ 19 * s.num ^ 2 := ⟨4 * b - a ^ 2, by linarith⟩
    have hdvdN : s.den ^ 2 ∣ 19 * s.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (s.den ^ 2) (s.num.natAbs ^ 2) := s.reduced.symm.pow 2 2
    have hdvd19 : s.den ^ 2 ∣ 19 := hcop.dvd_of_dvd_mul_right hdvdN
    have hle19 : s.den ^ 2 ≤ 19 := Nat.le_of_dvd (by norm_num) hdvd19
    have hpos : 0 < s.den := s.den_pos
    have hlt5 : s.den < 5 := by nlinarith
    have : s.den = 1 ∨ s.den = 2 ∨ s.den = 3 ∨ s.den = 4 := by omega
    rcases this with h1 | h2 | h3 | h4
    · exact h1
    · rw [h2] at hdvd19; norm_num at hdvd19
    · rw [h3] at hdvd19; norm_num at hdvd19
    · rw [h4] at hdvd19; norm_num at hdvd19
  have hs_eq : (z : Kneg19).im = (s.num : ℚ) := by
    change s = (s.num : ℚ); rw [← Rat.num_div_den s, hs_den]; simp
  let n : ℤ := s.num
  have h4b : a ^ 2 + 19 * n ^ 2 = 4 * b := by
    have h1 : ((a ^ 2 + 19 * n ^ 2 : ℤ) : ℚ) = ((4 * b : ℤ) : ℚ) := by
      push_cast at h19s ⊢
      rw [hs_eq] at h19s
      change (a : ℚ) ^ 2 + 19 * (s.num : ℚ) ^ 2 = 4 * (b : ℚ)
      linarith
    exact_mod_cast h1
  have hpar : 2 ∣ (a - n) := by
    have hmod : (a * a + 19 * (n * n)) % 2 = 0 := by
      have hsq : a * a + 19 * (n * n) = 4 * b := by linarith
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
  · change (z : Kneg19).re = (m : ℚ)
    have h1 : (2 : ℚ) * (z : Kneg19).re + (n : ℚ) = (a : ℚ) := by
      rw [← hs_eq]; exact ha'.symm
    have h2 : (a : ℚ) - (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
    linarith
  · exact hs_eq

/-! ## 3. Generic split-prime constructor `heegnerPrime_Kneg19_of_split` -/

private theorem one_le_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have h : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  omega

/-- Principal integer `a + bω ∈ 𝓞 Kneg19` (where `ω = (1 + √−19)/2`). -/
def intKneg19 (a b : ℤ) : 𝓞 Kneg19 := ⟨⟨(a : ℚ), (b : ℚ)⟩, isIntegral_mk_int_Kneg19 a b⟩

private theorem intKneg19_mul_conj {N : ℕ} {a b : ℤ} (hN : a ^ 2 + a * b + 5 * b ^ 2 = (N : ℤ)) :
    intKneg19 a b * intKneg19 (a + b) (-b) = (N : 𝓞 Kneg19) := by
  apply RingOfIntegers.ext
  change (⟨(a : ℚ), (b : ℚ)⟩ : Kneg19) * ⟨((a + b : ℤ) : ℚ), ((-b : ℤ) : ℚ)⟩ = (N : Kneg19)
  have hNK : (N : Kneg19) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg19) N).symm
  rw [hNK]
  ext
  · change (a : ℚ) * ((a + b : ℤ) : ℚ) + (-5) * (b : ℚ) * ((-b : ℤ) : ℚ) = (N : ℚ)
    have hQ : ((a ^ 2 + a * b + 5 * b ^ 2 : ℤ) : ℚ) = (N : ℚ) := by exact_mod_cast hN
    push_cast at hQ ⊢; linarith
  · change (a : ℚ) * ((-b : ℤ) : ℚ) + (b : ℚ) * ((a + b : ℤ) : ℚ) +
      1 * (b : ℚ) * ((-b : ℤ) : ℚ) = 0
    push_cast; ring

private theorem absNorm_span_intKneg19_pair {N : ℕ} (hp : N.Prime) {a b : ℤ}
    (hN : a ^ 2 + a * b + 5 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    Ideal.absNorm (Ideal.span {intKneg19 a b}) = N ∧
    Ideal.absNorm (Ideal.span {intKneg19 (a + b) (-b)}) = N := by
  have hmul : Ideal.span {intKneg19 a b} * Ideal.span {intKneg19 (a + b) (-b)} =
      Ideal.span {(N : 𝓞 Kneg19)} := by
    rw [Ideal.span_singleton_mul_span_singleton, intKneg19_mul_conj hN]
  have hprod : Ideal.absNorm (Ideal.span {intKneg19 a b}) *
      Ideal.absNorm (Ideal.span {intKneg19 (a + b) (-b)}) = N ^ 2 := by
    rw [← map_mul, hmul, Ideal.absNorm_span_singleton]
    have hcast : (N : 𝓞 Kneg19) = algebraMap ℤ (𝓞 Kneg19) (N : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis Kneg19),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, finrank_Kneg19]
    simp [Int.natAbs_pow]
  have hne_one : ∀ a' b' : ℤ, a' ^ 2 + a' * b' + 5 * b' ^ 2 = (N : ℤ) → b' ≠ 0 →
      Ideal.absNorm (Ideal.span {intKneg19 a' b'}) ≠ 1 := by
    intro a' b' hN' hb' h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 Kneg19, intKneg19 a' b' * c = 1 :=
      ⟨(u⁻¹ : (𝓞 Kneg19)ˣ), by rw [← hu, Units.mul_inv]⟩
    have hNc : (N : 𝓞 Kneg19) * c = intKneg19 (a' + b') (-b') := by
      rw [← intKneg19_mul_conj hN', mul_comm (intKneg19 a' b'), mul_assoc, hc, mul_one]
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg19 c
    have hK := congrArg (algebraMap (𝓞 Kneg19) Kneg19) hNc
    change (N : Kneg19) * (c : Kneg19) = (⟨((a' + b' : ℤ) : ℚ), ((-b' : ℤ) : ℚ)⟩ : Kneg19) at hK
    rw [hmn] at hK
    have him := congrArg QuadraticAlgebra.im hK
    have hNK : (N : Kneg19) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg19) N).symm
    rw [hNK] at him
    change (N : ℚ) * (n : ℚ) + 0 * (m : ℚ) + 1 * 0 * (n : ℚ) = ((-b' : ℤ) : ℚ) at him
    have hZ : (N : ℤ) * n = -b' := by
      exact_mod_cast (by linarith : (N : ℚ) * (n : ℚ) = ((-b' : ℤ) : ℚ))
    have hn_ne : n ≠ 0 := by intro hn0; rw [hn0, mul_zero] at hZ; exact hb' (by linarith)
    have hn2 : 1 ≤ n ^ 2 := one_le_sq_of_ne_zero hn_ne
    have hsq : (N : ℤ) ^ 2 ≤ b' ^ 2 := by
      have : ((N : ℤ) * n) ^ 2 = (-b') ^ 2 := congrArg (· ^ 2) hZ
      nlinarith [sq_nonneg (N : ℤ)]
    have h4N : 4 * (N : ℤ) = (2 * a' + b') ^ 2 + 19 * b' ^ 2 := by linarith
    have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hp.two_le
    nlinarith [sq_nonneg (2 * a' + b')]
  have hne1 : Ideal.absNorm (Ideal.span {intKneg19 a b}) ≠ 1 := hne_one a b hN hb
  have hne1' : Ideal.absNorm (Ideal.span {intKneg19 (a + b) (-b)}) ≠ 1 :=
    hne_one (a + b) (-b) (by linarith) (neg_ne_zero.mpr hb)
  have hdvd : Ideal.absNorm (Ideal.span {intKneg19 a b}) ∣ N ^ 2 := ⟨_, hprod.symm⟩
  rw [Nat.dvd_prime_pow hp] at hdvd
  obtain ⟨k, hk2, hk⟩ := hdvd
  have hk1 : k = 1 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (by simpa using hk) hne1
    · rfl
    · rw [hk] at hprod
      have hN2pos : 0 < N ^ 2 := pow_pos hp.pos 2
      have : Ideal.absNorm (Ideal.span {intKneg19 (a + b) (-b)}) = 1 := by nlinarith
      exact absurd this hne1'
  subst hk1
  have ha : Ideal.absNorm (Ideal.span {intKneg19 a b}) = N := by simpa using hk
  refine ⟨ha, ?_⟩
  rw [ha] at hprod
  have hNpos : 0 < N := hp.pos
  nlinarith

/-- **Generic split-prime `HeegnerPrime Kneg19 N`** for any prime `N = a² + ab + 5b²` with `b ≠ 0`:
`𝔫 = (a + bω)`, `𝔫' = ((a + b) − bω)`. -/
def heegnerPrime_Kneg19_of_split {N : ℕ} (hp : N.Prime) (a b : ℤ)
    (hN : a ^ 2 + a * b + 5 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) : HeegnerPrime Kneg19 N where
  𝔫 := Ideal.span {intKneg19 a b}
  𝔫' := Ideal.span {intKneg19 (a + b) (-b)}
  absNorm_𝔫 := (absNorm_span_intKneg19_pair hp hN hb).1
  absNorm_𝔫' := (absNorm_span_intKneg19_pair hp hN hb).2

theorem heegnerPrime_Kneg19_mul {N : ℕ} (hp : N.Prime) (a b : ℤ)
    (hN : a ^ 2 + a * b + 5 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    (heegnerPrime_Kneg19_of_split hp a b hN hb).𝔫 *
      (heegnerPrime_Kneg19_of_split hp a b hN hb).𝔫' = Ideal.span {(N : 𝓞 Kneg19)} := by
  simp only [heegnerPrime_Kneg19_of_split, Ideal.span_singleton_mul_span_singleton,
    intKneg19_mul_conj hN]

theorem heegnerPrime_Kneg19_ne {N : ℕ} (hp : N.Prime) (hN19 : N ≠ 19) (a b : ℤ)
    (hN : a ^ 2 + a * b + 5 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    (heegnerPrime_Kneg19_of_split hp a b hN hb).𝔫 ≠
      (heegnerPrime_Kneg19_of_split hp a b hN hb).𝔫' := by
  intro heq
  have hmem : intKneg19 (a + b) (-b) ∈ Ideal.span {intKneg19 a b} := by
    rw [show Ideal.span {intKneg19 a b} = (heegnerPrime_Kneg19_of_split hp a b hN hb).𝔫 from rfl,
      heq]
    exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hNc : (N : 𝓞 Kneg19) * c = intKneg19 (a + b) (-b) * intKneg19 (a + b) (-b) := by
    calc (N : 𝓞 Kneg19) * c
        = intKneg19 (a + b) (-b) * (intKneg19 a b * c) := by
            rw [← mul_assoc, mul_comm (intKneg19 (a + b) (-b)), intKneg19_mul_conj hN]
      _ = intKneg19 (a + b) (-b) * intKneg19 (a + b) (-b) := by rw [← hc]
  obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg19 c
  have hK := congrArg (algebraMap (𝓞 Kneg19) Kneg19) hNc
  change (N : Kneg19) * (c : Kneg19) =
    (⟨((a + b : ℤ) : ℚ), ((-b : ℤ) : ℚ)⟩ : Kneg19) * ⟨((a + b : ℤ) : ℚ), ((-b : ℤ) : ℚ)⟩ at hK
  rw [hmn] at hK
  have him := congrArg QuadraticAlgebra.im hK
  have hNK : (N : Kneg19) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg19) N).symm
  rw [hNK] at him
  change (N : ℚ) * (n : ℚ) + 0 * (m : ℚ) + 1 * 0 * (n : ℚ) =
    ((a + b : ℤ) : ℚ) * ((-b : ℤ) : ℚ) + ((-b : ℤ) : ℚ) * ((a + b : ℤ) : ℚ) +
      1 * ((-b : ℤ) : ℚ) * ((-b : ℤ) : ℚ) at him
  have hZ : (N : ℤ) * n = -((2 * a + b) * b) := by
    have hQ : ((N : ℤ) * n : ℚ) = ((-((2 * a + b) * b) : ℤ) : ℚ) := by push_cast at him ⊢; linarith
    exact_mod_cast hQ
  have hdvd : (N : ℤ) ∣ (2 * a + b) * b := ⟨-n, by linarith⟩
  have hpZ : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h4N : 4 * (N : ℤ) = (2 * a + b) ^ 2 + 19 * b ^ 2 := by linarith
  have hb2 : 1 ≤ b ^ 2 := one_le_sq_of_ne_zero hb
  rcases hpZ.dvd_or_dvd hdvd with h2ab | hb_dvd
  · obtain ⟨k, hk⟩ := h2ab
    have hk0 : k = 0 := by
      by_contra hk_ne
      have h1 : 1 ≤ k ^ 2 := one_le_sq_of_ne_zero hk_ne
      rw [hk] at h4N
      nlinarith [sq_nonneg ((N : ℤ) - 2), sq_nonneg (N : ℤ)]
    subst hk0
    have h0 : 2 * a + b = 0 := by simpa using hk
    rw [h0] at h4N
    have hN19' : (N : ℤ) ∣ 19 * b ^ 2 := ⟨4, by linarith⟩
    have h4N' : 4 * (N : ℤ) = 19 * b ^ 2 := by linarith
    rcases hpZ.dvd_or_dvd hN19' with h19 | hb2_dvd
    · have : N ∣ 19 := Int.natCast_dvd_natCast.mp h19
      exact hN19 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this)
    · have hb_d : (N : ℤ) ∣ b := hpZ.dvd_of_dvd_pow hb2_dvd
      obtain ⟨t, ht⟩ := hb_d
      have ht0 : t = 0 := by
        by_contra ht_ne
        have h1 : 1 ≤ t ^ 2 := one_le_sq_of_ne_zero ht_ne
        rw [ht] at h4N'
        nlinarith [sq_nonneg (N : ℤ)]
      subst ht0
      exact hb (by simpa using ht)
  · obtain ⟨k, hk⟩ := hb_dvd
    have hk0 : k = 0 := by
      by_contra hk_ne
      have h1 : 1 ≤ k ^ 2 := one_le_sq_of_ne_zero hk_ne
      rw [hk] at h4N
      nlinarith [sq_nonneg (2 * a + b), sq_nonneg (N : ℤ)]
    subst hk0
    exact hb (by simpa using hk)

/-! ## 4. Singular modulus `j((1 + i√19)/2) = −884736` -/

private theorem j_tau0Neg19_eq_intCast : ∃ m : ℤ, TauCeti.ModularForm.j tau0Neg19 = (m : ℂ) := by
  have : NeZero (19 : ℕ) := ⟨by norm_num⟩
  have hform : (⟨1, -1, 5⟩ : BinaryQuadraticForm ℤ) ∈ posDef 19 ⊓ primitiveForms (-19) :=
    ⟨⟨by simp [BinaryQuadraticForm.discrim, discrim], by norm_num⟩,
      ⟨by simp [BinaryQuadraticForm.discrim, discrim], by
        show ({ a := 1, b := -1, c := 5 } : BinaryQuadraticForm ℤ).content = 1
        simp [BinaryQuadraticForm.content]⟩⟩
  have hroot : (hilbertClassPolynomial 19).IsRoot (TauCeti.ModularForm.j tau0Neg19) := by
    rw [isRoot_hilbertClassPolynomial_iff]
    refine ⟨Quotient.mk _ ⟨⟨1, -1, 5⟩, hform⟩, ?_⟩
    change TauCeti.ModularForm.j (BinaryQuadraticForm.root ⟨⟨1, -1, 5⟩, hform.1⟩) =
      TauCeti.ModularForm.j tau0Neg19
    congr 1
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [BinaryQuadraticForm.root, tau0Neg19, s19]
  have hdeg : (hilbertClassPolynomialInt 19).natDegree = 1 := by
    rw [natDegree_hilbertClassPolynomialInt, natDegree_hilbertClassPolynomial,
      TauCeti.card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants (by simp)]
  have hmonic : (hilbertClassPolynomialInt 19).Monic := monic_hilbertClassPolynomialInt 19
  have hlin : hilbertClassPolynomialInt 19 =
      Polynomial.X + Polynomial.C ((hilbertClassPolynomialInt 19).coeff 0) := by
    have h1 := Polynomial.eq_X_add_C_of_degree_le_one
      (Polynomial.degree_le_of_natDegree_le hdeg.le)
    have hc1 : (hilbertClassPolynomialInt 19).coeff 1 = 1 := by
      rw [← hdeg]; exact hmonic.coeff_natDegree
    rw [hc1, map_one, one_mul] at h1
    exact h1
  have hmap : hilbertClassPolynomial 19 =
      Polynomial.X + Polynomial.C (((hilbertClassPolynomialInt 19).coeff 0 : ℤ) : ℂ) := by
    rw [← map_hilbertClassPolynomialInt 19, hlin]
    simp
  rw [Polynomial.IsRoot.def, hmap] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hroot
  exact ⟨-(hilbertClassPolynomialInt 19).coeff 0, by push_cast; linear_combination hroot⟩

private theorem tprod_real_one_add_tail_bounds {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1 / 4) :
    1 - 2 * A ^ 2 ≤ ∏' n : ℕ, (1 + (-A) ^ (n + 2)) ∧
      ∏' n : ℕ, (1 + (-A) ^ (n + 2)) ≤ 1 + 2 * A ^ 2 := by
  have hsum : Summable (fun n : ℕ ↦ A ^ (n + 2)) := by
    have heq : (fun n : ℕ ↦ A ^ (n + 2)) = fun n ↦ A ^ n * A ^ 2 := funext fun n ↦ pow_add A n 2
    rw [heq]
    exact (summable_geometric_of_lt_one hA0.le (by linarith)).mul_right (A ^ 2)
  have htsum : ∑' n : ℕ, A ^ (n + 2) = A ^ 2 / (1 - A) := by
    simp_rw [pow_add, mul_comm (A ^ _) (A ^ 2)]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hA0.le (by linarith), div_eq_mul_inv]
  have htsum_le : ∑' n : ℕ, A ^ (n + 2) ≤ (4 / 3 : ℝ) * A ^ 2 := by
    rw [htsum]
    have h1 : (0 : ℝ) < 1 - A := by linarith
    rw [div_le_iff₀ h1]
    nlinarith [sq_nonneg A]
  have hmul : Multipliable (fun n : ℕ ↦ 1 + (-A) ^ (n + 2)) := by
    refine Real.multipliable_one_add_of_summable ?_
    refine hsum.of_norm_bounded (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hA0]
  have hpos_term : ∀ n : ℕ, 0 ≤ 1 + (-A) ^ (n + 2) := fun n ↦ by
    have hle : |(-A) ^ (n + 2)| ≤ A := by
      rw [abs_pow, abs_neg, abs_of_pos hA0]
      exact pow_le_of_le_one hA0.le (by linarith) (by omega)
    linarith [neg_abs_le ((-A) ^ (n + 2))]
  have hpart_lo : ∀ N : ℕ, 1 - ∑ n ∈ Finset.range N, A ^ (n + 2) ≤
      ∏ n ∈ Finset.range N, (1 + (-A) ^ (n + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hterm : 1 - A ^ (N + 2) ≤ 1 + (-A) ^ (N + 2) := by
        have h1 : -A ^ (N + 2) ≤ (-A) ^ (N + 2) := by
          have := neg_abs_le ((-A) ^ (N + 2))
          rw [abs_pow, abs_neg, abs_of_pos hA0] at this
          linarith
        linarith
      have hnn : 0 ≤ 1 - A ^ (N + 2) := by
        have : A ^ (N + 2) ≤ A := pow_le_of_le_one hA0.le (by linarith) (by omega)
        linarith
      have hs_nn : 0 ≤ ∑ n ∈ Finset.range N, A ^ (n + 2) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hA0.le _
      have hmul_le : (1 - ∑ n ∈ Finset.range N, A ^ (n + 2)) * (1 - A ^ (N + 2)) ≤
          (∏ n ∈ Finset.range N, (1 + (-A) ^ (n + 2))) * (1 + (-A) ^ (N + 2)) := by
        calc (1 - ∑ n ∈ Finset.range N, A ^ (n + 2)) * (1 - A ^ (N + 2))
            ≤ (∏ n ∈ Finset.range N, (1 + (-A) ^ (n + 2))) * (1 - A ^ (N + 2)) :=
              mul_le_mul_of_nonneg_right ih hnn
          _ ≤ (∏ n ∈ Finset.range N, (1 + (-A) ^ (n + 2))) * (1 + (-A) ^ (N + 2)) :=
              mul_le_mul_of_nonneg_left hterm (Finset.prod_nonneg fun i _ ↦ hpos_term i)
      nlinarith [mul_nonneg hs_nn (pow_nonneg hA0.le (N + 2))]
  have hpart_hi : ∀ N : ℕ, ∏ n ∈ Finset.range N, (1 + (-A) ^ (n + 2)) ≤
      Real.exp (∑ n ∈ Finset.range N, A ^ (n + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      have hterm : 1 + (-A) ^ (N + 2) ≤ Real.exp (A ^ (N + 2)) := by
        have hle : (-A) ^ (N + 2) ≤ A ^ (N + 2) := by
          have := le_abs_self ((-A) ^ (N + 2))
          rw [abs_pow, abs_neg, abs_of_pos hA0] at this
          exact this
        linarith [Real.add_one_le_exp (A ^ (N + 2))]
      exact mul_le_mul ih hterm (hpos_term N) (Real.exp_pos _).le
  have htend_prod := hmul.hasProd.tendsto_prod_nat
  have htend_sum := hsum.hasSum.tendsto_sum_nat
  constructor
  · have hlo_lim : 1 - ∑' n : ℕ, A ^ (n + 2) ≤ ∏' n : ℕ, (1 + (-A) ^ (n + 2)) :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.sub htend_sum) htend_prod
        (Filter.Eventually.of_forall hpart_lo)
    nlinarith [sq_nonneg A]
  · have hhi_lim : ∏' n : ℕ, (1 + (-A) ^ (n + 2)) ≤ Real.exp (∑' n : ℕ, A ^ (n + 2)) :=
      le_of_tendsto_of_tendsto htend_prod (Real.continuous_exp.continuousAt.tendsto.comp htend_sum)
        (Filter.Eventually.of_forall hpart_hi)
    have hsm : ∑' n : ℕ, A ^ (n + 2) ≤ 1 / 4 := by nlinarith [sq_nonneg A]
    have hexp_le : Real.exp (∑' n : ℕ, A ^ (n + 2)) ≤ 1 + (3 / 2 : ℝ) * ∑' n : ℕ, A ^ (n + 2) := by
      have hq := Real.exp_bound (x := ∑' n : ℕ, A ^ (n + 2)) (n := 2) (by
        rw [abs_of_nonneg (tsum_nonneg fun _ ↦ pow_nonneg hA0.le _)]; linarith) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hq
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hq
      have hts_nn : 0 ≤ ∑' n : ℕ, A ^ (n + 2) := tsum_nonneg fun _ ↦ pow_nonneg hA0.le _
      have habs := (abs_sub_le_iff.mp hq).1
      rw [abs_of_nonneg hts_nn] at habs
      nlinarith
    linarith

private theorem exp_pi_sqrt19_bounds :
    (4427398413 / 5000 : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 19) ∧
      Real.exp (Real.pi * Real.sqrt 19) ≤ (8854799273 / 10000 : ℝ) := by
  have hs_lo : (4.3588989435 : ℝ) < Real.sqrt 19 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 19 < (4.3588989436 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  set t : ℝ := Real.pi * Real.sqrt 19 / 32
  have ht_lo : (427933903 / 1000000000 : ℝ) ≤ t := by
    have : (3.14159265358979323846 : ℝ) * 4.3588989435 < Real.pi * Real.sqrt 19 :=
      mul_lt_mul'' hpi_lo hs_lo (by norm_num) (by norm_num)
    simp only [t]; linarith
  have ht_hi : t ≤ (427933904 / 1000000000 : ℝ) := by
    have : Real.pi * Real.sqrt 19 < (3.14159265358979323847 : ℝ) * 4.3588989436 :=
      mul_lt_mul'' hpi_hi hs_hi (by positivity) (by positivity)
    simp only [t]; linarith
  have he_lo0 : (1534084679 / 1000000000 : ℝ) ≤ Real.exp t := by
    calc (1534084679 / 1000000000 : ℝ)
        ≤ ∑ k ∈ Finset.range 10, (427933903 / 1000000000 : ℝ) ^ k / (k.factorial : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
      _ ≤ Real.exp (427933903 / 1000000000 : ℝ) :=
          Real.sum_le_exp_of_nonneg (by norm_num) 10
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht_lo
  have he_hi0 : Real.exp t ≤ (1534084681 / 1000000000 : ℝ) := by
    have hb := Real.exp_bound (x := (427933904 / 1000000000 : ℝ)) (n := 10)
      (by norm_num) (by norm_num)
    have hup : Real.exp (427933904 / 1000000000 : ℝ) ≤ (1534084681 / 1000000000 : ℝ) := by
      have habs := (abs_sub_le_iff.mp hb).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at habs
      linarith
    exact (Real.exp_le_exp.mpr ht_hi).trans hup
  have hexp32 : Real.exp (Real.pi * Real.sqrt 19) = Real.exp t ^ 32 := by
    rw [← Real.exp_natCast_mul]; congr 1; simp only [t]; push_cast; ring
  rw [hexp32]
  have h2_lo : (11767079 / 5000000 : ℝ) ≤ Real.exp t ^ 2 := by nlinarith
  have h2_hi : Real.exp t ^ 2 ≤ (235341581 / 100000000 : ℝ) := by nlinarith
  have h4_lo : (55385659 / 10000000 : ℝ) ≤ Real.exp t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; nlinarith
  have h4_hi : Real.exp t ^ 4 ≤ (2769283 / 500000 : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; nlinarith
  have h8_lo : (479308 / 15625 : ℝ) ≤ Real.exp t ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul]; nlinarith
  have h8_hi : Real.exp t ^ 8 ≤ (15337857 / 500000 : ℝ) := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul]; nlinarith
  have h16_lo : (9409993 / 10000 : ℝ) ≤ Real.exp t ^ 16 := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul]; nlinarith
  have h16_hi : Real.exp t ^ 16 ≤ (94099943 / 100000 : ℝ) := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul]; nlinarith
  rw [show (32 : ℕ) = 16 * 2 from rfl, pow_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem one_sub_pow24_bounds {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1 / 1000) :
    1 - 24 * A ≤ (1 - A) ^ 24 ∧ (1 - A) ^ 24 ≤ 1 - 24 * A + 300 * A ^ 2 := by
  constructor
  · have h := one_add_mul_le_pow (a := -A) (by linarith) 24
    push_cast at h
    rw [← sub_eq_add_neg] at h
    linarith
  · have h3 : (1 - A) ^ 3 ≤ 1 - 3 * A + 3 * A ^ 2 := by nlinarith [pow_nonneg hA0 3]
    have h6 : (1 - A) ^ 6 ≤ 1 - 6 * A + 16 * A ^ 2 := by
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul]
      have hsq : ((1 - A) ^ 3) ^ 2 ≤ (1 - 3 * A + 3 * A ^ 2) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (by linarith) 3) h3 2
      nlinarith [sq_nonneg A, pow_nonneg hA0 3, pow_nonneg hA0 4]
    have h12 : (1 - A) ^ 12 ≤ 1 - 12 * A + 70 * A ^ 2 := by
      rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul]
      have hsq : ((1 - A) ^ 6) ^ 2 ≤ (1 - 6 * A + 16 * A ^ 2) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (by linarith) 6) h6 2
      nlinarith [sq_nonneg A, pow_nonneg hA0 3, pow_nonneg hA0 4]
    rw [show (24 : ℕ) = 12 * 2 from rfl, pow_mul]
    have hsq : ((1 - A) ^ 12) ^ 2 ≤ (1 - 12 * A + 70 * A ^ 2) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (by linarith) 12) h12 2
    nlinarith [sq_nonneg A, pow_nonneg hA0 3, pow_nonneg hA0 4]

private theorem one_add_two_sq_pow24_le {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1 / 1000) :
    (1 + 2 * A ^ 2) ^ 24 ≤ 1 + 75 * A ^ 2 := by
  set y : ℝ := A ^ 2
  have hy0 : 0 ≤ y := sq_nonneg A
  have hy1 : y ≤ 1 / 1000000 := by simp only [y]; nlinarith
  have h2 : (1 + 2 * y) ^ 2 ≤ 1 + 5 * y := by nlinarith
  have h4 : (1 + 2 * y) ^ 4 ≤ 1 + 11 * y := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    have hsq := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith
  have h8 : (1 + 2 * y) ^ 8 ≤ 1 + 23 * y := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    have hsq := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have h16 : (1 + 2 * y) ^ 16 ≤ 1 + 47 * y := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul]
    have hsq := pow_le_pow_left₀ (by positivity) h8 2
    nlinarith
  have h24 : (1 + 2 * y) ^ 24 = (1 + 2 * y) ^ 16 * (1 + 2 * y) ^ 8 := by rw [← pow_add]
  have hprod : (1 + 2 * y) ^ 16 * (1 + 2 * y) ^ 8 ≤ (1 + 47 * y) * (1 + 23 * y) :=
    mul_le_mul h16 h8 (by positivity) (by positivity)
  nlinarith

private theorem u_bounds_of_factors {A P1 P2 : ℝ}
    (hA_lo : (11293310 / 10000000000000 : ℝ) ≤ A)
    (hA_hi : A ≤ (11293315 / 10000000000000 : ℝ))
    (hP1_lo : 1 - 24 * A ≤ P1) (hP1_hi : P1 ≤ 1 - 24 * A + 300 * A ^ 2)
    (hP2_lo : 1 - 48 * A ^ 2 ≤ P2) (hP2_hi : P2 ≤ 1 + 75 * A ^ 2) :
    (4625613 / 1000000000 : ℝ) ≤ 4096 * A * P1 * P2 ∧
      4096 * A * P1 * P2 ≤ (4625617 / 1000000000 : ℝ) := by
  have hA2_hi : A ^ 2 ≤ (1 / 500000 : ℝ) ^ 2 := by nlinarith
  have hP1_lo' : (9999728 / 10000000 : ℝ) ≤ P1 := by linarith
  have hP1_hi' : P1 ≤ (9999730 / 10000000 : ℝ) := by nlinarith
  have hP2_lo' : (999999999 / 1000000000 : ℝ) ≤ P2 := by linarith
  have hP2_hi' : P2 ≤ (1000000001 / 1000000000 : ℝ) := by linarith
  constructor
  · have h1 : (4096 * (11293310 / 10000000000000 : ℝ)) * (9999728 / 10000000 : ℝ) ≤
        (4096 * A) * P1 := mul_le_mul (by linarith) hP1_lo' (by norm_num) (by linarith)
    have h2 : (4096 * (11293310 / 10000000000000 : ℝ)) * (9999728 / 10000000 : ℝ) *
        (999999999 / 1000000000 : ℝ) ≤ (4096 * A * P1) * P2 :=
      mul_le_mul h1 hP2_lo' (by norm_num) (by linarith)
    exact le_trans (by norm_num) h2
  · have h1 : (4096 * A) * P1 ≤
        (4096 * (11293315 / 10000000000000 : ℝ)) * (9999730 / 10000000 : ℝ) :=
      mul_le_mul (by linarith) hP1_hi' (by linarith) (by norm_num)
    have h2 : (4096 * A * P1) * P2 ≤
        (4096 * (11293315 / 10000000000000 : ℝ)) * (9999730 / 10000000 : ℝ) *
        (1000000001 / 1000000000 : ℝ) :=
      mul_le_mul h1 hP2_hi' (by linarith) (by norm_num)
    exact h2.trans (by norm_num)

private theorem int_eq_of_weber_bounds {m : ℤ} {u : ℝ}
    (hweberR : (16 - u) ^ 3 = -(m : ℝ) * u)
    (hu_lo : (4625613 / 1000000000 : ℝ) ≤ u) (hu_hi : u ≤ (4625617 / 1000000000 : ℝ)) :
    m = -884736 := by
  have hm_gt : (-884737 : ℝ) < (m : ℝ) := by
    have hcub : (16 - u) ^ 3 ≤ (16 - (4625613 / 1000000000 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnum : (16 - (4625613 / 1000000000 : ℝ)) ^ 3 < 884737 * (4625613 / 1000000000 : ℝ) := by
      norm_num
    nlinarith
  have hm_lt : (m : ℝ) < (-884735 : ℝ) := by
    have hcub : (16 - (4625617 / 1000000000 : ℝ)) ^ 3 ≤ (16 - u) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hnum : 884735 * (4625617 / 1000000000 : ℝ) < (16 - (4625617 / 1000000000 : ℝ)) ^ 3 := by
      norm_num
    nlinarith
  have hm_gtZ : (-884737 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_ltZ : m < (-884735 : ℤ) := by exact_mod_cast hm_lt
  omega

/-- **`j((1 + i√19)/2) = −884736` (`= (−96)³`)**. -/
theorem j_tau0Neg19_eq : TauCeti.ModularForm.j tau0Neg19 = (-884736 : ℂ) := by
  obtain ⟨m, hm⟩ := j_tau0Neg19_eq_intCast
  rw [hm]
  congr 1
  set A : ℝ := Real.exp (-(Real.pi * Real.sqrt 19))
  have hA_pos : 0 < A := Real.exp_pos _
  obtain ⟨hea_lo, hea_hi⟩ := exp_pi_sqrt19_bounds
  have hA_inv : A = (Real.exp (Real.pi * Real.sqrt 19))⁻¹ := Real.exp_neg _
  have hA_lo : (11293310 / 10000000000000 : ℝ) ≤ A := by
    rw [hA_inv, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have hA_hi : A ≤ (11293315 / 10000000000000 : ℝ) := by
    rw [hA_inv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hq : cexp (2 * Real.pi * Complex.I * (tau0Neg19 : ℂ)) = ((-A : ℝ) : ℂ) := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (tau0Neg19 : ℂ) =
        (Real.pi : ℂ) * Complex.I + ((-(Real.pi * Real.sqrt 19) : ℝ) : ℂ) := by
      simp only [coe_tau0Neg19, s19]
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Real.pi : ℂ) * (Real.sqrt 19 : ℂ) * hI2
    rw [harg, Complex.exp_add, Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi,
      ← Complex.ofReal_exp]
    simp [A]
  have hmulR : Multipliable (fun n : ℕ ↦ (1 : ℝ) + (-A) ^ (n + 1)) := by
    refine Real.multipliable_one_add_of_summable ?_
    have hsum : Summable (fun n : ℕ ↦ A ^ (n + 1)) := by
      have heq : (fun n : ℕ ↦ A ^ (n + 1)) = fun n ↦ A ^ n * A := funext fun n ↦ pow_succ A n
      rw [heq]
      exact (summable_geometric_of_lt_one hA_pos.le (by linarith)).mul_right A
    refine hsum.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hA_pos]
  have hmulR_tail : Multipliable (fun n : ℕ ↦ (1 : ℝ) + (-A) ^ (n + 2)) := by
    refine Real.multipliable_one_add_of_summable ?_
    have hsum : Summable (fun n : ℕ ↦ A ^ (n + 2)) := by
      have heq : (fun n : ℕ ↦ A ^ (n + 2)) = fun n ↦ A ^ n * A ^ 2 := funext fun n ↦ pow_add A n 2
      rw [heq]
      exact (summable_geometric_of_lt_one hA_pos.le (by linarith)).mul_right (A ^ 2)
    refine hsum.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hA_pos]
  have hprod_peel : ∏' n : ℕ, ((1 : ℝ) + (-A) ^ (n + 1)) =
      (1 - A) * ∏' n : ℕ, ((1 : ℝ) + (-A) ^ (n + 2)) := by
    have ht1 := hmulR.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have ht2 := hmulR_tail.hasProd.tendsto_prod_nat.const_mul (1 - A)
    have hfun : (fun N : ℕ ↦ ∏ n ∈ Finset.range (N + 1), ((1 : ℝ) + (-A) ^ (n + 1))) =
        fun N : ℕ ↦ (1 - A) * ∏ n ∈ Finset.range N, ((1 : ℝ) + (-A) ^ (n + 2)) := by
      funext N
      rw [Finset.prod_range_succ', mul_comm]
      simp [pow_one, sub_eq_add_neg, add_assoc]
    exact tendsto_nhds_unique ht1 (by simpa only [Function.comp_def, hfun] using ht2)
  have hofReal_prod : (∏' n : ℕ, (1 + ((-A : ℝ) : ℂ) ^ (n + 1))) =
      ((∏' n : ℕ, ((1 : ℝ) + (-A) ^ (n + 1)) : ℝ) : ℂ) := by
    have hfun : (fun n : ℕ ↦ (1 : ℂ) + ((-A : ℝ) : ℂ) ^ (n + 1)) =
        fun n ↦ (((1 : ℝ) + (-A) ^ (n + 1) : ℝ) : ℂ) := by
      funext n; push_cast; rfl
    rw [hfun]
    exact (hmulR.hasProd.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal).tprod_eq
  let Ptail : ℝ := ∏' n : ℕ, ((1 : ℝ) + (-A) ^ (n + 2))
  let u : ℝ := 4096 * A * (1 - A) ^ 24 * Ptail ^ 24
  have hg12 : siegelFunction ![0, 1 / 2] (tau0Neg19 : ℂ) ^ 12 = ((-u : ℝ) : ℂ) := by
    rw [siegelFunction_zero_half_pow_twelve tau0Neg19.im_pos, hq, hofReal_prod, hprod_peel]
    change (4096 : ℂ) * ((-A : ℝ) : ℂ) * (((1 - A) * Ptail : ℝ) : ℂ) ^ 24 = ((-u : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, mul_pow, show (4096 : ℂ) = ((4096 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    simp only [u]
    rw [mul_neg, neg_mul, mul_assoc (4096 * A)]
  have hweber := siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three tau0Neg19
  rw [hg12, hm] at hweber
  have hweberR : (16 - u) ^ 3 = -(m : ℝ) * u := by
    have h1 : (((-u + 16 : ℝ) ^ 3 : ℝ) : ℂ) = (((m : ℝ) * (-u) : ℝ) : ℂ) := by
      simpa using hweber
    have h2 : (-u + 16 : ℝ) ^ 3 = (m : ℝ) * (-u) := Complex.ofReal_injective h1
    linarith
  obtain ⟨ht_lo, ht_hi⟩ := tprod_real_one_add_tail_bounds hA_pos (by linarith)
  obtain ⟨h1mA_lo, h1mA_hi⟩ := one_sub_pow24_bounds hA_pos.le (by linarith)
  have hPt_lo : 1 - 48 * A ^ 2 ≤ Ptail ^ 24 := by
    have h1 : (1 - 2 * A ^ 2) ^ 24 ≤ Ptail ^ 24 := pow_le_pow_left₀ (by nlinarith) ht_lo 24
    have h2 := one_add_mul_le_pow (a := -(2 * A ^ 2)) (by nlinarith) 24
    push_cast at h2
    rw [← sub_eq_add_neg] at h2
    linarith
  have hPt_hi : Ptail ^ 24 ≤ 1 + 75 * A ^ 2 :=
    (pow_le_pow_left₀ (by nlinarith) ht_hi 24).trans (one_add_two_sq_pow24_le hA_pos.le (by linarith))
  obtain ⟨hu_lo, hu_hi⟩ := u_bounds_of_factors hA_lo hA_hi h1mA_lo h1mA_hi hPt_lo hPt_hi
  exact int_eq_of_weber_bounds hweberR hu_lo hu_hi

end TauTrack.PrimeLevel
