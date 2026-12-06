import TauTrack.S73.ChowlaSelbergGamma
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding

/-!
# `η` at the nine imaginary quadratic fields of class number one

`ChowlaSelbergGamma` proved, for an imaginary quadratic field `K` of discriminant `−D` with
`h = 1` and `w` roots of unity, and `z` in the upper half-plane with `𝓞_K` homothetic to
`ℤ + ℤ z`,

`4π Im z |η(z)|⁴ = D^{−1/2} (Π_{0<a<D} Γ(a/D)^{(−D/a)})^{w/2}`.

Here it is made explicit for the nine fields `D = 3, 4, 7, 8, 11, 19, 43, 67, 163` of class
number one (Heegner 1952, Baker and Stark 1966–67 for the completeness of the list, which is not
used here). Each field is Tau Ceti's model `ℚ(√d)`, `d = −3, −1, −7, −2, −11, −19, −43, −67,
−163`:

* `image_one_eq_span_half`, `image_one_eq_span`: the distinguished complex embedding sends `𝓞_K`
  onto `ℤ + ℤ (1 + √d)/2` (`d ≡ 1 mod 4`) or `ℤ + ℤ √d` (`d = −1, −2`), from Tau Ceti's integral
  models `ringOfIntegersEquivHalf`, `ringOfIntegersEquiv`.
* `classNumber_eq_one_of`: class number one is a count of primitive reduced forms of discriminant
  `−D` (Tau Ceti's `classNumber_eq_card_primitiveReducedForms_of_discr_eq`), checked by
  `decide +kernel`; for `D = 163` the only reduced form is `x² + xy + 41y²`.
* `eta_3`, `eta_4`, `eta_7`, `eta_8`, `eta_11`, `eta_19`, `eta_43`, `eta_67`, `eta_163`: the
  Chowla–Selberg values, with `w = 6, 4` at `D = 3, 4` and `w = 2` otherwise.
* `norm_eta_I_pow_four`, `norm_eta_rho_pow_four`, `eta_I`: with the reflection formula, the
  classical `η(i) = Γ(1/4)/(2π^{3/4})` and `|η(ρ)| = 3^{1/8} Γ(1/3)^{3/2}/(2π)`.

The value at `D = 8` is `η(√−2)` once more, now as a corollary of the general theorem; S73
§8.26–§8.28 found it by theta-AGM and by Lerch at level eight.
-/

open Complex NumberField NumberField.Units
open scoped Real NumberField nonZeroDivisors ModularForm

namespace TauTrack.S73.ChowlaSelbergHeegner

open TauTrack.S73.ChowlaSelbergGamma
open TauCeti (kroneckerSym)

section Model

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- **`σ(𝓞_K) = ℤ + ℤ (1 + √d)/2`** for `d ≡ 1 (mod 4)`, `d < 0`, under Tau Ceti's distinguished
complex embedding of `ℚ(√d)`. -/
theorem image_one_eq_span_half (hsf : Squarefree d) (hd4 : d % 4 = 1) (hd : (d : ℚ) ≤ 0) :
    ((QuadraticAlgebra.complexEmbedding hd).toRingHom : QuadraticAlgebra ℚ (d : ℚ) 0 → ℂ) ''
        ((1 : FractionalIdeal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))⁰
          (QuadraticAlgebra ℚ (d : ℚ) 0)) : Set (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      (Submodule.span ℤ {(1 : ℂ), (1 + (√(-(d : ℝ)) : ℂ) * Complex.I) / 2} : Set ℂ) := by
  set e := QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_one_iff, Submodule.mem_span_pair]
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨(e z).re, (e z).im, ?_⟩
    have hz : algebraMap (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) _ z =
        ((e.symm (e z) : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0) := by
      rw [e.symm_apply_apply]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hz,
      QuadraticAlgebra.complexEmbedding_ringOfIntegersEquivHalf_symm]
    simp [zsmul_eq_mul]
  · rintro ⟨a, b, rfl⟩
    refine ⟨((e.symm ⟨a, b⟩ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0),
      ⟨e.symm ⟨a, b⟩, rfl⟩, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      QuadraticAlgebra.complexEmbedding_ringOfIntegersEquivHalf_symm]
    simp [zsmul_eq_mul]

/-- **`σ(𝓞_K) = ℤ + ℤ √d`** for `d ≢ 1 (mod 4)`, `d < 0`. -/
theorem image_one_eq_span (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (hd : (d : ℚ) ≤ 0) :
    ((QuadraticAlgebra.complexEmbedding hd).toRingHom : QuadraticAlgebra ℚ (d : ℚ) 0 → ℂ) ''
        ((1 : FractionalIdeal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))⁰
          (QuadraticAlgebra ℚ (d : ℚ) 0)) : Set (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      (Submodule.span ℤ {(1 : ℂ), (√(-(d : ℝ)) : ℂ) * Complex.I} : Set ℂ) := by
  set e := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_one_iff, Submodule.mem_span_pair]
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨(e z).re, (e z).im, ?_⟩
    have hz : algebraMap (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) _ z =
        ((e.symm (e z) : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0) := by
      rw [e.symm_apply_apply]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hz,
      QuadraticAlgebra.complexEmbedding_ringOfIntegersEquiv_symm]
    simp [zsmul_eq_mul]
  · rintro ⟨a, b, rfl⟩
    refine ⟨((e.symm ⟨a, b⟩ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0),
      ⟨e.symm ⟨a, b⟩, rfl⟩, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      QuadraticAlgebra.complexEmbedding_ringOfIntegersEquiv_symm]
    simp [zsmul_eq_mul]

end Model

section Generic

/-- The point `(1 + i√q)/2` of the upper half-plane. -/
noncomputable def halfPoint (q : ℝ) (hq : 0 < q) : UpperHalfPlane :=
  ⟨(1 + (√q : ℂ) * I) / 2, by simp [hq]⟩

theorem halfPoint_im (q : ℝ) (hq : 0 < q) : (halfPoint q hq).im = √q / 2 := by
  simp [halfPoint, UpperHalfPlane.im]

/-- The point `i√q` of the upper half-plane. -/
noncomputable def sqrtPoint (q : ℝ) (hq : 0 < q) : UpperHalfPlane :=
  ⟨(√q : ℂ) * I, by simp [hq]⟩

theorem sqrtPoint_im (q : ℝ) (hq : 0 < q) : (sqrtPoint q hq).im = √q := by
  simp [sqrtPoint, UpperHalfPlane.im]

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- Class number one of `ℚ(√d)` from a count of primitive reduced forms of discriminant `−n`. -/
theorem classNumber_eq_one_of (n : ℕ) (hdisc : discr (QuadraticAlgebra ℚ (d : ℚ) 0) = -n)
    (hcard : (TauCeti.primitiveReducedForms n).card = 1) :
    classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  rw [TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq
    (K := QuadraticAlgebra ℚ (d : ℚ) 0) hK hdisc, hcard]

/-- **Chowla–Selberg at `(1 + i√−d)/2`** for `d ≡ 1 (mod 4)` of class number one. -/
theorem eta_pow_four_half (hsf : Squarefree d) (hd4 : d % 4 = 1) (hd : d < 0)
    (hh : classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    4 * π * (√(-(d : ℝ)) / 2) * ‖η ((1 + (√(-(d : ℝ)) : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico 1 d.natAbs, Real.Gamma (a / d.natAbs) ^ TauCeti.kroneckerSym d a) ^
        (torsionOrder (QuadraticAlgebra ℚ (d : ℚ) 0) / 2) / √(d.natAbs : ℝ) := by
  have hdq : (d : ℚ) ≤ 0 := by exact_mod_cast hd.le
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (QuadraticAlgebra ℚ (d : ℚ) 0) = d :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4
  have hq : (0 : ℝ) < -(d : ℝ) := by
    have : (d : ℝ) < 0 := by exact_mod_cast hd
    linarith
  have h := eta_pow_four_of_classNumber_eq_one hK (by rw [hdisc]; exact hd) hh _ (halfPoint _ hq)
    (image_one_eq_span_half hsf hd4 hdq)
  rw [hdisc, halfPoint_im] at h
  exact h

/-- **Chowla–Selberg at `i√−d`** for `d ≢ 1 (mod 4)` of class number one (`D = −4d`). -/
theorem eta_pow_four_sqrt (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (hd : d < 0)
    (hh : classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    4 * π * √(-(d : ℝ)) * ‖η ((√(-(d : ℝ)) : ℂ) * I)‖ ^ 4 =
      (∏ a ∈ Finset.Ico 1 (4 * d).natAbs,
        Real.Gamma (a / (4 * d).natAbs) ^ TauCeti.kroneckerSym (4 * d) a) ^
        (torsionOrder (QuadraticAlgebra ℚ (d : ℚ) 0) / 2) / √((4 * d).natAbs : ℝ) := by
  have hdq : (d : ℚ) ≤ 0 := by exact_mod_cast hd.le
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (QuadraticAlgebra ℚ (d : ℚ) 0) = 4 * d :=
    QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4
  have hq : (0 : ℝ) < -(d : ℝ) := by
    have : (d : ℝ) < 0 := by exact_mod_cast hd
    linarith
  have h := eta_pow_four_of_classNumber_eq_one hK (by rw [hdisc]; omega) hh _ (sqrtPoint _ hq)
    (image_one_eq_span hsf hd4 hdq)
  rw [hdisc, sqrtPoint_im] at h
  exact h

end Generic

section Fields

/-! ### `D = 163` -/

instance fact_neg_163 : Fact (¬ IsSquare (-163 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 163`**:
`4π (√163/2) |η((1 + i√163)/2)|⁴ = 163^{−1/2} Π_{0<a<163} Γ(a/163)^{(−163/a)}`. -/
theorem eta_163 :
    4 * π * (√163 / 2) * ‖η ((1 + (√163 : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 163,
        Real.Gamma ((a : ℝ) / 163) ^ kroneckerSym (-163) (a : ℤ)) / √163 := by
  have hsf : Squarefree (-163 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -163) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -163) 163 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-163 : ℤ) : ℚ) 0) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-163 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_half hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 4` -/

instance fact_neg_one : Fact (¬ IsSquare (-1 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 4`**: `4π |η(i)|⁴ = (Γ(1/4)/Γ(3/4))²/2`. -/
theorem eta_4 :
    4 * π * ‖η I‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 4,
        Real.Gamma ((a : ℝ) / 4) ^ kroneckerSym (-4) (a : ℤ)) ^ 2 / 2 := by
  have hsf : Squarefree (-1 : ℤ) := by
    exact isUnit_one.neg.squarefree
  have hdisc := QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -1) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -1) 4 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = 4 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_sqrt hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 3` -/

instance fact_neg_3 : Fact (¬ IsSquare (-3 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 3`**: `4π (√3/2) |η(ρ)|⁴ = 3^{−1/2} (Γ(1/3)/Γ(2/3))³`, `ρ = (1 + i√3)/2`. -/
theorem eta_3 :
    4 * π * (√3 / 2) * ‖η ((1 + (√3 : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 3,
        Real.Gamma ((a : ℝ) / 3) ^ kroneckerSym (-3) (a : ℤ)) ^ 3 / √3 := by
  have hsf : Squarefree (-3 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -3) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -3) 3 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0) = 6 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_half hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 7` -/

instance fact_neg_7 : Fact (¬ IsSquare (-7 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 7`**: `4π (√7/2) |η((1 + i√7)/2)|⁴ = 7^{−1/2} Π_{0<a<7} Γ(a/7)^{(−7/a)}`. -/
theorem eta_7 :
    4 * π * (√7 / 2) * ‖η ((1 + (√7 : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 7,
        Real.Gamma ((a : ℝ) / 7) ^ kroneckerSym (-7) (a : ℤ)) / √7 := by
  have hsf : Squarefree (-7 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -7) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -7) 7 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_half hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 11` -/

instance fact_neg_11 : Fact (¬ IsSquare (-11 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 11`**: `4π (√11/2) |η((1 + i√11)/2)|⁴ = 11^{−1/2} Π_{0<a<11} Γ(a/11)^{(−11/a)}`. -/
theorem eta_11 :
    4 * π * (√11 / 2) * ‖η ((1 + (√11 : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 11,
        Real.Gamma ((a : ℝ) / 11) ^ kroneckerSym (-11) (a : ℤ)) / √11 := by
  have hsf : Squarefree (-11 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -11) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -11) 11 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-11 : ℤ) : ℚ) 0) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-11 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_half hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 19` -/

instance fact_neg_19 : Fact (¬ IsSquare (-19 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 19`**: `4π (√19/2) |η((1 + i√19)/2)|⁴ = 19^{−1/2} Π_{0<a<19} Γ(a/19)^{(−19/a)}`. -/
theorem eta_19 :
    4 * π * (√19 / 2) * ‖η ((1 + (√19 : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 19,
        Real.Gamma ((a : ℝ) / 19) ^ kroneckerSym (-19) (a : ℤ)) / √19 := by
  have hsf : Squarefree (-19 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -19) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -19) 19 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-19 : ℤ) : ℚ) 0) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-19 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_half hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 43` -/

instance fact_neg_43 : Fact (¬ IsSquare (-43 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 43`**: `4π (√43/2) |η((1 + i√43)/2)|⁴ = 43^{−1/2} Π_{0<a<43} Γ(a/43)^{(−43/a)}`. -/
theorem eta_43 :
    4 * π * (√43 / 2) * ‖η ((1 + (√43 : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 43,
        Real.Gamma ((a : ℝ) / 43) ^ kroneckerSym (-43) (a : ℤ)) / √43 := by
  have hsf : Squarefree (-43 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -43) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -43) 43 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-43 : ℤ) : ℚ) 0) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-43 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_half hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 67` -/

instance fact_neg_67 : Fact (¬ IsSquare (-67 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 67`**: `4π (√67/2) |η((1 + i√67)/2)|⁴ = 67^{−1/2} Π_{0<a<67} Γ(a/67)^{(−67/a)}`. -/
theorem eta_67 :
    4 * π * (√67 / 2) * ‖η ((1 + (√67 : ℂ) * I) / 2)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 67,
        Real.Gamma ((a : ℝ) / 67) ^ kroneckerSym (-67) (a : ℤ)) / √67 := by
  have hsf : Squarefree (-67 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -67) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -67) 67 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-67 : ℤ) : ℚ) 0) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-67 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_half hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### `D = 8` -/

instance fact_neg_2 : Fact (¬ IsSquare (-2 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- **`D = 8`**: `4π √2 |η(i√2)|⁴ = 8^{−1/2} Π_{0<a<8} Γ(a/8)^{(−8/a)}`. -/
theorem eta_8 :
    4 * π * √2 * ‖η ((√2 : ℂ) * I)‖ ^ 4 =
      (∏ a ∈ Finset.Ico (1 : ℕ) 8,
        Real.Gamma ((a : ℝ) / 8) ^ kroneckerSym (-8) (a : ℤ)) / √8 := by
  have hsf : Squarefree (-2 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hdisc := QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -2) hsf (by decide)
  have hh := classNumber_eq_one_of (d := -2) 8 (by rw [hdisc]; rfl) (by decide +kernel)
  have hw : torsionOrder (QuadraticAlgebra ℚ ((-2 : ℤ) : ℚ) 0) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      (K := QuadraticAlgebra ℚ ((-2 : ℤ) : ℚ) 0) (QuadraticAlgebra.finrank_eq_two _ _), hdisc]
    norm_num
  have h := eta_pow_four_sqrt hsf (by decide) (by norm_num) hh
  rw [hw] at h
  norm_num at h
  exact h

/-! ### The two classical closed forms at `i` and `ρ` -/

/-- Reflection at `1/4`: `Γ(1/4) Γ(3/4) = π √2`. -/
theorem Gamma_quarter_mul_three_quarters :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = π * √2 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    Real.sin_pi_div_four] at h
  rw [h]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Reflection at `1/3`: `Γ(1/3) Γ(2/3) = 2π/√3`. -/
theorem Gamma_third_mul_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * π / √3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at h
  rw [h]
  field_simp

/-- **`|η(i)|⁴ = Γ(1/4)⁴ / (16π³)`**, i.e. `|η(i)| = Γ(1/4)/(2π^{3/4})`. -/
theorem norm_eta_I_pow_four : ‖η I‖ ^ 4 = Real.Gamma (1 / 4) ^ 4 / (16 * π ^ 3) := by
  have h := eta_4
  have k1 : TauCeti.kroneckerSym (-4) ((1 : ℕ) : ℤ) = 1 := TauCeti.kroneckerSym_one_right _
  have k2 : TauCeti.kroneckerSym (-4) ((2 : ℕ) : ℤ) = 0 := by
    rw [Nat.cast_ofNat, TauCeti.kroneckerSym_two_right]; decide
  have k3 : TauCeti.kroneckerSym (-4) ((3 : ℕ) : ℤ) = -1 := by
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ (by decide)]; norm_num
  rw [Finset.prod_Ico_succ_top (by norm_num), Finset.prod_Ico_succ_top (by norm_num),
    Finset.prod_Ico_succ_top (by norm_num), Finset.Ico_self, Finset.prod_empty, one_mul, k1, k2,
    k3] at h
  have hr := Gamma_quarter_mul_three_quarters
  have hg : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg3 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hπ := Real.pi_pos
  norm_num at h
  have h3 : Real.Gamma (3 / 4) = π * √2 / Real.Gamma (1 / 4) := by
    field_simp; linarith
  rw [h3] at h
  field_simp at h
  rw [h2] at h
  field_simp
  linarith

/-- **`|η(ρ)|⁴ = √3 Γ(1/3)⁶ / (16π⁴)`** at `ρ = (1 + i√3)/2`, i.e.
`|η(ρ)| = 3^{1/8} Γ(1/3)^{3/2}/(2π)`. -/
theorem norm_eta_rho_pow_four :
    ‖η ((1 + (√3 : ℂ) * I) / 2)‖ ^ 4 = √3 * Real.Gamma (1 / 3) ^ 6 / (16 * π ^ 4) := by
  have h := eta_3
  have k1 : TauCeti.kroneckerSym (-3) ((1 : ℕ) : ℤ) = 1 := TauCeti.kroneckerSym_one_right _
  have k2 : TauCeti.kroneckerSym (-3) ((2 : ℕ) : ℤ) = -1 := by
    rw [Nat.cast_ofNat, TauCeti.kroneckerSym_two_right]; decide
  rw [Finset.prod_Ico_succ_top (by norm_num), Finset.prod_Ico_succ_top (by norm_num),
    Finset.Ico_self, Finset.prod_empty, one_mul, k1, k2] at h
  have hr := Gamma_third_mul_two_thirds
  have hg : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := by positivity
  have hπ := Real.pi_pos
  norm_num at h
  have hr' : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * √3 = 2 * π := by
    rw [hr]; field_simp
  have h23 : Real.Gamma (2 / 3) = 2 * π / (√3 * Real.Gamma (1 / 3)) := by
    field_simp; linear_combination hr'
  rw [h23] at h
  field_simp at h
  field_simp
  nlinarith [h, h3]

/-- **`η(i) = Γ(1/4) / (2π^{3/4})`**: `η(i)` is real and positive (`EtaSqrtTwoLerch.eta_I_mul`),
so it is its modulus, the fourth root of `norm_eta_I_pow_four`. -/
theorem eta_I : η I = ((Real.Gamma (1 / 4) / (2 * π ^ (3 / 4 : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨him, hre⟩ := TauTrack.S73.EtaSqrtTwoLerch.eta_I_mul (y := 1) one_pos
  rw [ofReal_one, mul_one] at him hre
  have hz : η I = (((η I).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hn : ‖η I‖ = (η I).re := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre, Complex.ofReal_re]
  rw [hz]
  congr 1
  have hg : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hπ := Real.pi_pos
  have hp : 0 < π ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hπ _
  have h4 : (π ^ (3 / 4 : ℝ)) ^ 4 = π ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hπ.le]
    norm_num
  refine (pow_left_inj₀ hre.le (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  rw [← hn, norm_eta_I_pow_four, div_pow, mul_pow, h4]
  norm_num

end Fields

end TauTrack.S73.ChowlaSelbergHeegner
