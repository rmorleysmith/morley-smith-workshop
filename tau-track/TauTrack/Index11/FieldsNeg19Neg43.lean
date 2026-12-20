module

public import TauTrack.Kolyvagin.Main

/-!
# The fields `ℚ(√−19)` and `ℚ(√−43)` and their Heegner points on 11a1

The two class-number-one imaginary quadratic fields, besides `ℚ(√−7)` and `ℚ(√−2)`, in which
`11` splits, as Mathlib quadratic algebras `ℚ[ω]`, `ω² = ω − m` (`m = 5, 11`), with the setup
used for `Kneg7` in `TauTrack.Kolyvagin.Main`.

* Generic facts for `QuadraticAlgebra ℚ a 1` with `1 + 4a = d < 0`: `isGalois_quadraticAlgebra_one`,
  `isTotallyComplex_quadraticAlgebra_one`, `discr_quadraticAlgebra_one` (`d` squarefree,
  `d ≡ 1 (mod 4)`), and the integral basis `1, ω` (`exists_int_coords_of_isIntegral`).
* `Kneg19`, `Kneg43` with `finrank_`, `isGalois_`, `isTotallyComplex_`, `discr_`.
* `heegnerPointNeg19 = (4ω − 9, 4ω + 35)` and `heegnerPointNeg43 = (8ω + 49, −88ω − 303)` on 11a1:
  in terms of `s = 2ω − 1 = √D`, the points `(−7 + 2s, 37 + 2s)` and `(53 + 4s, −347 − 44s)` of
  `TauTrack.Heegner.Level11Neg19` and `TauTrack.Heegner.Level11Neg43`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.WorkedExamples TauTrack.S48

namespace TauTrack.Index11

/-! ### Quadratic algebras `ℚ[ω]`, `ω² = ω + a` -/

section Generic

open QuadraticAlgebra

variable {a : ℚ}

/-- `X² − X − a` has no rational root when `1 + 4a < 0`. -/
theorem fact_of_one_add_four_mul_neg (ha : 1 + 4 * a < 0) :
    Fact (∀ r : ℚ, r ^ 2 ≠ a + 1 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg (2 * r - 1)]⟩

/-- `(2ω − 1)² = 1 + 4a`. -/
theorem sq_two_mul_omega_sub_one {d : ℤ} (hd : 1 + 4 * a = d) :
    (2 * (ω : QuadraticAlgebra ℚ a 1) - 1) ^ 2 = (d : QuadraticAlgebra ℚ a 1) := by
  ext
  · simp [sq]
    linarith
  · simp [sq]
    ring

/-- `1, ω` is an integral basis when `a = −m` with `4m − 1` squarefree: an element integral over
`ℤ` has integer coordinates. -/
theorem exists_int_coords_of_isIntegral {m : ℤ} (ha : a = -m) (hsf : Squarefree (4 * m - 1))
    {z : QuadraticAlgebra ℚ a 1} (hz : IsIntegral ℤ z) :
    ∃ u v : ℤ, z = ⟨(u : ℚ), (v : ℚ)⟩ := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := QuadraticAlgebra.isIntegral_iff.mp hz
  have ht' : (t : ℚ) = 2 * z.re + z.im := by
    rw [trace_def] at ht
    simpa using ht
  have hn' : (n : ℚ) = z.re ^ 2 + z.re * z.im + m * z.im ^ 2 := by
    rw [norm_def, eq_intCast] at hn
    linear_combination hn - z.im ^ 2 * ha
  have hds : ((4 * m - 1 : ℤ) : ℚ) * z.im ^ 2 = ((4 * n - t ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hn', ht']
    ring
  set s : ℚ := z.im with hs
  have hs_den : s.den = 1 := by
    have hmul : (4 * m - 1) * s.num ^ 2 = (4 * n - t ^ 2) * (s.den : ℤ) ^ 2 := by
      have h1 : ((4 * m - 1 : ℤ) : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) ^ 2 =
          ((4 * n - t ^ 2 : ℤ) : ℚ) := by
        rw [Rat.num_div_den]
        exact hds
      have hd0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have h2 : ((4 * m - 1 : ℤ) : ℚ) * (s.num : ℚ) ^ 2 =
          ((4 * n - t ^ 2 : ℤ) : ℚ) * (s.den : ℚ) ^ 2 := by
        field_simp at h1
        linarith
      exact_mod_cast h2
    have hcop : IsCoprime ((s.den : ℤ) ^ 2) (s.num ^ 2) :=
      (Rat.isCoprime_num_den s).symm.pow
    have hdvd : (s.den : ℤ) ^ 2 ∣ 4 * m - 1 :=
      hcop.dvd_of_dvd_mul_right ⟨4 * n - t ^ 2, by linarith⟩
    have hunit : IsUnit (s.den : ℤ) := hsf _ (by rwa [← sq])
    have := Int.isUnit_iff.mp hunit
    omega
  have hs_eq : s = (s.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den s, hs_den]
    simp
  have h4n : t ^ 2 + (4 * m - 1) * s.num ^ 2 = 4 * n := by
    have h1 : ((t ^ 2 + (4 * m - 1) * s.num ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast at hds ⊢
      rw [← hs_eq]
      linarith
    exact_mod_cast h1
  have hpar : (2 : ℤ) ∣ t - s.num := by
    have h2 : (t - s.num) % 2 = 0 := by
      have hsq : (t * t - s.num * s.num) % 4 = 0 := by
        have : t * t - s.num * s.num = 4 * (n - m * (s.num * s.num)) := by linarith
        omega
      rcases Int.emod_two_eq_zero_or_one t with h | h <;>
        rcases Int.emod_two_eq_zero_or_one s.num with h' | h'
      · omega
      · exfalso
        obtain ⟨t', rfl⟩ : ∃ t', t = 2 * t' := ⟨t / 2, by omega⟩
        obtain ⟨v', hv'⟩ : ∃ v', s.num = 2 * v' + 1 := ⟨s.num / 2, by omega⟩
        rw [hv'] at hsq
        ring_nf at hsq
        omega
      · exfalso
        obtain ⟨t', rfl⟩ : ∃ t', t = 2 * t' + 1 := ⟨t / 2, by omega⟩
        obtain ⟨v', hv'⟩ : ∃ v', s.num = 2 * v' := ⟨s.num / 2, by omega⟩
        rw [hv'] at hsq
        ring_nf at hsq
        omega
      · omega
    exact Int.dvd_of_emod_eq_zero h2
  obtain ⟨u, hu⟩ := hpar
  refine ⟨u, s.num, ?_⟩
  ext
  · change z.re = (u : ℚ)
    have h2 : (t : ℚ) - (s.num : ℚ) = 2 * (u : ℚ) := by exact_mod_cast hu
    rw [← hs_eq] at h2
    linarith
  · exact hs_eq

/-- `u + vω` is integral over `ℤ` when `a` is an integer. -/
theorem isIntegral_mk_int {m : ℤ} (ha : a = -m) (u v : ℤ) :
    IsIntegral ℤ (⟨(u : ℚ), (v : ℚ)⟩ : QuadraticAlgebra ℚ a 1) := by
  have heq : (⟨(u : ℚ), (v : ℚ)⟩ : QuadraticAlgebra ℚ a 1) =
      (u : QuadraticAlgebra ℚ a 1) + (v : QuadraticAlgebra ℚ a 1) * ω := by
    ext <;> simp
  rw [heq]
  exact (isIntegral_intCast u).add ((isIntegral_intCast v).mul
    (QuadraticAlgebra.isIntegral_omega ⟨-m, by simp [ha]⟩ ⟨1, by simp⟩))

variable [Fact (∀ r : ℚ, r ^ 2 ≠ a + 1 * r)]

theorem isGalois_quadraticAlgebra_one {d : ℤ} (hd : 1 + 4 * a = d) (hneg : d < 0) :
    IsGalois ℚ (QuadraticAlgebra ℚ a 1) := by
  have hD : ¬ IsSquare ((d : ℤ) : ℚ) := fun h => by
    have h0 := h.nonneg
    have : (d : ℚ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨σ, hσ, -⟩ := exists_algEquiv_apply_eq_neg hD (sq_two_mul_omega_sub_one hd)
  exact Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one ℚ _ hσ

theorem isTotallyComplex_quadraticAlgebra_one {d : ℤ} (hd : 1 + 4 * a = d) (hneg : d < 0) :
    NumberField.IsTotallyComplex (QuadraticAlgebra ℚ a 1) := by
  refine NumberField.isTotallyComplex_of_sq_ratCast_of_neg
    (x := (2 * (ω : QuadraticAlgebra ℚ a 1) - 1)) (r := d) ?_ (by exact_mod_cast hneg)
  rw [sq_two_mul_omega_sub_one hd, map_intCast]

/-- The discriminant of `ℚ[ω]`, `ω² = ω + a`, is `d = 1 + 4a` when `d < 0` is squarefree and
`d ≡ 1 (mod 4)`. -/
theorem discr_quadraticAlgebra_one {d : ℤ} (hd : 1 + 4 * a = d) (hneg : d < 0)
    (hsf : Squarefree d) (h4 : d % 4 = 1) :
    NumberField.discr (QuadraticAlgebra ℚ a 1) = d := by
  have : Fact (¬ IsSquare d) := ⟨fun h => by have := h.nonneg; omega⟩
  let e : QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ a 1 :=
    { toFun := fun z => ⟨z.re - z.im, 2 * z.im⟩
      invFun := fun z => ⟨z.re + z.im / 2, z.im / 2⟩
      left_inv := fun z => by ext <;> dsimp <;> ring
      right_inv := fun z => by ext <;> dsimp <;> ring
      map_mul' := fun z w => by
        ext
        · simp only [re_mul, im_mul]
          linear_combination (-(z.im * w.im)) * hd
        · simp only [im_mul]
          ring
      map_add' := fun z w => by ext <;> simp <;> ring
      commutes' := fun r => by ext <;> simp }
  rw [← NumberField.discr_eq_discr_of_algEquiv (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) e]
  exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := d) hsf h4

end Generic

end TauTrack.Index11

namespace TauTrack.Kolyvagin

open TauTrack.Index11

/-- The imaginary quadratic field `ℚ(√−19)` as `QuadraticAlgebra ℚ (-5) 1` (`ω² = ω − 5`). -/
abbrev Kneg19 : Type := QuadraticAlgebra ℚ (-5) 1

/-- The imaginary quadratic field `ℚ(√−43)` as `QuadraticAlgebra ℚ (-11) 1` (`ω² = ω − 11`). -/
abbrev Kneg43 : Type := QuadraticAlgebra ℚ (-11) 1

end TauTrack.Kolyvagin

namespace TauTrack.Index11

section Concrete

open TauTrack.Kolyvagin QuadraticAlgebra

/-- `X² − X + 5` has no rational root, so `ℚ[ω]`, `ω² = ω − 5`, is a field. -/
theorem fact_neg19 : Fact (∀ r : ℚ, r ^ 2 ≠ -5 + 1 * r) :=
  fact_of_one_add_four_mul_neg (by norm_num)

/-- `X² − X + 11` has no rational root, so `ℚ[ω]`, `ω² = ω − 11`, is a field. -/
theorem fact_neg43 : Fact (∀ r : ℚ, r ^ 2 ≠ -11 + 1 * r) :=
  fact_of_one_add_four_mul_neg (by norm_num)

theorem omega_sq_neg19 : (ω : QuadraticAlgebra ℚ (-5) 1) ^ 2 = ω - 5 := by
  rw [sq, omega_mul_omega_eq_mk]; ext <;> simp

theorem omega_sq_neg43 : (ω : QuadraticAlgebra ℚ (-11) 1) ^ 2 = ω - 11 := by
  rw [sq, omega_mul_omega_eq_mk]; ext <;> simp

end Concrete

end TauTrack.Index11

namespace TauTrack.Kolyvagin

open TauTrack.Index11

attribute [local instance] TauTrack.Index11.fact_neg19 TauTrack.Index11.fact_neg43

theorem finrank_Kneg19 : Module.finrank ℚ Kneg19 = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ Kneg19

theorem finrank_Kneg43 : Module.finrank ℚ Kneg43 = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ Kneg43

theorem isGalois_Kneg19 : IsGalois ℚ Kneg19 :=
  isGalois_quadraticAlgebra_one (d := -19) (by norm_num) (by norm_num)

theorem isGalois_Kneg43 : IsGalois ℚ Kneg43 :=
  isGalois_quadraticAlgebra_one (d := -43) (by norm_num) (by norm_num)

theorem isTotallyComplex_Kneg19 : NumberField.IsTotallyComplex Kneg19 :=
  isTotallyComplex_quadraticAlgebra_one (d := -19) (by norm_num) (by norm_num)

theorem isTotallyComplex_Kneg43 : NumberField.IsTotallyComplex Kneg43 :=
  isTotallyComplex_quadraticAlgebra_one (d := -43) (by norm_num) (by norm_num)

theorem discr_Kneg19 : NumberField.discr Kneg19 = -19 :=
  discr_quadraticAlgebra_one (d := -19) (by norm_num) (by norm_num)
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree (by norm_num)

theorem discr_Kneg43 : NumberField.discr Kneg43 = -43 :=
  discr_quadraticAlgebra_one (d := -43) (by norm_num) (by norm_num)
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree (by norm_num)

end TauTrack.Kolyvagin

namespace TauTrack.Index11

/-! ### The Heegner points -/

section Points

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]

omit [Algebra ℚ K] [CharZero K] [DecidableEq K] in
theorem sq_two_mul_sub_one_neg19 {ω : K} (hω : ω ^ 2 = ω - 5) :
    (2 * ω - 1) ^ 2 = ((-19 : ℤ) : K) := by
  push_cast; linear_combination 4 * hω

omit [Algebra ℚ K] [CharZero K] [DecidableEq K] in
theorem sq_two_mul_sub_one_neg43 {ω : K} (hω : ω ^ 2 = ω - 11) :
    (2 * ω - 1) ^ 2 = ((-43 : ℤ) : K) := by
  push_cast; linear_combination 4 * hω

omit [CharZero K] [DecidableEq K] in
/-- `y_K = (4ω − 9, 4ω + 35)` is a point of 11a1 over `K ∋ ω`, `ω² = ω − 5`. -/
theorem nonsingular_heegner_neg19 {ω : K} (hω : ω ^ 2 = ω - 5) :
    (curveK K).toAffine.Nonsingular (4 * ω - 9) (4 * ω + 35) := by
  have := LargeImage.isElliptic_curve11a2
  rw [← equation_iff_nonsingular, equation_iff]
  simp [curve11a2]
  linear_combination (-64 * ω + 400) * hω

/-- **The Heegner point** `y_K = (4ω − 9, 4ω + 35) = (−7 + 2√−19, 37 + 2√−19)` of 11a1 over
`K = ℚ(ω)`, `ω² = ω − 5` (the image of the CM point `τ_Q` of the form `[11, 5, 1]` by
`TauTrack.Heegner.Level11Neg19`). -/
noncomputable def heegnerPointNeg19 {ω : K} (hω : ω ^ 2 = ω - 5) : (curveK K).toAffine.Point :=
  .some _ _ (nonsingular_heegner_neg19 hω)

omit [CharZero K] [DecidableEq K] in
/-- `y_K = (8ω + 49, −88ω − 303)` is a point of 11a1 over `K ∋ ω`, `ω² = ω − 11`. -/
theorem nonsingular_heegner_neg43 {ω : K} (hω : ω ^ 2 = ω - 11) :
    (curveK K).toAffine.Nonsingular (8 * ω + 49) (-88 * ω - 303) := by
  have := LargeImage.isElliptic_curve11a2
  rw [← equation_iff_nonsingular, equation_iff]
  simp [curve11a2]
  linear_combination (-512 * ω - 2112) * hω

/-- **The Heegner point** `y_K = (8ω + 49, −88ω − 303) = (53 + 4√−43, −347 − 44√−43)` of 11a1
over `K = ℚ(ω)`, `ω² = ω − 11` (the image of the CM point `τ_Q` of the form `[11, 1, 1]` by
`TauTrack.Heegner.Level11Neg43`). -/
noncomputable def heegnerPointNeg43 {ω : K} (hω : ω ^ 2 = ω - 11) : (curveK K).toAffine.Point :=
  .some _ _ (nonsingular_heegner_neg43 hω)

end Points

end TauTrack.Index11
