import TauTrack.HodgeRho.EulerTwoThree
import TauTrack.HodgeRho.InertiaTwistThree
import TauTrack.HodgeRho.RankinPsiSq

/-!
# The Euler factors of `H⁴(E_i² × E_ρ²)` at `2` and `3`, with no named input

EulerTwoThree computed the local factors at `2` and `3` given local property (iv) of
LocalInertia (`hdiag`). InertiaTwistTwo's `hdiag_two` and InertiaTwistThree's `hdiag_three` prove
(iv), so the factors now rest on no hypothesis beyond the CM eigenbases of `V_i` and `V_ρ`
(which exist over any `k` containing the eigenvalues `±li`, `lr`, `−1 − lr`).

## Results

* `euler_two_actual`: **for an arithmetic Frobenius lift `φ` at `2` and `ℓ ≠ 2`,
  `det(1 − X φ | (⋀⁴ V_ℓ)^{I_2}) = (1 − 4X)¹⁴ (1 + 4X)⁶`** in every basis, and the characteristic
  polynomial is `(X − 4)¹⁴ (X + 4)⁶`.
* `euler_three_actual`: **the same at `3`, `ℓ ≠ 3`: `(1 − 9X)¹⁴ (1 + 9X)⁶`.**

These are the factors at `2` and `3` of 1.169's product (InertiaInvariants'
`euler_factor_two_three`).

## The analytic product at `2` and `3`

* `bell_h4AF_two`, `bell_h4AF_three`: **the Bell series of round 7's product `h4AF`
  (FourfoldEuler) at `2` and `3` inverts `(1 − 4X)¹⁴(1 + 4X)⁶` and `(1 − 9X)¹⁴(1 + 9X)⁶`**,
  factor by factor: `ζ(s − 2)¹¹`, the three characters, `L(f₁₆, s − 1)²`, `L(f₂₇, s − 1)²`,
  `L_K(α², s − 1)`, `L_K(β², s − 1)`, `L_K(Ψ, s − 1)⁸` and `L_K(Ψ², s)` (RankinPsiSq's
  `normCoeff_psiSq_series_all`).
* `eulerFactor_two`, `eulerFactor_three`: **the Euler factor of `L(H⁴(E_i² × E_ρ²), s)` at `2`
  (at `3`) is the Galois local factor**: one integer polynomial `eulerPoly 4` (`eulerPoly 9`)
  is inverted by the Bell series of `h4AF` over `ℂ` and is `det(1 − Xφ | (⋀⁴V_ℓ)^{I_p})` over
  `k`.
* `LH4Fourfold_eulerFactor_all`: with FourfoldEuler's `LH4Fourfold_eulerFactor`, **on `Re s > 3`
  the continued product `LH4Fourfold` is the Dirichlet series of `h4AF`, whose Bell series is
  `det(1 − X Frob_p | Λ⁴H¹)⁻¹` at every `p ≥ 5` and `eulerPoly 4⁻¹`, `eulerPoly 9⁻¹` at `2`, `3`.**

Classical sources: Serre–Tate, *Good reduction of abelian varieties* (1968) (the local factor
`det(1 − X φ | V^{I_p})` and the action of inertia after good reduction); Deuring,
Shimura–Taniyama (the CM description of `ρ_ℓ`).
-/

open Module Polynomial

namespace TauTrack.HodgeRho.EulerActual

open TauCeti FourfoldGalois CMEigenbasis InertiaInvariants LocalFrobenius LocalInertia
  EulerTwoThree InertiaTwist

local notation "Qbar" => AlgebraicClosure ℚ

variable {ℓ : ℕ} [Fact ℓ.Prime] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {k : Type*} [Field k]
  [Algebra ℤ_[ℓ] k] [CharZero k] {li lr : k} {ei : Basis (Fin 2) k (Vi ℓ k)}
  {er : Basis (Fin 2) k (Vr ℓ k)}

/-- **The Euler factor at `2`, unconditionally**: for an arithmetic Frobenius lift `φ` at `2` and
`ℓ ≠ 2`, the restriction of `⋀⁴ρ_ℓ(φ)` to `(⋀⁴ V_ℓ)^{I_2}` has characteristic polynomial
`(X − 4)¹⁴ (X + 4)⁶`, and `det(1 − X φ | (⋀⁴ V_ℓ)^{I_2}) = (1 − 4X)¹⁴ (1 + 4X)⁶` in every
basis. -/
theorem euler_two_actual (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 2)
    {φ : AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]}
    (hφ : IsArithFrobeniusLift ℚ_[2] φ) :
    ∃ hW : ∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 2),
        (ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap x ∈ fixed4 (galV ℓ k) (inertiaAt 2),
      ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW).charpoly =
          (X - C 4) ^ 14 * (X + C 4) ^ 6 ∧
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
          (b : Basis ι k (fixed4 (galV ℓ k) (inertiaAt 2))),
          (LinearMap.toMatrix b b
              ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW)).charpolyRev =
            (1 - C 4 * X) ^ 14 * (1 + C 4 * X) ^ 6 :=
  euler_two hli hei hlr her hℓ (hdiag_two ℓ k hℓ hξ) hφ

/-- **The Euler factor at `3`, unconditionally**: `det(1 − X φ | (⋀⁴ V_ℓ)^{I_3}) =
(1 − 9X)¹⁴ (1 + 9X)⁶` in every basis, and the characteristic polynomial is
`(X − 9)¹⁴ (X + 9)⁶`, for an arithmetic Frobenius lift `φ` at `3` and `ℓ ≠ 3`. -/
theorem euler_three_actual (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 3)
    {φ : AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3]}
    (hφ : IsArithFrobeniusLift ℚ_[3] φ) :
    ∃ hW : ∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 3),
        (ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap x ∈ fixed4 (galV ℓ k) (inertiaAt 3),
      ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW).charpoly =
          (X - C 9) ^ 14 * (X + C 9) ^ 6 ∧
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
          (b : Basis ι k (fixed4 (galV ℓ k) (inertiaAt 3))),
          (LinearMap.toMatrix b b
              ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW)).charpolyRev =
            (1 - C 9 * X) ^ 14 * (1 + C 9 * X) ^ 6 :=
  euler_three hli hei hlr her hℓ (hdiag_three ℓ k hℓ hξ) hφ

/-! ### The analytic product at `2` and `3` -/

section Analytic

open NumberField TauTrack TauTrack.S54 TauTrack.S69 TauTrack.S69.CycloTwelve PsiCross FourfoldEuler
  RankinPsiSq ArithmeticFunction

/-- `det(1 − X Frob | Ψ)` is `1` at `2` and `3`: the Bell series of the `Ψ` ideal sums is `1`. -/
theorem bell_psi_small {p : ℕ} [Fact p.Prime] (h5 : p < 5) :
    TauTrack.bell p (normCoeff Kz psiRaw.toIdealArithmeticFunction) * 1 = 1 := by
  rw [mul_one, normCoeff_psiRaw_eq, bell_intCoe, TauTrack.HodgeRho.bell_crossFun_of_lt p h5,
    map_one]

/-- The Bell series of `h4AF` at `p < 5`, factor by factor. -/
theorem bell_h4AF_mul_small {p : ℕ} [Fact p.Prime] (h5 : p < 5) :
    TauTrack.bell p h4AF *
      ((1 - PowerSeries.C ((p : ℂ) ^ 2) * PowerSeries.X) ^ 11 *
        (1 - PowerSeries.C (chiThree (p : ZMod 3) * (p : ℂ) ^ 2) * PowerSeries.X) ^ 3 *
        (1 - PowerSeries.C (chiFour (p : ZMod 4) * (p : ℂ) ^ 2) * PowerSeries.X) ^ 3 *
        (1 - PowerSeries.C (chiTwelve (p : ZMod 12) * (p : ℂ) ^ 2) * PowerSeries.X) *
        PowerSeries.rescale (p : ℂ) (TauTrack.heckePoly ((PowerSeries.coeff p eta16Series : ℤ) : ℂ)
          (chiFour (p : ZMod 4) * (p : ℂ) ^ 2)) ^ 2 *
        PowerSeries.rescale (p : ℂ) (TauTrack.heckePoly
          ((PowerSeries.coeff p eta27HexSeries : ℤ) : ℂ)
          (chiThree (p : ZMod 3) * (p : ℂ) ^ 2)) ^ 2 *
        PowerSeries.rescale (p : ℂ) (alphaPS p) * PowerSeries.rescale (p : ℂ) (betaPS p) *
        PowerSeries.rescale (p : ℂ) 1 ^ 8 * psiSqPS p) = 1 := by
  rw [h4AF]
  exact bell_pair_mul (bell_pair_mul (bell_pair_mul (bell_pair_mul (bell_pair_mul
    (bell_pair_mul (bell_pair_mul (bell_pair_mul (bell_pair_mul
      (bell_pair_pow bell_shift_zeta 11) (bell_pair_pow (bell_shift_char chiThree) 3))
      (bell_pair_pow (bell_shift_char chiFour) 3)) (bell_shift_char chiTwelve))
      (bell_pair_pow (bell_shift_one bell_f16AF) 2)) (bell_pair_pow (bell_shift_one bell_f27AF) 2))
      (bell_shift_one normCoeff_alpha_series_all)) (bell_shift_one normCoeff_beta_series_all))
      (bell_pair_pow (bell_shift_one (bell_psi_small h5)) 8)) (normCoeff_psiSq_series_all p)

/-- **The Bell series of `h4AF` at `2` inverts `(1 − 4X)¹⁴(1 + 4X)⁶`.** -/
theorem bell_h4AF_two : TauTrack.bell 2 h4AF *
    ((1 - PowerSeries.C 4 * PowerSeries.X) ^ 14 * (1 + PowerSeries.C 4 * PowerSeries.X) ^ 6) =
      1 := by
  refine (congrArg (TauTrack.bell 2 h4AF * ·) ?_).trans
    (bell_h4AF_mul_small (p := 2) (by norm_num))
  rw [alphaPS, betaPS, psiSqPS_two, coeff_eta16Series_of_mod_four (by norm_num),
    coeff_eta27HexSeries_of_mod_three (by norm_num), chiFour_of_even (p := 2) (by norm_num),
    chiThree_of_mod_three_eq_two (p := 2) (by norm_num),
    chiTwelve_of_not_coprime (p := 2) (by decide)]
  simp only [TauTrack.heckePoly, map_mul, map_sub, map_add, map_one, map_pow, map_neg,
    _root_.map_zero, PowerSeries.rescale_X, Int.cast_zero, zero_mul, mul_zero, Nat.cast_ofNat,
    map_ofNat]
  ring

/-- **The Bell series of `h4AF` at `3` inverts `(1 − 9X)¹⁴(1 + 9X)⁶`.** -/
theorem bell_h4AF_three : TauTrack.bell 3 h4AF *
    ((1 - PowerSeries.C 9 * PowerSeries.X) ^ 14 * (1 + PowerSeries.C 9 * PowerSeries.X) ^ 6) =
      1 := by
  refine (congrArg (TauTrack.bell 3 h4AF * ·) ?_).trans
    (bell_h4AF_mul_small (p := 3) (by norm_num))
  rw [alphaPS, betaPS, psiSqPS_three, coeff_eta16Series_of_mod_four (by norm_num),
    coeff_eta27HexSeries_of_mod_three (by norm_num),
    chiFour_of_mod_four_eq_three (p := 3) (by norm_num),
    chiThree_of_mod_three_eq_zero (p := 3) (by norm_num),
    chiTwelve_of_not_coprime (p := 3) (by decide)]
  simp only [TauTrack.heckePoly, map_mul, map_sub, map_add, map_one, map_pow, map_neg,
    _root_.map_zero, PowerSeries.rescale_X, Int.cast_zero, zero_mul, mul_zero, Nat.cast_ofNat,
    map_ofNat]
  ring

/-- `(1 − qX)¹⁴ (1 + qX)⁶ ∈ ℤ[X]`. -/
noncomputable def eulerPoly (q : ℤ) : ℤ[X] := (1 - C q * X) ^ 14 * (1 + C q * X) ^ 6

theorem map_eulerPoly (q : ℤ) (R : Type*) [CommRing R] :
    (eulerPoly q).map (Int.castRingHom R) = (1 - C (q : R) * X) ^ 14 * (1 + C (q : R) * X) ^ 6 := by
  simp [eulerPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_add]

theorem coe_map_eulerPoly (q : ℤ) :
    (((eulerPoly q).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) ^ 14 *
        (1 + PowerSeries.C (q : ℂ) * PowerSeries.X) ^ 6 := by
  rw [map_eulerPoly]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]

/-- **The Euler factor at `2` is the Galois local factor**: the Bell series at `2` of round 7's
product inverts `E₂ = (1 − 4X)¹⁴(1 + 4X)⁶ ∈ ℤ[X]`, and for an arithmetic Frobenius lift `φ` at
`2` and `ℓ ≠ 2`, `E₂ = det(1 − Xφ | (⋀⁴V_ℓ)^{I_2})` in every basis. -/
theorem eulerFactor_two (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 2)
    {φ : AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]}
    (hφ : IsArithFrobeniusLift ℚ_[2] φ) :
    TauTrack.bell 2 h4AF * (((eulerPoly 4).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        1 ∧
      ∃ hW : ∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 2),
          (ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap x ∈
            fixed4 (galV ℓ k) (inertiaAt 2),
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
          (b : Basis ι k (fixed4 (galV ℓ k) (inertiaAt 2))),
          (LinearMap.toMatrix b b
              ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW)).charpolyRev =
            (eulerPoly 4).map (Int.castRingHom k) := by
  refine ⟨?_, ?_⟩
  · rw [coe_map_eulerPoly]
    exact_mod_cast bell_h4AF_two
  · obtain ⟨hW, -, hb⟩ := euler_two_actual hli hei hlr her hℓ hφ
    refine ⟨hW, fun b ↦ ?_⟩
    rw [hb b, map_eulerPoly]
    simp

/-- **The Euler factor at `3` is the Galois local factor**: the Bell series at `3` of round 7's
product inverts `E₃ = (1 − 9X)¹⁴(1 + 9X)⁶ ∈ ℤ[X]`, and for an arithmetic Frobenius lift `φ` at
`3` and `ℓ ≠ 3`, `E₃ = det(1 − Xφ | (⋀⁴V_ℓ)^{I_3})` in every basis. -/
theorem eulerFactor_three (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 3)
    {φ : AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3]}
    (hφ : IsArithFrobeniusLift ℚ_[3] φ) :
    TauTrack.bell 3 h4AF * (((eulerPoly 9).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        1 ∧
      ∃ hW : ∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 3),
          (ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap x ∈
            fixed4 (galV ℓ k) (inertiaAt 3),
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
          (b : Basis ι k (fixed4 (galV ℓ k) (inertiaAt 3))),
          (LinearMap.toMatrix b b
              ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW)).charpolyRev =
            (eulerPoly 9).map (Int.castRingHom k) := by
  refine ⟨?_, ?_⟩
  · rw [coe_map_eulerPoly]
    exact_mod_cast bell_h4AF_three
  · obtain ⟨hW, -, hb⟩ := euler_three_actual hli hei hlr her hℓ hφ
    refine ⟨hW, fun b ↦ ?_⟩
    rw [hb b, map_eulerPoly]
    simp

/-- **The Euler product of `L(H⁴(E_i² × E_ρ²), s)` at every prime**: on `Re s > 3` round 7's
continued product is the Dirichlet series of `h4AF`; its Bell series inverts
`det(1 − X Frob_p | Λ⁴H¹)` at every `p ≥ 5` (FourfoldEuler) and `eulerPoly 4`, `eulerPoly 9` at
`2`, `3`, which are the Galois local factors `det(1 − Xφ | (⋀⁴V_ℓ)^{I_p})` (`eulerFactor_two`,
`eulerFactor_three`). -/
theorem LH4Fourfold_eulerFactor_all :
    (∀ s : ℂ, 3 < s.re → LSeriesHasSum (fun n ↦ h4AF n) s (PsiCross.LH4Fourfold s)) ∧
      (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ {u u' v v' : ℂ},
        u + u' = (curve32 (ZMod p)).frobeniusTrace → u * u' = p →
        v + v' = (curve27 (ZMod p)).frobeniusTrace → v * v' = p →
        TauTrack.bell p h4AF *
          lambdaFour (PowerSeries.C u) (PowerSeries.C u') (PowerSeries.C v) (PowerSeries.C v')
            PowerSeries.X = 1) ∧
      TauTrack.bell 2 h4AF * (((eulerPoly 4).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        1 ∧
      TauTrack.bell 3 h4AF * (((eulerPoly 9).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        1 := by
  refine ⟨LH4Fourfold_eulerFactor.1, LH4Fourfold_eulerFactor.2, ?_, ?_⟩
  · rw [coe_map_eulerPoly]
    exact_mod_cast bell_h4AF_two
  · rw [coe_map_eulerPoly]
    exact_mod_cast bell_h4AF_three

end Analytic

end TauTrack.HodgeRho.EulerActual
