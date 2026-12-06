import TauTrack.S54.Rademacher

/-!
# Modular knots: Rademacher's `Ψ` on the words `LⁿRᵐ` (S73 §8.5 stage 5, §9.4)

The geodesic flow of the modular orbifold lives on `SL(2, ℤ)\SL(2, ℝ) ≅ S³ ∖ trefoil` (Milnor,
after Quillen). A hyperbolic `A ∈ SL(2, ℤ)` gives a closed orbit `k_A`, a modular knot. Ghys
(ICM 2006, Thm 3.15) proves that the linking number of `k_A` with the trefoil is Rademacher's
function

`Ψ(A) = Φ(A) − 3·sgn(c(a + d))`,

with `Φ` the corpus's `rademacherPhi` (`S54/Rademacher.lean`), read from the eta multiplier.
Every hyperbolic class with positive trace contains a positive word in `L = T = (1 1; 0 1)` and
`R = (1 0; 1 1)`, and then `Ψ = #L − #R` (Ghys, from Rademacher; checked on all 494 words of length
at most 8 by `scripts/numerics/s73_ghys_linking.py`, which also computes the linking numbers in
`S³`).

This file proves the two-letter case from the definition of `Φ`:

* `dedekindSum_one_left`: `s(1, m) = (m − 1)(m − 2)/(12m)`, from TauCeti's reciprocity law.
* `coe_T_pow_mul_R_pow`: `LⁿRᵐ = (1 + nm, n; m, 1)`.
* `rademacherPsi_T_pow_mul_R_pow`: **`Ψ(LⁿRᵐ) = n − m`** for `m ≥ 1`.
* `rademacherPsi_R_pow_mul_T_pow`: **`Ψ(RᵐLⁿ) = n − m`** as well. `RᵐLⁿ` is conjugate to `LⁿRᵐ`,
  and `Ψ` is a class function while `Φ` is not; here both orders are computed directly.

Ghys's theorem itself (the topology: the identification with `S³ ∖ trefoil` and the linking
number) is cited, not formalised. In the script the linking number is computed twice, by the
Gauss integral and by the winding of `arg Δ` (the Milnor fibration), and both agree with `Ψ`.
-/

open Matrix Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.S73.ModularKnots

open TauTrack.S54 ModularGroup

/-- **Rademacher's `Ψ`**: `Ψ(γ) = Φ(γ) − 3·sgn(c(a + d))`. -/
noncomputable def rademacherPsi (γ : SL(2, ℤ)) : ℚ :=
  rademacherPhi γ - 3 * ((γ 1 0 * (γ 0 0 + γ 1 1)).sign : ℤ)

/-- **`s(1, m) = (m − 1)(m − 2)/(12m)`**, from Dedekind reciprocity with `s(m, 1) = 0`. -/
theorem dedekindSum_one_left {m : ℤ} (hm : 0 < m) :
    dedekindSum 1 m = ((m : ℚ) - 1) * (m - 2) / (12 * m) := by
  have h := dedekindSum_add_dedekindSum one_pos hm isCoprime_one_left
  rw [dedekindSum_one_right, add_zero] at h
  rw [h]
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
  ring

/-- The generator `R = (1 0; 1 1)`. -/
def R : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩

theorem coe_R_pow (m : ℕ) :
    ((R ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (m : ℤ), 1] := by
  induction m with
  | zero => simp [one_fin_two]
  | succ m ih =>
    rw [pow_succ, coe_mul, ih]
    simp [R]

/-- **`LⁿRᵐ = (1 + nm, n; m, 1)`.** -/
theorem coe_T_pow_mul_R_pow (n m : ℕ) :
    ((T ^ (n : ℤ) * R ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 + (n : ℤ) * m, (n : ℤ); (m : ℤ), 1] := by
  rw [coe_mul, coe_T_zpow, coe_R_pow]
  simp

/-- **`RᵐLⁿ = (1, n; m, 1 + mn)`.** -/
theorem coe_R_pow_mul_T_pow (n m : ℕ) :
    ((R ^ m * T ^ (n : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (n : ℤ); (m : ℤ), 1 + (m : ℤ) * n] := by
  rw [coe_mul, coe_T_zpow, coe_R_pow]
  simp [add_comm]

/-- **`Ψ(LⁿRᵐ) = n − m`**: the linking number of the modular knot of `LⁿRᵐ` with the trefoil
(Ghys), `#L − #R`. -/
theorem rademacherPsi_T_pow_mul_R_pow (n m : ℕ) (hm : 0 < m) :
    rademacherPsi (T ^ (n : ℤ) * R ^ m) = (n : ℚ) - m := by
  set γ := T ^ (n : ℤ) * R ^ m with hγ_def
  have hγ := coe_T_pow_mul_R_pow n m
  have h00 : γ 0 0 = 1 + n * m := by rw [hγ]; simp
  have h10 : γ 1 0 = m := by rw [hγ]; simp
  have h11 : γ 1 1 = 1 := by rw [hγ]; simp
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hpos : 0 < (m : ℤ) * (1 + n * m + 1) := by positivity
  rw [rademacherPsi, rademacherPhi_of_c_ne_zero γ (by rw [h10]; exact hm'.ne'), h00, h10, h11,
    Int.sign_eq_one_of_pos hpos, Int.sign_eq_one_of_pos hm', Int.natAbs_natCast,
    dedekindSum_one_left hm']
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
  ring

/-- **`Ψ(RᵐLⁿ) = n − m`**, the same value for the conjugate word. -/
theorem rademacherPsi_R_pow_mul_T_pow (n m : ℕ) (hm : 0 < m) :
    rademacherPsi (R ^ m * T ^ (n : ℤ)) = (n : ℚ) - m := by
  set γ := R ^ m * T ^ (n : ℤ) with hγ_def
  have hγ := coe_R_pow_mul_T_pow n m
  have h00 : γ 0 0 = 1 := by rw [hγ]; simp
  have h10 : γ 1 0 = m := by rw [hγ]; simp
  have h11 : γ 1 1 = 1 + m * n := by rw [hγ]; simp
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hpos : 0 < (m : ℤ) * (1 + (1 + m * n)) := by positivity
  have hs : dedekindSum (1 + m * n) m = dedekindSum 1 m := by
    simp [mul_comm]
  rw [rademacherPsi, rademacherPhi_of_c_ne_zero γ (by rw [h10]; exact hm'.ne'), h00, h10, h11,
    Int.sign_eq_one_of_pos hpos, Int.sign_eq_one_of_pos hm', Int.natAbs_natCast, hs,
    dedekindSum_one_left hm']
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
  ring

end TauTrack.S73.ModularKnots
