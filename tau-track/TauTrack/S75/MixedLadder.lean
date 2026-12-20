module

public import TauTrack.Zeta12.MixedProduct

/-!
# The ladder for `E_i × E_ρ`: the bottom rung over `ℂ`, and the rungs over finite fields

S51 puts every product of two elliptic curves on a ladder, `ρ(E × E′) = 2 + rank Hom(E, E′)` with
`2 ≤ ρ ≤ 4` (`finrank_hodgeClasses_prod`, `finrank_hodgeClasses_prod_le`). S67 (ZETA12 task 2) finds
`ρ(E_i × E_ρ) = 2` (`finrank_NSiRho`) and computes Frobenius on `H¹(E_i) ⊗ H¹(E_ρ)` at every prime
`p ≥ 5` (`mixedTensorCharPoly`, `h2Mixed`). This file reads the second on the first.

* `finrank_homLattice_I_rho`, `homLattice_I_rho_eq_bot`: **`Hom(E_i, E_ρ) = 0`**: S67's rank `2`
  on S51's ladder. `E_i × E_ρ` is the bottom rung.
* `rootMultiplicity_h2Mixed_off`, `rootMultiplicity_h2Mixed_eleven`: **the multiplicity of the
  eigenvalue `p` of Frobenius on `H²(E_i × E_ρ)` is `2` for `p ≢ 11 (mod 12)` and `4` for
  `p ≡ 11`**; the eigenvalue `−p` has multiplicity `0` and `2`. Eigenvalues `λ` are read as roots
  `λ⁻¹` of `det(1 − X·Frob)`.
* `tateCount_off`, `tateCount_eleven`: Frobenius over `𝔽_{p²}` is the square, whose eigenvalue `p²`
  comes from `±p`. So the count over `𝔽_{p²}` is `2` for `p ≢ 11` and **`6` for `p ≡ 11`**, which is
  `dim H² = 6`; `h2Mixed_mul_comp_neg_eleven`: at `p ≡ 11`,
  `det(1 − X·Frob) det(1 + X·Frob) = (1 − p²X²)⁶`, so every eigenvalue of `Frob²` is `p²`.
* `ladder_EiErho`: the three counts side by side with S51's ceiling `ρ ≤ 4` over `ℂ`.

Reading (classical, not formalised): by Tate's theorem for abelian varieties over finite fields
(1966), the multiplicity of `q` as an eigenvalue of the `q`-Frobenius on `H²` is the Picard number
over `𝔽_q`, and `ρ = 2 + rank Hom_{𝔽_q}` as over `ℂ`. So over `𝔽_p` the ladder reads `2` off the
`χ₁₂` row and `4` on it, where both reductions are supersingular with trace `0` and isogenous; over
`𝔽_{p²}` it reaches `6 = b₂`, a supersingular abelian surface (Shioda), above the ceiling `4` of
characteristic `0`.
-/

@[expose] public section

open Polynomial

namespace TauTrack.S75

open TauTrack.S51 TauTrack.Zeta12 Complex

/-! ### `Hom(E_i, E_ρ) = 0` on S51's ladder -/

/-- **`rank Hom(E_i, E_ρ) = 0`**: S67's `ρ(E_i × E_ρ) = 2` (`finrank_NSiRho`) against S51's
`ρ = 2 + rank Hom` (`finrank_hodgeClasses_prod`). -/
theorem finrank_homLattice_I_rho : Module.finrank ℤ (homLattice I rho) = 0 := by
  have h := finrank_hodgeClasses_prod (τ := I) (τ' := rho) I_im_ne_zero rho_im_ne_zero
  have h2 : Module.finrank ℤ NSiRho = 2 := finrank_NSiRho
  rw [NSiRho] at h2
  omega

/-- **`Hom(E_i, E_ρ) = 0`**. -/
theorem homLattice_I_rho_eq_bot : homLattice I rho = ⊥ :=
  Submodule.finrank_eq_zero.mp finrank_homLattice_I_rho

/-! ### Multiplicities of the eigenvalues `±q` -/

section Mult

variable {K : Type*} [Field K]

theorem one_sub_C_mul_X_eq {q : K} (hq : q ≠ 0) :
    (1 - C q * X : K[X]) = C (-q) * (X - C q⁻¹) := by
  rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hq]
  simp only [map_neg, map_one, neg_mul]
  ring

theorem one_add_C_mul_X_eq {q : K} (hq : q ≠ 0) :
    (1 + C q * X : K[X]) = C q * (X - C (-q⁻¹)) := by
  rw [mul_sub, ← C_mul, mul_neg, mul_inv_cancel₀ hq]
  simp only [map_neg, map_one]
  ring

theorem one_sub_C_mul_X_ne_zero {q : K} (hq : q ≠ 0) : (1 - C q * X : K[X]) ≠ 0 := by
  rw [one_sub_C_mul_X_eq hq]
  exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hq)) (X_sub_C_ne_zero _)

theorem one_add_C_mul_X_ne_zero {q : K} (hq : q ≠ 0) : (1 + C q * X : K[X]) ≠ 0 := by
  rw [one_add_C_mul_X_eq hq]
  exact mul_ne_zero (C_ne_zero.mpr hq) (X_sub_C_ne_zero _)

/-- The root `q⁻¹` of `1 − qX` is simple. -/
theorem rootMultiplicity_one_sub_pow {q : K} (hq : q ≠ 0) (k : ℕ) :
    rootMultiplicity q⁻¹ ((1 - C q * X : K[X]) ^ k) = k := by
  have h0 : C ((-q) ^ k) * (X - C q⁻¹) ^ k ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr hq)))
      (pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [one_sub_C_mul_X_eq hq, mul_pow, ← C_pow, rootMultiplicity_mul h0, rootMultiplicity_C,
    rootMultiplicity_X_sub_C_pow, zero_add]

/-- The root `−q⁻¹` of `1 + qX` is simple. -/
theorem rootMultiplicity_one_add_pow {q : K} (hq : q ≠ 0) (m : ℕ) :
    rootMultiplicity (-q⁻¹) ((1 + C q * X : K[X]) ^ m) = m := by
  have h0 : C (q ^ m) * (X - C (-q⁻¹)) ^ m ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hq)) (pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [one_add_C_mul_X_eq hq, mul_pow, ← C_pow, rootMultiplicity_mul h0, rootMultiplicity_C,
    rootMultiplicity_X_sub_C_pow, zero_add]

/-- `q⁻¹` is not a root of `1 + qX` when `2 ≠ 0`. -/
theorem rootMultiplicity_one_add_pow_inv {q : K} (hq : q ≠ 0) (h2 : (2 : K) ≠ 0) (m : ℕ) :
    rootMultiplicity q⁻¹ ((1 + C q * X : K[X]) ^ m) = 0 := by
  apply rootMultiplicity_eq_zero
  simp only [IsRoot, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X,
    mul_inv_cancel₀ hq, one_add_one_eq_two]
  exact pow_ne_zero _ h2

/-- `−q⁻¹` is not a root of `1 − qX` when `2 ≠ 0`. -/
theorem rootMultiplicity_one_sub_pow_neg_inv {q : K} (hq : q ≠ 0) (h2 : (2 : K) ≠ 0) (k : ℕ) :
    rootMultiplicity (-q⁻¹) ((1 - C q * X : K[X]) ^ k) = 0 := by
  apply rootMultiplicity_eq_zero
  simp only [IsRoot, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_neg,
    mul_inv_cancel₀ hq, sub_neg_eq_add, one_add_one_eq_two]
  exact pow_ne_zero _ h2

end Mult

/-! ### Frobenius on `H²(E_i × E_ρ)` over `𝔽_p` and `𝔽_{p²}` -/

section Frobenius

open TauTrack.S54

variable (p : ℕ) [hp : Fact p.Prime]

/-- `det(1 − X·Frob_p | H²(E_i × E_ρ))` (S67's Künneth model), over `ℚ`. -/
noncomputable abbrev h2MixedQ : ℚ[X] :=
  (h2Mixed (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace (p : ℤ)).map
    (Int.castRingHom ℚ)

/-- **The count over `𝔽_{p²}`**: the multiplicity of `p²` as an eigenvalue of `Frob_p²` on `H²`,
the sum of the multiplicities of `p` and `−p` as eigenvalues of `Frob_p`. -/
noncomputable abbrev tateCount : ℕ :=
  rootMultiplicity (p : ℚ)⁻¹ (h2MixedQ p) + rootMultiplicity (-(p : ℚ)⁻¹) (h2MixedQ p)

theorem p_ne_zero_rat : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

theorem h2MixedQ_eq :
    h2MixedQ p = (1 - C (p : ℚ) * X) ^ 2 *
      (mixedTensorCharPoly (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace
        (p : ℤ)).map (Int.castRingHom ℚ) := by
  simp only [h2MixedQ, h2Mixed, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_natCast, C_eq_natCast]

/-- **At `p ≡ 11 (mod 12)`: `det(1 − X·Frob_p | H²) = (1 − pX)⁴(1 + pX)²`.** -/
theorem h2Mixed_eleven (h : p % 12 = 11) :
    h2Mixed (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace (p : ℤ) =
      (1 - C (p : ℤ) * X) ^ 4 * (1 + C (p : ℤ) * X) ^ 2 := by
  rw [h2Mixed, mixedTensorCharPoly_eleven p h]
  ring

theorem h2MixedQ_eleven (h : p % 12 = 11) :
    h2MixedQ p = (1 - C (p : ℚ) * X) ^ 4 * (1 + C (p : ℚ) * X) ^ 2 := by
  rw [h2MixedQ, h2Mixed_eleven p h]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_natCast, C_eq_natCast]

/-- **On the `χ₁₂` row the eigenvalue `p` has multiplicity `4` and `−p` has `2`.** -/
theorem rootMultiplicity_h2Mixed_eleven (h : p % 12 = 11) :
    rootMultiplicity (p : ℚ)⁻¹ (h2MixedQ p) = 4 ∧
      rootMultiplicity (-(p : ℚ)⁻¹) (h2MixedQ p) = 2 := by
  have hq := p_ne_zero_rat p
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  have hne : ((1 - C (p : ℚ) * X) ^ 4 * (1 + C (p : ℚ) * X) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (one_sub_C_mul_X_ne_zero hq))
      (pow_ne_zero _ (one_add_C_mul_X_ne_zero hq))
  rw [h2MixedQ_eleven p h, rootMultiplicity_mul hne, rootMultiplicity_mul hne,
    rootMultiplicity_one_sub_pow hq, rootMultiplicity_one_add_pow_inv hq h2,
    rootMultiplicity_one_sub_pow_neg_inv hq h2, rootMultiplicity_one_add_pow hq]
  exact ⟨rfl, rfl⟩

/-- **Off the `χ₁₂` row the eigenvalue `p` has multiplicity `2` and `−p` none**: only the two
fibres, from S67's `no_eigenvalue_pm_p_off_chi12`. -/
theorem rootMultiplicity_h2Mixed_off (h5 : 5 ≤ p) (h : p % 12 ≠ 11) :
    rootMultiplicity (p : ℚ)⁻¹ (h2MixedQ p) = 2 ∧
      rootMultiplicity (-(p : ℚ)⁻¹) (h2MixedQ p) = 0 := by
  have hq := p_ne_zero_rat p
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  obtain ⟨hM, hM'⟩ := no_eigenvalue_pm_p_off_chi12 p h5 h
  set M := (mixedTensorCharPoly (curve32 (ZMod p)).frobeniusTrace
    (curve27 (ZMod p)).frobeniusTrace (p : ℤ)).map (Int.castRingHom ℚ) with hMdef
  have hM0 : M ≠ 0 := fun h0 ↦ hM (by rw [h0, eval_zero])
  have hne : (1 - C (p : ℚ) * X) ^ 2 * M ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (one_sub_C_mul_X_ne_zero hq)) hM0
  rw [h2MixedQ_eq, ← hMdef, rootMultiplicity_mul hne, rootMultiplicity_mul hne,
    rootMultiplicity_one_sub_pow hq, rootMultiplicity_one_sub_pow_neg_inv hq h2,
    rootMultiplicity_eq_zero hM, rootMultiplicity_eq_zero hM']
  exact ⟨rfl, rfl⟩

/-- **Over `𝔽_{p²}`: `2` off the `χ₁₂` row.** -/
theorem tateCount_off (h5 : 5 ≤ p) (h : p % 12 ≠ 11) : tateCount p = 2 := by
  obtain ⟨h1, h2⟩ := rootMultiplicity_h2Mixed_off p h5 h
  rw [tateCount, h1, h2]

/-- **Over `𝔽_{p²}`: `6 = dim H²` on the `χ₁₂` row.** -/
theorem tateCount_eleven (h : p % 12 = 11) : tateCount p = 6 := by
  obtain ⟨h1, h2⟩ := rootMultiplicity_h2Mixed_eleven p h
  rw [tateCount, h1, h2]

/-- **Every eigenvalue of `Frob_p²` on `H²` is `p²` at `p ≡ 11`**:
`det(1 − X·Frob) det(1 + X·Frob) = det(1 − X²·Frob²) = (1 − p²X²)⁶`. -/
theorem h2Mixed_mul_comp_neg_eleven (h : p % 12 = 11) :
    h2Mixed (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace (p : ℤ) *
        (h2Mixed (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace
          (p : ℤ)).comp (-X) =
      (1 - C ((p : ℤ) ^ 2) * X ^ 2) ^ 6 := by
  rw [h2Mixed_eleven p h]
  simp only [mul_comp, pow_comp, sub_comp, add_comp, one_comp, C_comp, X_comp, C_pow]
  ring

/-- **The ladder of `E_i × E_ρ`**: over `ℂ`, `ρ = 2 + rank Hom = 2 + 0` (S51, S67); over `𝔽_p`
the eigenvalue `p` has multiplicity `2` off the `χ₁₂` row and `4` on it; over `𝔽_{p²}`, `2` and `6`.
S51's ceiling in characteristic `0` is `4` (`finrank_hodgeClasses_prod_le`). -/
theorem ladder_EiErho (h5 : 5 ≤ p) :
    Module.finrank ℤ NSiRho = 2 + Module.finrank ℤ (homLattice I rho) ∧
      Module.finrank ℤ (homLattice I rho) = 0 ∧
      (p % 12 ≠ 11 → rootMultiplicity (p : ℚ)⁻¹ (h2MixedQ p) = 2 ∧ tateCount p = 2) ∧
      (p % 12 = 11 → rootMultiplicity (p : ℚ)⁻¹ (h2MixedQ p) = 4 ∧ tateCount p = 6) :=
  ⟨finrank_hodgeClasses_prod I_im_ne_zero rho_im_ne_zero, finrank_homLattice_I_rho,
    fun h ↦ ⟨(rootMultiplicity_h2Mixed_off p h5 h).1, tateCount_off p h5 h⟩,
    fun h ↦ ⟨(rootMultiplicity_h2Mixed_eleven p h).1, tateCount_eleven p h⟩⟩

end Frobenius

end TauTrack.S75
