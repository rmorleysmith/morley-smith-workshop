import TauTrack.Braiding.MMSDuality
import TauCeti.NumberTheory.Modular.SpecialLinearPresentation

/-!
# The modular data of the semion and of `E₇` as representations of `SL₂(ℤ)` (S77, 7 Dec 2026)

`SemionMonodromy.lean` and `MMSDuality.lean` compute how `τ ↦ τ + 1` and `τ ↦ −1/τ` act on the
two characters of the semion (`c = 1`) and of `E₇` (`c = 7`):

  `S = (1/√2)[[1, 1], [1, −1]]`,   `T_semion = diag(e(−1/24), e(5/24))`,
  `T_{E₇} = diag(e(−7/24), e(11/24))`,   `e(x) = exp(2πix)`.

This file checks the relations of `SL₂(ℤ)` on these matrices and builds the representations.

* `sMat_sq`: **`S² = 1`** (the charge conjugation of both theories is trivial).
* `semion_ST_cube`, `e7_ST_cube`: **`(ST)³ = S² = 1`** for both. The central phase is absorbed:
  `T` already carries `e(−c/24)`. With the bare twists `T' = diag(e(hᵢ))` one gets
  `(ST')³ = e(c/8)·S²`, the Gauss–Milgram phase `e(1/8)` for the semion and `e(7/8)` for `E₇`
  (`semion_ST'_cube`, `e7_ST'_cube`).
* `cube_aux`: the computation behind both. If `b = εia` with `ε² = 1` and `a³(1 + εi) = √2`,
  then `((1/√2)[[1, 1], [1, −1]]·diag(a, b))³ = 1`. For the semion `b = ia`, `a³ = e(−1/8)`; for
  `E₇`, `b = −ia`, `a³ = e(1/8)`.
* `rep`, `rep_S`, `rep_T`: any `S, T` with `S² = 1`, `(ST)³ = 1` define a homomorphism
  `SL₂(ℤ) → GL₂(ℂ)` with `S ↦ S`, `T ↦ T`, by Tau Ceti's presentation
  `SL₂(ℤ) = ⟨s, r | s⁴, s²r⁻³⟩` (`TauCeti.ModularGroup.slLift`, `r = ST`).
* `semionRep`, `e7Rep`, `semionVec_smul`, `e7Vec_smul`: **the characters are equivariant**,
  `χ(γτ) = ρ(γ)χ(τ)` for every `γ ∈ SL₂(ℤ)`, by Mathlib's generation of `SL₂(ℤ)` by `S` and `T`
  (`SpecialLinearGroup.SL2Z_generators`). So `ρ` is the monodromy of the MMS equation on its
  two-dimensional solution space, written in the basis of characters.

Classical: Mathur–Mukhi–Sen (1988) for the characters and their monodromy `[memory]`; Moore–
Seiberg (1989) for `(ST)³ = e(c/8)S²` `[memory]`; Serre's *Trees* for the amalgam presentation of
`SL₂(ℤ)` (cited by Tau Ceti). No novelty is claimed.
-/

open Complex Matrix
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Braiding.SemionSL2

open SemionTheta SemionMonodromy MMSDuality

/-! ## The matrices and their relations -/

/-- **`S = (1/√2)[[1, 1], [1, −1]]`**, for the semion and for `E₇`. -/
noncomputable def sMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹; (√2 : ℂ)⁻¹, -(√2 : ℂ)⁻¹]

/-- **The semion's `T = diag(e(−1/24), e(5/24))`**. -/
noncomputable def tSemion : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cexp (-(2 * π * I / 24)), 0; 0, cexp (2 * π * I * 5 / 24)]

/-- **`E₇`'s `T = diag(e(−7/24), e(11/24))`**. -/
noncomputable def tE7 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cexp (-(2 * π * I * 7 / 24)), 0; 0, cexp (2 * π * I * 11 / 24)]

theorem sqrt_two_ne_zero : (√2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem sqrt_two_sq : (√2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **`S² = 1`**. -/
theorem sMat_sq : sMat ^ 2 = 1 := by
  have h : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ * 2 = 1 := by
    field_simp
    exact sqrt_two_sq.symm
  rw [sq, sMat, mul_fin_two, one_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination h

/-- **The cube of `S·diag(a, εia)`**: if `ε² = 1` and `a³(1 + εi) = s` with `rs = 1`, `s² = 2`,
then `([[r, r], [r, −r]]·diag(a, εia))³ = 1`. -/
theorem cube_aux {r s a ε : ℂ} (hrs : r * s = 1) (hs2 : s ^ 2 = 2) (hε : ε ^ 2 = 1)
    (ha : a ^ 3 * (1 + ε * I) = s) :
    (!![r, r; r, -r] * !![a, 0; 0, ε * I * a]) ^ 3 = 1 := by
  have hI : I ^ 2 = -1 := I_sq
  rw [pow_three, mul_fin_two, mul_fin_two, mul_fin_two, one_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-r ^ 3 * a ^ 3 * ε ^ 2) * hI + (r ^ 3 * a ^ 3) * hε + 2 * r ^ 3 * ha +
      (2 * r ^ 2 + r * s + 1) * hrs + (-r ^ 2) * hs2
  · linear_combination (r ^ 3 * a ^ 3 * ε * I * ε ^ 2) * hI - (r ^ 3 * a ^ 3 * ε * I) * hε
  · linear_combination (r ^ 3 * a ^ 3 * ε ^ 2) * hI - (r ^ 3 * a ^ 3) * hε
  · linear_combination (-(r ^ 3 * a ^ 3 * (2 + ε * I) * ε ^ 2)) * hI +
      (r ^ 3 * a ^ 3 * (2 + ε * I)) * hε + 2 * r ^ 3 * ha + (2 * r ^ 2 + r * s + 1) * hrs +
      (-r ^ 2) * hs2

/-- `e(1/8) = (1 + i)/√2`. -/
theorem exp_pi_div_four : cexp (π / 4 * I) = (√2 : ℂ) / 2 * (1 + I) := by
  have h : (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

/-- `e(−1/8) = (1 − i)/√2`. -/
theorem exp_neg_pi_div_four : cexp (-(π / 4) * I) = (√2 : ℂ) / 2 * (1 - I) := by
  have h : (-(π / 4) : ℂ) = ((-(π / 4) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- The semion's `T` is `diag(a, ia)`, `a = e(−1/24)`. -/
theorem tSemion_eq :
    tSemion = !![cexp (-(2 * π * I / 24)), 0; 0, 1 * I * cexp (-(2 * π * I / 24))] := by
  rw [tSemion, show 2 * π * I * 5 / 24 = π / 2 * I + -(2 * π * I / 24) by ring, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I, one_mul]

/-- `E₇`'s `T` is `diag(a, −ia)`, `a = e(−7/24)`. -/
theorem tE7_eq :
    tE7 = !![cexp (-(2 * π * I * 7 / 24)), 0; 0, -1 * I * cexp (-(2 * π * I * 7 / 24))] := by
  rw [tE7, show 2 * π * I * 11 / 24 = -π / 2 * I + 2 * π * I + -(2 * π * I * 7 / 24) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, Complex.exp_two_pi_mul_I]
  ring_nf

/-- **`(ST)³ = 1` for the semion.** -/
theorem semion_ST_cube : (sMat * tSemion) ^ 3 = 1 := by
  rw [sMat, tSemion_eq]
  refine cube_aux (inv_mul_cancel₀ sqrt_two_ne_zero) sqrt_two_sq (by norm_num) ?_
  rw [← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * -(2 * π * I / 24) = -(π / 4) * I by
    push_cast; ring, exp_neg_pi_div_four]
  linear_combination -((√2 : ℂ) / 2) * I_sq

/-- **`(ST)³ = 1` for `E₇`.** -/
theorem e7_ST_cube : (sMat * tE7) ^ 3 = 1 := by
  rw [sMat, tE7_eq]
  refine cube_aux (inv_mul_cancel₀ sqrt_two_ne_zero) sqrt_two_sq (by norm_num) ?_
  rw [← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * -(2 * π * I * 7 / 24) =
    π / 4 * I + -(2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, exp_pi_div_four]
  linear_combination -((√2 : ℂ) / 2) * I_sq

/-- **The semion's modular data**: `S² = 1` and `(ST)³ = S²`. -/
theorem semion_modular : sMat ^ 2 = 1 ∧ (sMat * tSemion) ^ 3 = sMat ^ 2 :=
  ⟨sMat_sq, by rw [semion_ST_cube, sMat_sq]⟩

/-- **`E₇`'s modular data**: `S² = 1` and `(ST)³ = S²`. -/
theorem e7_modular : sMat ^ 2 = 1 ∧ (sMat * tE7) ^ 3 = sMat ^ 2 :=
  ⟨sMat_sq, by rw [e7_ST_cube, sMat_sq]⟩

/-- **The central phase with the bare twists**: `T' = e(1/24)T = diag(1, e(1/4))` gives
`(ST')³ = e(1/8)·S²` for the semion (`c = 1`). -/
theorem semion_ST'_cube :
    (sMat * (cexp (2 * π * I / 24) • tSemion)) ^ 3 = cexp (2 * π * I / 8) • sMat ^ 2 := by
  rw [mul_smul_comm, smul_pow, semion_ST_cube, sMat_sq, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **The central phase for `E₇`**: `T' = e(7/24)T` gives `(ST')³ = e(7/8)·S²` (`c = 7`). -/
theorem e7_ST'_cube :
    (sMat * (cexp (2 * π * I * 7 / 24) • tE7)) ^ 3 = cexp (2 * π * I * 7 / 8) • sMat ^ 2 := by
  rw [mul_smul_comm, smul_pow, e7_ST_cube, sMat_sq, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-! ## Representations of `SL₂(ℤ)` -/

section Rep

variable (Sm Tm : Matrix (Fin 2) (Fin 2) ℂ) (hS : Sm ^ 2 = 1) (hST : (Sm * Tm) ^ 3 = 1)

/-- **The representation of `SL₂(ℤ)` with `S ↦ Sm`, `ST ↦ SmTm`**, from Tau Ceti's presentation
`⟨s, r | s⁴, s²r⁻³⟩`. -/
noncomputable def rep : SL(2, ℤ) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  TauCeti.ModularGroup.slLift (Units.ofPowEqOne Sm 2 hS two_ne_zero)
    (Units.ofPowEqOne (Sm * Tm) 3 hST three_ne_zero)
    (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one,
        show 4 = 2 * 2 from rfl, pow_mul, hS, one_pow]))
    (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_ofPowEqOne,
        Units.val_ofPowEqOne, hS, hST]))

theorem rep_S : (rep Sm Tm hS hST ModularGroup.S : Matrix (Fin 2) (Fin 2) ℂ) = Sm := by
  rw [rep, TauCeti.ModularGroup.slLift_S, Units.val_ofPowEqOne]

theorem rep_T : (rep Sm Tm hS hST ModularGroup.T : Matrix (Fin 2) (Fin 2) ℂ) = Tm := by
  have hinv : (Units.ofPowEqOne Sm 2 hS two_ne_zero)⁻¹ = Units.ofPowEqOne Sm 2 hS two_ne_zero := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, Units.val_ofPowEqOne, Units.val_one, ← sq, hS]
  rw [← TauCeti.ModularGroup.S_inv_mul_R, map_mul, map_inv, rep, TauCeti.ModularGroup.slLift_S,
    TauCeti.ModularGroup.slLift_R, hinv, Units.val_mul, Units.val_ofPowEqOne,
    Units.val_ofPowEqOne, ← mul_assoc, ← sq, hS, one_mul]

end Rep

/-- **Equivariance from the generators**: a vector function on `ℍ` transforming by `ρ(S)` under
`S` and by `ρ(T)` under `T` transforms by `ρ(γ)` under every `γ ∈ SL₂(ℤ)`. -/
theorem equivariant_of_S_T (ρ : SL(2, ℤ) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (v : ℍ → Fin 2 → ℂ)
    (hS : ∀ τ : ℍ, v (ModularGroup.S • τ) = (ρ ModularGroup.S : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v τ)
    (hT : ∀ τ : ℍ, v (ModularGroup.T • τ) = (ρ ModularGroup.T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v τ)
    (γ : SL(2, ℤ)) (τ : ℍ) : v (γ • τ) = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v τ := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hγ using Subgroup.closure_induction generalizing τ with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hS τ
    · exact hT τ
  | one => simp
  | mul x y _ _ hx hy => rw [mul_smul, hx, hy, map_mul, Units.val_mul, mulVec_mulVec]
  | inv x _ hx =>
    have h := hx (x⁻¹ • τ)
    rw [smul_inv_smul] at h
    rw [h, map_inv, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-! ## The semion and `E₇` -/

/-- The semion's representation. -/
noncomputable def semionRep : SL(2, ℤ) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  rep sMat tSemion sMat_sq semion_ST_cube

/-- `E₇`'s representation. -/
noncomputable def e7Rep : SL(2, ℤ) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  rep sMat tE7 sMat_sq e7_ST_cube

/-- The vector of semion characters `(χ₀, χ₁)`. -/
noncomputable def semionVec (τ : ℍ) : Fin 2 → ℂ := ![semionChar 0 τ, semionChar 1 τ]

/-- The vector of `E₇` characters `(χ^{E₇}₀, χ^{E₇}₁)`. -/
noncomputable def e7Vec (τ : ℍ) : Fin 2 → ℂ := ![e7Char0 τ, e7Char1 τ]

theorem coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  push_cast
  ring

theorem coe_S_smul' (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ :=
  coe_S_smul τ.im_pos

/-- **The semion characters transform by `semionRep`**: `χ(γτ) = ρ(γ)χ(τ)`. -/
theorem semionVec_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    semionVec (γ • τ) = (semionRep γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ semionVec τ := by
  refine equivariant_of_S_T semionRep semionVec (fun σ ↦ ?_) (fun σ ↦ ?_) γ τ
  · rw [semionRep, rep_S, semionVec, semionVec, coe_S_smul', semionChar_neg_one_div 0 σ.im_pos,
      semionChar_neg_one_div 1 σ.im_pos]
    ext i
    fin_cases i <;> simp [sMat, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [semionRep, rep_T, semionVec, semionVec, coe_T_smul, semionChar_zero_add_one,
      semionChar_one_add_one]
    ext i
    fin_cases i <;> simp [tSemion, mulVec, dotProduct, Fin.sum_univ_two]

/-- **The `E₇` characters transform by `e7Rep`**: `χ(γτ) = ρ(γ)χ(τ)`. -/
theorem e7Vec_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    e7Vec (γ • τ) = (e7Rep γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e7Vec τ := by
  refine equivariant_of_S_T e7Rep e7Vec (fun σ ↦ ?_) (fun σ ↦ ?_) γ τ
  · obtain ⟨h0, h1⟩ := e7Char_neg_one_div σ.im_pos
    rw [e7Rep, rep_S, e7Vec, e7Vec, coe_S_smul', h0, h1]
    ext i
    fin_cases i <;> simp [sMat, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · have hσ : 0 < ((σ : ℂ)).im := σ.im_pos
    rw [e7Rep, rep_T, e7Vec, e7Vec, coe_T_smul, e7Char0_add_one hσ, e7Char1_add_one hσ]
    ext i
    fin_cases i <;> simp [tE7, mulVec, dotProduct, Fin.sum_univ_two]

end TauTrack.Braiding.SemionSL2
