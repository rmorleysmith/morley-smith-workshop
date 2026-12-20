/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Congruence.BoundedDenom
public import TauTrack.HeegnerBridge.Congruence.CyclotomicDescent
import all Mathlib.Basic.Real.Basic
import all Mathlib.Tactic.IntervalCases
import all Mathlib.Tactic.Ring.Common
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import all TauTrack.HeegnerBridge.CMValues

/-!
# Level-free Kronecker quotient and universal integrality at Heegner points

For any prime level `N`, any nonzero `M : ℤ`, and any function `F ∈ IsGamma0Fn N (AwayInt M)`:

1. **Hecke polynomial invariance and Fricke commutation** (`cyclicIsogenyPolynomial_smul_Gamma0`,
   `cyclicIsogenyPolynomial_fricke`): for any prime `ℓ ≠ N`, `cyclicIsogenyPolynomial ℓ F` is
   `Γ₀(N)`-invariant and commutes with the Fricke involution:
   `cyclicIsogenyPolynomial ℓ F (fricke N τ) = cyclicIsogenyPolynomial ℓ (F ∘ fricke N) τ`.
2. **Kronecker quotient** (`kroneckerQuot`, `isGamma0Fn_kroneckerQuot`): for any prime `ℓ ≠ N` with
   `ℓ ∤ M`, the divided difference
   `kroneckerQuot ℓ F k τ = ((cyclicIsogenyPolynomial ℓ F τ).coeff k - ((X - C (F τ^ℓ)) * (X^ℓ - C (F τ))).coeff k) / ℓ`
   again belongs to `IsGamma0Fn N (AwayInt M)`.
3. **Universal integrality** (`exists_monic_poly_j_eval_eq_zero`, `valuation_heegnerValue_le_one`,
   `exists_pow_mul_isIntegral_int_heegnerValue`): for ANY `h ∈ IsGamma0Fn N (AwayInt M)`, the
   `SL₂(ℤ)`-invariant polynomial `∏ᵢ (X - orbitVal N h τ i)` has coefficients in `(AwayInt M)[j]`
   (using `shiftProd_laurent_descent` at `q = N`, with no assumption on `N` vs `M`). Consequently,
   the ring-class-field value `heegnerValue` of `h` at ANY Heegner point has valuation `≤ 1` at
   every place of residue characteristic `ℓ ∤ M` (even if the place divides the Vandermonde
   discriminant `D(j(c))`), and `M^e * heegnerValue` is integral over `ℤ` for some `e : ℕ`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField ValuativeRel IsLocalRing
open TauCeti TauCeti.ModularForm TauCeti.UpperHalfPlane FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Kolyvagin
open scoped MatrixGroups Manifold LaurentSeries ValuativeRel

noncomputable section

namespace TauTrack.HeegnerBridge.Congruence

/-! ## `Γ₀(N)`-invariance of `cyclicIsogenyPolynomial ℓ F` for `ℓ ≠ N` -/

theorem repsRightMulFactor_mem_Gamma0_of_ne {N ℓ : ℕ} (hN : N.Prime) (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) {A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)}
    (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
    repsRightMulFactor (by exact_mod_cast hℓ.ne_zero) γ⁻¹ A ∈ Gamma0 N := by
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  set g := repsRightMulFactor hℓne γ⁻¹ A
  set B := repsRightMul hℓne γ⁻¹ A
  have hB : B ∈ FixedDetMatrices.reps (ℓ : ℤ) := repsRightMul_mem_reps hℓne γ⁻¹ A
  have hArep : A ∈ FixedDetMatrices.reps (ℓ : ℤ) := (FixedDetMatrices.mem_primitiveReps.mp hA).1
  have hmat : (g : Matrix (Fin 2) (Fin 2) ℤ) * A.val =
      B.val * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℤ) * (A.val * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
        B.val := by
      have h1 : B.val = (g • traceFormulaMatrixRight γ⁻¹ A).val := rfl
      simpa [FixedDetMatrices.smul_coe, val_traceFormulaMatrixRight] using h1.symm
    calc (g : Matrix (Fin 2) (Fin 2) ℤ) * A.val
        = ((g : Matrix (Fin 2) (Fin 2) ℤ) * A.val) *
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) *
              ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
            have : (γ : Matrix (Fin 2) (Fin 2) ℤ) *
                ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.SpecialLinearGroup.coe_one]
            rw [this, Matrix.mul_one]
      _ = ((g : Matrix (Fin 2) (Fin 2) ℤ) * (A.val * (γ : Matrix (Fin 2) (Fin 2) ℤ))) *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
            simp only [Matrix.mul_assoc]
      _ = B.val * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by rw [hmul]
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hmat
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hArep.1, hB.1, mul_zero, add_zero,
    zero_mul, zero_add] at h10
  have hγinv : (N : ℤ) ∣ (γ⁻¹ : SL(2, ℤ)) 1 0 :=
    (CongruenceSubgroup.mem_Gamma0_iff_dvd).mp (Subgroup.inv_mem _ hγ)
  have hdvd : (N : ℤ) ∣ g 1 0 * A.val 0 0 := by
    rw [h10]
    exact dvd_mul_of_dvd_right hγinv _
  have hNp : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
  have hnot : ¬ ((N : ℤ) ∣ A.val 0 0) := by
    intro hNa
    have hNℓ : (N : ℤ) ∣ (ℓ : ℤ) := by
      have hdet := FixedDetMatrices.apply_zero_zero_mul_apply_one_one hArep.1
      rw [← hdet]
      exact dvd_mul_of_dvd_left hNa _
    have hNnat : N ∣ ℓ := by exact_mod_cast hNℓ
    rcases hℓ.eq_one_or_self_of_dvd N hNnat with h1 | hNeq
    · exact hN.ne_one h1
    · exact hℓN hNeq.symm
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  exact (hNp.dvd_or_dvd hdvd).resolve_right hnot

theorem cyclicIsogenyPolynomial_smul_Gamma0 {N ℓ : ℕ} [NeZero ℓ] (hN : N.Prime) (hℓ : ℓ.Prime)
    (hℓN : ℓ ≠ N) {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    cyclicIsogenyPolynomial ℓ F (γ • τ) = cyclicIsogenyPolynomial ℓ F τ := by
  classical
  have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hSL : ∀ (g : SL(2, ℤ)) (z : ℍ),
      Matrix.SpecialLinearGroup.mapGL ℝ g • z = g • z :=
    fun _ _ ↦ (MulAction.compHom_smul_def _ _ _).symm
  have hperm (A : FixedDetMatrix (Fin 2) ℤ ℓ)
      (hA : A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ)) :
      Polynomial.X - Polynomial.C (F (FixedDetMatrices.toGLReal hℓne A • (γ • τ))) =
        Polynomial.X - Polynomial.C
          (F (FixedDetMatrices.toGLReal hℓne (repsRightMul hℓne γ⁻¹ A) • τ)) := by
    rw [toGLReal_repsRightMul, inv_inv, mul_smul, mul_smul, hSL, hSL,
      hF _ (repsRightMulFactor_mem_Gamma0_of_ne hN hℓ hℓN hγ hA)]
  rw [cyclicIsogenyPolynomial, cyclicIsogenyPolynomial, Finset.prod_congr rfl hperm,
    ← Finset.prod_image (f := fun A ↦
      Polynomial.X - Polynomial.C (F (FixedDetMatrices.toGLReal hℓne A • τ)))
      (repsRightMul_injOn_primitiveReps hℓne γ⁻¹),
    image_repsRightMul_primitiveReps]

/-! ## Exact Fricke commutation of `cyclicIsogenyPolynomial ℓ` -/

private theorem toGLReal_infMat_smul_fricke {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hN : N.Prime)
    (hℓ : ℓ.Prime) (τ : ℍ) :
    FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • fricke N τ =
      fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
        (shiftMat ℓ ⟨0, hℓ.pos⟩) • τ) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne_zero
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  apply UpperHalfPlane.ext
  rw [toGLReal_infMat_smul, scaleGL_smul_eq, UpperHalfPlane.coe_pos_real_smul, coe_fricke,
    coe_fricke, toGLReal_shiftMat_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul]
  simp only [posN, Complex.real_smul, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_add,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp [hNne, hℓne, hτ]

private theorem toGLReal_shiftMat_zero_smul_fricke {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hN : N.Prime)
    (hℓ : ℓ.Prime) (τ : ℍ) :
    FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ ⟨0, hℓ.pos⟩) • fricke N τ =
      fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • τ) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne_zero
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  apply UpperHalfPlane.ext
  rw [toGLReal_shiftMat_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul,
    coe_fricke, coe_fricke, toGLReal_infMat_smul, scaleGL_smul_eq,
    UpperHalfPlane.coe_pos_real_smul]
  simp only [posN, Complex.real_smul, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_add,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp [hNne, hℓne, hτ]

/-- **Exact Fricke commutation**: for distinct primes `N, ℓ` and any `Γ₀(N)`-invariant `F`,
`cyclicIsogenyPolynomial ℓ F (fricke N τ) = cyclicIsogenyPolynomial ℓ (F ∘ fricke N) τ`. -/
theorem cyclicIsogenyPolynomial_fricke {N ℓ : ℕ} [NeZero N] [NeZero ℓ]
    (hN : N.Prime) (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) (τ : ℍ) :
    cyclicIsogenyPolynomial ℓ F (fricke N τ) =
      cyclicIsogenyPolynomial ℓ (F ∘ fricke N) τ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hN_zmod_ne : (N : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ N := (ZMod.natCast_eq_zero_iff N ℓ).mp h0
    rcases hN.eq_one_or_self_of_dvd ℓ hdvd with h1 | heq
    · exact hℓ.ne_one h1
    · exact hℓN heq
  -- Involution `b ↦ b'` on `{b : Fin ℓ | b ≠ 0}` satisfying `N * b * b' ≡ -1 (mod ℓ)`.
  let invFin : Fin ℓ → Fin ℓ := fun b ↦
    if (b : ℕ) = 0 then ⟨0, hℓ.pos⟩
    else ⟨((-( (N : ZMod ℓ) * (b : ZMod ℓ) ))⁻¹).val, ZMod.val_lt _⟩
  have hinv_zero : invFin ⟨0, hℓ.pos⟩ = ⟨0, hℓ.pos⟩ := by simp [invFin]
  have hb_zmod_ne : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 → (b : ZMod ℓ) ≠ 0 := fun b hb0 h0 ↦ by
    have hdvd : ℓ ∣ (b : ℕ) := (ZMod.natCast_eq_zero_iff (b : ℕ) ℓ).mp h0
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd
    exact absurd b.isLt (not_lt_of_ge hle)
  have hinv_ne_zero : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 → (invFin b : ℕ) ≠ 0 := fun b hb0 ↦ by
    simp only [invFin, hb0, ↓reduceIte]
    have hprod_ne : -((N : ZMod ℓ) * (b : ZMod ℓ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hN_zmod_ne (hb_zmod_ne b hb0))
    have hinv_ne : (-((N : ZMod ℓ) * (b : ZMod ℓ)))⁻¹ ≠ 0 := inv_ne_zero hprod_ne
    intro hval0
    exact hinv_ne ((ZMod.val_eq_zero _).mp hval0)
  have hinv_prod : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 →
      (N : ZMod ℓ) * (b : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) = -1 := fun b hb0 ↦ by
    simp only [invFin, hb0, ↓reduceIte, ZMod.natCast_zmod_val]
    have hprod_ne : (N : ZMod ℓ) * (b : ZMod ℓ) ≠ 0 := mul_ne_zero hN_zmod_ne (hb_zmod_ne b hb0)
    rw [inv_neg, mul_neg, mul_inv_cancel₀ hprod_ne]
  have hinv_invol : ∀ b : Fin ℓ, invFin (invFin b) = b := fun b ↦ by
    by_cases hb0 : (b : ℕ) = 0
    · have hb : b = ⟨0, hℓ.pos⟩ := Fin.ext hb0
      subst hb; simp [invFin]
    · have hb'0 := hinv_ne_zero b hb0
      apply Fin.ext
      have h1 := hinv_prod b hb0
      have h2 := hinv_prod (invFin b) hb'0
      have hprod_ne : (N : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) ≠ 0 :=
        mul_ne_zero hN_zmod_ne (hb_zmod_ne _ hb'0)
      have heqZ : ((invFin (invFin b) : ℕ) : ZMod ℓ) = (b : ZMod ℓ) := by
        apply mul_left_cancel₀ hprod_ne
        calc (N : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) * ((invFin (invFin b) : ℕ) : ZMod ℓ)
            = -1 := h2
          _ = (N : ZMod ℓ) * (b : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) := h1.symm
          _ = (N : ZMod ℓ) * ((invFin b : ℕ) : ZMod ℓ) * (b : ZMod ℓ) := by ring
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heqZ
      rwa [Nat.mod_eq_of_lt (invFin (invFin b)).isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  -- Key value identity for `b ≠ 0`: `F (shiftMat ℓ b • fricke N τ) = F (fricke N (shiftMat ℓ (invFin b) • τ))`.
  have hshift_pos : ∀ b : Fin ℓ, (b : ℕ) ≠ 0 →
      F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) • fricke N τ) =
        F (fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
          (shiftMat ℓ (invFin b)) • τ)) := fun b hb0 ↦ by
    set b' := invFin b
    have hmod0 : (((N : ℤ) * (b : ℤ) * (b' : ℤ) + 1 : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      rw [hinv_prod b hb0, neg_add_cancel]
    obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hmod0
    have hdet : (ℓ : ℤ) * d - (-(b : ℤ)) * (-(N : ℤ) * (b' : ℤ)) = 1 := by linarith
    let γ : SL(2, ℤ) := ⟨!![(ℓ : ℤ), -(b : ℤ); -(N : ℤ) * (b' : ℤ), d], by
      simp only [Matrix.det_fin_two_of]; exact hdet⟩
    have hγ : γ ∈ Gamma0 N := by
      rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
      exact ⟨-(b' : ℤ), by change -(N : ℤ) * (b' : ℤ) = (N : ℤ) * -(b' : ℤ); ring⟩
    have hmapGL : ∀ r c : Fin 2,
        ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) r c =
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) r c : ℝ) := fun r c ↦ by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; simp
    have hshiftGL : ∀ (x : Fin ℓ) (r c : Fin 2),
        ((FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ x) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) r c = ((shiftMat ℓ x).val r c : ℝ) := fun _ _ _ ↦ rfl
    have hGL_eq :
        Matrix.SpecialLinearGroup.mapGL ℝ γ *
          FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) * frickeGL ℝ N =
        frickeGL ℝ N * FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b') := by
      apply Units.ext
      ext r c
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmapGL, hshiftGL]
      have hdetR : (ℓ : ℝ) * (d : ℝ) - (N : ℝ) * (b : ℝ) * (b' : ℝ) = 1 := by
        have : (ℓ : ℤ) * d - (N : ℤ) * (b : ℤ) * (b' : ℤ) = 1 := by linarith
        exact_mod_cast this
      fin_cases r <;> fin_cases c <;> simp [frickeGL, γ, shiftMat]
      · exact Or.inl (by ring)
      · linear_combination (N : ℝ) * hdetR
    have hSL : ∀ z : ℍ, γ • z = Matrix.SpecialLinearGroup.mapGL ℝ γ • z :=
      fun _ ↦ MulAction.compHom_smul_def _ _ _
    have hsmul : γ • (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) •
        fricke N τ) =
        fricke N (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b') • τ) := by
      rw [hSL, fricke, fricke, ← mul_smul, ← mul_smul, hGL_eq, mul_smul]
    rw [← hF γ hγ, hsmul]
  -- Split `shiftProd` into `b = 0` and `b ≠ 0`, swapping `infMat` with `shiftMat 0` and
  -- permuting `b ≠ 0` by `invFin`.
  rw [cyclicIsogenyPolynomial_eq_mul_shiftProd hℓ F (fricke N τ),
    cyclicIsogenyPolynomial_eq_mul_shiftProd hℓ (F ∘ fricke N) τ, shiftProd, shiftProd]
  have h0_mem : (⟨0, hℓ.pos⟩ : Fin ℓ) ∈ (Finset.univ : Finset (Fin ℓ)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ h0_mem]
  have hswap1 :
      F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • fricke N τ) =
      (F ∘ fricke N) (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
        (shiftMat ℓ ⟨0, hℓ.pos⟩) • τ) :=
    congrArg F (toGLReal_infMat_smul_fricke hN hℓ τ)
  have hswap2 :
      F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ ⟨0, hℓ.pos⟩) •
        fricke N τ) =
      (F ∘ fricke N) (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • τ) :=
    congrArg F (toGLReal_shiftMat_zero_smul_fricke hN hℓ τ)
  have hrest :
      ∏ b ∈ Finset.univ.erase (⟨0, hℓ.pos⟩ : Fin ℓ),
        (Polynomial.X - Polynomial.C
          (F (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (shiftMat ℓ b) • fricke N τ))) =
      ∏ b ∈ Finset.univ.erase (⟨0, hℓ.pos⟩ : Fin ℓ),
        (Polynomial.X - Polynomial.C
          ((F ∘ fricke N) (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ)
            (shiftMat ℓ b) • τ))) := by
    refine Finset.prod_bij' (fun b _ ↦ invFin b) (fun b _ ↦ invFin b) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      exact Finset.mem_erase.mpr ⟨fun h ↦ hinv_ne_zero b hb0 (congrArg Fin.val h), Finset.mem_univ _⟩
    · intro b hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      exact Finset.mem_erase.mpr ⟨fun h ↦ hinv_ne_zero b hb0 (congrArg Fin.val h), Finset.mem_univ _⟩
    · intro b _; exact hinv_invol b
    · intro b _; exact hinv_invol b
    · intro b hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      rw [hshift_pos b hb0]; rfl
  rw [hswap1, hswap2, hrest]
  ring

/-! ## The Kronecker quotient lies in `IsGamma0Fn N (AwayInt M)` -/

/-- The `k`-th Kronecker quotient of `F` at prime `ℓ`:
`((cyclicIsogenyPolynomial ℓ F τ).coeff k - ((X - C (F τ^ℓ)) * (X^ℓ - C (F τ))).coeff k) / ℓ`. -/
def kroneckerQuot (ℓ : ℕ) [NeZero ℓ] (F : ℍ → ℂ) (k : ℕ) (τ : ℍ) : ℂ :=
  ((cyclicIsogenyPolynomial ℓ F τ).coeff k -
    ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) *
      (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k) / (ℓ : ℂ)

/-- Explicit formula for `((X - C (a ^ ℓ)) * (X ^ ℓ - C a)).coeff k` in any commutative ring. -/
private theorem coeff_kroneckerModel {R : Type*} [CommRing R] (ℓ : ℕ) (a : R) (k : ℕ) :
    ((Polynomial.X - Polynomial.C (a ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C a)).coeff k =
      (if k = ℓ + 1 then 1 else 0) -
      (if k = ℓ then a ^ ℓ else 0) -
      (if k = 1 then a else 0) +
      (if k = 0 then a ^ (ℓ + 1) else 0) := by
  have hexp : (Polynomial.X - Polynomial.C (a ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C a) =
      Polynomial.X ^ (ℓ + 1) - Polynomial.C (a ^ ℓ) * Polynomial.X ^ ℓ -
        Polynomial.C a * Polynomial.X + Polynomial.C (a ^ (ℓ + 1)) := by
    rw [pow_succ, pow_succ, map_mul]
    ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C]
  have h1k : (if 1 = k then (1 : R) else 0) = if k = 1 then 1 else 0 := by
    simp only [eq_comm]
  rw [h1k]
  split_ifs <;> ring

/-- Helper: cusp-`∞` meromorphicity and `AwayInt M` `q`-expansion of `kroneckerQuot ℓ F k`. -/
private theorem kroneckerQuot_cusp {M : ℤ} {ℓ : ℕ} [NeZero ℓ] (hM : M ≠ 0) (hℓ : ℓ.Prime)
    (hℓM : ¬ ((ℓ : ℤ) ∣ M)) {F : ℍ → ℂ} (hF_mdiff : MDiff F)
    (hF_per : Function.Periodic (F ∘ ofComplex) 1) (hF_mer : MeromorphicAt (cuspFunction 1 F) 0)
    (hF_coeff : TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries (AwayInt M)) (k : ℕ) :
    MeromorphicAt (cuspFunction 1 (kroneckerQuot ℓ F k)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (kroneckerQuot ℓ F k) ∈ coeffSeries (AwayInt M) := by
  classical
  obtain ⟨FSeries, hFser⟩ := hF_coeff
  obtain ⟨hmer_c, cR, hcR_C, hcR_Z⟩ :=
    cyclicIsogenyPolynomial_laurent_descent_and_kronecker hℓ hF_mdiff hF_per hF_mer FSeries hFser
  -- Meromorphicity and `q`-expansion of the model polynomial's `k`-th coefficient.
  let modelFn : ℍ → ℂ := fun τ ↦
    ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k
  let dR : LaurentSeries (AwayInt M) :=
    ((Polynomial.X - Polynomial.C (FSeries ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C FSeries)).coeff k
  have hmodel_eq : modelFn =
      (fun _ ↦ if k = ℓ + 1 then (1 : ℂ) else 0) -
      (if k = ℓ then F ^ ℓ else 0) -
      (if k = 1 then F else 0) +
      (if k = 0 then F ^ (ℓ + 1) else 0) := by
    funext τ
    simp only [modelFn, Pi.add_apply, Pi.sub_apply, coeff_kroneckerModel]
    congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;> simp
  have hmer_if : ∀ {p : Prop} [Decidable p] {g : ℍ → ℂ},
      MeromorphicAt (cuspFunction 1 g) 0 → MeromorphicAt (cuspFunction 1 (if p then g else 0)) 0 := by
    intro p _ g hg
    split_ifs
    · exact hg
    · exact meromorphicAt_cuspFunction_const 0
  have hmer_model : MeromorphicAt (cuspFunction 1 modelFn) 0 := by
    rw [hmodel_eq]
    exact meromorphicAt_cuspFunction_add
      (meromorphicAt_cuspFunction_sub
        (meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_const _)
          (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)))
        (hmer_if hF_mer))
      (hmer_if (meromorphicAt_cuspFunction_pow hF_mer (ℓ + 1)))
  have hlau_if : ∀ {p : Prop} [Decidable p] {g : ℍ → ℂ},
      laurentQExpansion 1 (if p then g else 0) = if p then laurentQExpansion 1 g else 0 := by
    intro p _ g; split_ifs
    · rfl
    · exact laurentQExpansion_zero 1
  have hlau_model : HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) dR =
      laurentQExpansion 1 modelFn := by
    rw [hmodel_eq,
      laurentQExpansion_add
        (meromorphicAt_cuspFunction_sub
          (meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_const _)
            (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)))
          (hmer_if hF_mer))
        (hmer_if (meromorphicAt_cuspFunction_pow hF_mer (ℓ + 1))),
      laurentQExpansion_sub
        (meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_const _)
          (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)))
        (hmer_if hF_mer),
      laurentQExpansion_sub (meromorphicAt_cuspFunction_const _)
        (hmer_if (meromorphicAt_cuspFunction_pow hF_mer ℓ)),
      laurentQExpansion_const, hlau_if, hlau_if, hlau_if,
      laurentQExpansion_pow hF_mer, laurentQExpansion_pow hF_mer]
    simp only [dR, coeff_kroneckerModel, map_add, map_sub]
    congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;>
      simp [hFser, map_pow]
  -- `kroneckerQuot ℓ F k` is `(c - modelFn) * ℓ⁻¹`, hence meromorphic at `0`.
  have hquot_eq : kroneckerQuot ℓ F k =
      (fun _ ↦ ((ℓ : ℂ)⁻¹)) * ((fun τ ↦ (cyclicIsogenyPolynomial ℓ F τ).coeff k) - modelFn) := by
    funext τ; simp [kroneckerQuot, modelFn, div_eq_inv_mul]
  have hmer_diff : MeromorphicAt (cuspFunction 1
      ((fun τ ↦ (cyclicIsogenyPolynomial ℓ F τ).coeff k) - modelFn)) 0 :=
    meromorphicAt_cuspFunction_sub (hmer_c k) hmer_model
  have hmer_quot : MeromorphicAt (cuspFunction 1 (kroneckerQuot ℓ F k)) 0 := by
    rw [hquot_eq]
    exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hmer_diff
  -- Every coefficient of `cR k - dR` is divisible by `ℓ` in `AwayInt M`.
  let φ : AwayInt M →+* ZMod ℓ := AwayInt.toZMod hM hℓ hℓM
  have hmod_zero : HahnSeries.mapRingHom φ (cR k - dR) = 0 := by
    rw [map_sub, hcR_Z φ k]
    have hdR_Z : HahnSeries.mapRingHom φ dR =
        ((Polynomial.X - Polynomial.C (HahnSeries.mapRingHom φ FSeries ^ ℓ)) *
          (Polynomial.X ^ ℓ - Polynomial.C (HahnSeries.mapRingHom φ FSeries))).coeff k := by
      simp only [dR, coeff_kroneckerModel, map_add, map_sub]
      congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;> simp [map_pow]
    rw [hdR_Z, sub_self]
  have hdvd_coeff : ∀ n : ℤ, ∃ y : AwayInt M, (cR k - dR).coeff n = (ℓ : AwayInt M) * y := fun n ↦ by
    apply AwayInt.ker_toZMod hM hℓ hℓM
    have := congrArg (fun s : LaurentSeries (ZMod ℓ) ↦ s.coeff n) hmod_zero
    simpa [HahnSeries.coeff_mapRingHom] using this
  let divEll : ZeroHom (AwayInt M) (AwayInt M) :=
    ⟨fun x ↦ if hx : ∃ y : AwayInt M, x = (ℓ : AwayInt M) * y then hx.choose else 0, by
      have h0 : ∃ y : AwayInt M, (0 : AwayInt M) = (ℓ : AwayInt M) * y := ⟨0, by simp⟩
      simp only [h0, ↓reduceDIte]
      have hℓne : (ℓ : AwayInt M) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      exact (mul_eq_zero.mp h0.choose_spec.symm).resolve_left hℓne⟩
  let QSeries : LaurentSeries (AwayInt M) := (cR k - dR).map divEll
  have hℓQ : HahnSeries.C (ℓ : AwayInt M) * QSeries = cR k - dR := by
    ext n
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    have hcoeff_map : QSeries.coeff n = divEll ((cR k - dR).coeff n) := rfl
    rw [hcoeff_map]
    simp only [divEll, ZeroHom.coe_mk, hdvd_coeff n, ↓reduceDIte]
    exact congrArg AwayInt.val (hdvd_coeff n).choose_spec.symm
  refine ⟨hmer_quot, ⟨QSeries, ?_⟩⟩
  have hℓC_ne : (HahnSeries.C (ℓ : ℂ) : LaurentSeries ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 0) h0
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at this
    exact (Nat.cast_ne_zero.mpr hℓ.ne_zero) this
  apply mul_left_cancel₀ hℓC_ne
  have hLHS : HahnSeries.C (ℓ : ℂ) * HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) QSeries =
      HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) (cR k - dR) := by
    rw [← hℓQ, map_mul]
    congr 1
    ext n; simp
  rw [hLHS, map_sub, hcR_C k, hlau_model, hquot_eq,
    laurentQExpansion_mul (meromorphicAt_cuspFunction_const _) hmer_diff,
    laurentQExpansion_const, laurentQExpansion_sub (hmer_c k) hmer_model, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero), map_one, one_mul]

/-- **The Kronecker quotient lies in `IsGamma0Fn N (AwayInt M)`** for every prime `ℓ ≠ N` with
`ℓ ∤ M` and every `F ∈ IsGamma0Fn N (AwayInt M)`. -/
theorem isGamma0Fn_kroneckerQuot {N ℓ : ℕ} [NeZero N] [NeZero ℓ] {M : ℤ}
    (hN : N.Prime) (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N) (hM : M ≠ 0) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {F : ℍ → ℂ} (hF : IsGamma0Fn N (AwayInt M) F) (k : ℕ) :
    IsGamma0Fn N (AwayInt M) (kroneckerQuot ℓ F k) := by
  have hF_per : Function.Periodic (F ∘ ofComplex) 1 := periodic_of_Gamma0_inv N hF.inv
  have hFw_per : Function.Periodic ((F ∘ fricke N) ∘ ofComplex) 1 :=
    periodic_of_Gamma0_inv N hF.fricke.inv
  have hcusp_inf := kroneckerQuot_cusp hM hℓ hℓM hF.mdiff hF_per hF.mer hF.coeff k
  have hcusp_fr := kroneckerQuot_cusp hM hℓ hℓM hF.fricke.mdiff hFw_per hF.mer_fricke
    hF.coeff_fricke k
  have hcomp_fr : kroneckerQuot ℓ F k ∘ fricke N = kroneckerQuot ℓ (F ∘ fricke N) k := by
    funext τ
    simp only [Function.comp_apply, kroneckerQuot, cyclicIsogenyPolynomial_fricke hN hℓ hℓN hF.inv]
  have hmdiff_model : MDiff (fun τ : ℍ ↦
      ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k :
      ℍ → ℂ) := by
    have hfun : (fun τ : ℍ ↦ ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) *
        (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k) =
        fun τ ↦ (if k = ℓ + 1 then (1 : ℂ) else 0) -
          (if k = ℓ then F τ ^ ℓ else 0) - (if k = 1 then F τ else 0) +
          (if k = 0 then F τ ^ (ℓ + 1) else 0) :=
      funext fun τ ↦ coeff_kroneckerModel ℓ (F τ) k
    rw [hfun]
    have hm0 : MDiff (fun _ : ℍ ↦ if k = ℓ + 1 then (1 : ℂ) else 0) := mdifferentiable_const
    have hm1 : MDiff (fun τ : ℍ ↦ if k = ℓ then F τ ^ ℓ else (0 : ℂ)) := by
      by_cases hk : k = ℓ
      · simp only [hk, ↓reduceIte]; exact (hF.pow ℓ).mdiff
      · simp only [hk, ↓reduceIte]; exact mdifferentiable_const
    have hm2 : MDiff (fun τ : ℍ ↦ if k = 1 then F τ else (0 : ℂ)) := by
      by_cases hk : k = 1
      · simp only [hk, ↓reduceIte]; exact hF.mdiff
      · simp only [hk, ↓reduceIte]; exact mdifferentiable_const
    have hm3 : MDiff (fun τ : ℍ ↦ if k = 0 then F τ ^ (ℓ + 1) else (0 : ℂ)) := by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact (hF.pow (ℓ + 1)).mdiff
      · simp only [hk, ↓reduceIte]; exact mdifferentiable_const
    exact ((hm0.sub hm1).sub hm2).add hm3
  refine ⟨?_, ?_, hcusp_inf.1, hcusp_inf.2, ?_, ?_⟩
  · have hfun : kroneckerQuot ℓ F k = fun τ ↦
        ((cyclicIsogenyPolynomial ℓ F τ).coeff k -
          ((Polynomial.X - Polynomial.C (F τ ^ ℓ)) *
            (Polynomial.X ^ ℓ - Polynomial.C (F τ))).coeff k) * (ℓ : ℂ)⁻¹ := by
      funext τ; simp [kroneckerQuot, div_eq_mul_inv]
    rw [hfun]
    exact ((mdiff_coeff_cyclicIsogenyPolynomial hF.mdiff k).sub hmdiff_model).mul
      mdifferentiable_const
  · intro γ hγ τ
    simp only [kroneckerQuot, cyclicIsogenyPolynomial_smul_Gamma0 hN hℓ hℓN hF.inv hγ τ,
      hF.inv γ hγ τ]
  · rw [hcomp_fr]; exact hcusp_fr.1
  · rw [hcomp_fr]; exact hcusp_fr.2

/-! ## Universal integrality of `heegnerValue` for any `h ∈ IsGamma0Fn N (AwayInt M)` -/

/-- The `SL₂(ℤ)`-invariant monic polynomial over the fibre of `X₀(N) → X(1)` for `h`. -/
def orbitPoly (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) : ℂ[X] :=
  ∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (orbitVal N h τ i))

theorem orbitPoly_eq_mul_shiftProd (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    orbitPoly N h τ = (Polynomial.X - Polynomial.C (h τ)) * shiftProd N (h ∘ fricke N) τ := by
  simp only [orbitPoly, Fin.prod_univ_succ, orbitVal_zero, orbitVal_succ, shiftProd, shift,
    Function.comp_apply]

theorem orbitPoly_monic (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    (orbitPoly N h τ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem orbitPoly_natDegree (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    (orbitPoly N h τ).natDegree = N + 1 := by
  rw [orbitPoly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp

theorem orbitPoly_eval_self (N : ℕ) [NeZero N] (h : ℍ → ℂ) (τ : ℍ) :
    (orbitPoly N h τ).eval (h τ) = 0 := by
  rw [orbitPoly_eq_mul_shiftProd, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul]

section OrbitPolySL2Z

local instance (N : ℕ) [NeZero N] : Fintype (SL(2, ℤ) ⧸ Gamma0 N) :=
  Subgroup.fintypeQuotientOfFiniteIndex

private theorem orbitPoly_eq_prod_cosetVal {N : ℕ} [NeZero N] (hN : N.Prime) {h : ℍ → ℂ}
    (hh : ∀ γ ∈ Gamma0 N, ∀ τ, h (γ • τ) = h τ) (τ : ℍ) :
    orbitPoly N h τ =
      ∏ q : SL(2, ℤ) ⧸ Gamma0 N, (Polynomial.X - Polynomial.C (cosetVal hh τ q)) := by
  rw [orbitPoly, ← (cosetOf_bijective hN).prod_comp
    (fun q ↦ Polynomial.X - Polynomial.C (cosetVal hh τ q))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [cosetVal_cosetOf]

theorem orbitPoly_smul {N : ℕ} [NeZero N] (hN : N.Prime) {h : ℍ → ℂ}
    (hh : ∀ γ ∈ Gamma0 N, ∀ τ, h (γ • τ) = h τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    orbitPoly N h (γ • τ) = orbitPoly N h τ := by
  rw [orbitPoly_eq_prod_cosetVal hN hh, orbitPoly_eq_prod_cosetVal hN hh]
  rw [← Equiv.prod_comp (MulAction.toPerm (γ⁻¹ : SL(2, ℤ)) : Equiv.Perm (SL(2, ℤ) ⧸ Gamma0 N))
    (fun q ↦ Polynomial.X - Polynomial.C (cosetVal hh τ q))]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [cosetVal_smul]; rfl

end OrbitPolySL2Z

/-- **Monic polynomial relation over `R[j]` for every `h ∈ IsGamma0Fn N R`**: for any integral
domain `R` of characteristic zero and any prime level `N` (including `N = 2`, with no coprimality
assumption on `N`), there exist polynomials `P : Fin (N + 1) → R[X]` such that
`h τ ^ (N + 1) + ∑ k : Fin (N + 1), aeval (j τ) (P k) * h τ ^ k = 0` for all `τ : ℍ`. -/
theorem exists_monic_poly_j_eval_eq_zero {N : ℕ} [NeZero N] {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Algebra R ℂ] (hN : N.Prime) {h : ℍ → ℂ} (hh : IsGamma0Fn N R h) :
    ∃ P : Fin (N + 1) → R[X], ∀ τ : ℍ,
      h τ ^ (N + 1) + ∑ k : Fin (N + 1), aeval (j τ) (P k) * h τ ^ (k : ℕ) = 0 := by
  obtain ⟨HSeries, hHser⟩ := hh.coeff
  obtain ⟨HwSeries, hHwser⟩ := hh.coeff_fricke
  have hHw_per : Function.Periodic ((h ∘ fricke N) ∘ ofComplex) 1 :=
    periodic_of_Gamma0_inv N hh.fricke.inv
  obtain ⟨hmer_sh, cSh, hcSh_C, -⟩ :=
    shiftProd_laurent_descent hN hh.fricke.mdiff hHw_per hh.mer_fricke HwSeries hHwser
  have hcoeff_split : ∀ k : ℕ,
      (fun τ : ℍ ↦ (orbitPoly N h τ).coeff k) =
        match k with
        | 0 => -(h * fun τ ↦ (shiftProd N (h ∘ fricke N) τ).coeff 0)
        | m + 1 => (fun τ ↦ (shiftProd N (h ∘ fricke N) τ).coeff m) -
            (h * fun τ ↦ (shiftProd N (h ∘ fricke N) τ).coeff (m + 1)) := fun k ↦ by
    funext τ
    rw [orbitPoly_eq_mul_shiftProd, sub_mul, Polynomial.coeff_sub]
    cases k with
    | zero => simp [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero]
    | succ m => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  have hpoly_k : ∀ k : Fin (N + 1), ∃ Pk : R[X], ∀ τ : ℍ,
      aeval (j τ) Pk = (orbitPoly N h τ).coeff (k : ℕ) := fun k ↦ by
    have hmdiff_k : MDiff fun τ : ℍ ↦ (orbitPoly N h τ).coeff (k : ℕ) := by
      refine mdiff_coeff_prod_X_sub_C _ _ (fun i _ ↦ ?_) (k : ℕ)
      refine Fin.cases hh.mdiff (fun b ↦ ?_) i
      exact (hh.mdiff.comp (mdifferentiable_fricke N)).comp (mdifferentiable_shift N b)
    have hinv_k : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
        (orbitPoly N h (γ • τ)).coeff (k : ℕ) = (orbitPoly N h τ).coeff (k : ℕ) :=
      fun γ τ ↦ congrArg (fun Q : ℂ[X] ↦ Q.coeff (k : ℕ)) (orbitPoly_smul hN hh.inv γ τ)
    have hmer_k : MeromorphicAt (cuspFunction 1 fun τ ↦ (orbitPoly N h τ).coeff (k : ℕ)) 0 := by
      rw [hcoeff_split (k : ℕ)]
      cases (k : ℕ) with
      | zero => exact meromorphicAt_cuspFunction_neg (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh 0))
      | succ m =>
        exact meromorphicAt_cuspFunction_sub (hmer_sh m)
          (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh (m + 1)))
    have hser_k : laurentQExpansion 1 (fun τ ↦ (orbitPoly N h τ).coeff (k : ℕ)) ∈ coeffSeries R := by
      rw [hcoeff_split (k : ℕ)]
      cases (k : ℕ) with
      | zero =>
        refine ⟨-(HSeries * cSh 0), ?_⟩
        rw [map_neg, map_mul, hHser, hcSh_C 0,
          laurentQExpansion_neg (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh 0)),
          laurentQExpansion_mul hh.mer (hmer_sh 0)]
      | succ m =>
        refine ⟨cSh m - HSeries * cSh (m + 1), ?_⟩
        rw [map_sub, map_mul, hHser, hcSh_C m, hcSh_C (m + 1),
          laurentQExpansion_sub (hmer_sh m) (meromorphicAt_cuspFunction_mul hh.mer (hmer_sh (m + 1))),
          laurentQExpansion_mul hh.mer (hmer_sh (m + 1))]
    refine exists_aeval_j_eq (R := R) hmdiff_k hinv_k hmer_k fun n _ ↦ ?_
    exact mem_coeffSeries.mp hser_k n
  choose P hP using hpoly_k
  refine ⟨P, fun τ ↦ ?_⟩
  have hlc : (orbitPoly N h τ).coeff (N + 1) = 1 := by
    rw [← orbitPoly_natDegree N h τ]
    exact (orbitPoly_monic N h τ).coeff_natDegree
  have hev := orbitPoly_eval_self N h τ
  rw [Polynomial.eval_eq_sum_range, orbitPoly_natDegree, Finset.sum_range_succ, hlc, one_mul,
    add_comm, ← Fin.sum_univ_eq_sum_range] at hev
  rw [← hev]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by rw [hP k τ]

/-- Pulling the monic `R[j]`-relation back to the ring class field `K[f]` at any Heegner point. -/
theorem exists_monic_poly_jRCF_eval_heegnerValue {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ}
    {h : ℍ → ℂ} (hh : IsGamma0Fn N (AwayInt M) h)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ∃ P : Fin (N + 1) → (AwayInt M)[X],
      let z := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
      z ^ (N + 1) + ∑ k : Fin (N + 1),
        (P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
          (jRCF K hK ψ f c) * z ^ (k : ℕ) = 0 := by
  obtain ⟨P, hP⟩ := exists_monic_poly_j_eval_eq_zero (Fact.out : N.Prime) hh
  refine ⟨P, ?_⟩
  dsimp only
  set z := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
  have hτ := heegnerTau_spec hK ψ H f hNf c
  have hpsi_z : RatExpr.psiRCF ψ f z = h (heegnerTau hK ψ H f hNf c) :=
    psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ
  have hpsi_j : RatExpr.psiRCF ψ f (jRCF K hK ψ f c) = j (heegnerTau hK ψ H f hNf c) := by
    rw [RatExpr.psiRCF_jRCF, hτ.1]
  apply RatExpr.psiRCF_injective ψ f
  rw [map_zero, map_add, map_pow, map_sum, hpsi_z]
  have hterm : ∀ k : Fin (N + 1),
      RatExpr.psiRCF ψ f ((P k).eval₂
        ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M)) (jRCF K hK ψ f c) *
        z ^ (k : ℕ)) =
      aeval (j (heegnerTau hK ψ H f hNf c)) (P k) * h (heegnerTau hK ψ H f hNf c) ^ (k : ℕ) := by
    intro k
    rw [map_mul, map_pow, hpsi_z, Polynomial.hom_eval₂, hpsi_j, Polynomial.aeval_def]
    congr 2
    ext x
    change RatExpr.psiRCF ψ f (algebraMap ℚ (ringClassFieldOf K f) x.val) = algebraMap (AwayInt M) ℂ x
    rw [eq_ratCast, map_ratCast, AwayInt.algebraMap_complex_apply]
  simp_rw [hterm]
  exact hP (heegnerTau hK ψ H f hNf c)

/-- **Universal valuation bound**: for ANY `h ∈ IsGamma0Fn N (AwayInt M)` (`M ≠ 0`), ANY ring hom
`ι : K[f] →+* F` into a valued field `F` of residue characteristic `ℓ ∤ M`, and ANY class `c`, the
Heegner value of `h` at `c` lies in `𝒪[F]` (even if the place divides `D(j(c))`). -/
theorem valuation_heegnerValue_le_one {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ} (hM : M ≠ 0)
    {h : ℍ → ℂ} (hh : IsGamma0Fn N (AwayInt M) h)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    {F : Type*} [Field F] [CharZero F] [ValuativeRel F] {ℓ : ℕ} [CharP 𝓀[F] ℓ]
    (hℓM : ¬ ((ℓ : ℤ) ∣ M)) (ι : ringClassFieldOf K f →+* F) :
    ValuativeRel.valuation F
      (ι (heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c)) ≤ 1 := by
  obtain ⟨P, hP⟩ := exists_monic_poly_jRCF_eval_heegnerValue hh hK ψ H f hNf hunit hnd c
  set z := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
  set v := ValuativeRel.valuation F
  -- `jRCF c` is integral over `ℤ`, hence `v (ι (jRCF c)) ≤ 1`.
  have hj_le : v (ι (jRCF K hK ψ f c)) ≤ 1 := by
    obtain ⟨Q, hQ_monic, hQ_eval⟩ := isIntegral_jRCF hK ψ f c
    have hQ_F : (Q.map (Int.castRingHom (AwayInt M))).eval₂
        ((algebraMap ℚ F).comp (AwayInt.toRatHom M)) (ι (jRCF K hK ψ f c)) = 0 := by
      rw [Polynomial.eval₂_map]
      have h1 := congrArg ι hQ_eval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      convert h1 using 2
      ext n; simp
    exact AwayInt.valuation_le_one_of_isIntegral hM hℓM (hQ_monic.map _) hQ_F
  -- Every `x : AwayInt M` maps to an element of `F` with `v ≤ 1`.
  have hM_unit : IsUnit (M : 𝒪[F]) := by
    by_contra hnu
    have hmem : (M : 𝒪[F]) ∈ maximalIdeal 𝒪[F] := (mem_maximalIdeal _).mpr hnu
    have hres0 : residue 𝒪[F] (M : 𝒪[F]) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_intCast] at hres0
    exact hℓM ((CharP.intCast_eq_zero_iff 𝓀[F] ℓ M).mp hres0)
  let φO : AwayInt M →+* 𝒪[F] := AwayInt.toRingHomOfIsUnit hM hM_unit
  have haway_le : ∀ x : AwayInt M, v (algebraMap ℚ F x.val) ≤ 1 := fun x ↦ by
    obtain ⟨a, k, hx⟩ := AwayInt.exists_int_div_pow hM x
    have h1 : (M : AwayInt M) ^ k * x = (a : AwayInt M) := by
      apply AwayInt.ext
      rw [AwayInt.val_mul, AwayInt.val_pow, AwayInt.val_intCast, AwayInt.val_intCast, hx]
      exact mul_div_cancel₀ _ (pow_ne_zero k (Int.cast_ne_zero.mpr hM))
    have h2 : (M : F) ^ k * ((φO x : 𝒪[F]) : F) = (a : F) := by
      have := congrArg (fun t : AwayInt M ↦ ((φO t : 𝒪[F]) : F)) h1
      simpa only [map_mul, map_pow, map_intCast, Subring.coe_mul, Subring.coe_pow,
        Subring.coe_intCast] using this
    have hMF : (M : F) ≠ 0 := Int.cast_ne_zero.mpr hM
    have h3 : ((φO x : 𝒪[F]) : F) = algebraMap ℚ F x.val := by
      apply mul_left_cancel₀ (pow_ne_zero k hMF)
      rw [h2, hx, map_div₀, map_intCast, map_pow, map_intCast,
        mul_div_cancel₀ _ (pow_ne_zero k hMF)]
    rw [← h3]
    exact (φO x).prop
  -- Each coefficient `ι ((P k)(jRCF c))` has `v ≤ 1`.
  have hPk_le : ∀ k : Fin (N + 1),
      v (ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
        (jRCF K hK ψ f c))) ≤ 1 := fun k ↦ by
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range]
    refine Valuation.map_sum_le v fun i _ ↦ ?_
    rw [map_mul, map_pow]
    have hcoeff_eq : ι (((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
        ((P k).coeff i)) = algebraMap ℚ F ((P k).coeff i).val := by
      change ι (algebraMap ℚ (ringClassFieldOf K f) ((P k).coeff i).val) = _
      rw [eq_ratCast, map_ratCast, eq_ratCast]
    rw [RingHom.comp_apply, hcoeff_eq]
    calc v (algebraMap ℚ F ((P k).coeff i).val) * v (ι (jRCF K hK ψ f c)) ^ i
        ≤ 1 * 1 ^ i := mul_le_mul' (haway_le _) (pow_le_pow_left' hj_le i)
      _ = 1 := by simp
  -- Ultrametric triangle inequality on `ι z ^ (N + 1) + ∑ k, c_k * ι z ^ k = 0`.
  have hF_rel : ι z ^ (N + 1) + ∑ k : Fin (N + 1),
      ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
        (jRCF K hK ψ f c)) * ι z ^ (k : ℕ) = 0 := by
    have := congrArg ι hP
    simpa only [map_zero, map_add, map_pow, map_sum, map_mul] using this
  by_contra hgt
  push Not at hgt
  have hsum_lt :
      v (∑ k : Fin (N + 1),
        ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
          (jRCF K hK ψ f c)) * ι z ^ (k : ℕ)) < v (ι z ^ (N + 1)) := by
    refine Valuation.map_sum_lt v
      (by rw [map_pow]; exact (pow_pos (zero_lt_one.trans hgt) (N + 1)).ne') fun k _ ↦ ?_
    rw [map_mul, map_pow, map_pow]
    calc v (ι ((P k).eval₂ _ _)) * v (ι z) ^ (k : ℕ)
        ≤ 1 * v (ι z) ^ (k : ℕ) := mul_le_mul_of_nonneg_right (hPk_le k) zero_le
      _ = v (ι z) ^ (k : ℕ) := one_mul _
      _ < v (ι z) ^ (N + 1) := pow_lt_pow_right₀ hgt k.isLt
  have heq : v (ι z ^ (N + 1)) =
      v (∑ k : Fin (N + 1),
        ι ((P k).eval₂ ((algebraMap ℚ (ringClassFieldOf K f)).comp (AwayInt.toRatHom M))
          (jRCF K hK ψ f c)) * ι z ^ (k : ℕ)) := by
    rw [eq_neg_of_add_eq_zero_left hF_rel, Valuation.map_neg]
  exact hsum_lt.ne heq.symm

/-- **Cleared-denominator `ℤ`-integrality**: for ANY `h ∈ IsGamma0Fn N (AwayInt M)` (`M ≠ 0`),
there exists `e : ℕ` such that `M ^ e * heegnerValue h` is integral over `ℤ`. -/
theorem exists_pow_mul_isIntegral_int_heegnerValue {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ}
    (hM : M ≠ 0) {h : ℍ → ℂ} (hh : IsGamma0Fn N (AwayInt M) h)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ∃ e : ℕ, IsIntegral ℤ ((M : ringClassFieldOf K f) ^ e *
      heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c) := by
  classical
  obtain ⟨P, hP⟩ := exists_monic_poly_jRCF_eval_heegnerValue hh hK ψ H f hNf hunit hnd c
  set L := ringClassFieldOf K f
  set z : L := heegnerValue hK ψ H f ((hh.baseChange ℚ).ratExpr Fact.out) hNf c
  set jC : L := jRCF K hK ψ f c
  -- Common power `M^e` clearing denominators across all coefficients of all `P k`.
  let S : Finset (Fin (N + 1) × ℕ) :=
    Finset.univ.biUnion fun k : Fin (N + 1) ↦ (P k).support.image fun i ↦ (k, i)
  obtain ⟨e, he⟩ := AwayInt.exists_common_pow_mul_int hM S fun p ↦ (P p.1).coeff p.2
  have hck_int : ∀ k : Fin (N + 1),
      IsIntegral ℤ ((M : L) ^ e *
        (P k).eval₂ ((algebraMap ℚ L).comp (AwayInt.toRatHom M)) jC) := fun k ↦ by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine IsIntegral.sum _ fun i hi ↦ ?_
    have hmem : (k, i) ∈ S :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    obtain ⟨a, ha⟩ := he (k, i) hmem
    have haL : (M : L) ^ e * algebraMap ℚ L ((P k).coeff i).val = (a : L) := by
      have := congrArg (algebraMap ℚ L) ha
      simpa [map_mul, map_pow] using this
    have hmul : (M : L) ^ e *
        (((algebraMap ℚ L).comp (AwayInt.toRatHom M)) ((P k).coeff i) * jC ^ i) =
        (a : L) * jC ^ i := by
      change (M : L) ^ e * (algebraMap ℚ L ((P k).coeff i).val * jC ^ i) = _
      rw [← mul_assoc, haL]
    rw [hmul]
    exact IsIntegral.mul (isIntegral_intCast (n := a)) ((isIntegral_jRCF hK ψ f c).pow i)
  -- Scale the monic degree-(N+1) relation for `z` by `M^(e*(N+1))` to make `M^e * z` integral
  -- over `integralClosure ℤ L`, hence over `ℤ`.
  let O := integralClosure ℤ L
  let coeffO : Fin (N + 1) → O := fun k ↦
    ⟨(M : L) ^ (e * (N - (k : ℕ))) *
      ((M : L) ^ e * (P k).eval₂ ((algebraMap ℚ L).comp (AwayInt.toRatHom M)) jC),
      IsIntegral.mul ((isIntegral_intCast (n := M)).pow _) (hck_int k)⟩
  let Q : O[X] := Polynomial.X ^ (N + 1) + ∑ k : Fin (N + 1), Polynomial.C (coeffO k) * Polynomial.X ^ (k : ℕ)
  have hQ_monic : Q.Monic := by
    have hdeg : (∑ k : Fin (N + 1), Polynomial.C (coeffO k) * Polynomial.X ^ (k : ℕ)).degree <
        ((N + 1 : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun k _ ↦
          (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)
    exact Polynomial.monic_X_pow_add hdeg
  have hQ_eval : Polynomial.eval₂ (algebraMap O L) ((M : L) ^ e * z) Q = 0 := by
    change Polynomial.eval₂RingHom (algebraMap O L) ((M : L) ^ e * z) Q = 0
    simp only [Q, map_add, map_pow, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hterm : ∀ k : Fin (N + 1),
        (Polynomial.C (coeffO k) * Polynomial.X ^ (k : ℕ)).eval₂ (algebraMap O L) ((M : L) ^ e * z) =
        (M : L) ^ (e * (N + 1)) *
          ((P k).eval₂ ((algebraMap ℚ L).comp (AwayInt.toRatHom M)) jC * z ^ (k : ℕ)) := fun k ↦ by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow, ← pow_mul]
      have hexp : e * (N - (k : ℕ)) + e + e * (k : ℕ) = e * (N + 1) := by
        have hk : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
        have : (N - (k : ℕ)) + 1 + (k : ℕ) = N + 1 := by omega
        calc e * (N - (k : ℕ)) + e + e * (k : ℕ)
            = e * ((N - (k : ℕ)) + 1 + (k : ℕ)) := by ring
          _ = e * (N + 1) := by rw [this]
      change ((M : L) ^ (e * (N - (k : ℕ))) *
          ((M : L) ^ e * (P k).eval₂ _ jC)) * ((M : L) ^ (e * (k : ℕ)) * z ^ (k : ℕ)) = _
      calc ((M : L) ^ (e * (N - (k : ℕ))) * ((M : L) ^ e * (P k).eval₂ _ jC)) *
            ((M : L) ^ (e * (k : ℕ)) * z ^ (k : ℕ))
          = (M : L) ^ (e * (N - (k : ℕ)) + e + e * (k : ℕ)) *
              ((P k).eval₂ _ jC * z ^ (k : ℕ)) := by rw [pow_add, pow_add]; ring
        _ = (M : L) ^ (e * (N + 1)) * ((P k).eval₂ _ jC * z ^ (k : ℕ)) := by rw [hexp]
    simp_rw [hterm]
    rw [mul_pow, ← pow_mul, ← Finset.mul_sum, ← mul_add, hP, mul_zero]
  have hintO : IsIntegral O ((M : L) ^ e * z) := ⟨Q, hQ_monic, hQ_eval⟩
  exact ⟨e, isIntegral_trans (R := ℤ) (A := O) (B := L) _ hintO⟩

end TauTrack.HeegnerBridge.Congruence
