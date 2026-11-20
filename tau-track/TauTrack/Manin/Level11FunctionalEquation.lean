module

public import TauTrack.Manin.Level11Twist
public import TauTrack.RankinSelberg.Level11
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
import Mathlib.Tactic

/-!
# The functional equation of `L(f, s)` at level 11: root number `+1`

For `f = η(z)² η(11z)²` the Fricke involution `W₁₁ = (0 −1; 11 0)` acts by `−1`:
`f ∣ W₁₁ = −f` (`normalizedFrickeOperatorCusp_eta11Form₁`), from the Fricke relation
`f(−1/w) = −(w²/11) f(w/11)` (`RankinSelberg.eta11_S_smul`). TauCeti's functional equation for
Fricke eigenvectors then gives, for the level-11 completed `L`-function
`Λ₁₁(s) = ∫₀^∞ f(it/√11) t^{s−1} dt = 11^{s/2}(2π)^{−s}Γ(s)L(f, s)`,

  `Λ₁₁(2 − s) = Λ₁₁(s)`   (`frickeCompletedL_eta11_two_sub`),

the sign `i² · (−1) = +1`. In Mathlib's normalisation, `Λ(2 − s) = 11^{s−1} Λ(s)`
(`Λ_eta11_two_sub`). The root number `+1` is the parity of the analytic rank of 11a1 (rank 0):
`L(f, s)` has even order at the centre, and in fact `L(f, 1) ≠ 0` (`Level11.L_one_pos`).

This settles the root-number item left open in S35(h); the numerics of the zeros and of Weil's
explicit formula are in `scripts/numerics/explicit_formula.py` (S35(e)).
-/

@[expose] public section

open Complex UpperHalfPlane CongruenceSubgroup ModularGroup
open TauCeti
open scoped MatrixGroups ModularForm Real

namespace TauTrack.Manin

/-- `f(−1/(11z)) = −11 z² f(z)`. -/
theorem eta11_frickeGL_smul (z : ℍ) :
    eta11 (frickeGL ℝ 11 • z) = -(11 * (z : ℂ) ^ 2) * eta11 z := by
  rw [frickeGL_smul_eq_S_smul, RankinSelberg.eta11_S_smul]
  set w : ℍ := (⟨((11 : ℕ) : ℝ), Nat.cast_pos.mpr (NeZero.pos 11)⟩ : {r : ℝ // 0 < r}) • z
  have hw : (w : ℂ) = 11 * z := by
    simp only [w, coe_pos_real_smul, Complex.real_smul]
    push_cast
    ring
  have hd : RankinSelberg.div11 w = z := by
    apply UpperHalfPlane.ext
    rw [RankinSelberg.coe_div11, hw]
    ring
  rw [hd, hw]
  ring

/-- **`f ∣ W₁₁ = −f`**: the normalized Fricke operator acts on `f` by `−1`. -/
theorem normalizedFrickeOperatorCusp_eta11Form₁ :
    normalizedFrickeOperatorCusp 2 eta11Form₁ = (-1 : ℂ) • eta11Form₁ := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ 11).det : ℝ) := val_det_frickeGL_pos
  have hcoe : ⇑eta11Form₁ = eta11 := rfl
  have hσ : σ (frickeGL ℝ 11) = .refl ℝ ℂ := by simp only [σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ 11) z = 11 * z := by simp [denom]
  have hN : atkinLehnerNormalizer 11 2 = 1 := by simp [atkinLehnerNormalizer_def]
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [Pi.smul_apply, hN, one_smul, FunLike.coe_smul, Pi.smul_apply, hcoe, ModularForm.slash_apply,
    eta11_frickeGL_smul, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  norm_num
  field_simp

/-- **The functional equation at level 11, root number `+1`**: `Λ₁₁(2 − s) = Λ₁₁(s)`. -/
theorem frickeCompletedL_eta11_two_sub (s : ℂ) :
    CuspForm.frickeCompletedL eta11Form₁ ((11 : ℕ).toPNat (NeZero.pos 11)) (2 - s) =
      CuspForm.frickeCompletedL eta11Form₁ ((11 : ℕ).toPNat (NeZero.pos 11)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    eta11Form₁ (by norm_num) normalizedFrickeOperatorCusp_eta11Form₁ s
  rw [show ((2 : ℤ) : ℂ) = 2 by norm_num] at h
  rw [h]
  simp [I_sq]

/-- **The functional equation in Mathlib's normalisation**: `Λ(2 − s) = 11^{s−1} Λ(s)`. -/
theorem Λ_eta11_two_sub (s : ℂ) :
    ModularForm.Λ (by norm_num : (0 : ℤ) < 2) eta11Form₁ (2 - s) =
      (11 : ℂ) ^ (s - 1) * ModularForm.Λ (by norm_num : (0 : ℤ) < 2) eta11Form₁ s := by
  have h := CuspForm.Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    eta11Form₁ (by norm_num) normalizedFrickeOperatorCusp_eta11Form₁ s
  rw [show ((2 : ℤ) : ℂ) = 2 by norm_num] at h
  rw [h]
  norm_num [I_sq]

end TauTrack.Manin
