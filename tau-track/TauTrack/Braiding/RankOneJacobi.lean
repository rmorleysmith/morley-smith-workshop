module

public import TauTrack.Braiding.Weil
public import TauTrack.Siegel.PlusSpaceComponents

/-!
# The theta components of a Jacobi form carry the `⟨2N⟩` braiding's S-matrix (S76)

The `S`-law of the theta components `F_μ`, `μ mod 2N`, of a Jacobi form of index `N`
(`Siegel/PlusSpaceComponents.lean`) is

`F_μ(−1/τ) = C_k(τ) Σ_ν e(μν/2N) F_ν(τ)`,  `C_k(τ) = τᵏ (−2Niτ)^{−1/2}`.

The finite Fourier transform `zFourier` on the right is `√(2N)` times the **inverse** of the
S-matrix of the `⟨2N⟩` braiding (`zFourier_eq_modularS`, `modularS_inv_mul_modularS`): the S-matrix
has kernel `e(−μν/2N)`, and its inverse `C S` has kernel `e(+μν/2N)`. So the `S`-law reads
`F(−1/τ) = √(2N) C_k(τ) · S⁻¹ F(τ)` (`CompData.sLaw_iff_modularS`), where `S` is the S-matrix of
the braiding `rankOneBraiding N` over the carry cocycle, equivalently the Weil `S` of `⟨2N⟩`
(`Weil.lean`).
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti FiniteQuadraticModule TauTrack.Siegel.PlusSpace

variable (N : ℕ) [NeZero N]

/-- `S⁻¹ = C S` for the S-matrix of the `⟨2N⟩` braiding. -/
theorem rankOneBraiding_modularS_inv :
    chargeConjMatrix (zmodStandard (2 * N) (even_two_mul N)) *
        modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm *
        modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm = 1 :=
  chargeConjMatrix_mul_modularS_mul_self (isNondegenerate_zmodStandard _ _)
    (rankOneBraiding_twist N)

/-- **The plus-space Fourier transform is `√(2N)` times the inverse S-matrix of the `⟨2N⟩`
braiding.** -/
theorem zFourier_eq_modularS (x : ZMod (2 * N) → ℂ) :
    zFourier N x = (√(2 * N : ℝ) : ℂ) •
      (chargeConjMatrix (zmodStandard (2 * N) (even_two_mul N)) *
        modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm).mulVec
          x := by
  funext μ
  rw [Pi.smul_apply,
    chargeConjMatrix_mul_modularS_mulVec (A := zmodStandard (2 * N) (even_two_mul N))
      (rankOneBraiding_twist N), smul_eq_mul, ← mul_assoc]
  have hc : Nat.card (zmodStandard (2 * N) (even_two_mul N)) = 2 * N := Nat.card_zmod _
  have h0 : (√(2 * N : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    have := NeZero.pos N
    positivity
  rw [hc, show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, mul_inv_cancel₀ h0, one_mul, zFourier]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [FiniteBilinearModule.zmodStandard_pairing_val, expCircle_coe, phase4N]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  congr 2
  push_cast
  field_simp
  ring

/-- **The `S`-law of the theta components is the inverse S-matrix of the `⟨2N⟩` braiding**:
`F(−1/τ) = √(2N) C_k(τ) · S⁻¹ F(τ)`. -/
theorem CompData.sLaw_iff_modularS (F : CompData N) (k : ℤ) :
    F.SLaw k ↔ ∀ τ : ℂ, 0 < τ.im →
      (fun μ ↦ F.comp μ (-1 / τ)) = (sFactorLevel N k τ * √(2 * N : ℝ)) •
        (chargeConjMatrix (zmodStandard (2 * N) (even_two_mul N)) *
          modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm).mulVec
            fun ν ↦ F.comp ν τ := by
  refine forall₂_congr fun τ _ ↦ ?_
  rw [funext_iff, mul_smul, ← zFourier_eq_modularS]
  rfl

/-- **The `T`-law of the theta components is `T⁻¹` of the `⟨2N⟩` braiding**: `T F(τ + 1) = F(τ)`,
from `F_μ(τ + 1) = e(−μ²/4N) F_μ(τ)` (`comp_add_int`). -/
theorem CompData.modularT_mulVec_comp_add_one (F : CompData N) {τ : ℂ} (hτ : 0 < τ.im) :
    (modularT (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm).mulVec
      (fun μ ↦ F.comp μ (τ + 1)) = fun μ ↦ F.comp μ τ := by
  funext μ
  have h := F.comp_add_int μ hτ 1
  push_cast at h
  rw [modularT, Matrix.mulVec_diagonal, h, rankOneBraiding_twist, zmodStandard_quadratic,
    zmodStandardMap_val, expCircle_coe, phase4N, ← mul_assoc, ← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h0 : 2 * ↑Real.pi * Complex.I * (((μ.val : ℚ) ^ 2 / (2 * ((2 * N : ℕ) : ℚ)) : ℚ) : ℂ) +
      2 * ↑Real.pi * Complex.I * ((-1 * (μ.val : ℤ) ^ 2 : ℤ) : ℂ) / (4 * N) = 0 := by
    push_cast
    field_simp
    ring
  rw [h0, Complex.exp_zero, one_mul]

/-- **The theta components undo the Weil operators of `⟨2N⟩`**: `T F(τ + 1) = F(τ)` and
`S F(−1/τ) = √(2N) C_k(τ) F(τ)`. So the vector of components transforms by `T⁻¹` and `S⁻¹`, the
dual Weil representation on the generators. -/
theorem CompData.modularS_mulVec_comp_neg_inv (F : CompData N) {k : ℤ} (hS : F.SLaw k) {τ : ℂ}
    (hτ : 0 < τ.im) :
    (modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm).mulVec
      (fun μ ↦ F.comp μ (-1 / τ)) =
        (sFactorLevel N k τ * √(2 * N : ℝ)) • fun μ ↦ F.comp μ τ := by
  rw [(CompData.sLaw_iff_modularS N F k).mp hS τ hτ, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (rankOneBraiding_modularS_inv N), Matrix.one_mulVec]

end TauTrack.Braiding
