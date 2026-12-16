/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.BrandtModularity
import TauTrack.HeegnerDenom.WeightTwelveChart

/-!
# Fricke involution on `BrandtPlaneEigen`: `a_N(f) = 1` without `q^N` shell counting

For any `B : BrandtPlaneEigen N` whose maximal-order genus is closed under the Fricke
involution `k ↦ dual k` via unimodular isometries `U_kᵀ · G_{dual k} · U_k = A_k` and whose
eigenvector is Fricke-symmetric (`v (dual k) = v k`), proves in one step:

* `BrandtPlaneEigen.slash_fricke_neg_of_dual`: `(⇑B.cusp ∣[2] W_N) = -⇑B.cusp`;
* `BrandtPlaneEigen.coeff_level_eq_one_of_dual`: `(qExpansion 1 B.cusp).coeff N = 1`;
* `BrandtPlaneEigen.two_mul_d_dvd_R_of_dual`: `2 * B.d ∣ B.R N`.

This completely eliminates `q^N` lattice shell enumeration (which would otherwise require
counting vectors of norm `2N` up to `N = 659`) across every rank-0 prime-conductor curve.
-/

open UpperHalfPlane hiding I
open Matrix ModularForm TauCeti TauCeti.ModularForm
open TauTrack.Siegel TauTrack.EichlerFricke TauTrack.HeegnerBridge TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.TernarySplit.PrimeLevel
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.PrimeLevel.BrandtPlaneEigen

variable {N : ℕ} [NeZero N] (B : BrandtPlaneEigen N)

/-- **`f ∣₂ W_N = −f`** for a Fricke-symmetric `BrandtPlaneEigen N` (`v (dual k) = v k` with
unimodular isometries `U_kᵀ · G_{dual k} · U_k = A_k = (L_k).dual.G`). -/
theorem slash_fricke_neg_of_dual
    (dual : Fin B.r → Fin B.r)
    (hinv : ∀ k, dual (dual k) = k)
    (hv : ∀ k, B.v (dual k) = B.v k)
    (U : Fin B.r → Matrix (Fin 4) (Fin 4) ℤ)
    (hdet : ∀ k, (U k).det = 1 ∨ (U k).det = -1)
    (hiso : ∀ k, (U k)ᵀ * (B.L (dual k)).G * U k = (B.L k).A) :
    (⇑B.cusp ∣[(2 : ℤ)] frickeGL ℝ N) = -⇑B.cusp := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdet_fr : ((frickeGL ℝ N).det : ℝ) = (N : ℝ) := val_det_frickeGL
  have hdet_pos : 0 < ((frickeGL ℝ N).det : ℝ) := by
    rw [hdet_fr]; exact_mod_cast NeZero.pos N
  have hσ : UpperHalfPlane.σ (frickeGL ℝ N) = ContinuousAlgEquiv.refl ℝ ℂ := by
    change (if 0 < ((frickeGL ℝ N).det : ℝ) then _ else _) = _
    exact ite_eq_left_iff.mpr fun h ↦ absurd hdet_pos h
  have hdual_theta : ∀ k : Fin B.r, (B.L k).dual.thetaForm = (B.L (dual k)).thetaForm := fun k ↦
    (EvenQuatGram.thetaForm_eq_of_isometry (B.L (dual k)) (B.L k).dual (U k) (hdet k)
      (hiso k)).symm
  let eDual : Fin B.r ≃ Fin B.r :=
    { toFun := dual
      invFun := dual
      left_inv := hinv
      right_inv := hinv }
  ext τ
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hden : denom (frickeGL ℝ N) τ = (N : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.denom, coe_frickeGL]
  have hact : frickeGL ℝ N • τ = fricke N τ := rfl
  rw [ModularForm.slash_apply, Pi.neg_apply, hσ, ContinuousAlgEquiv.refl_apply, hact, hdet_fr,
    hden, abs_of_pos (Nat.cast_pos.mpr (NeZero.pos N)), Complex.ofReal_natCast, _root_.zpow_neg,
    zpow_ofNat, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
  have hcusp : ∀ w : ℍ, B.cusp w = ((B.d : ℂ)⁻¹) * ((1 / 2 : ℂ) *
      ∑ k : Fin B.r, (B.v k : ℂ) * (B.L k).thetaForm w) := fun w ↦ by
    simp only [BrandtPlaneEigen.cusp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      coe_combCuspN, combN_apply]
  rw [hcusp, hcusp]
  set f : Fin B.r → ℂ := fun j ↦ (B.v j : ℂ) * (B.L j).thetaForm τ
  have hsum_fr : ∑ k : Fin B.r, (B.v k : ℂ) * (B.L k).thetaForm (fricke N τ) =
      -(N : ℂ) * (τ : ℂ) ^ 2 * ∑ k : Fin B.r, f k := by
    have hstep1 : ∑ k : Fin B.r, (B.v k : ℂ) * (B.L k).thetaForm (fricke N τ) =
        ∑ k : Fin B.r, (-(N : ℂ) * (τ : ℂ) ^ 2) * f (eDual k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (B.v k : ℂ) * (B.L k).thetaForm (fricke N τ) =
        (-(N : ℂ) * (τ : ℂ) ^ 2) * ((B.v (dual k) : ℂ) * (B.L (dual k)).thetaForm τ)
      rw [(B.L k).thetaForm_fricke τ, hdual_theta k, hv k]
      ring
    rw [hstep1, ← Finset.mul_sum, Equiv.sum_comp eDual f]
  change (((B.d : ℂ)⁻¹) * ((1 / 2 : ℂ) *
      ∑ k : Fin B.r, (B.v k : ℂ) * (B.L k).thetaForm (fricke N τ))) *
      (N : ℂ) * (((N : ℂ) * (τ : ℂ)) ^ 2)⁻¹ =
    -(((B.d : ℂ)⁻¹) * ((1 / 2 : ℂ) * ∑ k : Fin B.r, f k))
  rw [hsum_fr]
  set S : ℂ := ∑ k : Fin B.r, f k
  field_simp [hN0, hτ0]

/-- **`a_N(f) = 1`** from the Fricke involution on the genus (no `q^N` shell counting). -/
theorem coeff_level_eq_one_of_dual
    (dual : Fin B.r → Fin B.r)
    (hinv : ∀ k, dual (dual k) = k)
    (hv : ∀ k, B.v (dual k) = B.v k)
    (U : Fin B.r → Matrix (Fin 4) (Fin 4) ℤ)
    (hdet : ∀ k, (U k).det = 1 ∨ (U k).det = -1)
    (hiso : ∀ k, (U k)ᵀ * (B.L (dual k)).G * U k = (B.L k).A) :
    (qExpansion 1 B.cusp).coeff N = 1 :=
  B.toHeckeEigenCut.coeff_level_eq_one_of_slash_fricke_neg
    (B.slash_fricke_neg_of_dual dual hinv hv U hdet hiso)

/-- **`2 * B.d ∣ B.R N`** from the Fricke involution on the genus (needed by `phiInt` and
`rel_of_scaled_rel` with zero `q^N` shell counting). -/
theorem two_mul_d_dvd_R_of_dual
    (dual : Fin B.r → Fin B.r)
    (hinv : ∀ k, dual (dual k) = k)
    (hv : ∀ k, B.v (dual k) = B.v k)
    (U : Fin B.r → Matrix (Fin 4) (Fin 4) ℤ)
    (hdet : ∀ k, (U k).det = 1 ∨ (U k).det = -1)
    (hiso : ∀ k, (U k)ᵀ * (B.L (dual k)).G * U k = (B.L k).A) :
    2 * B.d ∣ B.R N := by
  have h1 := B.coeff_level_eq_one_of_dual dual hinv hv U hdet hiso
  rw [B.qExpansion_cusp_coeff N] at h1
  have hdC : (B.d : ℂ) ≠ 0 := by exact_mod_cast B.hd
  have hRC : (B.R N : ℂ) = ((2 * B.d : ℤ) : ℂ) := by
    push_cast
    field_simp [hdC] at h1
    linear_combination h1
  have hRZ : B.R N = 2 * B.d := by exact_mod_cast hRC
  rw [hRZ]

end TauTrack.PrimeLevel.BrandtPlaneEigen
