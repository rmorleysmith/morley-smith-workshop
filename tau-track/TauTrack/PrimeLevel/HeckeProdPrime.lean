/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.WeightTwelveChart
import TauTrack.HeegnerBridge.Heegner
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.Perm.Fin

/-!
# Universal Prime-Index Hecke Product `F_{T_ℓ}` and Weight-`12m` `HeckeBezout ℓ` Constructor

Generalizes `WeightTwelveChart.heckeProdTwoMF`, `prod_primitiveReps_two_etaSymSq`, and
`ofWeightTwoHeckeTwoBezout` from `ℓ = 2` to **every odd prime `ℓ ∤ N`** (in particular
`ℓ = 3` at `571a1` with `m = 1` weight 12, and `ℓ = 5` at `307a1` with `m = 2` weight 24):

1. **Slash invariance (`heckeProdPrimeFun_slash`) & modular form (`heckeProdPrimeMF`)**:
   for any prime `ℓ` with `Nat.Coprime N ℓ` and any `F ∈ M_k(Γ₀(N))`,
   `heckeProdPrimeFun ℓ F τ := ∏ A ∈ primitiveReps ℓ, F (A • τ)` lies in `M_{(ℓ + 1)k}(Γ₀(N))`,
   proved uniformly via `TauCeti.repsRightMul` with no mod-`ℓ` case split.
2. **Twisted-circulant `q`-expansion (`heckeProdPrimeZ` & `map_heckeProdPrimeZ`)**:
   using Vandermonde diagonalization `M · Vᵀ = Vᵀ · diag(F((τ + k)/ℓ))` on the `ℓ × ℓ`
   twisted circulant matrix of residue slices `slicePart ℓ r FZ`, proves
   `qExpansion 1 (heckeProdPrimeMF F) = expand ℓ FZ * det (twistedCirculant ℓ FZ)` for every
   prime `ℓ`, together with explicit fast formulas `heckeProd3Z` and `heckeProd5Z`.
3. **Fricke law (`heckeProdPrimeMF_fricke`) & `FrickeDualMF.heckeProdPrime`**:
   if `F(w_N τ) = τ^k F'(τ)`, then `(heckeProdPrimeMF F)(w_N τ) = τ^{(ℓ+1)k} (heckeProdPrimeMF F')(τ)`.
4. **Universal `Δ`-product (`heckeProdPrime_discriminant`) & `prod_primitiveReps_prime_etaSymSq`**:
   for every odd prime `ℓ`, `∏_{A ∈ prim ℓ} Δ(A•τ) = Δ(τ)^{ℓ+1}` (by Sturm's theorem on `SL₂(ℤ)`
   using only `deltaZ.coeff 0 = 0` and `deltaZ.coeff 1 = 1`), hence for `Nat.Coprime N ℓ`,
   `∏_{A ∈ prim ℓ} (Δ(A•τ) Δ(N(A•τ))) = (Δ(τ) Δ(Nτ))^{ℓ+1}`.
5. **Universal `ofWeightTwoHeckePrimeBezout`**:
   from a single weight-`12m` identity `U · F + V · F_{T_ℓ} = E₀^m` (`2(ℓ + 1) ≤ 12m`),
   produces `D.HeckeBezout ℓ` (with `m = 1`) for the standard weight-2 `DenomBridge`
   `D.d = F^{12} / E₀^2`.
-/

open UpperHalfPlane hiding I
open Complex Filter Topology CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open PowerSeries ModularForm TauCeti TauCeti.ModularForm FixedDetMatrices
open TauTrack.EichlerFricke TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.BoxSlicePure
open TauTrack.HeegnerDenom.BoxSliceBridge TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.Kronecker (Cert)
open scoped MatrixGroups ModularForm Manifold Real Classical

noncomputable section

namespace TauTrack.PrimeLevel

private abbrev Γ0N (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

/-! ## 1. Pointwise `T_ℓ`-product and uniform slash invariance -/

/-- Pointwise `T_ℓ`-product `∏_{A ∈ primitiveReps ℓ} F(A • τ)`. -/
def heckeProdPrimeFun (ℓ : ℕ) [NeZero ℓ] (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∏ A ∈ primitiveReps (ℓ : ℤ),
    F (toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) A • τ)

/-- The shifted upper-half-plane point `(τ + r) / ℓ = shiftMat ℓ r • τ`. -/
def tauShift (ℓ : ℕ) [NeZero ℓ] (r : Fin ℓ) (τ : ℍ) : ℍ :=
  toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (shiftMat ℓ r) • τ

theorem coe_tauShift (ℓ : ℕ) [NeZero ℓ] (r : Fin ℓ) (τ : ℍ) :
    (tauShift ℓ r τ : ℂ) = ((τ : ℂ) + (r.val : ℂ)) / (ℓ : ℂ) := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne ℓ))
  rw [tauShift, UpperHalfPlane.coe_smul_of_det_pos (by rw [det_toGLReal]; exact_mod_cast hℓ0)]
  have h00 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (shiftMat ℓ r) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0) = 1 := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [shiftMat]
  have h01 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (shiftMat ℓ r) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1) = (r.val : ℝ) := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [shiftMat]
  have h10 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (shiftMat ℓ r) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 0 := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [shiftMat]
  have h11 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (shiftMat ℓ r) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1) = (ℓ : ℝ) := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [shiftMat]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, h00, h01, h10, h11]
  simp

theorem toGLReal_infMat_smul (ℓ : ℕ) [NeZero ℓ] (τ : ℍ) :
    toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (infMat ℓ) • τ = scaleGL ℓ • τ := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne ℓ))
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul,
    UpperHalfPlane.coe_smul_of_det_pos (by rw [det_toGLReal]; exact_mod_cast hℓ0)]
  have h00 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (infMat ℓ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0) = (ℓ : ℝ) := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [infMat]
  have h01 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (infMat ℓ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1) = 0 := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [infMat]
  have h10 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (infMat ℓ) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 0 := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [infMat]
  have h11 : ((toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) (infMat ℓ) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1) = 1 := by
    rw [FixedDetMatrices.toGLReal_apply]; simp [infMat]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, h00, h01, h10, h11]
  simp

theorem heckeProdPrimeFun_eq_mul_prod_tauShift {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime)
    (F : ℍ → ℂ) (τ : ℍ) :
    heckeProdPrimeFun ℓ F τ =
      F (scaleGL ℓ • τ) * ∏ r : Fin ℓ, F (tauShift ℓ r τ) := by
  rw [heckeProdPrimeFun, primitiveReps_eq_image_orbitMat hℓ,
    Finset.prod_image (fun i _ j _ h ↦ orbitMat_injective ℓ hℓ.one_lt h),
    Fin.prod_univ_succ]
  simp only [orbitMat, Fin.cons_zero, Fin.cons_succ, toGLReal_infMat_smul]
  rfl

private theorem apply_smul_mf' {N : ℕ} {k : ℤ} (F : ModularForm (Γ0N N) k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (w : ℍ) :
    F (γ • w) = denom γ w ^ k * F w := by
  have h := congrFun (F.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at h
  have hd := denom_ne_zero γ w
  have h' : F (γ • w) * denom γ w ^ (-k) = F w := h
  rw [← h', _root_.zpow_neg]
  field_simp [hd]

private theorem reps_entries_of_mem_primitiveReps {ℓ : ℕ} [NeZero ℓ]
    {A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)} (hA : A ∈ primitiveReps (ℓ : ℤ)) :
    A.val 1 0 = 0 ∧ 0 < A.val 0 0 ∧ 0 < A.val 1 1 ∧ A.val 0 0 * A.val 1 1 = (ℓ : ℤ) := by
  have hr := (FixedDetMatrices.mem_primitiveReps.mp hA).1
  obtain ⟨h10, h00, -, -⟩ := hr
  have hdet : A.val 0 0 * A.val 1 1 = (ℓ : ℤ) := by
    have hd := A.prop
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
    exact hd
  have hℓpos : (0 : ℤ) < (ℓ : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne ℓ))
  have h11 : 0 < A.val 1 1 := by nlinarith
  exact ⟨h10, h00, h11, hdet⟩

private theorem matrix_eq_of_toGLReal_eq {ℓ : ℕ} [NeZero ℓ]
    {A B : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)} {γ u : SL(2, ℤ)}
    (hGL : toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) A * mapGL ℝ γ =
      mapGL ℝ u * toGLReal (Int.natCast_ne_zero.mpr (NeZero.ne ℓ)) B) :
    A.val * γ.1 = u.1 * B.val := by
  ext i j
  have hR := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) i j) hGL
  simp only [Units.val_mul, Matrix.mul_apply, FixedDetMatrices.toGLReal_apply,
    SpecialLinearGroup.mapGL_coe_matrix] at hR
  have hR' : ((∑ x : Fin 2, A.val i x * γ.1 x j : ℤ) : ℝ) =
      ((∑ x : Fin 2, u.1 i x * B.val x j : ℤ) : ℝ) := by
    push_cast; exact hR
  exact_mod_cast hR'

/-- **Uniform slash invariance of `heckeProdPrimeFun ℓ F`** in weight `(ℓ + 1) * k` on `Γ₀(N)`
for every prime `ℓ` coprime to `N`. -/
theorem heckeProdPrimeFun_slash {N ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hcop : Nat.Coprime N ℓ)
    {k : ℤ} (F : ModularForm (Γ0N N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    heckeProdPrimeFun ℓ F (γ • τ) =
      denom γ τ ^ (((ℓ + 1 : ℕ) : ℤ) * k) * heckeProdPrimeFun ℓ F τ := by
  have hn : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hℓ.ne_zero
  let perm : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) → FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) :=
    repsRightMul hn γ⁻¹
  let uOf : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) → SL(2, ℤ) :=
    fun A ↦ (repsRightMulFactor hn γ⁻¹ A)⁻¹
  have hGL : ∀ A, toGLReal hn A * mapGL ℝ γ = mapGL ℝ (uOf A) * toGLReal hn (perm A) := fun A ↦ by
    have h := toGLReal_repsRightMul hn γ⁻¹ A
    simp only [inv_inv] at h
    have h' : mapGL ℝ (uOf A) * toGLReal hn (perm A) = toGLReal hn A * mapGL ℝ γ := by
      rw [h, ← mul_assoc, ← map_mul]
      simp only [uOf, inv_mul_cancel, map_one, one_mul]
    exact h'.symm
  have hmat : ∀ A, A.val * γ.1 = (uOf A).1 * (perm A).val := fun A ↦
    matrix_eq_of_toGLReal_eq (hGL A)
  have hu_mem : ∀ A ∈ primitiveReps (ℓ : ℤ), uOf A ∈ Gamma0 N := fun A hA ↦ by
    have hB : perm A ∈ primitiveReps (ℓ : ℤ) := repsRightMul_mem_primitiveReps hn γ⁻¹ hA
    obtain ⟨hA10, -, -, -⟩ := reps_entries_of_mem_primitiveReps hA
    obtain ⟨hB10, -, -, hBdet⟩ := reps_entries_of_mem_primitiveReps hB
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) (hmat A)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10, zero_mul, mul_zero, zero_add,
      add_zero] at h10
    have hNγ : (N : ℤ) ∣ γ.1 1 0 := mem_Gamma0_iff_dvd.mp hγ
    have hNdvd : (N : ℤ) ∣ (uOf A).1 1 0 * (perm A).val 0 0 := by
      rw [← h10]; exact dvd_mul_of_dvd_right hNγ _
    have hcopZ : IsCoprime (N : ℤ) (ℓ : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop)
    have hcopB : IsCoprime (N : ℤ) ((perm A).val 0 0) :=
      (show IsCoprime (N : ℤ) ((perm A).val 0 0 * (perm A).val 1 1) by
        rw [hBdet]; exact hcopZ).of_mul_right_left
    exact mem_Gamma0_iff_dvd.mpr (hcopB.dvd_of_dvd_mul_right hNdvd)
  have hden_eq : ∀ A ∈ primitiveReps (ℓ : ℤ),
      (((perm A).val 1 1 : ℤ) : ℂ) * denom (uOf A) ((toGLReal hn (perm A) • τ : ℍ)) =
        ((A.val 1 1 : ℤ) : ℂ) * denom γ τ := fun A hA ↦ by
    have hB : perm A ∈ primitiveReps (ℓ : ℤ) := repsRightMul_mem_primitiveReps hn γ⁻¹ hA
    obtain ⟨hA10, -, -, -⟩ := reps_entries_of_mem_primitiveReps hA
    obtain ⟨hB10, -, hB11, -⟩ := reps_entries_of_mem_primitiveReps hB
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) (hmat A)
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) (hmat A)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10, zero_mul, mul_zero, zero_add,
      add_zero] at h10 h11
    have hBdetpos : 0 < ((toGLReal hn (perm A)).det : ℝ) := by
      rw [det_toGLReal]; exact_mod_cast hℓ.pos
    have hBsmul : ((toGLReal hn (perm A) • τ : ℍ) : ℂ) =
        ((((perm A).val 0 0 : ℤ) : ℂ) * (τ : ℂ) + (((perm A).val 0 1 : ℤ) : ℂ)) /
          (((perm A).val 1 1 : ℤ) : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hBdetpos]
      have h00 : ((toGLReal hn (perm A) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) = ((perm A).val 0 0 : ℝ) :=
        FixedDetMatrices.toGLReal_apply hn (perm A) 0 0
      have h01 : ((toGLReal hn (perm A) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) = ((perm A).val 0 1 : ℝ) :=
        FixedDetMatrices.toGLReal_apply hn (perm A) 0 1
      have h10' : ((toGLReal hn (perm A) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 0 := by
        rw [FixedDetMatrices.toGLReal_apply, hB10, Int.cast_zero]
      have h11' : ((toGLReal hn (perm A) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = ((perm A).val 1 1 : ℝ) :=
        FixedDetMatrices.toGLReal_apply hn (perm A) 1 1
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, h00, h01, h10', h11',
        Complex.ofReal_intCast, Complex.ofReal_zero, zero_mul, zero_add]
    have hB11ne : (((perm A).val 1 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, hBsmul]
    have h10C : ((A.val 1 1 : ℤ) : ℂ) * (γ.1 1 0 : ℂ) =
        ((uOf A).1 1 0 : ℂ) * (((perm A).val 0 0 : ℤ) : ℂ) := by exact_mod_cast h10
    have h11C : ((A.val 1 1 : ℤ) : ℂ) * (γ.1 1 1 : ℂ) =
        ((uOf A).1 1 0 : ℂ) * (((perm A).val 0 1 : ℤ) : ℂ) +
          ((uOf A).1 1 1 : ℂ) * (((perm A).val 1 1 : ℤ) : ℂ) := by exact_mod_cast h11
    field_simp [hB11ne]
    linear_combination -(τ : ℂ) * h10C - h11C
  have hprod_den : (∏ A ∈ primitiveReps (ℓ : ℤ), denom (uOf A) ((toGLReal hn (perm A) • τ : ℍ))) =
      denom γ τ ^ (ℓ + 1) := by
    have hmul_eq : (∏ A ∈ primitiveReps (ℓ : ℤ), (((perm A).val 1 1 : ℤ) : ℂ)) *
        (∏ A ∈ primitiveReps (ℓ : ℤ), denom (uOf A) ((toGLReal hn (perm A) • τ : ℍ))) =
        (∏ A ∈ primitiveReps (ℓ : ℤ), ((A.val 1 1 : ℤ) : ℂ)) * denom γ τ ^ (ℓ + 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_congr rfl fun A hA ↦ (hden_eq A hA).symm,
        Finset.prod_mul_distrib, Finset.prod_const, card_primitiveReps hℓ]
    have hbij : (∏ A ∈ primitiveReps (ℓ : ℤ), (((perm A).val 1 1 : ℤ) : ℂ)) =
        ∏ A ∈ primitiveReps (ℓ : ℤ), ((A.val 1 1 : ℤ) : ℂ) := by
      have himg := Finset.prod_image (f := fun B : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦
        ((B.val 1 1 : ℤ) : ℂ)) (g := repsRightMul hn γ⁻¹) (s := primitiveReps (ℓ : ℤ))
        (fun a ha b hb h ↦ repsRightMul_injOn_primitiveReps hn γ⁻¹ ha hb h)
      rw [image_repsRightMul_primitiveReps hn γ⁻¹] at himg
      exact himg.symm
    have hne : (∏ A ∈ primitiveReps (ℓ : ℤ), ((A.val 1 1 : ℤ) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun A hA ↦
        Int.cast_ne_zero.mpr (by linarith [(reps_entries_of_mem_primitiveReps hA).2.2.1])
    rw [hbij] at hmul_eq
    exact mul_left_cancel₀ hne hmul_eq
  have hprod_F : (∏ A ∈ primitiveReps (ℓ : ℤ), F (toGLReal hn (perm A) • τ)) =
      heckeProdPrimeFun ℓ F τ := by
    have himg := Finset.prod_image (f := fun B : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦
      F (toGLReal hn B • τ)) (g := repsRightMul hn γ⁻¹) (s := primitiveReps (ℓ : ℤ))
      (fun a ha b hb h ↦ repsRightMul_injOn_primitiveReps hn γ⁻¹ ha hb h)
    rw [image_repsRightMul_primitiveReps hn γ⁻¹] at himg
    exact himg.symm
  rw [heckeProdPrimeFun]
  have hstep : ∀ A ∈ primitiveReps (ℓ : ℤ),
      F (toGLReal hn A • (γ • τ)) =
        denom (uOf A) ((toGLReal hn (perm A) • τ : ℍ)) ^ k * F (toGLReal hn (perm A) • τ) := fun A hA ↦ by
    have hsm : toGLReal hn A • (γ • τ) = uOf A • (toGLReal hn (perm A) • τ) := by
      change toGLReal hn A • (mapGL ℝ γ • τ) = mapGL ℝ (uOf A) • (toGLReal hn (perm A) • τ)
      rw [← mul_smul, ← mul_smul, hGL A]
    rw [hsm, apply_smul_mf' F (hu_mem A hA)]
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, hprod_F]
  congr 1
  have hzpow : ∀ (s : Finset (FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ))) (g : _ → ℂ),
      (∏ A ∈ s, g A ^ k) = (∏ A ∈ s, g A) ^ k := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_zpow]
  rw [hzpow, hprod_den, ← _root_.zpow_natCast, ← _root_.zpow_mul]

private theorem isBoundedAtImInfty_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, IsBoundedAtImInfty (f i)) :
    IsBoundedAtImInfty (fun τ ↦ ∏ i ∈ s, f i τ) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (show IsBoundedAtImInfty (fun _ : ℍ ↦ (1 : ℂ)) by
        rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
        exact Asymptotics.isBigO_of_le atImInfty fun _ ↦ by simp)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = f a * (fun τ ↦ ∏ i ∈ s, f i τ) := by
      funext τ; simp [Finset.prod_insert ha]
    rw [heq]
    exact h1.mul h2

private theorem mdifferentiable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) : MDiff (fun τ ↦ ∏ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using mdifferentiable_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = fun τ ↦ f a τ * ∏ i ∈ s, f i τ := by
      funext τ; simp [Finset.prod_insert ha]
    rw [heq]
    exact h1.mul h2

/-- **The `T_ℓ`-product modular form `∏_{A ∈ prim ℓ} F(A • τ) ∈ M_{(ℓ+1)k}(Γ₀(N))`**
for any prime `ℓ` coprime to `N` and `F ∈ M_k(Γ₀(N))`. -/
def heckeProdPrimeMF {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hℓ : ℓ.Prime) (hcop : Nat.Coprime N ℓ)
    {k : ℤ} (F : ModularForm (Γ0N N) k) :
    ModularForm (Γ0N N) (((ℓ + 1 : ℕ) : ℤ) * k) :=
  let hn : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hℓ.ne_zero
  { toFun := heckeProdPrimeFun ℓ F
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      ext τ
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
        ModularForm.SL_slash_apply, heckeProdPrimeFun_slash hℓ hcop F hγ τ, _root_.zpow_neg]
      have hd : denom γ τ ^ (((ℓ + 1 : ℕ) : ℤ) * k) ≠ 0 := zpow_ne_zero _ (denom_ne_zero γ τ)
      field_simp [hd]
    holo' := mdifferentiable_finset_prod _ _ fun A _ ↦ by
      have hdet : 0 < ((toGLReal hn A).det : ℝ) := by rw [det_toGLReal]; exact_mod_cast hℓ.pos
      exact F.holo'.comp (UpperHalfPlane.mdifferentiable_smul hdet)
    bdd_at_cusps' := by
      intro c hc
      have hcSL : IsCusp c (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ0N N)).mp hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL]
      intro γ _
      have hbdd_each : ∀ A ∈ primitiveReps (ℓ : ℤ),
          IsBoundedAtImInfty (⇑F ∣[k] (toGLReal hn A * mapGL ℝ γ)) := by
        intro A _
        let M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) :=
          ⟨A.val * γ.1, by rw [Matrix.det_mul, A.prop, γ.prop, mul_one]⟩
        obtain ⟨g', hg'⟩ := FixedDetMatrices.exists_smul_mem_reps hn M
        let U : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) := g' • M
        have hM_eq : toGLReal hn A * mapGL ℝ γ = mapGL ℝ g'⁻¹ * toGLReal hn U := by
          have h1 : toGLReal hn U = mapGL ℝ g' * toGLReal hn M := toGLReal_smul hn g' M
          have h2 : toGLReal hn M = toGLReal hn A * mapGL ℝ γ := by
            apply Units.ext; ext i j
            have hij : M.val i j = ∑ x : Fin 2, A.val i x * γ.1 x j := rfl
            change (toGLReal hn M : Matrix (Fin 2) (Fin 2) ℝ) i j =
              ∑ x : Fin 2, (toGLReal hn A : Matrix (Fin 2) (Fin 2) ℝ) i x *
                (mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) x j
            rw [FixedDetMatrices.toGLReal_apply, hij, Int.cast_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Int.cast_mul, FixedDetMatrices.toGLReal_apply, SpecialLinearGroup.mapGL_coe_matrix]
            simp
          rw [h1, h2, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
        have hU_infty : toGLReal hn U • (.infty : OnePoint ℝ) = .infty := by
          rw [OnePoint.smul_infty_eq_self_iff]
          have h10 : U.val 1 0 = 0 := hg'.1
          change (toGLReal hn U : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
          rw [FixedDetMatrices.toGLReal_apply, h10, Int.cast_zero]
        have hc' : (toGLReal hn A * mapGL ℝ γ) • (.infty : OnePoint ℝ) =
            mapGL ℝ g'⁻¹ • .infty := by rw [hM_eq, mul_smul, hU_infty]
        have hc'_cusp : IsCusp (mapGL ℝ g'⁻¹ • (.infty : OnePoint ℝ)) (Γ0N N) :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ0N N)).mpr
            (isCusp_SL2Z_iff'.mpr ⟨g'⁻¹, rfl⟩)
        exact (OnePoint.isBoundedAt_iff hc').mp (F.bdd_at_cusps' hc'_cusp)
      let Cconst : ℂ :=
        (∏ A ∈ primitiveReps (ℓ : ℤ), ((ℓ : ℂ) ^ (1 - k : ℤ) * ((A.val 1 1 : ℤ) : ℂ) ^ k))
      have hprod : (heckeProdPrimeFun ℓ F ∣[((ℓ + 1 : ℕ) : ℤ) * k] γ) =
          Cconst • (fun τ ↦ ∏ A ∈ primitiveReps (ℓ : ℤ),
            (⇑F ∣[k] (toGLReal hn A * mapGL ℝ γ)) τ) := by
        ext τ
        have hγ1 : ((mapGL ℝ γ).det : ℝ) = 1 := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, SpecialLinearGroup.mapGL_coe_matrix]
          exact ((SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).prop
        have hdetA : ∀ A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ),
            ((toGLReal hn A * mapGL ℝ γ).det : ℝ) = (ℓ : ℝ) := fun A ↦ by
          rw [map_mul, Units.val_mul, det_toGLReal, hγ1, mul_one]; norm_cast
        have hσA : ∀ A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ),
            UpperHalfPlane.σ (toGLReal hn A * mapGL ℝ γ) = ContinuousAlgEquiv.refl ℝ ℂ := fun A ↦ by
          have hp : 0 < ((toGLReal hn A * mapGL ℝ γ).det : ℝ) := by
            rw [hdetA A]; exact Nat.cast_pos.mpr hℓ.pos
          simp only [UpperHalfPlane.σ, hp, ↓reduceIte]
        have hσγ : UpperHalfPlane.σ (mapGL ℝ γ) = ContinuousAlgEquiv.refl ℝ ℂ := by
          have hp : 0 < ((mapGL ℝ γ).det : ℝ) := by rw [hγ1]; norm_num
          simp only [UpperHalfPlane.σ, hp, ↓reduceIte]
        have hden_mul : ∀ A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ),
            UpperHalfPlane.denom (toGLReal hn A * mapGL ℝ γ) τ =
              UpperHalfPlane.denom (toGLReal hn A) ((γ • τ : ℍ) : ℂ) *
                UpperHalfPlane.denom γ τ := fun A ↦ by
          have h := UpperHalfPlane.denom_cocycle' (toGLReal hn A) (mapGL ℝ γ) τ
          have hsm : (UpperHalfPlane.smulAux (mapGL ℝ γ) τ : ℂ) = ((γ • τ : ℍ) : ℂ) := rfl
          rw [hσγ, ContinuousAlgEquiv.refl_apply, hsm,
            ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] at h
          exact h
        have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hterm : ∀ A ∈ primitiveReps (ℓ : ℤ),
            ((ℓ : ℂ) ^ (1 - k : ℤ) * ((A.val 1 1 : ℤ) : ℂ) ^ k) *
              (⇑F ∣[k] (toGLReal hn A * mapGL ℝ γ)) τ =
            F (toGLReal hn A • (γ • τ)) * denom γ τ ^ (-k) := fun A hA ↦ by
          obtain ⟨hA10, -, hA11, -⟩ := reps_entries_of_mem_primitiveReps hA
          have hdenA : UpperHalfPlane.denom (toGLReal hn A) ((γ • τ : ℍ) : ℂ) =
              ((A.val 1 1 : ℤ) : ℂ) := by
            simp only [UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply, hA10,
              Int.cast_zero, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_intCast]
          have hA11ne : ((A.val 1 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          have hact : (toGLReal hn A * mapGL ℝ γ) • τ = toGLReal hn A • (γ • τ) := by
            rw [mul_smul]; rfl
          simp only [ModularForm.slash_apply, hσA, ContinuousAlgEquiv.refl_apply, hdetA,
            abs_of_pos (Nat.cast_pos.mpr hℓ.pos : (0 : ℝ) < (ℓ : ℝ)), Complex.ofReal_natCast,
            hden_mul, hdenA, hact, mul_zpow]
          have hcancel1 : (ℓ : ℂ) ^ (1 - k : ℤ) * (ℓ : ℂ) ^ (k - 1) = 1 := by
            rw [← zpow_add₀ hℓne, show (1 - k : ℤ) + (k - 1) = 0 by ring, zpow_zero]
          have hcancel2 : ((A.val 1 1 : ℤ) : ℂ) ^ k * ((A.val 1 1 : ℤ) : ℂ) ^ (-k) = 1 := by
            rw [← zpow_add₀ hA11ne, add_neg_cancel, zpow_zero]
          have hrearr : ((ℓ : ℂ) ^ (1 - k : ℤ) * ((A.val 1 1 : ℤ) : ℂ) ^ k) *
                (F (toGLReal hn A • (γ • τ)) * (ℓ : ℂ) ^ (k - 1) *
                  (((A.val 1 1 : ℤ) : ℂ) ^ (-k) * denom γ τ ^ (-k))) =
              ((ℓ : ℂ) ^ (1 - k : ℤ) * (ℓ : ℂ) ^ (k - 1)) *
                (((A.val 1 1 : ℤ) : ℂ) ^ k * ((A.val 1 1 : ℤ) : ℂ) ^ (-k)) *
                (F (toGLReal hn A • (γ • τ)) * denom γ τ ^ (-k)) := by ring
          rw [hrearr, hcancel1, hcancel2, one_mul, one_mul]
        simp only [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, Cconst]
        rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
          Finset.prod_const, card_primitiveReps hℓ, heckeProdPrimeFun]
        congr 1
        rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm (-k), mul_neg]
      rw [hprod]
      exact (isBoundedAtImInfty_finset_prod _ _ hbdd_each).const_smul_left Cconst }

@[simp] theorem heckeProdPrimeMF_apply {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime N ℓ) {k : ℤ} (F : ModularForm (Γ0N N) k) (τ : ℍ) :
    heckeProdPrimeMF hℓ hcop F τ = heckeProdPrimeFun ℓ F τ := rfl

/-! ## 2. Twisted-circulant `q`-expansion in `ℤ⟦X⟧` (all primes `ℓ`, plus fast `ℓ = 3, 5`) -/

/-- The `r`-th mod-`ℓ` residue slice `∑_m a_{ℓm + r} X^m` of `A ∈ ℤ⟦X⟧`. -/
def slicePart (ℓ : ℕ) (r : Fin ℓ) (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m ↦ A.coeff (ℓ * m + r.val)

@[simp] theorem coeff_slicePart (ℓ : ℕ) (r : Fin ℓ) (A : ℤ⟦X⟧) (m : ℕ) :
    (slicePart ℓ r A).coeff m = A.coeff (ℓ * m + r.val) :=
  PowerSeries.coeff_mk m _

/-- The `ℓ × ℓ` twisted circulant matrix of residue slices of `A ∈ ℤ⟦X⟧`:
`M_{i, j} = slicePart ℓ (j - i) A` if `i ≤ j`, and `X · slicePart ℓ (ℓ + j - i) A` if `j < i`. -/
def twistedCirculant (ℓ : ℕ) (A : ℤ⟦X⟧) : Matrix (Fin ℓ) (Fin ℓ) ℤ⟦X⟧ :=
  fun i j ↦
    if h : i.val ≤ j.val then
      slicePart ℓ ⟨j.val - i.val, by omega⟩ A
    else
      PowerSeries.X * slicePart ℓ ⟨ℓ + j.val - i.val, by omega⟩ A

/-- **General `ℤ⟦X⟧` `T_ℓ`-product**: `expand ℓ A * det (twistedCirculant ℓ A)`. -/
def heckeProdPrimeZ (ℓ : ℕ) [NeZero ℓ] (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.expand ℓ (NeZero.ne ℓ) A * (twistedCirculant ℓ A).det

/-- Fast explicit 4-term `ℓ = 3` circulant determinant `F₀³ + X(F₁³ - 3 F₀ F₁ F₂ + X F₂³)`. -/
def heckeProd3Z (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  let a := slicePart 3 ⟨0, by decide⟩ A
  let b := slicePart 3 ⟨1, by decide⟩ A
  let c := slicePart 3 ⟨2, by decide⟩ A
  PowerSeries.expand 3 (by norm_num) A *
    (a ^ 3 + PowerSeries.X * (b ^ 3 - 3 * a * b * c + PowerSeries.X * c ^ 3))

theorem heckeProd3Z_eq (A : ℤ⟦X⟧) : heckeProd3Z A = heckeProdPrimeZ 3 A := by
  simp only [heckeProd3Z, heckeProdPrimeZ]
  congr 1
  rw [Matrix.det_fin_three]
  simp only [twistedCirculant, Fin.val_zero, Fin.val_one, Fin.val_two, le_refl, ↓reduceDIte,
    Nat.zero_le, show ¬ (1 : ℕ) ≤ 0 by decide, show (1 : ℕ) ≤ 2 by decide,
    show ¬ (2 : ℕ) ≤ 0 by decide, show ¬ (2 : ℕ) ≤ 1 by decide]
  ring

/-- Fast explicit Horner-form `ℓ = 5` circulant determinant (24 monomials grouped in 4 levels). -/
def heckeProd5Z (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  let a := slicePart 5 ⟨0, by decide⟩ A
  let b := slicePart 5 ⟨1, by decide⟩ A
  let c := slicePart 5 ⟨2, by decide⟩ A
  let d := slicePart 5 ⟨3, by decide⟩ A
  let e := slicePart 5 ⟨4, by decide⟩ A
  let d0 := a ^ 5
  let d1 := b ^ 5 + 5 * a * (-(a ^ 2 * (b * e + c * d)) + a * b * (b * d + c ^ 2) - b ^ 3 * c)
  let d2 := c ^ 5 + 5 * (a ^ 2 * e * (c * e + d ^ 2) +
    a * (b ^ 2 * e ^ 2 - b * c * d * e - b * d ^ 3 - c ^ 3 * e + c ^ 2 * d ^ 2) +
    b * (-(b ^ 2 * d * e) + b * c ^ 2 * e + b * c * d ^ 2 - c ^ 3 * d))
  let d3 := d ^ 5 + 5 * e * (-(e ^ 2 * (a * d + b * c)) + d * e * (b * d + c ^ 2) - c * d ^ 3)
  let d4 := e ^ 5
  PowerSeries.expand 5 (by norm_num) A *
    (d0 + PowerSeries.X * (d1 + PowerSeries.X * (d2 + PowerSeries.X * (d3 + PowerSeries.X * d4))))

private theorem det_twistedCirculant5 {R : Type*} [CommRing R] (a b c d e x : R) :
    (!![a, b, c, d, e;
        x * e, a, b, c, d;
        x * d, x * e, a, b, c;
        x * c, x * d, x * e, a, b;
        x * b, x * c, x * d, x * e, a] : Matrix (Fin 5) (Fin 5) R).det =
      a ^ 5 + x * (
        (b ^ 5 + 5 * a * (-(a ^ 2 * (b * e + c * d)) + a * b * (b * d + c ^ 2) - b ^ 3 * c)) + x * (
        (c ^ 5 + 5 * (a ^ 2 * e * (c * e + d ^ 2) +
          a * (b ^ 2 * e ^ 2 - b * c * d * e - b * d ^ 3 - c ^ 3 * e + c ^ 2 * d ^ 2) +
          b * (-(b ^ 2 * d * e) + b * c ^ 2 * e + b * c * d ^ 2 - c ^ 3 * d))) + x * (
        (d ^ 5 + 5 * e * (-(e ^ 2 * (a * d + b * c)) + d * e * (b * d + c ^ 2) - c * d ^ 3)) + x *
        e ^ 5))) := by
  have h4 : ∀ (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : R),
      (!![m00, m01, m02, m03; m10, m11, m12, m13; m20, m21, m22, m23; m30, m31, m32, m33] :
        Matrix (Fin 4) (Fin 4) R).det =
        m00 * (m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) +
          m13 * (m21 * m32 - m22 * m31)) -
        m01 * (m10 * (m22 * m33 - m23 * m32) - m12 * (m20 * m33 - m23 * m30) +
          m13 * (m20 * m32 - m22 * m30)) +
        m02 * (m10 * (m21 * m33 - m23 * m31) - m11 * (m20 * m33 - m23 * m30) +
          m13 * (m20 * m31 - m21 * m30)) -
        m03 * (m10 * (m21 * m32 - m22 * m31) - m11 * (m20 * m32 - m22 * m30) +
          m12 * (m20 * m31 - m21 * m30)) :=
    fun m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 ↦ by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    have ht0 : (!![m00, m01, m02, m03; m10, m11, m12, m13; m20, m21, m22, m23;
        m30, m31, m32, m33] : Matrix (Fin 4) (Fin 4) R).submatrix Fin.succ (Fin.succAbove 0) =
        !![m11, m12, m13; m21, m22, m23; m31, m32, m33] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have ht1 : (!![m00, m01, m02, m03; m10, m11, m12, m13; m20, m21, m22, m23;
        m30, m31, m32, m33] : Matrix (Fin 4) (Fin 4) R).submatrix Fin.succ (Fin.succAbove 1) =
        !![m10, m12, m13; m20, m22, m23; m30, m32, m33] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have ht2 : (!![m00, m01, m02, m03; m10, m11, m12, m13; m20, m21, m22, m23;
        m30, m31, m32, m33] : Matrix (Fin 4) (Fin 4) R).submatrix Fin.succ (Fin.succAbove 2) =
        !![m10, m11, m13; m20, m21, m23; m30, m31, m33] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have ht3 : (!![m00, m01, m02, m03; m10, m11, m12, m13; m20, m21, m22, m23;
        m30, m31, m32, m33] : Matrix (Fin 4) (Fin 4) R).submatrix Fin.succ (Fin.succAbove 3) =
        !![m10, m11, m12; m20, m21, m22; m30, m31, m32] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht0, ht1, ht2, ht3, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.tail_cons, Matrix.vecHead]
    ring
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  have hs0 : (!![a, b, c, d, e; x * e, a, b, c, d; x * d, x * e, a, b, c;
      x * c, x * d, x * e, a, b; x * b, x * c, x * d, x * e, a] :
      Matrix (Fin 5) (Fin 5) R).submatrix Fin.succ (Fin.succAbove 0) =
      !![a, b, c, d; x * e, a, b, c; x * d, x * e, a, b; x * c, x * d, x * e, a] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs1 : (!![a, b, c, d, e; x * e, a, b, c, d; x * d, x * e, a, b, c;
      x * c, x * d, x * e, a, b; x * b, x * c, x * d, x * e, a] :
      Matrix (Fin 5) (Fin 5) R).submatrix Fin.succ (Fin.succAbove 1) =
      !![x * e, b, c, d; x * d, a, b, c; x * c, x * e, a, b; x * b, x * d, x * e, a] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs2 : (!![a, b, c, d, e; x * e, a, b, c, d; x * d, x * e, a, b, c;
      x * c, x * d, x * e, a, b; x * b, x * c, x * d, x * e, a] :
      Matrix (Fin 5) (Fin 5) R).submatrix Fin.succ (Fin.succAbove 2) =
      !![x * e, a, c, d; x * d, x * e, b, c; x * c, x * d, a, b; x * b, x * c, x * e, a] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs3 : (!![a, b, c, d, e; x * e, a, b, c, d; x * d, x * e, a, b, c;
      x * c, x * d, x * e, a, b; x * b, x * c, x * d, x * e, a] :
      Matrix (Fin 5) (Fin 5) R).submatrix Fin.succ (Fin.succAbove 3) =
      !![x * e, a, b, d; x * d, x * e, a, c; x * c, x * d, x * e, b; x * b, x * c, x * d, a] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs4 : (!![a, b, c, d, e; x * e, a, b, c, d; x * d, x * e, a, b, c;
      x * c, x * d, x * e, a, b; x * b, x * c, x * d, x * e, a] :
      Matrix (Fin 5) (Fin 5) R).submatrix Fin.succ (Fin.succAbove 4) =
      !![x * e, a, b, c; x * d, x * e, a, b; x * c, x * d, x * e, a; x * b, x * c, x * d, x * e] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hs0, hs1, hs2, hs3, hs4, h4, h4, h4, h4, h4]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.vecHead]
  ring

theorem heckeProd5Z_eq (A : ℤ⟦X⟧) : heckeProd5Z A = heckeProdPrimeZ 5 A := by
  simp only [heckeProd5Z, heckeProdPrimeZ]
  congr 1
  have hM : twistedCirculant 5 A =
      !![slicePart 5 ⟨0, by decide⟩ A, slicePart 5 ⟨1, by decide⟩ A, slicePart 5 ⟨2, by decide⟩ A,
          slicePart 5 ⟨3, by decide⟩ A, slicePart 5 ⟨4, by decide⟩ A;
        PowerSeries.X * slicePart 5 ⟨4, by decide⟩ A, slicePart 5 ⟨0, by decide⟩ A,
          slicePart 5 ⟨1, by decide⟩ A, slicePart 5 ⟨2, by decide⟩ A, slicePart 5 ⟨3, by decide⟩ A;
        PowerSeries.X * slicePart 5 ⟨3, by decide⟩ A, PowerSeries.X * slicePart 5 ⟨4, by decide⟩ A,
          slicePart 5 ⟨0, by decide⟩ A, slicePart 5 ⟨1, by decide⟩ A, slicePart 5 ⟨2, by decide⟩ A;
        PowerSeries.X * slicePart 5 ⟨2, by decide⟩ A, PowerSeries.X * slicePart 5 ⟨3, by decide⟩ A,
          PowerSeries.X * slicePart 5 ⟨4, by decide⟩ A, slicePart 5 ⟨0, by decide⟩ A,
          slicePart 5 ⟨1, by decide⟩ A;
        PowerSeries.X * slicePart 5 ⟨1, by decide⟩ A, PowerSeries.X * slicePart 5 ⟨2, by decide⟩ A,
          PowerSeries.X * slicePart 5 ⟨3, by decide⟩ A, PowerSeries.X * slicePart 5 ⟨4, by decide⟩ A,
          slicePart 5 ⟨0, by decide⟩ A] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hM, det_twistedCirculant5]

private theorem hasSum_cauchy_mul {q : ℂ} {A B : ℤ⟦X⟧} {vA vB : ℂ}
    (hA : HasSum (fun m : ℕ ↦ (A.coeff m : ℂ) * q ^ m) vA)
    (hAabs : Summable (fun m : ℕ ↦ ‖(A.coeff m : ℂ) * q ^ m‖))
    (hB : HasSum (fun m : ℕ ↦ (B.coeff m : ℂ) * q ^ m) vB)
    (hBabs : Summable (fun m : ℕ ↦ ‖(B.coeff m : ℂ) * q ^ m‖)) :
    HasSum (fun m : ℕ ↦ ((A * B).coeff m : ℂ) * q ^ m) (vA * vB) ∧
      Summable (fun m : ℕ ↦ ‖((A * B).coeff m : ℂ) * q ^ m‖) := by
  have hterm : ∀ m : ℕ, (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
      ((A.coeff kl.1 : ℂ) * q ^ kl.1) * ((B.coeff kl.2 : ℂ) * q ^ kl.2)) =
      (((A * B).coeff m : ℤ) : ℂ) * q ^ m := fun m ↦ by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hkl' := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [Int.cast_mul, ← hkl', pow_add]; ring
  have hnorm : Summable (fun m : ℕ ↦ ‖(((A * B).coeff m : ℤ) : ℂ) * q ^ m‖) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hAabs hBabs).congr fun m ↦ by
      rw [hterm m]
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hAabs hBabs
  have hhs : HasSum (fun m : ℕ ↦ (((A * B).coeff m : ℤ) : ℂ) * q ^ m) (vA * vB) := by
    have hEq : vA * vB = ∑' m : ℕ, (((A * B).coeff m : ℤ) : ℂ) * q ^ m := by
      rw [← hA.tsum_eq, ← hB.tsum_eq, htsum]
      exact tsum_congr hterm
    rw [hEq]
    exact hnorm.of_norm.hasSum
  exact ⟨hhs, hnorm⟩

private theorem hasSum_finset_prod_series {ι : Type*} (s : Finset ι) {q : ℂ}
    (f : ι → ℤ⟦X⟧) (v : ι → ℂ)
    (hf : ∀ i ∈ s, HasSum (fun m : ℕ ↦ ((f i).coeff m : ℂ) * q ^ m) (v i) ∧
      Summable (fun m : ℕ ↦ ‖((f i).coeff m : ℂ) * q ^ m‖)) :
    HasSum (fun m : ℕ ↦ ((∏ i ∈ s, f i).coeff m : ℂ) * q ^ m) (∏ i ∈ s, v i) ∧
      Summable (fun m : ℕ ↦ ‖((∏ i ∈ s, f i).coeff m : ℂ) * q ^ m‖) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨(hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ ?_,
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_⟩
    · rcases m with _ | m
      · simp
      · simp [PowerSeries.coeff_one]
    · have hm0 : m ≠ 0 := Finset.notMem_singleton.mp hm
      simp [PowerSeries.coeff_one, hm0]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨h1, h1a⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h2a⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact hasSum_cauchy_mul h1 h1a h2 h2a

private theorem hasSum_finset_sum_series {ι : Type*} (s : Finset ι) {q : ℂ}
    (f : ι → ℤ⟦X⟧) (v : ι → ℂ)
    (hf : ∀ i ∈ s, HasSum (fun m : ℕ ↦ ((f i).coeff m : ℂ) * q ^ m) (v i) ∧
      Summable (fun m : ℕ ↦ ‖((f i).coeff m : ℂ) * q ^ m‖)) :
    HasSum (fun m : ℕ ↦ ((∑ i ∈ s, f i).coeff m : ℂ) * q ^ m) (∑ i ∈ s, v i) ∧
      Summable (fun m : ℕ ↦ ‖((∑ i ∈ s, f i).coeff m : ℂ) * q ^ m‖) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero, Int.cast_zero, zero_mul, norm_zero]
    exact ⟨hasSum_zero, summable_zero⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨h1, h1a⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h2a⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨(h1.add h2).congr_fun fun m ↦ by simp [map_add, add_mul],
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (h1a.add h2a)⟩
    simp only [map_add, Int.cast_add, add_mul]
    exact norm_add_le _ _

/-- **Universal `q`-expansion of `heckeProdPrimeMF ℓ F`**: equals
`PowerSeries.map (Int.castRingHom ℂ) (heckeProdPrimeZ ℓ FZ)`. -/
theorem map_heckeProdPrimeZ {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime N ℓ) {k : ℤ} (F : ModularForm (Γ0N N) k) (FZ : ℤ⟦X⟧)
    (hFZ : PowerSeries.map (Int.castRingHom ℂ) FZ = qExpansion 1 F) :
    PowerSeries.map (Int.castRingHom ℂ) (heckeProdPrimeZ ℓ FZ) =
      qExpansion 1 (heckeProdPrimeMF hℓ hcop F) := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map N
  have hF_has : ∀ u : ℍ, HasSum (fun n : ℕ ↦ (FZ.coeff n : ℂ) * Function.Periodic.qParam 1 (u : ℂ) ^ n) (F u) := fun u ↦ by
    have h := ModularForm.hasSum_qExpansion (f := F) one_pos h1 u
    refine h.congr_fun fun n ↦ ?_
    have hc : (qExpansion 1 F).coeff n = (FZ.coeff n : ℂ) := by
      rw [← hFZ, PowerSeries.coeff_map]; rfl
    rw [hc]
  have hF_abs : ∀ u : ℍ, Summable (fun n : ℕ ↦ ‖(FZ.coeff n : ℂ) * Function.Periodic.qParam 1 (u : ℂ) ^ n‖) := fun u ↦ by
    let w' : ℍ := ⟨(u : ℂ) / 2, by rw [Complex.div_ofNat_im]; exact half_pos u.im_pos⟩
    have hs' := (hF_has w').summable.tendsto_cofinite_zero
    have hbd : ∀ᶠ n : ℕ in Filter.atTop,
        ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w' : ℂ) ^ n‖ ≤ 1 := by
      have hs_norm : Filter.Tendsto (fun n ↦ ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w' : ℂ) ^ n‖)
          Filter.cofinite (𝓝 0) := by
        simpa only [norm_zero] using hs'.norm
      have h1' := hs_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      rw [Nat.cofinite_eq_atTop] at h1'
      filter_upwards [h1'] with n hn
      simpa [Metric.mem_ball, dist_zero_right] using hn.le
    have hq_sq : Function.Periodic.qParam 1 (w' : ℂ) ^ 2 = Function.Periodic.qParam 1 (u : ℂ) := by
      simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
      congr 1; simp [w']; ring
    have hq'_lt : ‖Function.Periodic.qParam 1 (w' : ℂ)‖ < 1 :=
      Function.Periodic.norm_qParam_lt_one one_pos w'.im_pos
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg _) hq'_lt) ?_
    filter_upwards [hbd] with n hn
    rw [norm_norm, ← hq_sq, ← pow_mul, mul_comm 2 n, pow_mul, norm_mul, norm_pow,
      show ‖Function.Periodic.qParam 1 (w' : ℂ) ^ n‖ ^ 2 = ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n *
        ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n by rw [sq, norm_pow]]
    have hrewrite : ‖((FZ.coeff n : ℤ) : ℂ)‖ *
        (‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n * ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n) =
        ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w' : ℂ) ^ n‖ *
          ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n := by
      rw [norm_mul, norm_pow]; ring
    rw [hrewrite]
    calc _ ≤ 1 * ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n :=
          mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg _) _)
      _ = _ := one_mul _
  ext n
  rw [PowerSeries.coeff_map, Int.coe_castRingHom]
  refine ModularFormClass.qExpansion_coeff_unique (f := heckeProdPrimeMF hℓ hcop F)
    (c := fun m ↦ ((heckeProdPrimeZ ℓ FZ).coeff m : ℂ)) zero_lt_one h1 (fun w ↦ ?_) n
  set q : ℂ := Function.Periodic.qParam 1 (w : ℂ)
  set z : ℂ := cexp (2 * Real.pi * Complex.I * (w : ℂ) / (ℓ : ℂ))
  set ζ : ℂ := cexp (2 * Real.pi * Complex.I / (ℓ : ℂ))
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hζ_pow : ζ ^ ℓ = 1 := by
    simp only [ζ, ← Complex.exp_natCast_mul]
    rw [mul_div_cancel₀ _ hℓC]
    exact Complex.exp_two_pi_mul_I
  have hz_pow : z ^ ℓ = q := by
    simp only [z, q, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_natCast_mul]
    congr 1; field_simp [hℓC]
  have hq_shift : ∀ r : Fin ℓ,
      Function.Periodic.qParam 1 ((tauShift ℓ r w : ℍ) : ℂ) = ζ ^ r.val * z := fun r ↦ by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, coe_tauShift, ζ, z,
      ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; field_simp [hℓC]; ring
  have hq_scale : Function.Periodic.qParam 1 ((scaleGL ℓ • w : ℍ) : ℂ) = q ^ ℓ := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, coe_scaleGL_smul, q,
      ← Complex.exp_natCast_mul]
    congr 1; ring
  -- Slice sums `s r = ∑' m, FZ.coeff (ℓm + r) * q^m`
  have hslice_abs : ∀ r : Fin ℓ, Summable (fun m : ℕ ↦ ‖((slicePart ℓ r FZ).coeff m : ℂ) * q ^ m‖) := fun r ↦ by
    have h0 := hF_abs (tauShift ℓ ⟨0, hℓ.pos⟩ w)
    have hq0 : Function.Periodic.qParam 1 ((tauShift ℓ ⟨0, hℓ.pos⟩ w : ℍ) : ℂ) = z := by
      rw [hq_shift]; simp
    rw [hq0] at h0
    have hcomp := h0.comp_injective (show Function.Injective (fun m : ℕ ↦ ℓ * m + r.val) from
      fun m₁ m₂ h ↦ by dsimp only at h; exact Nat.mul_left_cancel hℓ.pos (by omega))
    have hnorm_z : ‖z‖ ^ r.val ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz_ne)
    refine (hcomp.mul_left (‖z‖ ^ r.val)⁻¹).congr fun m ↦ ?_
    simp only [Function.comp_apply, coeff_slicePart, norm_mul, norm_pow, ← hz_pow, pow_add,
      pow_mul]
    field_simp [hnorm_z]
  let sVal : Fin ℓ → ℂ := fun r ↦ ∑' m : ℕ, ((slicePart ℓ r FZ).coeff m : ℂ) * q ^ m
  have hslice_has : ∀ r : Fin ℓ, HasSum (fun m : ℕ ↦ ((slicePart ℓ r FZ).coeff m : ℂ) * q ^ m) (sVal r) :=
    fun r ↦ (Summable.of_norm (hslice_abs r)).hasSum
  -- Evaluate `F (tauShift ℓ k w) = ∑ r, sVal r * (ζ^k z)^r`
  have hF_shift : ∀ k : Fin ℓ, F (tauShift ℓ k w) = ∑ r : Fin ℓ, sVal r * (ζ ^ k.val * z) ^ r.val := fun k ↦ by
    have hsum_r : HasSum (fun m : ℕ ↦ ∑ r : Fin ℓ, ((slicePart ℓ r FZ).coeff m : ℂ) * q ^ m *
        (ζ ^ k.val * z) ^ r.val) (∑ r : Fin ℓ, sVal r * (ζ ^ k.val * z) ^ r.val) :=
      hasSum_sum fun r _ ↦ (hslice_has r).mul_right _
    have hF_k := hF_has (tauShift ℓ k w)
    rw [hq_shift k] at hF_k
    have hsplit : HasSum (fun m : ℕ ↦ ∑ r : Fin ℓ,
        (FZ.coeff (ℓ * m + r.val) : ℂ) * (ζ ^ k.val * z) ^ (ℓ * m + r.val)) (F (tauShift ℓ k w)) := by
      let e : ℕ × Fin ℓ ≃ ℕ :=
        { toFun := fun p ↦ ℓ * p.1 + p.2.val
          invFun := fun n ↦ (n / ℓ, ⟨n % ℓ, Nat.mod_lt n hℓ.pos⟩)
          left_inv := fun p ↦ by
            ext
            · simp [Nat.mul_add_div hℓ.pos, Nat.div_eq_of_lt p.2.isLt]
            · simp [Nat.mod_eq_of_lt p.2.isLt]
          right_inv := fun n ↦ Nat.div_add_mod n ℓ }
      have hprod_sum : HasSum (fun p : ℕ × Fin ℓ ↦
          (FZ.coeff (ℓ * p.1 + p.2.val) : ℂ) * (ζ ^ k.val * z) ^ (ℓ * p.1 + p.2.val))
          (F (tauShift ℓ k w)) := (e.hasSum_iff).mpr hF_k
      exact hprod_sum.prod_fiberwise fun m ↦ hasSum_fintype _
    have hfun_eq : (fun m : ℕ ↦ ∑ r : Fin ℓ, ((slicePart ℓ r FZ).coeff m : ℂ) * q ^ m *
        (ζ ^ k.val * z) ^ r.val) =
        fun m : ℕ ↦ ∑ r : Fin ℓ, (FZ.coeff (ℓ * m + r.val) : ℂ) * (ζ ^ k.val * z) ^ (ℓ * m + r.val) := by
      have hbase : (ζ ^ k.val * z) ^ ℓ = q := by
        calc (ζ ^ k.val * z) ^ ℓ = (ζ ^ k.val) ^ ℓ * z ^ ℓ := mul_pow _ _ _
          _ = (ζ ^ ℓ) ^ k.val * q := by rw [← pow_mul, mul_comm k.val ℓ, pow_mul, hz_pow]
          _ = q := by rw [hζ_pow, one_pow, one_mul]
      funext m; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coeff_slicePart, pow_add, pow_mul, hbase]
      ring
    rw [hfun_eq] at hsum_r
    exact hsplit.unique hsum_r
  -- Vandermonde diagonalization of the evaluated twisted circulant matrix `M`
  let M : Matrix (Fin ℓ) (Fin ℓ) ℂ := fun i j ↦
    if h : i.val ≤ j.val then sVal ⟨j.val - i.val, by omega⟩
    else q * sVal ⟨ℓ + j.val - i.val, by omega⟩
  have hdetM : M.det = ∏ k : Fin ℓ, F (tauShift ℓ k w) := by
    let α : Fin ℓ → ℂ := fun k ↦ ζ ^ k.val * z
    let VT : Matrix (Fin ℓ) (Fin ℓ) ℂ := (Matrix.vandermonde α)ᵀ
    have hMV : M * VT = VT * Matrix.diagonal (fun k ↦ F (tauShift ℓ k w)) := by
      ext i k
      rw [Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, VT, Matrix.transpose_apply, Matrix.vandermonde_apply,
        hF_shift k, Finset.mul_sum]
      let shiftEquiv : Fin ℓ ≃ Fin ℓ :=
        { toFun := fun j ↦ if h : i.val ≤ j.val then ⟨j.val - i.val, by omega⟩
            else ⟨ℓ + j.val - i.val, by omega⟩
          invFun := fun r ↦ if h : i.val + r.val < ℓ then ⟨i.val + r.val, h⟩
            else ⟨i.val + r.val - ℓ, by omega⟩
          left_inv := fun j ↦ by
            have hi := i.isLt; have hj := j.isLt
            dsimp only
            by_cases h1 : i.val ≤ j.val
            · have h2 : i.val + (j.val - i.val) < ℓ := by omega
              simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega
            · have h2 : ¬ i.val + (ℓ + j.val - i.val) < ℓ := by omega
              simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega
          right_inv := fun r ↦ by
            have hi := i.isLt; have hr := r.isLt
            dsimp only
            by_cases h1 : i.val + r.val < ℓ
            · have h2 : i.val ≤ i.val + r.val := by omega
              simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega
            · have h2 : ¬ i.val ≤ i.val + r.val - ℓ := by omega
              simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega }
      refine Fintype.sum_equiv shiftEquiv _ _ fun j ↦ ?_
      simp only [M, shiftEquiv, Equiv.coe_fn_mk]
      split_ifs with h
      · have hexp : α k ^ j.val = α k ^ i.val * α k ^ (j.val - i.val) := by
          rw [← pow_add, Nat.add_sub_of_le h]
        rw [hexp]; ring
      · have hα_pow : α k ^ ℓ = q := by
          calc α k ^ ℓ = (ζ ^ k.val) ^ ℓ * z ^ ℓ := mul_pow _ _ _
            _ = (ζ ^ ℓ) ^ k.val * q := by rw [← pow_mul, mul_comm k.val ℓ, pow_mul, hz_pow]
            _ = q := by rw [hζ_pow, one_pow, one_mul]
        have hi := i.isLt; have hj := j.isLt
        have hexp : q * α k ^ j.val = α k ^ i.val * α k ^ (ℓ + j.val - i.val) := by
          rw [← hα_pow, ← pow_add, ← pow_add]
          congr 1; omega
        calc q * sVal ⟨ℓ + j.val - i.val, by omega⟩ * α k ^ j.val
            = sVal ⟨ℓ + j.val - i.val, by omega⟩ * (q * α k ^ j.val) := by ring
          _ = α k ^ i.val * (sVal ⟨ℓ + j.val - i.val, by omega⟩ * α k ^ (ℓ + j.val - i.val)) := by
              rw [hexp]; ring
    have hdetVT_ne : VT.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Finset.mem_Ioi] at hj
      intro h0
      have hEq : α j = α i := sub_eq_zero.mp h0
      have hζEq : ζ ^ j.val = ζ ^ i.val := mul_right_cancel₀ hz_ne hEq
      have hdiff : ζ ^ (j.val - i.val) = 1 := by
        have := congrArg (· * (ζ ^ i.val)⁻¹) hζEq
        rw [mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _))] at this
        have hsub : ζ ^ j.val * (ζ ^ i.val)⁻¹ = ζ ^ (j.val - i.val) := by
          rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), ← pow_add,
            Nat.sub_add_cancel hj.le]
        rwa [hsub] at this
      have hexp1 : cexp (2 * Real.pi * Complex.I * ((j.val - i.val : ℕ) : ℂ) / (ℓ : ℂ)) = 1 := by
        rw [show 2 * Real.pi * Complex.I * ((j.val - i.val : ℕ) : ℂ) / (ℓ : ℂ) =
            ((j.val - i.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (ℓ : ℂ)) by ring,
          Complex.exp_natCast_mul]
        exact hdiff
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨n, hn⟩ := hexp1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hfrac : (((j.val - i.val : ℕ) : ℂ)) = (n : ℂ) * (ℓ : ℂ) := by
        have h1 : 2 * Real.pi * Complex.I * (((j.val - i.val : ℕ) : ℂ) / (ℓ : ℂ)) =
            2 * Real.pi * Complex.I * (n : ℂ) := by
          linear_combination hn
        have h2 := mul_left_cancel₀ h2piI h1
        exact (div_eq_iff hℓC).mp h2
      have hZ : ((j.val - i.val : ℕ) : ℤ) = n * (ℓ : ℤ) := by exact_mod_cast hfrac
      have hlt : 0 < j.val - i.val ∧ j.val - i.val < ℓ := ⟨by omega, by omega⟩
      have hdvd : (ℓ : ℤ) ∣ ((j.val - i.val : ℕ) : ℤ) := ⟨n, by linarith⟩
      have hdvdN : ℓ ∣ (j.val - i.val) := Int.natCast_dvd_natCast.mp hdvd
      have := Nat.le_of_dvd hlt.1 hdvdN
      omega
    have hdetEq := congrArg Matrix.det hMV
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdetEq
    exact mul_right_cancel₀ hdetVT_ne (by linear_combination hdetEq)
  -- `HasSum` for `X` and every entry of `twistedCirculant ℓ FZ`
  have hX_has : HasSum (fun m : ℕ ↦ (((PowerSeries.X : ℤ⟦X⟧).coeff m : ℤ) : ℂ) * q ^ m) q := by
    refine (hasSum_ite_eq 1 q).congr_fun fun m ↦ ?_
    by_cases hm : m = 1
    · subst hm; simp
    · simp [PowerSeries.coeff_X, hm]
  have hX_abs : Summable (fun m : ℕ ↦ ‖(((PowerSeries.X : ℤ⟦X⟧).coeff m : ℤ) : ℂ) * q ^ m‖) :=
    summable_of_ne_finset_zero (s := {1}) fun m hm ↦ by
      have hm1 : m ≠ 1 := Finset.notMem_singleton.mp hm
      simp [PowerSeries.coeff_X, hm1]
  have hentry : ∀ i j : Fin ℓ,
      HasSum (fun m : ℕ ↦ ((twistedCirculant ℓ FZ i j).coeff m : ℂ) * q ^ m) (M i j) ∧
        Summable (fun m : ℕ ↦ ‖((twistedCirculant ℓ FZ i j).coeff m : ℂ) * q ^ m‖) := fun i j ↦ by
    simp only [twistedCirculant, M]
    split_ifs with h
    · exact ⟨hslice_has _, hslice_abs _⟩
    · exact hasSum_cauchy_mul hX_has hX_abs (hslice_has _) (hslice_abs _)
  have hdet_has : HasSum (fun m : ℕ ↦ (((twistedCirculant ℓ FZ).det).coeff m : ℂ) * q ^ m) M.det ∧
      Summable (fun m : ℕ ↦ ‖(((twistedCirculant ℓ FZ).det).coeff m : ℂ) * q ^ m‖) := by
    rw [Matrix.det_apply, Matrix.det_apply]
    refine hasSum_finset_sum_series Finset.univ
      (fun σ : Equiv.Perm (Fin ℓ) ↦ Equiv.Perm.sign σ • ∏ i : Fin ℓ, twistedCirculant ℓ FZ (σ i) i)
      (fun σ : Equiv.Perm (Fin ℓ) ↦ Equiv.Perm.sign σ • ∏ i : Fin ℓ, M (σ i) i) fun σ _ ↦ ?_
    obtain ⟨hp, hpa⟩ := hasSum_finset_prod_series Finset.univ
      (fun i ↦ twistedCirculant ℓ FZ (σ i) i) (fun i ↦ M (σ i) i) (fun i _ ↦ hentry (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using And.intro hp hpa
    · refine ⟨by simpa [hs] using hp.neg, by simpa [hs] using hpa⟩
  -- `HasSum` for `expand ℓ FZ` evaluating to `F (scaleGL ℓ • w)`
  have hexp_has : HasSum (fun m : ℕ ↦ (((PowerSeries.expand ℓ hℓ.ne_zero FZ).coeff m : ℤ) : ℂ) * q ^ m)
      (F (scaleGL ℓ • w)) := by
    have hsc := hF_has (scaleGL ℓ • w)
    have hcomp : HasSum (fun k : ℕ ↦ (((PowerSeries.expand ℓ hℓ.ne_zero FZ).coeff (ℓ * k) : ℤ) : ℂ) * q ^ (ℓ * k))
        (F (scaleGL ℓ • w)) := by
      refine hsc.congr_fun fun k ↦ ?_
      rw [PowerSeries.coeff_expand_mul, hq_scale, pow_mul]
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun k : ℕ ↦ ℓ * k))]
    · let e : ℕ ≃ Set.range (fun k : ℕ ↦ ℓ * k) :=
        Equiv.ofInjective (fun k : ℕ ↦ ℓ * k) (fun a b h ↦ Nat.mul_left_cancel hℓ.pos h)
      exact (e.hasSum_iff).mp hcomp
    · intro m hm
      rw [Function.mem_support] at hm
      by_contra hnot
      apply hm
      have hndvd : ¬ ℓ ∣ m := fun ⟨r, hr⟩ ↦ hnot ⟨r, hr.symm⟩
      rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd, Int.cast_zero, zero_mul]
  have hexp_abs : Summable (fun m : ℕ ↦ ‖(((PowerSeries.expand ℓ hℓ.ne_zero FZ).coeff m : ℤ) : ℂ) * q ^ m‖) := by
    have hsc := (hF_abs (scaleGL ℓ • w)).hasSum
    have hcomp : HasSum (fun k : ℕ ↦ ‖(((PowerSeries.expand ℓ hℓ.ne_zero FZ).coeff (ℓ * k) : ℤ) : ℂ) * q ^ (ℓ * k)‖)
        (∑' n : ℕ, ‖(FZ.coeff n : ℂ) * Function.Periodic.qParam 1 ((scaleGL ℓ • w : ℍ) : ℂ) ^ n‖) := by
      refine hsc.congr_fun fun k ↦ ?_
      rw [PowerSeries.coeff_expand_mul, hq_scale, pow_mul]
    refine HasSum.summable (a := ∑' n : ℕ,
      ‖(FZ.coeff n : ℂ) * Function.Periodic.qParam 1 ((scaleGL ℓ • w : ℍ) : ℂ) ^ n‖) ?_
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun k : ℕ ↦ ℓ * k))]
    · let e : ℕ ≃ Set.range (fun k : ℕ ↦ ℓ * k) :=
        Equiv.ofInjective (fun k : ℕ ↦ ℓ * k) (fun a b h ↦ Nat.mul_left_cancel hℓ.pos h)
      exact (e.hasSum_iff).mp hcomp
    · intro m hm
      rw [Function.mem_support] at hm
      by_contra hnot
      apply hm
      have hndvd : ¬ ℓ ∣ m := fun ⟨r, hr⟩ ↦ hnot ⟨r, hr.symm⟩
      rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd, Int.cast_zero, zero_mul, norm_zero]
  obtain ⟨hfin, _⟩ := hasSum_cauchy_mul hexp_has hexp_abs hdet_has.1 hdet_has.2
  rw [hdetM, ← heckeProdPrimeFun_eq_mul_prod_tauShift hℓ F w] at hfin
  exact hfin

/-! ## 3. Fricke law for `heckeProdPrimeMF` and `FrickeDualMF.heckeProdPrime` -/

/-- **Uniform Fricke law for `heckeProdPrimeMF`**: if `F(w_N τ) = τ^k F'(τ)` for `F, F' ∈ M_k(Γ₀(N))`
and `ℓ` is a prime coprime to `N`, then
`(heckeProdPrimeMF F)(w_N τ) = τ^{(ℓ+1)k} · (heckeProdPrimeMF F')(τ)`. -/
theorem heckeProdPrimeMF_fricke {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime N ℓ) {k : ℤ} (F F' : ModularForm (Γ0N N) k)
    (hfr : ∀ τ : ℍ, F (fricke N τ) = (τ : ℂ) ^ k * F' τ) (τ : ℍ) :
    heckeProdPrimeMF hℓ hcop F (fricke N τ) =
      (τ : ℂ) ^ (((ℓ + 1 : ℕ) : ℤ) * k) * heckeProdPrimeMF hℓ hcop F' τ := by
  classical
  have hn : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hℓ.ne_zero
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN0R : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcopZ : IsCoprime (N : ℤ) (ℓ : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop)
  let Wmat : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; (N : ℤ), 0]
  let WGL : GL (Fin 2) ℝ :=
    ⟨!![0, -1; (N : ℝ), 0], !![0, (N : ℝ)⁻¹; -1, 0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hN0R],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hN0R]⟩
  have hWGL_smul : ∀ z : ℍ, fricke N z = WGL • z := fun z ↦ by
    apply UpperHalfPlane.ext
    rw [coe_fricke, UpperHalfPlane.coe_smul_of_det_pos (by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      simp [WGL, Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))])]
    simp [WGL, UpperHalfPlane.num, UpperHalfPlane.denom, div_eq_mul_inv]
  -- Construct `(B, h)` independently of `τ` for every `A ∈ primitiveReps ℓ`
  have hex : ∀ A ∈ primitiveReps (ℓ : ℤ),
      ∃ (B : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)) (h : SL(2, ℤ)),
        B ∈ primitiveReps (ℓ : ℤ) ∧ h ∈ Gamma0 N ∧
        A.val * Wmat = h.1 * (Wmat * B.val) := by
    intro A hA
    obtain ⟨hA10, hA00, hA11, hAdet⟩ := reps_entries_of_mem_primitiveReps hA
    let M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) :=
      ⟨!![A.val 1 1, 0; -(A.val 0 1 * (N : ℤ)), A.val 0 0], by
        rw [Matrix.det_fin_two]; simp [mul_comm (A.val 1 1), hAdet]⟩
    have hMprim : TauCeti.IsPrimitive M.val := by
      have hg1 : Int.gcd (A.val 1 1) (A.val 0 0) = 1 := by
        have hd1 : (Int.gcd (A.val 1 1) (A.val 0 0) : ℤ) ∣ A.val 1 1 := Int.gcd_dvd_left _ _
        have hd2 : (Int.gcd (A.val 1 1) (A.val 0 0) : ℤ) ∣ A.val 0 0 := Int.gcd_dvd_right _ _
        have hsq : ((Int.gcd (A.val 1 1) (A.val 0 0) : ℤ)) ^ 2 ∣ (ℓ : ℤ) := by
          have hmul : ((Int.gcd (A.val 1 1) (A.val 0 0) : ℤ)) ^ 2 ∣ A.val 0 0 * A.val 1 1 := by
            rw [sq]; exact mul_dvd_mul hd2 hd1
          rwa [hAdet] at hmul
        have hsqN : (Int.gcd (A.val 1 1) (A.val 0 0)) ^ 2 ∣ ℓ := by exact_mod_cast hsq
        by_contra hne
        have hd_p : Int.gcd (A.val 1 1) (A.val 0 0) ∣ ℓ :=
          dvd_trans (dvd_pow_self _ (by norm_num)) hsqN
        have heqℓ : Int.gcd (A.val 1 1) (A.val 0 0) = ℓ :=
          (hℓ.eq_one_or_self_of_dvd _ hd_p).resolve_left hne
        rw [heqℓ] at hsqN
        have hle : ℓ ^ 2 ≤ ℓ := Nat.le_of_dvd hℓ.pos hsqN
        nlinarith [hℓ.two_le]
      obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg1
      refine TauCeti.isPrimitive_def.2 ⟨x • (Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap +
        y • (Matrix.entryAddMonoidHom ℤ 1 1).toIntLinearMap, ?_⟩
      simp [M, hxy]
    obtain ⟨g, hB⟩ := FixedDetMatrices.exists_smul_mem_primitiveReps hn hMprim
    let B := g • M
    obtain ⟨hB10, -, -, -⟩ := reps_entries_of_mem_primitiveReps hB
    have hg10_eq : g.1 1 0 * A.val 1 1 - g.1 1 1 * (A.val 0 1 * (N : ℤ)) = 0 := by
      have h10 := hB10
      rw [FixedDetMatrices.smul_coe_apply] at h10
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h10
      linarith
    have hNg10 : (N : ℤ) ∣ g.1 1 0 := by
      have h1 : (N : ℤ) ∣ g.1 1 0 * A.val 1 1 := ⟨g.1 1 1 * A.val 0 1, by linarith⟩
      have hcopA11 : IsCoprime (N : ℤ) (A.val 1 1) :=
        (show IsCoprime (N : ℤ) (A.val 0 0 * A.val 1 1) by
          rw [hAdet]; exact hcopZ).of_mul_right_right
      exact hcopA11.dvd_of_dvd_mul_right h1
    obtain ⟨r, hr⟩ := hNg10
    let h : SL(2, ℤ) := ⟨!![g.1 0 0, r; g.1 0 1 * (N : ℤ), g.1 1 1], by
      rw [Matrix.det_fin_two]
      have hd := g.prop; rw [Matrix.det_fin_two] at hd
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hd + g.1 0 1 * hr⟩
    have hh_mem : h ∈ Gamma0 N := mem_Gamma0_iff_dvd.mpr ⟨g.1 0 1, by simp [h]; ring⟩
    have hAW : A.val * Wmat = Wmat * M.val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Wmat, M, hA10, mul_comm]
    have hhWg : h.1 * Wmat * g.1 = Wmat := by
      have hd := g.prop; rw [Matrix.det_fin_two] at hd
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h, Wmat]
      · linear_combination -g.1 0 0 * hr
      · linear_combination -hd - g.1 0 1 * hr
      · linear_combination (N : ℤ) * hd
      · ring
    refine ⟨B, h, hB, hh_mem, ?_⟩
    calc A.val * Wmat = Wmat * M.val := hAW
      _ = (h.1 * Wmat * g.1) * M.val := by rw [hhWg]
      _ = h.1 * (Wmat * (g.1 * M.val)) := by simp [Matrix.mul_assoc]
      _ = h.1 * (Wmat * B.val) := rfl
  let BOf : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) → FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) := fun A ↦
    if hA : A ∈ primitiveReps (ℓ : ℤ) then (hex A hA).choose else A
  let hOf : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) → SL(2, ℤ) := fun A ↦
    if hA : A ∈ primitiveReps (ℓ : ℤ) then (hex A hA).choose_spec.choose else 1
  have hB_mem : ∀ A ∈ primitiveReps (ℓ : ℤ), BOf A ∈ primitiveReps (ℓ : ℤ) := fun A hA ↦ by
    simp only [BOf, hA, ↓reduceDIte]; exact (hex A hA).choose_spec.choose_spec.1
  have hh_mem : ∀ A ∈ primitiveReps (ℓ : ℤ), hOf A ∈ Gamma0 N := fun A hA ↦ by
    simp only [hOf, hA, ↓reduceDIte]; exact (hex A hA).choose_spec.choose_spec.2.1
  have hmatW : ∀ A ∈ primitiveReps (ℓ : ℤ),
      A.val * Wmat = (hOf A).1 * (Wmat * (BOf A).val) := fun A hA ↦ by
    simp only [BOf, hOf, hA, ↓reduceDIte]; exact (hex A hA).choose_spec.choose_spec.2.2
  have hGLW : ∀ A ∈ primitiveReps (ℓ : ℤ),
      toGLReal hn A * WGL = mapGL ℝ (hOf A) * (WGL * toGLReal hn (BOf A)) := fun A hA ↦ by
    apply Units.ext; ext i j
    have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ (X i j : ℝ)) (hmatW A hA)
    have hW_entry : ∀ a b : Fin 2, ((Wmat a b : ℤ) : ℝ) = (WGL : Matrix (Fin 2) (Fin 2) ℝ) a b := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [Wmat, WGL]
    have hmap : ∀ (M : SL(2, ℤ)) (a b : Fin 2),
        ((mapGL ℝ M : Matrix (Fin 2) (Fin 2) ℝ) a b) = (M.1 a b : ℝ) := fun _ _ _ ↦ rfl
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      FixedDetMatrices.toGLReal_apply, hmap, ← hW_entry]
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] using hij
  -- `BOf` is injective on `primitiveReps ℓ`, hence a bijection onto `primitiveReps ℓ`
  have hB_inj : Set.InjOn BOf (primitiveReps (ℓ : ℤ) : Set _) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    have h1 := hGLW A₁ hA₁
    have h2 := hGLW A₂ hA₂
    rw [hEq] at h1
    let u : SL(2, ℤ) := hOf A₁ * (hOf A₂)⁻¹
    have hGL_u : toGLReal hn A₁ * WGL = (mapGL ℝ u * toGLReal hn A₂) * WGL := by
      have hmid : WGL * toGLReal hn (BOf A₂) = (mapGL ℝ (hOf A₂))⁻¹ * (toGLReal hn A₂ * WGL) := by
        rw [h2, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [h1, hmid, ← mul_assoc, ← mul_assoc, ← map_inv, ← map_mul]
    have hGL_eq : toGLReal hn A₁ = toGLReal hn (u • A₂) := by
      rw [toGLReal_smul hn u A₂]
      exact mul_right_cancel hGL_u
    have hA_eq : A₁ = u • A₂ := by
      apply Subtype.ext; ext i j
      have hR := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) i j) hGL_eq
      simp only [FixedDetMatrices.toGLReal_apply] at hR
      exact_mod_cast hR
    exact (FixedDetMatrices.eq_of_smul_eq_of_mem_reps
      (FixedDetMatrices.mem_primitiveReps.mp hA₂).1
      (FixedDetMatrices.mem_primitiveReps.mp hA₁).1 hA_eq.symm).symm
  have hB_img : (primitiveReps (ℓ : ℤ)).image BOf = primitiveReps (ℓ : ℤ) :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hB_mem)
      (Finset.card_image_of_injOn hB_inj).ge
  have hsmul_eq : ∀ A ∈ primitiveReps (ℓ : ℤ),
      toGLReal hn A • fricke N τ = hOf A • fricke N (toGLReal hn (BOf A) • τ) := fun A hA ↦ by
    rw [hWGL_smul, hWGL_smul]
    change toGLReal hn A • (WGL • τ) = mapGL ℝ (hOf A) • (WGL • (toGLReal hn (BOf A) • τ))
    rw [← mul_smul, ← mul_smul, ← mul_smul, hGLW A hA, mul_assoc]
  have hden_W : ∀ A ∈ primitiveReps (ℓ : ℤ),
      (((BOf A).val 1 1 : ℤ) : ℂ) *
        (denom (hOf A) (fricke N (toGLReal hn (BOf A) • τ)) * ((toGLReal hn (BOf A) • τ : ℍ) : ℂ)) =
        ((A.val 1 1 : ℤ) : ℂ) * (τ : ℂ) := fun A hA ↦ by
    obtain ⟨hA10, -, -, -⟩ := reps_entries_of_mem_primitiveReps hA
    obtain ⟨hB10, -, hB11, -⟩ := reps_entries_of_mem_primitiveReps (hB_mem A hA)
    have hBdetpos : 0 < ((toGLReal hn (BOf A)).det : ℝ) := by rw [det_toGLReal]; exact_mod_cast hℓ.pos
    have hBsmul : ((toGLReal hn (BOf A) • τ : ℍ) : ℂ) =
        ((((BOf A).val 0 0 : ℤ) : ℂ) * (τ : ℂ) + (((BOf A).val 0 1 : ℤ) : ℂ)) /
          (((BOf A).val 1 1 : ℤ) : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hBdetpos]
      have h00 : ((toGLReal hn (BOf A) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) = ((BOf A).val 0 0 : ℝ) :=
        FixedDetMatrices.toGLReal_apply hn (BOf A) 0 0
      have h01 : ((toGLReal hn (BOf A) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) = ((BOf A).val 0 1 : ℝ) :=
        FixedDetMatrices.toGLReal_apply hn (BOf A) 0 1
      have h10' : ((toGLReal hn (BOf A) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 0 := by
        rw [FixedDetMatrices.toGLReal_apply, hB10, Int.cast_zero]
      have h11' : ((toGLReal hn (BOf A) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = ((BOf A).val 1 1 : ℝ) :=
        FixedDetMatrices.toGLReal_apply hn (BOf A) 1 1
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, h00, h01, h10', h11',
        Complex.ofReal_intCast, Complex.ofReal_zero, zero_mul, zero_add]
    have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ (X 1 0 : ℂ)) (hmatW A hA)
    have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ (X 1 1 : ℂ)) (hmatW A hA)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Wmat, hA10, hB10, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, mul_zero, zero_add, add_zero, neg_mul, one_mul,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast] at h10 h11
    have hB11ne : (((BOf A).val 1 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hBne : ((toGLReal hn (BOf A) • τ : ℍ) : ℂ) ≠ 0 := (toGLReal hn (BOf A) • τ).ne_zero
    rw [ModularGroup.denom_apply, coe_fricke]
    have hkey : (N : ℂ) * ((((BOf A).val 1 1 : ℤ) : ℂ) *
        ((((hOf A).1 1 0 : ℂ) * (-1 / ((N : ℂ) * ((toGLReal hn (BOf A) • τ : ℍ) : ℂ))) +
          ((hOf A).1 1 1 : ℂ)) * ((toGLReal hn (BOf A) • τ : ℍ) : ℂ))) =
        (N : ℂ) * (((A.val 1 1 : ℤ) : ℂ) * (τ : ℂ)) := by
      have hsim : (N : ℂ) * ((((hOf A).1 1 0 : ℂ) *
          (-1 / ((N : ℂ) * ((toGLReal hn (BOf A) • τ : ℍ) : ℂ))) +
          ((hOf A).1 1 1 : ℂ)) * ((toGLReal hn (BOf A) • τ : ℍ) : ℂ)) =
          -((hOf A).1 1 0 : ℂ) +
            ((hOf A).1 1 1 : ℂ) * (N : ℂ) * ((toGLReal hn (BOf A) • τ : ℍ) : ℂ) := by
        field_simp [hN0, hBne]
      rw [mul_left_comm (N : ℂ) (((BOf A).val 1 1 : ℤ) : ℂ), hsim, hBsmul]
      field_simp [hB11ne]
      linear_combination -(τ : ℂ) * h10 - h11
    exact mul_left_cancel₀ hN0 hkey
  have hprod_den : (∏ A ∈ primitiveReps (ℓ : ℤ),
      (denom (hOf A) (fricke N (toGLReal hn (BOf A) • τ)) * ((toGLReal hn (BOf A) • τ : ℍ) : ℂ))) =
      (τ : ℂ) ^ (ℓ + 1) := by
    have hmul_eq : (∏ A ∈ primitiveReps (ℓ : ℤ), (((BOf A).val 1 1 : ℤ) : ℂ)) *
        (∏ A ∈ primitiveReps (ℓ : ℤ),
          (denom (hOf A) (fricke N (toGLReal hn (BOf A) • τ)) *
            ((toGLReal hn (BOf A) • τ : ℍ) : ℂ))) =
        (∏ A ∈ primitiveReps (ℓ : ℤ), ((A.val 1 1 : ℤ) : ℂ)) * (τ : ℂ) ^ (ℓ + 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_congr rfl fun A hA ↦ (hden_W A hA).symm,
        Finset.prod_mul_distrib, Finset.prod_const, card_primitiveReps hℓ]
    have hbij : (∏ A ∈ primitiveReps (ℓ : ℤ), (((BOf A).val 1 1 : ℤ) : ℂ)) =
        ∏ A ∈ primitiveReps (ℓ : ℤ), ((A.val 1 1 : ℤ) : ℂ) := by
      have himg := Finset.prod_image (f := fun B : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦
        ((B.val 1 1 : ℤ) : ℂ)) (g := BOf) (s := primitiveReps (ℓ : ℤ))
        (fun a ha b hb h ↦ hB_inj ha hb h)
      rw [hB_img] at himg
      exact himg.symm
    have hne : (∏ A ∈ primitiveReps (ℓ : ℤ), ((A.val 1 1 : ℤ) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun A hA ↦
        Int.cast_ne_zero.mpr (by linarith [(reps_entries_of_mem_primitiveReps hA).2.2.1])
    rw [hbij] at hmul_eq
    exact mul_left_cancel₀ hne hmul_eq
  have hprod_F' : (∏ A ∈ primitiveReps (ℓ : ℤ), F' (toGLReal hn (BOf A) • τ)) =
      heckeProdPrimeFun ℓ F' τ := by
    have himg := Finset.prod_image (f := fun B : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦
      F' (toGLReal hn B • τ)) (g := BOf) (s := primitiveReps (ℓ : ℤ))
      (fun a ha b hb h ↦ hB_inj ha hb h)
    rw [hB_img] at himg
    exact himg.symm
  rw [heckeProdPrimeMF_apply, heckeProdPrimeMF_apply, heckeProdPrimeFun]
  have hstep : ∀ A ∈ primitiveReps (ℓ : ℤ),
      F (toGLReal hn A • fricke N τ) =
        (denom (hOf A) (fricke N (toGLReal hn (BOf A) • τ)) *
          ((toGLReal hn (BOf A) • τ : ℍ) : ℂ)) ^ k * F' (toGLReal hn (BOf A) • τ) := fun A hA ↦ by
    rw [hsmul_eq A hA, apply_smul_mf' F (hh_mem A hA), hfr, mul_zpow, mul_assoc]
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, hprod_F']
  congr 1
  have hzpow : ∀ (s : Finset (FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ))) (g : _ → ℂ),
      (∏ A ∈ s, g A ^ k) = (∏ A ∈ s, g A) ^ k := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_zpow]
  rw [hzpow, hprod_den, ← _root_.zpow_natCast, ← _root_.zpow_mul]

/-- **`FrickeDualMF.heckeProdPrime`**: lifts any `F : FrickeDualMF N k` to
`FrickeDualMF N ((ℓ + 1) * k)` for every prime `ℓ` coprime to `N`. -/
def FrickeDualMF.heckeProdPrime {N ℓ k : ℕ} [NeZero N] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime N ℓ) (F : FrickeDualMF N k) (FZ FZ' : ℤ⟦X⟧)
    (hFZ : PowerSeries.map (Int.castRingHom ℂ) FZ = qExpansion 1 F.form)
    (hFZ' : PowerSeries.map (Int.castRingHom ℂ) FZ' = qExpansion 1 F.dual) :
    FrickeDualMF N ((ℓ + 1) * k) :=
  FrickeDualMF.ofIntQExp
    (ModularForm.mcast (by push_cast; rfl) (heckeProdPrimeMF hℓ hcop F.form))
    (ModularForm.mcast (by push_cast; rfl) (heckeProdPrimeMF hℓ hcop F.dual))
    (heckeProdPrimeZ ℓ FZ) (heckeProdPrimeZ ℓ FZ')
    (map_heckeProdPrimeZ hℓ hcop F.form FZ hFZ)
    (map_heckeProdPrimeZ hℓ hcop F.dual FZ' hFZ')
    (fun τ ↦ by
      have hfr := heckeProdPrimeMF_fricke hℓ hcop F.form F.dual
        (fun w ↦ by simpa only [zpow_natCast] using F.fricke_eq w) τ
      change heckeProdPrimeMF hℓ hcop F.form (fricke N τ) =
        (τ : ℂ) ^ ((ℓ + 1) * k) * heckeProdPrimeMF hℓ hcop F.dual τ
      simpa only [← Nat.cast_mul, zpow_natCast] using hfr)

@[simp] theorem FrickeDualMF.heckeProdPrime_form_apply {N ℓ k : ℕ} [NeZero N] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime N ℓ) (F : FrickeDualMF N k) (FZ FZ' : ℤ⟦X⟧)
    (hFZ hFZ') (τ : ℍ) :
    (FrickeDualMF.heckeProdPrime hℓ hcop F FZ FZ' hFZ hFZ').form τ =
      heckeProdPrimeFun ℓ F.form τ := rfl

/-! ## 4. Universal `Δ`-product identity `heckeProdPrime_discriminant` and `prod_primitiveReps_prime_etaSymSq` -/

private theorem coeff_pow_of_coeff_zero_one {A : ℤ⟦X⟧} (h0 : A.coeff 0 = 0) (h1 : A.coeff 1 = 1) :
    ∀ (k m : ℕ), m ≤ k → (A ^ k).coeff m = if m = k then 1 else 0
  | 0, m, hm => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; simp
  | k + 1, m, hm => by
      rw [pow_succ', PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * (A ^ k).coeff j)]
      by_cases hmk : m = k + 1
      · subst hmk
        rw [Finset.sum_eq_single 1]
        · simp [h1, coeff_pow_of_coeff_zero_one h0 h1 k k le_rfl]
        · intro i hi hi1
          have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rcases i with _ | _ | i'
          · simp [h0]
          · exact absurd rfl hi1
          · have hlt : k + 1 - (i' + 2) < k := by omega
            rw [coeff_pow_of_coeff_zero_one h0 h1 k (k + 1 - (i' + 2)) hlt.le,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases i with _ | i'
        · simp [h0]
        · have hlt : m - (i' + 1) < k := by omega
          rw [coeff_pow_of_coeff_zero_one h0 h1 k (m - (i' + 1)) hlt.le,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), mul_zero]

private theorem coeff_finset_prod_zero {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧) :
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih]

private theorem coeff_finset_prod_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ⟦X⟧)
    {a : ι} (ha : a ∈ s) (h0 : (f a).coeff 0 = 0) :
    (∏ i ∈ s, f i).coeff 1 = (f a).coeff 1 * ∏ i ∈ s.erase a, (f i).coeff 0 := by
  rw [← Finset.mul_prod_erase s f ha, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (f a).coeff i * (∏ x ∈ s.erase a, f x).coeff j)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    h0, zero_mul, coeff_finset_prod_zero]

/-- For ANY `A ∈ ℤ⟦X⟧` with `A.coeff 0 = 0` and `A.coeff 1 = 1` and ANY prime `ℓ`,
`(twistedCirculant ℓ A).det` has `coeff 0 = 0` and `coeff 1 = (-1) ^ (ℓ - 1)`. -/
private theorem coeff_det_twistedCirculant_zero_one {ℓ : ℕ} (hℓ : ℓ.Prime) {A : ℤ⟦X⟧}
    (h0 : A.coeff 0 = 0) (h1 : A.coeff 1 = 1) :
    (twistedCirculant ℓ A).det.coeff 0 = 0 ∧
      (twistedCirculant ℓ A).det.coeff 1 = (-1 : ℤ) ^ (ℓ - 1) := by
  have hM0 : ∀ i j : Fin ℓ, j.val ≤ i.val → (twistedCirculant ℓ A i j).coeff 0 = 0 := fun i j hij ↦ by
    simp only [twistedCirculant]
    split_ifs with h
    · have heq : j.val - i.val = 0 := by omega
      simp [heq, h0]
    · simp [PowerSeries.coeff_zero_X_mul]
  have hdet0 : (twistedCirculant ℓ A).det.coeff 0 = 0 := by
    rw [Matrix.det_apply, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Units.smul_def, map_zsmul, coeff_finset_prod_zero,
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hℓ.pos⟩ : Fin ℓ))
        (hM0 _ _ (Nat.zero_le _)), smul_zero]
  let σ₀ : Equiv.Perm (Fin ℓ) := (finRotate ℓ)⁻¹
  have hσ₀_zero : (σ₀ ⟨0, hℓ.pos⟩).val = ℓ - 1 := by
    rcases ℓ with _ | m
    · exact absurd hℓ.pos (by omega)
    · have hlast : finRotate (m + 1) ⟨m, Nat.lt_succ_self m⟩ = ⟨0, Nat.zero_lt_succ m⟩ :=
        finRotate_last'
      have hEq : σ₀ ⟨0, Nat.zero_lt_succ m⟩ = ⟨m, Nat.lt_succ_self m⟩ := by
        simpa [σ₀] using (congrArg σ₀ hlast).symm
      exact congrArg Fin.val hEq
  have hσ₀_pos : ∀ i : Fin ℓ, 0 < i.val → (σ₀ i).val = i.val - 1 := fun i hi ↦ by
    rcases ℓ with _ | m
    · exact absurd hℓ.pos (by omega)
    · have hlt : i.val - 1 < m := by omega
      have hrot : finRotate (m + 1) ⟨i.val - 1, by omega⟩ = i := by
        have h := finRotate_of_lt (n := m) hlt
        convert h using 1
        ext; dsimp; omega
      have hEq : σ₀ i = ⟨i.val - 1, by omega⟩ := by
        simpa [σ₀] using (congrArg σ₀ hrot).symm
      exact congrArg Fin.val hEq
  have hdet1 : (twistedCirculant ℓ A).det.coeff 1 = (-1 : ℤ) ^ (ℓ - 1) := by
    rw [Matrix.det_apply, map_sum, Finset.sum_eq_single σ₀]
    · -- Leading term `σ = σ₀`
      have hsign : ((Equiv.Perm.sign σ₀ : ℤˣ) : ℤ) = (-1 : ℤ) ^ (ℓ - 1) := by
        have hs : Equiv.Perm.sign σ₀ = (-1 : ℤˣ) ^ (ℓ - 1) := by
          simp only [σ₀, map_inv, sign_finRotate]
          rw [← inv_pow, inv_neg_one]
        rw [hs, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      rw [Units.smul_def, map_zsmul, zsmul_eq_mul]
      have h0_zero : (twistedCirculant ℓ A (σ₀ ⟨0, hℓ.pos⟩) ⟨0, hℓ.pos⟩).coeff 0 = 0 :=
        hM0 _ _ (Nat.zero_le _)
      let f₀ : Fin ℓ → ℤ⟦X⟧ := fun i ↦ twistedCirculant ℓ A (σ₀ i) i
      change ((Equiv.Perm.sign σ₀ : ℤˣ) : ℤ) * (∏ i : Fin ℓ, f₀ i).coeff 1 = (-1 : ℤ) ^ (ℓ - 1)
      rw [hsign, coeff_finset_prod_one Finset.univ f₀ (Finset.mem_univ (⟨0, hℓ.pos⟩ : Fin ℓ)) h0_zero]
      have h0_one : (f₀ ⟨0, hℓ.pos⟩).coeff 1 = 1 := by
        have hnot : ¬ (σ₀ ⟨0, hℓ.pos⟩).val ≤ 0 := by rw [hσ₀_zero]; have := hℓ.two_le; omega
        have hidx : ℓ + 0 - (σ₀ ⟨0, hℓ.pos⟩).val = 1 := by rw [hσ₀_zero]; have := hℓ.two_le; omega
        simp only [f₀, twistedCirculant, hnot, ↓reduceDIte, PowerSeries.coeff_succ_X_mul,
          coeff_slicePart, mul_zero, zero_add, hidx, h1]
      rw [h0_one, one_mul]
      convert mul_one ((-1 : ℤ) ^ (ℓ - 1)) using 2
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi0 : 0 < i.val := by
        have hne : i ≠ ⟨0, hℓ.pos⟩ := Finset.ne_of_mem_erase hi
        have : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        omega
      have hle : (σ₀ i).val ≤ i.val := by rw [hσ₀_pos i hi0]; omega
      have hdiff : i.val - (σ₀ i).val = 1 := by rw [hσ₀_pos i hi0]; omega
      simp only [f₀, twistedCirculant, hle, ↓reduceDIte, coeff_slicePart, mul_zero, zero_add,
        hdiff, h1]
    · -- Every `σ ≠ σ₀` contributes `0` at `X¹` because it has a second index `j ≠ 0` with `j ≤ σ j`
      intro σ _ hσne
      rw [Units.smul_def, map_zsmul]
      suffices hprod1 : (∏ i : Fin ℓ, twistedCirculant ℓ A (σ i) i).coeff 1 = 0 by
        rw [hprod1, smul_zero]
      have hex_j : ∃ j : Fin ℓ, j ≠ ⟨0, hℓ.pos⟩ ∧ j.val ≤ (σ j).val := by
        by_contra hall
        push Not at hall
        -- Strong induction shows `(σ ⟨k, _⟩).val = k - 1` for every `0 < k < ℓ`
        have hval : ∀ k : ℕ, ∀ hk : k < ℓ, 0 < k → (σ ⟨k, hk⟩).val = k - 1 := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro hk hk0
            have hlt : (σ ⟨k, hk⟩).val < k :=
              hall ⟨k, hk⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            by_contra hne
            have hlt2 : (σ ⟨k, hk⟩).val < k - 1 := by omega
            have hpos' : 0 < (σ ⟨k, hk⟩).val + 1 := Nat.succ_pos _
            have hlt_k : (σ ⟨k, hk⟩).val + 1 < k := by omega
            have heq := ih ((σ ⟨k, hk⟩).val + 1) hlt_k (by omega) hpos'
            have hfin : σ ⟨k, hk⟩ = σ ⟨(σ ⟨k, hk⟩).val + 1, by omega⟩ := by
              ext; simp [heq]
            have hinj := σ.injective hfin
            have hval_eq := congrArg Fin.val hinj
            dsimp at hval_eq
            omega
        apply hσne
        ext i
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, hℓ.pos⟩ := Fin.ext hi0
          rw [hi_eq, hσ₀_zero]
          by_contra hne
          have hlt0 := (σ ⟨0, hℓ.pos⟩).isLt
          have hlt : (σ ⟨0, hℓ.pos⟩).val < ℓ - 1 := by omega
          have heq := hval ((σ ⟨0, hℓ.pos⟩).val + 1) (by omega) (Nat.succ_pos _)
          have hfin : σ ⟨0, hℓ.pos⟩ = σ ⟨(σ ⟨0, hℓ.pos⟩).val + 1, by omega⟩ := by
            ext; simp [heq]
          have hval_eq := congrArg Fin.val (σ.injective hfin)
          dsimp at hval_eq
          omega
        · rw [hσ₀_pos i (by omega)]
          exact hval i.val i.isLt (by omega)
      obtain ⟨j, hj0, hjle⟩ := hex_j
      let fσ : Fin ℓ → ℤ⟦X⟧ := fun i ↦ twistedCirculant ℓ A (σ i) i
      change (∏ i : Fin ℓ, fσ i).coeff 1 = 0
      rw [coeff_finset_prod_one Finset.univ fσ
        (Finset.mem_univ (⟨0, hℓ.pos⟩ : Fin ℓ)) (hM0 _ _ (Nat.zero_le _)),
        Finset.prod_eq_zero (f := fun i ↦ (fσ i).coeff 0)
          (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) (hM0 _ _ hjle),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  exact ⟨hdet0, hdet1⟩

private theorem deltaZ_coeff_zero_one : deltaZ.coeff 0 = 0 ∧ deltaZ.coeff 1 = 1 := by
  have hpent6 : AgreeTo 6 (PowerSeries.pentagonalSeries ℤ) (zT [1, -1, -1, 0, 0, 1, 0]) := by
    intro m hm
    rw [agreeZ_pent46 m (by omega)]
    have h : ∀ j ≤ 6, zT pent46 j = zT [1, -1, -1, 0, 0, 1, 0] j := by decide
    exact h m hm
  have hcertP := cert_of_agree_zT_pure (10 ^ 16) hpent6 (by decide)
  have hcertD := cert_deltaZ_pure hcertP
  let targetS : ℤ⟦X⟧ := PowerSeries.mk (zT [0, 1, -24, 252, -1472, 4830, -6048])
  have hcertTarget := cert_of_agree_zT_pure (10 ^ 16) (N := 6)
    (A := targetS) (l := [0, 1, -24, 252, -1472, 4830, -6048])
    (fun m _ ↦ PowerSeries.coeff_mk m _) (by decide)
  have hdiff := hcertD.sub hcertTarget
  have hdel : ∀ k ≤ 6, deltaZ.coeff k = ([0, 1, -24, 252, -1472, 4830, -6048] : List ℤ).getD k 0 := by
    intro k hk
    have h0 := hdiff.coeff_eq_zero (by decide) (by decide) k hk
    rw [map_sub, sub_eq_zero] at h0
    simpa [targetS, zT] using h0
  exact ⟨hdel 0 (by norm_num), hdel 1 (by norm_num)⟩

/-- **Universal `T_ℓ`-product of Ramanujan's `Δ` for every odd prime `ℓ`**:
`∏_{A ∈ primitiveReps ℓ} Δ(A • τ) = Δ(τ)^{ℓ + 1}` on all of `ℍ`. -/
theorem heckeProdPrime_discriminant {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (τ : ℍ) :
    heckeProdPrimeFun ℓ (fun w ↦ ModularForm.discriminant w) τ =
      ModularForm.discriminant τ ^ (ℓ + 1) := by
  let lhs : ModularForm (Γ0N 1) (((ℓ + 1 : ℕ) : ℤ) * 12) :=
    heckeProdPrimeMF hℓ (Nat.coprime_one_left ℓ) (deltaFormN 1)
  let rhs : ModularForm (Γ0N 1) (((ℓ + 1 : ℕ) : ℤ) * 12) :=
    mfPowN (deltaFormN 1) (ℓ + 1)
  have hlhs_q : PowerSeries.map (Int.castRingHom ℂ) (heckeProdPrimeZ ℓ deltaZ) =
      qExpansion 1 lhs :=
    map_heckeProdPrimeZ hℓ (Nat.coprime_one_left ℓ) (deltaFormN 1) deltaZ (map_deltaZ 1)
  have hrhs_q : PowerSeries.map (Int.castRingHom ℂ) (deltaZ ^ (ℓ + 1)) =
      qExpansion 1 rhs := by
    change PowerSeries.map (Int.castRingHom ℂ) (deltaZ ^ (ℓ + 1)) =
      qExpansion 1 (mfPowN (deltaFormN 1) (ℓ + 1))
    rw [qExpansion_mfPowN, map_pow, map_deltaZ 1]
  have hsturm : lhs = rhs := by
    have hidx1 : (Gamma0 1).index = 1 := by
      have htop : (Gamma0 1 : Subgroup SL(2, ℤ)) = ⊤ := by ext γ; simp
      rw [htop, Subgroup.index_top]
    have hw1 : (Γ0N 1).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 1
    refine ModularForm.eq_of_sturm_bound lhs rhs fun n hn ↦ ?_
    rw [Subgroup.card_quotient_mapGL_eq_index, hidx1] at hn
    have hn_le : n ≤ ℓ + 1 := by
      have hmul : (((ℓ + 1 : ℕ) : ℤ) * 12) = ((12 * (ℓ + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [hmul] at hn
      have hnat : (12 * (ℓ + 1) : ℤ).toNat = 12 * (ℓ + 1) := by omega
      omega
    rw [hw1, ← hlhs_q, ← hrhs_q, PowerSeries.coeff_map, PowerSeries.coeff_map]
    congr 1
    obtain ⟨hdel0, hdel1⟩ := deltaZ_coeff_zero_one
    obtain ⟨hdet0, hdet1⟩ := coeff_det_twistedCirculant_zero_one hℓ hdel0 hdel1
    have hodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
    have hsign1 : (-1 : ℤ) ^ (ℓ - 1) = 1 := by
      obtain ⟨r, hr⟩ := hodd
      rw [show ℓ - 1 = 2 * r by omega, pow_mul]; norm_num
    rw [hsign1] at hdet1
    rw [coeff_pow_of_coeff_zero_one hdel0 hdel1 (ℓ + 1) n hn_le, heckeProdPrimeZ,
      PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (PowerSeries.expand ℓ hℓ.ne_zero deltaZ).coeff i *
          (twistedCirculant ℓ deltaZ).det.coeff j)]
    have hex_lt : ∀ i < ℓ, (PowerSeries.expand ℓ hℓ.ne_zero deltaZ).coeff i = 0 := fun i hi ↦ by
      rcases i with _ | i'
      · rw [PowerSeries.coeff_expand]; simp [hdel0]
      · have hndvd : ¬ ℓ ∣ (i' + 1) := fun h ↦ by have := Nat.le_of_dvd (Nat.succ_pos i') h; omega
        exact PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd
    have hex_eq : (PowerSeries.expand ℓ hℓ.ne_zero deltaZ).coeff ℓ = 1 := by
      have h := PowerSeries.coeff_expand_mul ℓ hℓ.ne_zero deltaZ 1
      simpa [hdel1] using h
    have hex_succ : (PowerSeries.expand ℓ hℓ.ne_zero deltaZ).coeff (ℓ + 1) = 0 := by
      have hndvd : ¬ ℓ ∣ (ℓ + 1) := by
        intro h
        have h1 : ℓ ∣ 1 := (Nat.dvd_add_right (dvd_refl ℓ)).mp h
        exact hℓ.ne_one (Nat.eq_one_of_dvd_one h1)
      exact PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd
    by_cases hn_eq : n = ℓ + 1
    · subst hn_eq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single ℓ]
      · simp [hex_eq, hdet1]
      · intro i hi hiℓ
        have hi_le : i ≤ ℓ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hlt : i < ℓ
        · rw [hex_lt i hlt, zero_mul]
        · have hi_succ : i = ℓ + 1 := by omega
          rw [hi_succ, hex_succ, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_eq)]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hlt : i < ℓ
      · rw [hex_lt i hlt, zero_mul]
      · have hiℓ : i = ℓ := by omega
        have hnℓ : n = ℓ := by omega
        rw [hiℓ, hnℓ, Nat.sub_self, hdet0, mul_zero]
  have hτ := congrArg (fun M : ModularForm (Γ0N 1) (((ℓ + 1 : ℕ) : ℤ) * 12) ↦ M τ) hsturm
  have hfun : (⇑(deltaFormN 1) : ℍ → ℂ) = fun w ↦ ModularForm.discriminant w :=
    funext (deltaFormN_apply 1)
  dsimp only [lhs, rhs] at hτ
  rw [heckeProdPrimeMF_apply, mfPowN_apply, hfun] at hτ
  exact hτ

/-- **Universal weight-12 `T_ℓ`-product identity for `Δ(τ) · Δ(Nτ)` (`E₀²`)**:
for any odd prime `ℓ` with `Nat.Coprime N ℓ`,
`∏_{A ∈ primitiveReps ℓ} (Δ(A • τ) · Δ(N (A • τ))) = (Δ(τ) · Δ(N τ))^{ℓ + 1}`. -/
theorem prod_primitiveReps_prime_etaSymSq {N ℓ : ℕ} [NeZero N] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hcop : Nat.Coprime N ℓ) (τ : ℍ) :
    ∏ A ∈ primitiveReps (ℓ : ℤ),
      (deltaFormN N (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) *
       deltaNFormN N (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ)) =
      (deltaFormN N τ * deltaNFormN N τ) ^ (ℓ + 1) := by
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ A ∈ primitiveReps (ℓ : ℤ),
      deltaFormN N (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ)) =
      ModularForm.discriminant τ ^ (ℓ + 1) :=
    heckeProdPrime_discriminant hℓ hℓ2 τ
  have hT_inv : ∀ (m : ℤ) (w : ℍ),
      ModularForm.discriminant ((ModularGroup.T ^ m) • w) = ModularForm.discriminant w := fun m w ↦ by
    have h := congrFun (CuspForm.discriminant.slash_action_eq'
      (mapGL ℝ (ModularGroup.T ^ m)) ⟨ModularGroup.T ^ m, rfl⟩) w
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at h
    have hden : denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ))
        (ModularGroup.T ^ m))) w = 1 := by
      rw [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]; simp
    rw [hden] at h
    simpa using h
  have h2 : (∏ A ∈ primitiveReps (ℓ : ℤ),
      deltaNFormN N (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ)) =
      ModularForm.discriminant (scaleGL N • τ) ^ (ℓ + 1) := by
    change heckeProdPrimeFun ℓ (fun w ↦ deltaNFormN N w) τ = _
    rw [heckeProdPrimeFun_eq_mul_prod_tauShift hℓ, ← heckeProdPrime_discriminant hℓ hℓ2 (scaleGL N • τ),
      heckeProdPrimeFun_eq_mul_prod_tauShift hℓ]
    have hsc : scaleGL N • (scaleGL ℓ • τ) = scaleGL ℓ • (scaleGL N • τ) := by
      apply UpperHalfPlane.ext; simp [coe_scaleGL_smul]; ring
    have hmul_bij : Function.Bijective (fun r : Fin ℓ ↦ (⟨(N * r.val) % ℓ, Nat.mod_lt _ hℓ.pos⟩ : Fin ℓ)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro r₁ r₂ hEq
      have hmod : (N * r₁.val) % ℓ = (N * r₂.val) % ℓ := congrArg Fin.val hEq
      have hcongr : N * r₁.val ≡ N * r₂.val [MOD ℓ] := hmod
      have hcancel : r₁.val ≡ r₂.val [MOD ℓ] := Nat.ModEq.cancel_left_of_coprime hcop.symm hcongr
      exact Fin.ext (by
        rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hcancel
        exact hcancel)
    let mulEquiv : Fin ℓ ≃ Fin ℓ := Equiv.ofBijective _ hmul_bij
    rw [deltaNFormN_apply, hsc]
    have hprod_eq : (∏ r : Fin ℓ, deltaNFormN N (tauShift ℓ r τ)) =
        ∏ r : Fin ℓ, ModularForm.discriminant (tauShift ℓ r (scaleGL N • τ)) := by
      refine Fintype.prod_equiv mulEquiv _ _ fun r ↦ ?_
      rw [deltaNFormN_apply]
      have hshift : scaleGL N • tauShift ℓ r τ =
          (ModularGroup.T ^ (((N * r.val) / ℓ : ℕ) : ℤ)) • tauShift ℓ (mulEquiv r) (scaleGL N • τ) := by
        apply UpperHalfPlane.ext
        rw [coe_scaleGL_smul, coe_tauShift, UpperHalfPlane.modular_T_zpow_smul,
          UpperHalfPlane.coe_vadd, coe_tauShift, coe_scaleGL_smul]
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hdiv : ((N * r.val : ℕ) : ℂ) =
            (ℓ : ℂ) * (((N * r.val) / ℓ : ℕ) : ℂ) + (((N * r.val) % ℓ : ℕ) : ℂ) := by
          exact_mod_cast (Nat.div_add_mod (N * r.val) ℓ).symm
        simp only [mulEquiv, Equiv.ofBijective_apply, Int.cast_natCast]
        field_simp [hℓC]
        push_cast at hdiv ⊢
        linear_combination hdiv
      rw [hshift, hT_inv]
    rw [hprod_eq]
  rw [h1, h2, deltaFormN_apply, deltaNFormN_apply, mul_pow]

/-! ## 5. Universal Weight-2 `HeckeBezout ℓ` constructor for every odd prime `ℓ ∤ N` -/

private def wt2PrimeAlpha {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (m kU : ℕ)
    (F : FrickeDualMF N 2) (U : FrickeDualMF N kU) (τ : ℍ) : ℂ :=
  U.form τ * F.form τ / etaSymFormN N hN2 τ ^ m

private def wt2PrimeBeta {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (m kFT kV : ℕ)
    (FT : FrickeDualMF N kFT) (V : FrickeDualMF N kV) (τ : ℍ) : ℂ :=
  V.form τ * FT.form τ / etaSymFormN N hN2 τ ^ m

private theorem wt2PrimeAlpha_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (m kU : ℕ) (hwtU : kU + 2 = 12 * m) (F : FrickeDualMF N 2) (U : FrickeDualMF N kU) :
    IsGamma0Fn N ℚ (wt2PrimeAlpha hN2 m kU F U) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn U F (FrickeDualMF.etaSym N hN2) 1 m
    (by omega) (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ U.form τ * F.form τ ^ 1 / (FrickeDualMF.etaSym N hN2).form τ ^ m) =
      wt2PrimeAlpha hN2 m kU F U :=
    funext fun τ ↦ by simp only [pow_one, FrickeDualMF.etaSym_form, wt2PrimeAlpha]
  rwa [heq] at h

private theorem wt2PrimeBeta_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (m kFT kV : ℕ) (hwtV : kV + kFT = 12 * m) (FT : FrickeDualMF N kFT) (V : FrickeDualMF N kV) :
    IsGamma0Fn N ℚ (wt2PrimeBeta hN2 m kFT kV FT V) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn V FT (FrickeDualMF.etaSym N hN2) 1 m
    (by omega) (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ V.form τ * FT.form τ ^ 1 / (FrickeDualMF.etaSym N hN2).form τ ^ m) =
      wt2PrimeBeta hN2 m kFT kV FT V :=
    funext fun τ ↦ by simp only [pow_one, FrickeDualMF.etaSym_form, wt2PrimeBeta]
  rwa [heq] at h

private theorem isGamma0Fn_binom_sum' {N : ℕ} [NeZero N] {α β : ℍ → ℂ}
    (hα : IsGamma0Fn N ℚ α) (hβ : IsGamma0Fn N ℚ β) (m : ℕ) (f : ℕ → ℕ) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦
      ∑ k ∈ Finset.range (m + 1), ((f k : ℕ) : ℂ) * α τ ^ (m - k) * β τ ^ k) := by
  suffices ∀ s : Finset ℕ, IsGamma0Fn N ℚ (fun τ : ℍ ↦
      ∑ k ∈ s, ((f k : ℕ) : ℂ) * α τ ^ (m - k) * β τ ^ k) from this (Finset.range (m + 1))
  intro s
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun _ : ℍ ↦ (0 : ℂ)) = fun _ : ℍ ↦ ((0 : ℚ) : ℂ) := by funext _; simp
    simpa [h0] using IsGamma0Fn.const (N := N) (0 : ℚ)
  | @insert k s hk ih =>
    have heq : (fun τ : ℍ ↦ ∑ j ∈ insert k s, ((f j : ℕ) : ℂ) * α τ ^ (m - j) * β τ ^ j) =
        (fun τ ↦ (((f k : ℚ) : ℂ) * α τ ^ (m - k)) * β τ ^ k) +
          fun τ ↦ ∑ j ∈ s, ((f j : ℕ) : ℂ) * α τ ^ (m - j) * β τ ^ j := by
      funext τ; simp [Finset.sum_insert hk]
    rw [heq]
    exact (((IsGamma0Fn.const (N := N) (f k : ℚ)).mul (hα.pow (m - k))).mul (hβ.pow k)).add ih

private def wt2PrimeUFun {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (m kFT kU kV : ℕ)
    (F : FrickeDualMF N 2) (FT : FrickeDualMF N kFT) (U : FrickeDualMF N kU)
    (V : FrickeDualMF N kV) : ℍ → ℂ :=
  (fun τ ↦ U.form τ ^ 12 / etaSymFormN N hN2 τ ^ kU) *
    (fun τ ↦ ∑ k ∈ Finset.range 12,
      (((23).choose k : ℕ) : ℂ) * wt2PrimeAlpha hN2 m kU F U τ ^ (11 - k) *
        wt2PrimeBeta hN2 m kFT kV FT V τ ^ k)

private def wt2PrimeVFun {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (m kFT kU kV : ℕ)
    (F : FrickeDualMF N 2) (FT : FrickeDualMF N kFT) (U : FrickeDualMF N kU)
    (V : FrickeDualMF N kV) : ℍ → ℂ :=
  (fun τ ↦ V.form τ ^ 12 / etaSymFormN N hN2 τ ^ kV) *
    (fun τ ↦ ∑ k ∈ Finset.range 12,
      (((23).choose (k + 12) : ℕ) : ℂ) * wt2PrimeAlpha hN2 m kU F U τ ^ (11 - k) *
        wt2PrimeBeta hN2 m kFT kV FT V τ ^ k)

private theorem wt2PrimeUFun_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (m kFT kU kV : ℕ) (hwtU : kU + 2 = 12 * m) (hwtV : kV + kFT = 12 * m)
    (F : FrickeDualMF N 2) (FT : FrickeDualMF N kFT) (U : FrickeDualMF N kU)
    (V : FrickeDualMF N kV) :
    IsGamma0Fn N ℚ (wt2PrimeUFun hN2 m kFT kU kV F FT U V) := by
  have hU := FrickeDualMF.pow_div_pow_isGamma0Fn U (FrickeDualMF.etaSym N hN2) 12 kU
    (by ring) (etaSymFormN_ne_zero N hN2)
  have hP := isGamma0Fn_binom_sum' (wt2PrimeAlpha_g0 hN2 m kU hwtU F U)
    (wt2PrimeBeta_g0 hN2 m kFT kV hwtV FT V) 11 (fun k ↦ (23).choose k)
  have hM := hU.mul hP
  have heq : ((fun τ : ℍ ↦ U.form τ ^ 12 / (FrickeDualMF.etaSym N hN2).form τ ^ kU) *
      (fun τ : ℍ ↦ ∑ k ∈ Finset.range (11 + 1),
        (((23).choose k : ℕ) : ℂ) * wt2PrimeAlpha hN2 m kU F U τ ^ (11 - k) *
          wt2PrimeBeta hN2 m kFT kV FT V τ ^ k)) =
      wt2PrimeUFun hN2 m kFT kU kV F FT U V := by
    funext τ; simp only [wt2PrimeUFun, Pi.mul_apply, FrickeDualMF.etaSym_form]
  rwa [heq] at hM

private theorem wt2PrimeVFun_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (m kFT kU kV : ℕ) (hwtU : kU + 2 = 12 * m) (hwtV : kV + kFT = 12 * m)
    (F : FrickeDualMF N 2) (FT : FrickeDualMF N kFT) (U : FrickeDualMF N kU)
    (V : FrickeDualMF N kV) :
    IsGamma0Fn N ℚ (wt2PrimeVFun hN2 m kFT kU kV F FT U V) := by
  have hV := FrickeDualMF.pow_div_pow_isGamma0Fn V (FrickeDualMF.etaSym N hN2) 12 kV
    (by ring) (etaSymFormN_ne_zero N hN2)
  have hP := isGamma0Fn_binom_sum' (wt2PrimeAlpha_g0 hN2 m kU hwtU F U)
    (wt2PrimeBeta_g0 hN2 m kFT kV hwtV FT V) 11 (fun k ↦ (23).choose (k + 12))
  have hM := hV.mul hP
  have heq : ((fun τ : ℍ ↦ V.form τ ^ 12 / (FrickeDualMF.etaSym N hN2).form τ ^ kV) *
      (fun τ : ℍ ↦ ∑ k ∈ Finset.range (11 + 1),
        (((23).choose (k + 12) : ℕ) : ℂ) * wt2PrimeAlpha hN2 m kU F U τ ^ (11 - k) *
          wt2PrimeBeta hN2 m kFT kV FT V τ ^ k)) =
      wt2PrimeVFun hN2 m kFT kU kV F FT U V := by
    funext τ; simp only [wt2PrimeVFun, Pi.mul_apply, FrickeDualMF.etaSym_form]
  rwa [heq] at hM

/-- **Universal Weight-2 `HeckeBezout ℓ` constructor (`m = 1`) for EVERY odd prime `ℓ ∤ N`**:
given ONE weight-`12m` Bézout identity `U · F + V · F_{T_ℓ} = E₀^m` (`kU + 2 = 12m`,
`kV + 2(ℓ + 1) = 12m`), produces `D.HeckeBezout ℓ` for any `D` with `D.d τ = F.form τ ^ 12 / E₀ τ ^ 2`!

In particular:
- `ℓ = 3, m = 1`: `kU = 10`, `kV = 4` (weight 12, Sturm bound `≈ N + 2` — used for `571a1`)
- `ℓ = 5, m = 2`: `kU = 22`, `kV = 12` (weight 24, Sturm bound `≈ 2N + 3` — used for `307a1`) -/
def ofWeightTwoHeckePrimeBezout
    {N ℓ m kU kV : ℕ} [hp : Fact N.Prime] [NeZero N] [NeZero ℓ]
    (hN2 : N ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓN : ¬ ℓ ∣ N)
    (hwtU : kU + 2 = 12 * m) (hwtV : kV + (ℓ + 1) * 2 = 12 * m)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (F : FrickeDualMF N 2) (FT : FrickeDualMF N ((ℓ + 1) * 2))
    (hFT : ∀ τ : ℍ, FT.form τ = heckeProdPrimeFun ℓ F.form τ)
    (U : FrickeDualMF N kU) (V : FrickeDualMF N kV)
    (hd : ∀ τ : ℍ, D.d τ = F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2)
    (hbez : ∀ τ : ℍ, U.form τ * F.form τ + V.form τ * FT.form τ = etaSymFormN N hN2 τ ^ m)
    (a_ℓ : ℤ)
    (hHeckeℓ : ∀ τ : ℍ,
      ∑ A ∈ primitiveReps (ℓ : ℤ),
          D.base.param (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) =
        a_ℓ • D.base.param τ) :
    D.HeckeBezout ℓ where
  hℓ := hℓ
  hℓN := hℓN
  a_ℓ := a_ℓ
  hHecke := hHeckeℓ
  u := wt2PrimeUFun hN2 m ((ℓ + 1) * 2) kU kV F FT U V
  v := wt2PrimeVFun hN2 m ((ℓ + 1) * 2) kU kV F FT U V
  m := 1
  hu := wt2PrimeUFun_g0 hN2 m ((ℓ + 1) * 2) kU kV hwtU hwtV F FT U V
  hv := wt2PrimeVFun_g0 hN2 m ((ℓ + 1) * 2) kU kV hwtU hwtV F FT U V
  hm := one_ne_zero
  bezout := fun τ ↦ by
    have hcop : Nat.Coprime N ℓ := (hℓ.coprime_iff_not_dvd.mpr hℓN).symm
    have hE := etaSymFormN_ne_zero N hN2 τ
    have hEm := pow_ne_zero m hE
    have hab : wt2PrimeAlpha hN2 m kU F U τ +
        wt2PrimeBeta hN2 m ((ℓ + 1) * 2) kV FT V τ = 1 := by
      rw [wt2PrimeAlpha, wt2PrimeBeta, ← add_div, hbez τ, div_self hEm]
    have hsp := binom_split_pow (n := 12) (by norm_num) hab
    have hprod_d : (∏ A ∈ primitiveReps (ℓ : ℤ),
        D.d (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ)) =
        FT.form τ ^ 12 / etaSymFormN N hN2 τ ^ ((ℓ + 1) * 2) := by
      have hnum : (∏ A ∈ primitiveReps (ℓ : ℤ),
          F.form (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) ^ 12) =
          FT.form τ ^ 12 := by
        rw [Finset.prod_pow, hFT, heckeProdPrimeFun]
      have hden : (∏ A ∈ primitiveReps (ℓ : ℤ),
          etaSymFormN N hN2 (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) ^ 2) =
          etaSymFormN N hN2 τ ^ ((ℓ + 1) * 2) := by
        simp_rw [etaSymFormN_sq N hN2]
        rw [prod_primitiveReps_prime_etaSymSq hℓ hℓ2 hcop τ, ← etaSymFormN_sq N hN2 τ,
          ← pow_mul, mul_comm 2 (ℓ + 1)]
      simp_rw [hd]
      rw [Finset.prod_div_distrib, hnum, hden]
    have hα12 : wt2PrimeAlpha hN2 m kU F U τ ^ 12 =
        (U.form τ ^ 12 / etaSymFormN N hN2 τ ^ kU) * D.d τ := by
      rw [wt2PrimeAlpha, hd τ, div_pow, mul_pow, ← pow_mul, div_mul_div_comm, ← pow_add,
        show m * 12 = kU + 2 by omega]
    have hβ12 : wt2PrimeBeta hN2 m ((ℓ + 1) * 2) kV FT V τ ^ 12 =
        (V.form τ ^ 12 / etaSymFormN N hN2 τ ^ kV) *
          (∏ A ∈ primitiveReps (ℓ : ℤ),
            D.d (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ)) := by
      rw [wt2PrimeBeta, hprod_d, div_pow, mul_pow, ← pow_mul, div_mul_div_comm, ← pow_add,
        show m * 12 = kV + (ℓ + 1) * 2 by omega]
    simp only [wt2PrimeUFun, wt2PrimeVFun, Pi.mul_apply, Rat.cast_one]
    rw [← hsp, hα12, hβ12]
    ring

end TauTrack.PrimeLevel
