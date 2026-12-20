/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauTrack.HeegnerBridge.Heegner
public import TauTrack.HeegnerBridge.Congruence.AwayInt
import all Mathlib.Basic.Real.Basic
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial

/-!
# Generic cyclotomic descent and Laurent-series Kronecker congruence

For any integral domain `R` of characteristic zero mapping into `ℂ`, any prime `q` (including
`q = 2`), and any holomorphic `1`-periodic function `g : ℍ → ℂ` meromorphic at `i∞` whose
`q`-expansion lies in `LaurentSeries R`:

1. `shiftProd_laurent_descent`: the polynomial
   `shiftProd q g τ = ∏ b : Fin q, (X - C (g ((τ + b) / q)))`
   is `1`-periodic, meromorphic at `i∞`, and its coefficients have `1`-periodic `q`-expansions in
   `LaurentSeries R`. Moreover, under any ring homomorphism `φ : R →+* ZMod q`, these coefficients
   reduce to those of `X^q - C (map φ GSeries)`.
2. `cyclicIsogenyPolynomial_laurent_descent_and_kronecker`: combining with the `infMat ℓ` factor
   `X - C (f (ℓτ))` yields `1`-periodic `q`-expansions in `LaurentSeries R` for all coefficients of
   `cyclicIsogenyPolynomial ℓ f`, reducing under any `φ : R →+* ZMod ℓ` to those of
   `(X - C (F_mod ^ ℓ)) * (X ^ ℓ - C F_mod)`.

This generalizes the level-11 cyclotomic descent of `Level11Kronecker.lean` §4 to arbitrary base
rings `R` (in particular `AwayInt M`) and all primes `q` (including `q = 2`), using only
`1`-periodicity.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Matrix Polynomial Filter Topology
open TauCeti TauCeti.ModularForm TauCeti.UpperHalfPlane FixedDetMatrices
open scoped MatrixGroups Manifold LaurentSeries

noncomputable section

namespace TauTrack.HeegnerBridge.Congruence

local notation "𝕢" => Function.Periodic.qParam

/-! ## Holomorphy and `q`-expansions of polynomial products -/

/-- The polynomial `∏ b : Fin q, (X - C (g ((τ + b) / q)))`. -/
def shiftProd (q : ℕ) [NeZero q] (g : ℍ → ℂ) (τ : ℍ) : ℂ[X] :=
  ∏ b : Fin q, (Polynomial.X -
    Polynomial.C (g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ)))

theorem mdifferentiable_toGLReal_smul_pos {n : ℤ} (hn : 0 < n)
    (A : FixedDetMatrix (Fin 2) ℤ n) :
    MDiff fun τ : ℍ ↦ FixedDetMatrices.toGLReal hn.ne' A • τ :=
  mdifferentiable_smul (by rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hn)

theorem mdiff_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι) (a : ι → ℍ → ℂ)
    (ha : ∀ i ∈ s, MDiff (a i)) (k : ℕ) :
    MDiff (fun τ : ℍ ↦
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i τ))).coeff k : ℍ → ℂ) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact mdifferentiable_const
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, MDiff (a j) := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    cases k with
    | zero =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j τ))).coeff 0) =
          fun τ : ℍ ↦
            -(a i τ * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff 0) := by
        funext τ
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, zero_sub, Polynomial.coeff_C_mul]
      rw [heq]
      exact ((ha i (Finset.mem_insert_self i s)).mul (ih hs 0)).neg
    | succ k =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j τ))).coeff (k + 1)) =
          fun τ : ℍ ↦
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff k -
            a i τ * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j τ))).coeff (k + 1) := by
        funext τ
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul]
      rw [heq]
      exact (ih hs k).sub ((ha i (Finset.mem_insert_self i s)).mul (ih hs (k + 1)))

theorem mdiff_coeff_shiftProd {q : ℕ} [NeZero q] {g : ℍ → ℂ} (hg : MDiff g) (k : ℕ) :
    MDiff fun τ : ℍ ↦ (shiftProd q g τ).coeff k := by
  refine mdiff_coeff_prod_X_sub_C _ _ (fun b _ ↦ ?_) k
  exact hg.comp (mdifferentiable_toGLReal_smul_pos (by exact_mod_cast NeZero.pos q) (shiftMat q b))

theorem mdiff_coeff_cyclicIsogenyPolynomial {q : ℕ} [NeZero q] {f : ℍ → ℂ}
    (hf : MDiff f) (k : ℕ) :
    MDiff fun τ : ℍ ↦ (cyclicIsogenyPolynomial q f τ).coeff k := by
  refine mdiff_coeff_prod_X_sub_C _ _ (fun A _ ↦ ?_) k
  exact hf.comp (mdifferentiable_toGLReal_smul_pos (by exact_mod_cast NeZero.pos q) A)

theorem cyclicIsogenyPolynomial_eq_mul_shiftProd {q : ℕ} [NeZero q] (hq : q.Prime)
    (f : ℍ → ℂ) (τ : ℍ) :
    cyclicIsogenyPolynomial q f τ =
      (Polynomial.X -
        Polynomial.C (f (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (infMat q) • τ))) *
      shiftProd q f τ := by
  classical
  have hnotmem : infMat q ∉ Finset.univ.image (shiftMat q) := by
    intro hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hmem
    have := congrArg (fun A : FixedDetMatrix (Fin 2) ℤ (q : ℤ) ↦ A.val 0 0) hb
    change (1 : ℤ) = (q : ℤ) at this
    have := hq.two_le
    omega
  have hinj : Function.Injective (shiftMat q) := fun a b hab ↦ by
    have := congrArg (fun A : FixedDetMatrix (Fin 2) ℤ (q : ℤ) ↦ A.val 0 1) hab
    change (a : ℤ) = (b : ℤ) at this
    exact Fin.ext (by exact_mod_cast this)
  have hreps : primitiveReps (q : ℤ) = insert (infMat q) (Finset.univ.image (shiftMat q)) := by
    rw [primitiveReps_eq_image_orbitMat hq]
    ext A
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun b ↦ Or.inr ⟨b, rfl⟩) i
    · rintro (rfl | ⟨b, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨b.succ, rfl⟩
  rw [cyclicIsogenyPolynomial, hreps, Finset.prod_insert hnotmem,
    Finset.prod_image (fun a _ b _ h ↦ hinj h), shiftProd]

/-! ## Affine `q`-expansions along `shiftMat` and `infMat` -/

private theorem qParam_vadd_eq (h x : ℝ) (τ : ℍ) :
    𝕢 h ↑(x +ᵥ τ) = 𝕢 h x * 𝕢 h τ := by
  simp only [coe_vadd, Function.Periodic.qParam, mul_add, add_div, Complex.exp_add]

private theorem cuspFunction_vadd_eq (h : ℝ) (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) (x : ℝ) :
    cuspFunction h (fun τ ↦ f (x +ᵥ τ)) =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction h f (𝕢 h x * q) := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
  have hq0 : q ≠ 0 := hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hq1) hq0
  have hτ : 𝕢 h (⟨_, him⟩ : ℍ) = q := Function.Periodic.qParam_right_inv hh.ne' hq0
  rw [cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him]
  conv_rhs => rw [← hτ]
  rw [← qParam_vadd_eq, eq_cuspFunction _ hh.ne' hfper]

private theorem periodic_vadd_ofComplex {h : ℝ} {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) (x : ℝ) :
    Function.Periodic ((fun τ ↦ f (x +ᵥ τ)) ∘ ofComplex) h :=
  periodic_comp_ofComplex_iff.mpr fun τ ↦ by
    rw [vadd_vadd, add_comm, ← vadd_vadd]
    exact periodic_comp_ofComplex_iff.mp hfper _

private theorem analyticAt_cuspFunction_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (x : ℝ) :
    AnalyticAt ℂ (cuspFunction h fun τ ↦ f (x +ᵥ τ)) 0 ∧
      cuspFunction h (fun τ ↦ f (x +ᵥ τ)) =ᶠ[𝓝 0]
        fun q ↦ cuspFunction h f (𝕢 h x * q) := by
  have heq : cuspFunction h (fun τ ↦ f (x +ᵥ τ)) =ᶠ[𝓝 0]
      fun q ↦ cuspFunction h f (𝕢 h x * q) :=
    cuspFunction_eventuallyEq_nhds_of_continuousAt (cuspFunction_vadd_eq h hh hfper x)
      (hf.continuousAt.comp_of_eq (by fun_prop) (mul_zero _))
  exact ⟨(hf.comp_of_eq (by fun_prop) (mul_zero _)).congr heq.symm, heq⟩

private theorem qExpansion_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (x : ℝ) :
    qExpansion h (fun τ ↦ f (x +ᵥ τ)) = PowerSeries.rescale (𝕢 h x) (qExpansion h f) := by
  set L : ℂ →L[ℂ] ℂ := 𝕢 h x • ContinuousLinearMap.id ℂ ℂ
  have hL : (fun q ↦ cuspFunction h f (𝕢 h x * q)) = cuspFunction h f ∘ L := by
    funext q; simp [L]
  obtain ⟨han, heq⟩ := analyticAt_cuspFunction_vadd' hh hfper hf x
  rw [hL] at heq
  have hcomp : HasFPowerSeriesAt (cuspFunction h f ∘ L)
      ((FormalMultilinearSeries.ofScalars ℂ fun m ↦
        (qExpansion h f).coeff m).compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := L) (x := 0)
      (by simpa using hasFPowerSeriesAt_cuspFunction hf)
  have huniq := (hasFPowerSeriesAt_cuspFunction han).eq_formalMultilinearSeries
    (hcomp.congr heq.symm)
  ext m
  have hm := congrArg (FormalMultilinearSeries.coeff · m) huniq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  rw [hm, PowerSeries.coeff_rescale, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.compContinuousLinearMap_apply]
  simp [L]

private theorem meromorphicAt_cuspFunction_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ) :
    MeromorphicAt (cuspFunction h fun τ ↦ f (x +ᵥ τ)) 0 :=
  (MeromorphicAt.comp_analyticAt (g := (𝕢 h x * ·)) (by rwa [mul_zero]) (by fun_prop)).congr
    (cuspFunction_vadd_eq h hh hfper x).symm

private theorem laurentQExpansion_vadd' {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ) :
    laurentQExpansion h (fun τ ↦ f (x +ᵥ τ)) =
      TauCeti.LaurentSeries.rescale (Units.mk0 (𝕢 h x) (Function.Periodic.qParam_ne_zero _))
        (laurentQExpansion h f) := by
  set u := Units.mk0 (𝕢 h x) (Function.Periodic.qParam_ne_zero _)
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction h f
  set F : ℍ → ℂ := fun τ ↦ 𝕢 h τ ^ k * f τ
  have hFper : Function.Periodic (F ∘ ofComplex) h :=
    periodic_qParam_pow_mul_comp_ofComplex hfper k
  have hF : AnalyticAt ℂ (cuspFunction h F) 0 := analyticAt_cuspFunction_qParam_pow_mul hf hk
  have htw : (fun τ : ℍ ↦ 𝕢 h τ ^ k * f (x +ᵥ τ)) =
      ((u ^ k)⁻¹ : ℂˣ).val • fun τ : ℍ ↦ F (x +ᵥ τ) := by
    funext τ
    simp only [F, qParam_vadd_eq, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_mk0, u, mul_pow]
    field_simp [Function.Periodic.qParam_ne_zero]
  have hFT := (analyticAt_cuspFunction_vadd' hh hFper hF x).1
  have hFT' : AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ 𝕢 h τ ^ k * f (x +ᵥ τ)) 0 := by
    rw [htw, cuspFunction_smul hFT.continuousAt]
    exact hFT.const_smul
  rw [laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hh hFT', laurentQExpansion_eq hh hf hk,
    htw, qExpansion_smul hFT, qExpansion_vadd' hh hFper hF, map_mul,
    TauCeti.LaurentSeries.rescale_single, TauCeti.LaurentSeries.rescale_coe]
  ext n
  simp [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, u, F]

private def zetaC (q : ℕ) : ℂ := 𝕢 1 ((1 / (q : ℝ) : ℝ) : ℂ)

private def zetaUnitC (q : ℕ) : ℂˣ :=
  Units.mk0 (zetaC q) (Function.Periodic.qParam_ne_zero _)

private theorem coe_zetaUnitC (q : ℕ) : (zetaUnitC q : ℂ) = zetaC q := rfl

private theorem zetaC_pow (q k : ℕ) :
    zetaC q ^ k = 𝕢 1 (((k : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
  simp only [zetaC, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem zetaC_pow_self {q : ℕ} (hq : q.Prime) : zetaC q ^ q = 1 := by
  rw [zetaC_pow, div_self (Nat.cast_ne_zero.mpr hq.ne_zero)]
  simp [Function.Periodic.qParam, Complex.exp_two_pi_mul_I]

private theorem zetaC_ne_one {q : ℕ} (hq : q.Prime) : zetaC q ≠ 1 := by
  intro h
  simp only [zetaC, Function.Periodic.qParam, div_one, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hn1 : (n : ℂ) * (q : ℂ) = 1 := by
    have hmul : (2 * Real.pi * Complex.I : ℂ) * ((1 : ℂ) / q) =
        (2 * Real.pi * Complex.I : ℂ) * n := by
      linear_combination hn
    have hdiv := mul_left_cancel₀ hpi hmul
    field_simp [hqC] at hdiv
    linear_combination -hdiv
  have hnZ : n * (q : ℤ) = 1 := by exact_mod_cast hn1
  have hdvd : (q : ℤ) ∣ 1 := ⟨n, by linarith⟩
  have h1 : q ∣ 1 := by exact_mod_cast hdvd
  exact hq.ne_one (Nat.dvd_one.mp h1)

theorem toGLReal_shiftMat_smul {q : ℕ} [NeZero q] (b : Fin q) (τ : ℍ) :
    FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ =
      ((b : ℝ) / (q : ℝ)) +ᵥ
        ((⟨((q : ℝ))⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))⟩ :
          {r : ℝ // 0 < r}) • τ) := by
  have hdetA : 0 < ((FixedDetMatrices.toGLReal (natCast_int_ne_zero q)
      (shiftMat q b)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast NeZero.pos q
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmat : ∀ r c : Fin 2,
      ((FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) r c = ((shiftMat q b).val r c : ℝ) := fun _ _ ↦ rfl
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hdetA, UpperHalfPlane.coe_vadd,
    UpperHalfPlane.coe_pos_real_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hmat]
  change ((((1 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + ((((b : ℤ) : ℝ) : ℂ))) /
    ((((0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + ((((q : ℤ) : ℝ) : ℂ))) = _
  simp only [Int.cast_one, Complex.ofReal_one, one_mul, Int.cast_natCast, Complex.ofReal_natCast,
    Int.cast_zero, Complex.ofReal_zero, zero_mul, zero_add, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_inv]
  field_simp [hqC]
  ring

private theorem meromorphicAt_and_laurent_shiftMat {q : ℕ} [NeZero q] (b : Fin q)
    {g : ℍ → ℂ} (hgper : Function.Periodic (g ∘ ofComplex) 1)
    (hg : MeromorphicAt (cuspFunction 1 g) 0) :
    MeromorphicAt (cuspFunction q fun τ ↦
        g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ)) 0 ∧
      laurentQExpansion q (fun τ ↦
        g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ)) =
        TauCeti.LaurentSeries.rescale (zetaUnitC q ^ (b : ℕ)) (laurentQExpansion 1 g) := by
  let c : {r : ℝ // 0 < r} := ⟨((q : ℝ))⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))⟩
  let x : ℝ := (b : ℝ) / (q : ℝ)
  have hfun : (fun τ : ℍ ↦
      g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ)) =
      fun τ ↦ (fun τ' ↦ g (x +ᵥ τ')) (c • τ) :=
    funext fun τ ↦ congrArg g (toGLReal_shiftMat_smul b τ)
  have hmer1 := meromorphicAt_cuspFunction_vadd' one_pos hgper hg x
  have hdiv : (1 : ℝ) / (c : ℝ) = (q : ℝ) := by simp [c]
  have hu : Units.mk0 (𝕢 1 (x : ℂ)) (Function.Periodic.qParam_ne_zero _) =
      zetaUnitC q ^ (b : ℕ) := by
    apply Units.ext
    rw [Units.val_mk0, Units.val_pow_eq_pow_val, coe_zetaUnitC, zetaC_pow]
  have hmer2 := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pos_real_smul one_pos c hmer1
  have hlau2 := TauCeti.UpperHalfPlane.laurentQExpansion_pos_real_smul one_pos c hmer1
  rw [hdiv] at hmer2 hlau2
  rw [hfun]
  exact ⟨hmer2, hlau2.trans (by rw [laurentQExpansion_vadd' one_pos hgper hg x, hu])⟩

theorem meromorphicAt_and_laurent_infMat {q : ℕ} [NeZero q]
    {f : ℍ → ℂ} (hfper : Function.Periodic (f ∘ ofComplex) 1)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) :
    MeromorphicAt (cuspFunction 1 fun τ ↦
        f (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (infMat q) • τ)) 0 ∧
      laurentQExpansion 1 (fun τ ↦
        f (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (infMat q) • τ)) =
        LaurentSeries.expand ℂ ⟨q, NeZero.pos q⟩ (laurentQExpansion 1 f) := by
  have hfun : (fun τ : ℍ ↦
      f (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (infMat q) • τ)) =
      fun τ ↦ f (posN q • τ) :=
    funext fun τ ↦ by rw [toGLReal_infMat_smul, scaleGL_smul_eq]
  have hper : Function.Periodic ((fun τ ↦ f (posN q • τ)) ∘ ofComplex)
      (((1 : ℝ) / (posN q : ℝ) : ℝ) : ℂ) :=
    TauCeti.UpperHalfPlane.periodic_pos_real_smul_comp_ofComplex
      (h := 1) (by simpa using hfper) (posN q)
  have hmer : MeromorphicAt (cuspFunction ((1 : ℝ) / (posN q : ℝ)) fun τ ↦ f (posN q • τ)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pos_real_smul one_pos (posN q) hf
  have hpos : (0 : ℝ) < (1 : ℝ) / (posN q : ℝ) := div_pos one_pos (posN q).property
  have hone : (((⟨q, NeZero.pos q⟩ : ℕ+) : ℕ) : ℝ) * ((1 : ℝ) / (posN q : ℝ)) = 1 := by
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp [posN, hqR]
  have h1' := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul hpos hper hmer
    ⟨q, NeZero.pos q⟩
  have h2' := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer ⟨q, NeZero.pos q⟩
  rw [hfun]
  refine ⟨by convert h1' using 2; exact hone.symm, ?_⟩
  have h2 : laurentQExpansion 1 (fun τ ↦ f (posN q • τ)) =
      LaurentSeries.expand ℂ ⟨q, NeZero.pos q⟩
        (laurentQExpansion ((1 : ℝ) / (posN q : ℝ)) fun τ ↦ f (posN q • τ)) := by
    rw [← h2']; congr 1; exact hone.symm
  rw [h2, TauCeti.UpperHalfPlane.laurentQExpansion_pos_real_smul one_pos (posN q) hf]

private theorem meromorphicAt_and_laurent_coeff_prod {ι : Type*} (h : ℝ) (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) (k : ℕ) :
    MeromorphicAt (cuspFunction h fun τ ↦
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (F i τ))).coeff k) 0 ∧
      laurentQExpansion h (fun τ ↦
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (F i τ))).coeff k) =
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F i)))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨meromorphicAt_cuspFunction_const _, ?_⟩
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, MeromorphicAt (cuspFunction h (F j)) 0 :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hFi := hF i (Finset.mem_insert_self i s)
    cases k with
    | zero =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (F j τ))).coeff 0) =
          -(F i * fun τ : ℍ ↦
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (F j τ))).coeff 0) := by
        funext τ
        simp only [Pi.neg_apply, Pi.mul_apply]
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, zero_sub, Polynomial.coeff_C_mul]
      rw [heq]
      refine ⟨meromorphicAt_cuspFunction_neg
        (meromorphicAt_cuspFunction_mul hFi (ih hs 0).1), ?_⟩
      rw [laurentQExpansion_neg (meromorphicAt_cuspFunction_mul hFi (ih hs 0).1),
        laurentQExpansion_mul hFi (ih hs 0).1, (ih hs 0).2]
      have hrhs :
          (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) =
          Polynomial.X * (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) -
          Polynomial.C (laurentQExpansion h (F i)) *
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) := by
        rw [Finset.prod_insert hi]; ring
      rw [hrhs, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        zero_sub, Polynomial.coeff_C_mul]
    | succ k =>
      have heq : (fun τ : ℍ ↦
            (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (F j τ))).coeff (k + 1)) =
          (fun τ : ℍ ↦ (∏ j ∈ s, (Polynomial.X - Polynomial.C (F j τ))).coeff k) -
          (F i * fun τ : ℍ ↦
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (F j τ))).coeff (k + 1)) := by
        funext τ
        simp only [Pi.sub_apply, Pi.mul_apply]
        rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul]
      rw [heq]
      have hmul := meromorphicAt_cuspFunction_mul hFi (ih hs (k + 1)).1
      refine ⟨meromorphicAt_cuspFunction_sub (ih hs k).1 hmul, ?_⟩
      rw [laurentQExpansion_sub (ih hs k).1 hmul, laurentQExpansion_mul hFi (ih hs (k + 1)).1,
        (ih hs k).2, (ih hs (k + 1)).2]
      have hrhs :
          (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) =
          Polynomial.X * (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) -
          Polynomial.C (laurentQExpansion h (F i)) *
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (laurentQExpansion h (F j)))) := by
        rw [Finset.prod_insert hi]; ring
      rw [hrhs, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

/-- `shiftProd q g` is `1`-periodic whenever `g` is `1`-periodic. -/
theorem periodic_shiftProd_coeff {q : ℕ} [NeZero q] (hq : q.Prime) {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (k : ℕ) :
    Function.Periodic ((fun τ ↦ (shiftProd q g τ).coeff k) ∘ ofComplex) 1 := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, periodic_comp_ofComplex_iff]
  intro τ
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) ?_
  have h1 : ∀ z : ℍ, g ((1 : ℝ) +ᵥ z) = g z :=
    periodic_comp_ofComplex_iff.mp (by simpa using hgper)
  have hstep : ∀ b : Fin q,
      g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • ((1 : ℝ) +ᵥ τ)) =
        g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q)
          (shiftMat q ⟨((b : ℕ) + 1) % q, Nat.mod_lt _ hq.pos⟩) • τ) := fun b ↦ by
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    let c : {r : ℝ // 0 < r} := ⟨(q : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hq.pos)⟩
    have hlhs : FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • ((1 : ℝ) +ᵥ τ) =
        (((b : ℝ) + 1) / (q : ℝ)) +ᵥ (c • τ) := by
      rw [toGLReal_shiftMat_smul]
      apply UpperHalfPlane.ext
      simp only [coe_vadd, coe_pos_real_smul, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast, c]
      ring
    rw [hlhs, toGLReal_shiftMat_smul]
    by_cases hlt : (b : ℕ) + 1 < q
    · simp only [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one, c]
    · have hbe : (b : ℕ) + 1 = q := by have := b.isLt; omega
      have hmod : ((b : ℕ) + 1) % q = 0 := by rw [hbe, Nat.mod_self]
      have hdiv : ((b : ℝ) + 1) / (q : ℝ) = 1 := by
        have : (b : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hbe
        rw [this, div_self hqR]
      rw [hdiv]
      simpa [hmod, c] using h1 (c • τ)
  simp only [shiftProd]
  refine Finset.prod_bij'
    (fun b _ ↦ ⟨((b : ℕ) + 1) % q, Nat.mod_lt _ hq.pos⟩)
    (fun j _ ↦ ⟨((j : ℕ) + (q - 1)) % q, Nat.mod_lt _ hq.pos⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun b _ ↦ by
      apply Fin.ext
      have hb := b.isLt; have hpos := hq.pos
      dsimp only
      rw [Nat.mod_add_mod, show (b : ℕ) + 1 + (q - 1) = (b : ℕ) + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb])
    (fun j _ ↦ by
      apply Fin.ext
      have hj := j.isLt; have hpos := hq.pos
      dsimp only
      rw [Nat.mod_add_mod, show (j : ℕ) + (q - 1) + 1 = (j : ℕ) + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj])
    (fun b _ ↦ by rw [hstep b])

/-! ## Generic cyclotomic ring `CycOver R q = R[ζ_q]` and Galois descent -/

section CyclotomicRing

variable (R : Type*) [CommRing R]

private def cycloPoly (q : ℕ) : R[X] :=
  ∑ i ∈ Finset.range q, Polynomial.X ^ i

private theorem coeff_cycloPoly (q n : ℕ) :
    (cycloPoly R q).coeff n = if n < q then 1 else 0 := by
  rw [cycloPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp [Polynomial.coeff_X_pow]

private theorem natDegree_cycloPoly [Nontrivial R] {q : ℕ} (hq : q.Prime) :
    (cycloPoly R q).natDegree = q - 1 := by
  have hpos : 0 < q := hq.pos
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_cycloPoly]
    simp [show ¬ n < q by omega]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_cycloPoly]
    simp [show q - 1 < q by omega]

private theorem monic_cycloPoly [Nontrivial R] {q : ℕ} (hq : q.Prime) :
    (cycloPoly R q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_cycloPoly R hq, coeff_cycloPoly]
  simp [Nat.sub_lt hq.pos one_pos]

private abbrev CycOver (q : ℕ) : Type _ := AdjoinRoot (cycloPoly R q)

private def zRoot (q : ℕ) : CycOver R q := AdjoinRoot.root (cycloPoly R q)

private theorem eval₂_cycloPoly {S : Type*} [CommRing S] (φ : R →+* S) (x : S) (q : ℕ) :
    Polynomial.eval₂ φ x (cycloPoly R q) = ∑ i ∈ Finset.range q, x ^ i := by
  rw [cycloPoly, show Polynomial.eval₂ φ x (∑ i ∈ Finset.range q, Polynomial.X ^ i) =
    Polynomial.eval₂RingHom φ x (∑ i ∈ Finset.range q, Polynomial.X ^ i) from rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem sum_zRoot_pow (q : ℕ) : ∑ i ∈ Finset.range q, zRoot R q ^ i = 0 := by
  have h := AdjoinRoot.eval₂_root (cycloPoly R q)
  rw [eval₂_cycloPoly] at h
  exact h

private theorem zRoot_pow_self (q : ℕ) : zRoot R q ^ q = 1 := by
  have hgeom :
      (zRoot R q - 1) * ∑ i ∈ Finset.range q, zRoot R q ^ i = zRoot R q ^ q - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [sum_zRoot_pow, mul_zero] at hgeom
  exact sub_eq_zero.mp hgeom.symm

private def zUnit (q : ℕ) (hq : q.Prime) : (CycOver R q)ˣ :=
  Units.ofPowEqOne (zRoot R q) q (zRoot_pow_self R q) hq.ne_zero

private theorem coe_zUnit (q : ℕ) (hq : q.Prime) : (zUnit R q hq : CycOver R q) = zRoot R q := rfl

private theorem zRoot_pow_mod (q n : ℕ) : zRoot R q ^ n = zRoot R q ^ (n % q) := by
  conv_lhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, zRoot_pow_self R q, one_pow, one_mul]

private theorem zUnit_zpow_eq_mod {q : ℕ} (hq : q.Prime) (n : ℤ) :
    ((zUnit R q hq ^ n : (CycOver R q)ˣ) : CycOver R q) = zRoot R q ^ (n % (q : ℤ)).toNat := by
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hmod_nn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqpos.ne'
  have hdiv : n = (q : ℤ) * (n / (q : ℤ)) + ((n % (q : ℤ)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hmod_nn, Int.mul_ediv_add_emod]
  have hzpow : zUnit R q hq ^ (q : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Units.ext (by simp [coe_zUnit, zRoot_pow_self R q])
  conv_lhs =>
    rw [hdiv, _root_.zpow_add, _root_.zpow_mul, hzpow, _root_.one_zpow, one_mul, zpow_natCast]
  simp [coe_zUnit]

private def cycToComplex [Algebra R ℂ] (q : ℕ) (hq : q.Prime) : CycOver R q →+* ℂ :=
  AdjoinRoot.lift (algebraMap R ℂ) (zetaC q) (by
    rw [eval₂_cycloPoly]
    have hgeom :
        (zetaC q - 1) * ∑ i ∈ Finset.range q, zetaC q ^ i = zetaC q ^ q - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [zetaC_pow_self hq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr (zetaC_ne_one hq)))

private theorem cycToComplex_comp [Algebra R ℂ] (q : ℕ) (hq : q.Prime) :
    (cycToComplex R q hq).comp (algebraMap R (CycOver R q)) = algebraMap R ℂ := by
  ext r; simp [cycToComplex, AdjoinRoot.algebraMap_eq]

private theorem cycToComplex_zRoot [Algebra R ℂ] (q : ℕ) (hq : q.Prime) :
    cycToComplex R q hq (zRoot R q) = zetaC q :=
  AdjoinRoot.lift_root _

private def cycToZMod {q : ℕ} (φ : R →+* ZMod q) : CycOver R q →+* ZMod q :=
  AdjoinRoot.lift φ (1 : ZMod q) (by
    rw [eval₂_cycloPoly]
    simp)

private theorem cycToZMod_comp {q : ℕ} (φ : R →+* ZMod q) :
    (cycToZMod R φ).comp (algebraMap R (CycOver R q)) = φ := by
  ext r; simp [cycToZMod, AdjoinRoot.algebraMap_eq]

private theorem cycToZMod_zRoot {q : ℕ} (φ : R →+* ZMod q) :
    cycToZMod R φ (zRoot R q) = 1 :=
  AdjoinRoot.lift_root _

private theorem mul_mod_bijOn {q a : ℕ} (hq : q.Prime) (ha1 : 1 ≤ a) (ha2 : a < q) :
    Set.BijOn (fun i ↦ (a * i) % q)
      (Finset.range q : Set ℕ) (Finset.range q : Set ℕ) := by
  have hcop : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr fun h ↦ by
    have := Nat.le_of_dvd (by omega) h; omega).symm
  refine ⟨fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)), ?_, ?_⟩
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hcong : a * i ≡ a * j [MOD q] := hij
    have hij' : i ≡ j [MOD q] := hcong.cancel_left_of_coprime hcop.symm
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij'
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    have hbez := Nat.gcd_eq_gcd_ab a q
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let i : ℕ := ((Nat.gcdA a q * (j : ℤ)) % (q : ℤ)).toNat
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have hi_lt : i < q := by
      have hlt := Int.emod_lt_of_pos (Nat.gcdA a q * (j : ℤ)) hqpos
      have hnn := Int.emod_nonneg (Nat.gcdA a q * (j : ℤ)) hqpos.ne'
      omega
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr hi_lt), ?_⟩
    have hmodZ : ((a * i : ℕ) : ℤ) % (q : ℤ) = (j : ℤ) := by
      have hiZ : (i : ℤ) = (Nat.gcdA a q * (j : ℤ)) % (q : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hqpos.ne')
      have h1 : ((a : ℤ) * (i : ℤ)) % (q : ℤ) =
          ((a : ℤ) * Nat.gcdA a q * (j : ℤ)) % (q : ℤ) := by
        rw [hiZ, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
      have h2 : (a : ℤ) * Nat.gcdA a q = 1 - (q : ℤ) * Nat.gcdB a q := by linarith
      rw [Nat.cast_mul, h1, h2, sub_mul, one_mul, mul_assoc, Int.sub_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj)]
    exact_mod_cast hmodZ

private def galoisEnd (q : ℕ) (hq : q.Prime) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < q) :
    CycOver R q →+* CycOver R q :=
  AdjoinRoot.lift (algebraMap R (CycOver R q)) (zRoot R q ^ a) (by
    rw [eval₂_cycloPoly]
    have hb := mul_mod_bijOn hq ha1 ha2
    calc ∑ i ∈ Finset.range q, (zRoot R q ^ a) ^ i
        = ∑ i ∈ Finset.range q, zRoot R q ^ ((a * i) % q) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← pow_mul, zRoot_pow_mod R q]
      _ = ∑ j ∈ Finset.range q, zRoot R q ^ j :=
            Finset.sum_bij' (fun i _ ↦ (a * i) % q)
              (fun j hj ↦ (hb.2.2 hj).choose)
              (fun i hi ↦ hb.1 hi)
              (fun j hj ↦ (hb.2.2 hj).choose_spec.1)
              (fun i hi ↦ hb.2.1 (hb.2.2 (hb.1 hi)).choose_spec.1 hi
                (hb.2.2 (hb.1 hi)).choose_spec.2)
              (fun j hj ↦ (hb.2.2 hj).choose_spec.2)
              (fun _ _ ↦ rfl)
      _ = 0 := sum_zRoot_pow R q)

private theorem galoisEnd_algebraMap {q a : ℕ} (hq : q.Prime) (ha1 : 1 ≤ a) (ha2 : a < q) (r : R) :
    galoisEnd R q hq a ha1 ha2 (algebraMap R (CycOver R q) r) = algebraMap R (CycOver R q) r :=
  AdjoinRoot.lift_of _

private theorem galoisEnd_zRoot {q a : ℕ} (hq : q.Prime) (ha1 : 1 ≤ a) (ha2 : a < q) :
    galoisEnd R q hq a ha1 ha2 (zRoot R q) = zRoot R q ^ a :=
  AdjoinRoot.lift_root _

private def cycPB [Nontrivial R] (q : ℕ) (hq : q.Prime) : PowerBasis R (CycOver R q) :=
  AdjoinRoot.powerBasis' (monic_cycloPoly R hq)

private theorem cycPB_dim [Nontrivial R] {q : ℕ} (hq : q.Prime) :
    (cycPB R q hq).dim = q - 1 := by
  simp [cycPB, AdjoinRoot.powerBasis'_dim, natDegree_cycloPoly R hq]

private theorem cycPB_gen [Nontrivial R] {q : ℕ} (hq : q.Prime) :
    (cycPB R q hq).gen = zRoot R q := by
  simp [cycPB, AdjoinRoot.powerBasis'_gen, zRoot]

private theorem cycPB_repr_algebraMap [Nontrivial R] {q : ℕ} (hq : q.Prime) (r : R)
    (i : Fin (cycPB R q hq).dim) :
    (cycPB R q hq).basis.repr (algebraMap R (CycOver R q) r) i =
      if (i : ℕ) = 0 then r else 0 := by
  have h1 : algebraMap R (CycOver R q) r = r • (1 : CycOver R q) := by
    rw [Algebra.algebraMap_eq_smul_one]
  have h0lt : 0 < (cycPB R q hq).dim := by rw [cycPB_dim R hq]; have := hq.two_le; omega
  have h1eq : (1 : CycOver R q) = (cycPB R q hq).basis ⟨0, h0lt⟩ := by simp
  rw [h1, h1eq, map_smul, (cycPB R q hq).basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply]
  split_ifs with h1' h2' h2'
  · simp
  · exact absurd (congrArg Fin.val h1').symm h2'
  · exact absurd (Fin.ext h2'.symm) h1'
  · simp

private theorem cycPB_repr_zRoot_pow [Nontrivial R] {q : ℕ} (hq : q.Prime) {j : ℕ}
    (hj : j < q - 1) (i : Fin (cycPB R q hq).dim) :
    (cycPB R q hq).basis.repr (zRoot R q ^ j) i = if (i : ℕ) = j then 1 else 0 := by
  have hj' : j < (cycPB R q hq).dim := by rw [cycPB_dim R hq]; exact hj
  have heq : zRoot R q ^ j = (cycPB R q hq).basis ⟨j, hj'⟩ := by simp [cycPB_gen]
  rw [heq, (cycPB R q hq).basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Fin.val h1).symm h2
  · exact absurd (Fin.ext h2.symm) h1
  · rfl

private theorem zRoot_pow_pred {q : ℕ} (hq : q.Prime) :
    zRoot R q ^ (q - 1) = -∑ i ∈ Finset.range (q - 1), zRoot R q ^ i := by
  have h := sum_zRoot_pow R q
  have h1 : Finset.range q = insert (q - 1) (Finset.range (q - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert]; have := hq.pos; omega
  rw [h1, Finset.sum_insert (by simp)] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem cycPB_repr_zRoot_pred [Nontrivial R] {q : ℕ} (hq : q.Prime)
    (i : Fin (cycPB R q hq).dim) :
    (cycPB R q hq).basis.repr (zRoot R q ^ (q - 1)) i = -1 := by
  rw [zRoot_pow_pred R hq, map_neg, map_sum, Finsupp.neg_apply]
  have hsum_apply :
      (∑ x ∈ Finset.range (q - 1), (cycPB R q hq).basis.repr (zRoot R q ^ x)) i =
      ∑ x ∈ Finset.range (q - 1), (cycPB R q hq).basis.repr (zRoot R q ^ x) i :=
    map_sum (Finsupp.applyAddHom i) _ _
  rw [hsum_apply]
  have hi : (i : ℕ) < q - 1 := cycPB_dim R hq ▸ i.isLt
  have hsum :
      ∑ j ∈ Finset.range (q - 1), (cycPB R q hq).basis.repr (zRoot R q ^ j) i = 1 := by
    rw [Finset.sum_eq_single (i : ℕ)]
    · rw [cycPB_repr_zRoot_pow R hq hi i]; simp
    · intro j hj hne
      rw [cycPB_repr_zRoot_pow R hq (Finset.mem_range.mp hj) i]; simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  rw [hsum]

private theorem cycPB_repr_algebraMap_mul [Nontrivial R] {q : ℕ} (hq : q.Prime) (r : R)
    (y : CycOver R q) (i : Fin (cycPB R q hq).dim) :
    (cycPB R q hq).basis.repr (algebraMap R (CycOver R q) r * y) i =
      r * (cycPB R q hq).basis.repr y i := by
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Works for ALL primes `q` (including `q = 2`) whenever `R` is an integral domain of
characteristic zero: `ζ_q^j * r = r` (`1 ≤ j < q`) implies `r = 0`. -/
private theorem eq_zero_of_zRoot_pow_mul_eq [IsDomain R] [CharZero R] {q j : ℕ} (hq : q.Prime)
    (hj1 : 1 ≤ j) (hj2 : j < q) {r : R}
    (h : zRoot R q ^ j * algebraMap R (CycOver R q) r = algebraMap R (CycOver R q) r) : r = 0 := by
  rw [mul_comm] at h
  have h0lt : 0 < (cycPB R q hq).dim := by rw [cycPB_dim R hq]; have := hq.two_le; omega
  have hrepr := congrArg (fun x ↦ (cycPB R q hq).basis.repr x ⟨0, h0lt⟩) h
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj2) with hjlt | rfl
  · rw [cycPB_repr_algebraMap_mul R hq, cycPB_repr_zRoot_pow R hq hjlt,
      cycPB_repr_algebraMap R hq] at hrepr
    have h0ne : (0 : ℕ) ≠ j := by omega
    simpa [h0ne] using hrepr.symm
  · rw [cycPB_repr_algebraMap_mul R hq, cycPB_repr_zRoot_pred R hq,
      cycPB_repr_algebraMap R hq] at hrepr
    simp only [↓reduceIte, mul_neg, mul_one] at hrepr
    have h2r : (2 : R) * r = 0 := by
      calc (2 : R) * r = r + r := two_mul r
        _ = -r + r := by rw [hrepr]
        _ = 0 := neg_add_cancel r
    exact (mul_eq_zero.mp h2r).resolve_left two_ne_zero

/-- Galois descent from `CycOver R q` down to `R` for every prime `q` (including `q = 2`). -/
private theorem exists_algebraMap_of_galoisEnd_eq [Nontrivial R] {q : ℕ} (hq : q.Prime)
    {x : CycOver R q}
    (hx : ∀ a (ha1 : 1 ≤ a) (ha2 : a < q), galoisEnd R q hq a ha1 ha2 x = x) :
    ∃ r : R, algebraMap R (CycOver R q) r = x := by
  let iA : R →+* CycOver R q := algebraMap R (CycOver R q)
  have hdim : (cycPB R q hq).dim = q - 1 := cycPB_dim R hq
  have h0lt : 0 < (cycPB R q hq).dim := by rw [hdim]; have := hq.two_le; omega
  let c : ℕ → R := fun j ↦
    if hj : j < (cycPB R q hq).dim then (cycPB R q hq).basis.repr x ⟨j, hj⟩ else 0
  have hx_sum : x = ∑ j ∈ Finset.range (q - 1), iA (c j) * zRoot R q ^ j := by
    have hbas := (cycPB R q hq).basis.sum_repr x
    rw [← hbas]
    have hfin :
        ∑ i : Fin (cycPB R q hq).dim,
          (cycPB R q hq).basis.repr x i • (cycPB R q hq).basis i =
        ∑ j ∈ Finset.range (cycPB R q hq).dim, iA (c j) * zRoot R q ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ iA (c j) * zRoot R q ^ j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, i.isLt, ↓reduceDIte, iA]
      rw [PowerBasis.coe_basis, cycPB_gen, ← Algebra.smul_def]
    rw [hfin, hdim]
  let d : ℕ → R := fun j ↦ if j = q - 1 then -c 0 else c j - c 0
  have hsum_d : ∑ j ∈ Finset.Ico 1 q, iA (d j) * zRoot R q ^ j = x := by
    have hsplit : Finset.Ico 1 q = insert (q - 1) (Finset.Ico 1 (q - 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hq.two_le; omega
    have hnotmem : q - 1 ∉ Finset.Ico 1 (q - 1) := by simp
    have hzero_split : Finset.range (q - 1) = insert 0 (Finset.Ico 1 (q - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hq.two_le; omega
    have h0not : 0 ∉ Finset.Ico 1 (q - 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, hx_sum, hzero_split, Finset.sum_insert h0not]
    have hd_pred : d (q - 1) = -c 0 := by simp [d]
    have hsum_mid : ∑ j ∈ Finset.Ico 1 (q - 1), iA (d j) * zRoot R q ^ j =
        ∑ j ∈ Finset.Ico 1 (q - 1), iA (c j) * zRoot R q ^ j -
          iA (c 0) * ∑ j ∈ Finset.Ico 1 (q - 1), zRoot R q ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ q - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
      simp only [d, hne, ↓reduceIte, map_sub, sub_mul]
    rw [hd_pred, hsum_mid, zRoot_pow_pred R hq, hzero_split, Finset.sum_insert h0not, pow_zero]
    simp only [map_neg, neg_mul, mul_neg, mul_add, mul_one]
    abel
  have huniq : ∀ (u v : ℕ → R),
      ∑ j ∈ Finset.Ico 1 q, iA (u j) * zRoot R q ^ j =
        ∑ j ∈ Finset.Ico 1 q, iA (v j) * zRoot R q ^ j →
      ∀ j ∈ Finset.Ico 1 q, u j = v j := by
    intro u v huv
    have hdiff : ∑ j ∈ Finset.Ico 1 q, iA (u j - v j) * zRoot R q ^ j = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, huv, sub_self]
    have hsplit : Finset.Ico 1 q = insert (q - 1) (Finset.Ico 1 (q - 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hq.two_le; omega
    have hnotmem : q - 1 ∉ Finset.Ico 1 (q - 1) := by simp
    have hrepr0 := congrArg (fun y ↦ (cycPB R q hq).basis.repr y ⟨0, h0lt⟩) hdiff
    have hsum0 : (∑ x ∈ Finset.Ico 1 (q - 1),
        (cycPB R q hq).basis.repr (iA (u x - v x) * zRoot R q ^ x)) ⟨0, h0lt⟩ =
        ∑ x ∈ Finset.Ico 1 (q - 1),
          (cycPB R q hq).basis.repr (iA (u x - v x) * zRoot R q ^ x) ⟨0, h0lt⟩ :=
      map_sum (Finsupp.applyAddHom (⟨0, h0lt⟩ : Fin (cycPB R q hq).dim)) _ _
    rw [hsplit, Finset.sum_insert hnotmem, map_add, map_sum, map_zero,
      Finsupp.add_apply, hsum0, cycPB_repr_algebraMap_mul R hq,
      cycPB_repr_zRoot_pred R hq] at hrepr0
    have hmid0 : ∑ j ∈ Finset.Ico 1 (q - 1),
        (cycPB R q hq).basis.repr (iA (u j - v j) * zRoot R q ^ j) ⟨0, h0lt⟩ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hj2 := (Finset.mem_Ico.mp hj).2
      rw [cycPB_repr_algebraMap_mul R hq, cycPB_repr_zRoot_pow R hq hj2]
      have h0ne : (0 : ℕ) ≠ j := by omega
      simp [h0ne]
    rw [hmid0, add_zero] at hrepr0
    have hpred : u (q - 1) = v (q - 1) := (sub_eq_zero.mp (by simpa using hrepr0)).symm
    have hpred0 : u (q - 1) - v (q - 1) = 0 := sub_eq_zero.mpr hpred
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt (Finset.mem_Ico.mp hj).2) with hjlt | rfl
    · have hjdim : j < (cycPB R q hq).dim := by rwa [hdim]
      have hreprj := congrArg (fun y ↦ (cycPB R q hq).basis.repr y ⟨j, hjdim⟩) hdiff
      have hsumj : (∑ x ∈ Finset.Ico 1 (q - 1),
          (cycPB R q hq).basis.repr (iA (u x - v x) * zRoot R q ^ x)) ⟨j, hjdim⟩ =
          ∑ x ∈ Finset.Ico 1 (q - 1),
            (cycPB R q hq).basis.repr (iA (u x - v x) * zRoot R q ^ x) ⟨j, hjdim⟩ :=
        map_sum (Finsupp.applyAddHom (⟨j, hjdim⟩ : Fin (cycPB R q hq).dim)) _ _
      rw [hsplit, Finset.sum_insert hnotmem, hpred0, map_zero, zero_mul, zero_add, map_sum,
        map_zero, hsumj, Finset.sum_eq_single j] at hreprj
      · rw [cycPB_repr_algebraMap_mul R hq, cycPB_repr_zRoot_pow R hq hjlt] at hreprj
        exact sub_eq_zero.mp (by simpa using hreprj)
      · intro k hk hkj
        rw [cycPB_repr_algebraMap_mul R hq, cycPB_repr_zRoot_pow R hq (Finset.mem_Ico.mp hk).2]
        simp [hkj.symm]
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hjlt⟩) hnot
    · exact hpred
  have hd_const : ∀ a ∈ Finset.Ico 1 q, d a = d 1 := by
    intro a ha
    have ha1 := (Finset.mem_Ico.mp ha).1
    have ha2 := (Finset.mem_Ico.mp ha).2
    have hgal := hx a ha1 ha2
    have hbij : Set.BijOn (fun j ↦ (a * j) % q) (Finset.Ico 1 q : Set ℕ)
        (Finset.Ico 1 q : Set ℕ) := by
      have hb := mul_mod_bijOn hq ha1 ha2
      have h0 : (a * 0) % q = 0 := by simp
      refine ⟨fun j hj ↦ ?_, fun i hi j hj hij ↦ hb.2.1
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)) hij,
        fun k hk ↦ ?_⟩
      · have hj1 := (Finset.mem_Ico.mp hj).1
        have hj2 := (Finset.mem_Ico.mp hj).2
        have hlt := Nat.mod_lt (a * j) hq.pos
        have hne0 : (a * j) % q ≠ 0 := fun hzero ↦ by
          have hj0 : j = 0 := hb.2.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr hj2))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hq.pos)) (hzero.trans h0.symm)
          omega
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne0, hlt⟩)
      · obtain ⟨j, hj, hjk⟩ := hb.2.2
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
        have hjlt := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        have hjne0 : j ≠ 0 := fun hj0 ↦ by
          subst hj0
          change (a * 0) % q = k at hjk
          rw [h0] at hjk
          have := (Finset.mem_Ico.mp hk).1
          omega
        exact ⟨j,
          Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hjne0, hjlt⟩), hjk⟩
    let invF : ℕ → ℕ := fun k ↦
      if hk : k ∈ Finset.Ico 1 q then (hbij.2.2 (Finset.mem_coe.mpr hk)).choose else 0
    have hinv_spec : ∀ k (hk : k ∈ Finset.Ico 1 q),
        invF k ∈ Finset.Ico 1 q ∧ (a * invF k) % q = k := by
      intro k hk
      simp only [invF, hk, ↓reduceDIte]
      exact (hbij.2.2 (Finset.mem_coe.mpr hk)).choose_spec
    have hinv_left : ∀ j ∈ Finset.Ico 1 q, invF ((a * j) % q) = j := by
      intro j hj
      have h1 : (a * j) % q ∈ Finset.Ico 1 q := hbij.1 (Finset.mem_coe.mpr hj)
      exact hbij.2.1 (Finset.mem_coe.mpr (hinv_spec _ h1).1) (Finset.mem_coe.mpr hj)
        (hinv_spec _ h1).2
    have hgal_sum : galoisEnd R q hq a ha1 ha2 x =
        ∑ k ∈ Finset.Ico 1 q, iA (d (invF k)) * zRoot R q ^ k := by
      conv_lhs => rw [← hsum_d]
      rw [map_sum]
      calc ∑ j ∈ Finset.Ico 1 q, galoisEnd R q hq a ha1 ha2 (iA (d j) * zRoot R q ^ j)
          = ∑ j ∈ Finset.Ico 1 q, iA (d j) * zRoot R q ^ ((a * j) % q) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_mul, galoisEnd_algebraMap, map_pow, galoisEnd_zRoot,
                ← pow_mul, zRoot_pow_mod R q]
        _ = ∑ k ∈ Finset.Ico 1 q, iA (d (invF k)) * zRoot R q ^ k := by
              refine Finset.sum_bij' (fun j _ ↦ (a * j) % q) (fun k _ ↦ invF k)
                (fun j hj ↦ hbij.1 (Finset.mem_coe.mpr hj))
                (fun k hk ↦ (hinv_spec k hk).1)
                (fun j hj ↦ hinv_left j hj)
                (fun k hk ↦ (hinv_spec k hk).2)
                (fun j hj ↦ by rw [hinv_left j hj])
    rw [hgal_sum, ← hsum_d] at hgal
    have heqa := huniq _ _ hgal a ha
    have hinv_a : invF a = 1 := by
      have h1 : (a * 1) % q = a := by rw [mul_one, Nat.mod_eq_of_lt ha2]
      rw [← h1]
      exact hinv_left 1 (Finset.mem_Ico.mpr ⟨le_rfl, hq.one_lt⟩)
    rw [hinv_a] at heqa
    exact heqa.symm
  refine ⟨-d 1, ?_⟩
  rw [← hsum_d, Finset.sum_congr rfl fun j hj ↦ by rw [hd_const j hj], ← Finset.mul_sum]
  have hsum_ico : ∑ j ∈ Finset.Ico 1 q, zRoot R q ^ j = -1 := by
    have h0 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hq.pos; omega
    have hsum0 := sum_zRoot_pow R q
    rw [h0, Finset.sum_insert (by simp), pow_zero] at hsum0
    exact eq_neg_of_add_eq_zero_right hsum0
  rw [hsum_ico]
  simp [iA]

end CyclotomicRing

/-! ## Descent for `shiftProd` and Kronecker congruence for `cyclicIsogenyPolynomial` -/

private theorem mapRingHom_rescale {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Rˣ) (f : LaurentSeries R) :
    HahnSeries.mapRingHom φ (TauCeti.LaurentSeries.rescale u f) =
      TauCeti.LaurentSeries.rescale (Units.map φ.toMonoidHom u) (HahnSeries.mapRingHom φ f) := by
  ext n
  simp only [HahnSeries.coeff_mapRingHom, TauCeti.LaurentSeries.coeff_rescale, map_mul]
  congr 1
  rw [← map_zpow (Units.map φ.toMonoidHom) u n, Units.coe_map]
  rfl

/-- **Cyclotomic descent for `shiftProd q g`**: over any integral domain `R` of characteristic zero
and any prime `q` (including `q = 2`), if `g` is holomorphic, `1`-periodic, meromorphic at `i∞`,
with `q`-expansion `GSeries ∈ LaurentSeries R`, then every coefficient of `shiftProd q g` is
meromorphic at `i∞` with `1`-periodic `q`-expansion `cR i ∈ LaurentSeries R`, and under any
homomorphism `φ : R →+* ZMod q` reduces to `(X ^ q - C (map φ GSeries)).coeff i`. -/
theorem shiftProd_laurent_descent {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra R ℂ] {q : ℕ} [NeZero q] (hq : q.Prime) {g : ℍ → ℂ} (hg_hol : MDiff g)
    (hg_per : Function.Periodic (g ∘ ofComplex) 1) (hg_mer : MeromorphicAt (cuspFunction 1 g) 0)
    (GSeries : LaurentSeries R)
    (hGser : HahnSeries.mapRingHom (algebraMap R ℂ) GSeries = laurentQExpansion 1 g) :
    (∀ i, MeromorphicAt (cuspFunction 1 fun τ ↦ (shiftProd q g τ).coeff i) 0) ∧
    ∃ cR : ℕ → LaurentSeries R,
      (∀ i, HahnSeries.mapRingHom (algebraMap R ℂ) (cR i) =
        laurentQExpansion 1 (fun τ ↦ (shiftProd q g τ).coeff i)) ∧
      (∀ (φ : R →+* ZMod q) (i : ℕ), HahnSeries.mapRingHom φ (cR i) =
        (Polynomial.X ^ q - Polynomial.C (HahnSeries.mapRingHom φ GSeries)).coeff i) := by
  have : Fact q.Prime := ⟨hq⟩
  let dq : ℕ+ := ⟨q, hq.pos⟩
  have hmer_rep : ∀ b ∈ (Finset.univ : Finset (Fin q)),
      MeromorphicAt (cuspFunction q fun τ ↦
        g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ)) 0 :=
    fun b _ ↦ (meromorphicAt_and_laurent_shiftMat b hg_per hg_mer).1
  have hmer_coeff_q (i : ℕ) :
      MeromorphicAt (cuspFunction q fun τ ↦ (shiftProd q g τ).coeff i) 0 :=
    (meromorphicAt_and_laurent_coeff_prod q _ _ hmer_rep i).1
  have hper_coeff (i : ℕ) :
      Function.Periodic ((fun τ ↦ (shiftProd q g τ).coeff i) ∘ ofComplex) 1 :=
    periodic_shiftProd_coeff hq hg_per i
  have hmer_coeff_1 (i : ℕ) :
      MeromorphicAt (cuspFunction 1 fun τ ↦ (shiftProd q g τ).coeff i) 0 := by
    refine meromorphicAt_cuspFunction_of_pnat_mul one_pos (hper_coeff i)
      (mdiff_coeff_shiftProd hg_hol i) dq ?_
    simpa [dq] using hmer_coeff_q i
  have hexpand_coeff (i : ℕ) :
      laurentQExpansion q (fun τ ↦ (shiftProd q g τ).coeff i) =
        LaurentSeries.expand ℂ dq (laurentQExpansion 1 (fun τ ↦ (shiftProd q g τ).coeff i)) := by
    simpa [dq] using laurentQExpansion_pnat_mul (hper_coeff i) (hmer_coeff_1 i) dq
  let iA : R →+* CycOver R q := algebraMap R (CycOver R q)
  let G_A : LaurentSeries (CycOver R q) := HahnSeries.mapRingHom iA GSeries
  let Q_A : Polynomial (LaurentSeries (CycOver R q)) :=
    ∏ k : Fin q, (Polynomial.X -
      Polynomial.C (TauCeti.LaurentSeries.rescale (zUnit R q hq ^ (k : ℕ)) G_A))
  have hmap_toC : ∀ i, HahnSeries.mapRingHom (cycToComplex R q hq) (Q_A.coeff i) =
      laurentQExpansion q (fun τ ↦ (shiftProd q g τ).coeff i) := fun i ↦ by
    have hGA_toC : HahnSeries.mapRingHom (cycToComplex R q hq) G_A = laurentQExpansion 1 g := by
      rw [← hGser]
      change (HahnSeries.mapRingHom (cycToComplex R q hq)).comp
        (HahnSeries.mapRingHom iA) GSeries = _
      rw [← HahnSeries.mapRingHom_comp, cycToComplex_comp]
    have hz_toC :
        Units.map (cycToComplex R q hq).toMonoidHom (zUnit R q hq) = zetaUnitC q := by
      apply Units.ext
      rw [Units.coe_map]
      exact (cycToComplex_zRoot R q hq).trans (coe_zetaUnitC q).symm
    have hpoly_toC : Q_A.map (HahnSeries.mapRingHom (cycToComplex R q hq)) =
        ∏ b : Fin q, (Polynomial.X - Polynomial.C (laurentQExpansion q fun τ ↦
          g (FixedDetMatrices.toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ))) := by
      simp only [Q_A, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        mapRingHom_rescale, hGA_toC]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [(meromorphicAt_and_laurent_shiftMat b hg_per hg_mer).2, map_pow, hz_toC]
    rw [← Polynomial.coeff_map, hpoly_toC,
      ← (meromorphicAt_and_laurent_coeff_prod q _ _ hmer_rep i).2]
    rfl
  have hgal_QA : ∀ a (ha1 : 1 ≤ a) (ha2 : a < q),
      Q_A.map (HahnSeries.mapRingHom (galoisEnd R q hq a ha1 ha2)) = Q_A := by
    intro a ha1 ha2
    have hGA_fix : HahnSeries.mapRingHom (galoisEnd R q hq a ha1 ha2) G_A = G_A := by
      ext n
      simp only [G_A, HahnSeries.coeff_mapRingHom, iA]
      exact galoisEnd_algebraMap R hq ha1 ha2 _
    have hz_map : Units.map (galoisEnd R q hq a ha1 ha2).toMonoidHom (zUnit R q hq) =
        zUnit R q hq ^ a := by
      apply Units.ext
      simp [coe_zUnit, galoisEnd_zRoot]
    simp only [Q_A, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      mapRingHom_rescale, hGA_fix]
    have hbij := mul_mod_bijOn hq ha1 ha2
    refine Finset.prod_bij'
      (fun k _ ↦ ⟨(a * (k : ℕ)) % q, Nat.mod_lt _ hq.pos⟩)
      (fun j _ ↦ ⟨(hbij.2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))).choose,
        Finset.mem_range.mp (Finset.mem_coe.mp
          (hbij.2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))).choose_spec.1)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by
        apply Fin.ext
        have hk := Finset.mem_coe.mpr (Finset.mem_range.mpr k.isLt)
        have h1 := hbij.1 hk
        exact hbij.2.1 (hbij.2.2 h1).choose_spec.1 hk (hbij.2.2 h1).choose_spec.2)
      (fun j _ ↦ by
        apply Fin.ext
        exact (hbij.2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))).choose_spec.2)
      (fun k _ ↦ by
        have hu : (zUnit R q hq ^ a) ^ (k : ℕ) = zUnit R q hq ^ ((a * (k : ℕ)) % q) := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
            coe_zUnit, ← pow_mul, zRoot_pow_mod R q]
        rw [map_pow, hz_map, hu])
  let rescaleZ : LaurentSeries (CycOver R q) →+* LaurentSeries (CycOver R q) :=
    (TauCeti.LaurentSeries.rescale (zUnit R q hq)).toRingHom
  have htrans_QA : Q_A.map rescaleZ = Q_A := by
    simp only [Q_A, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij'
      (fun k _ ↦ ⟨((k : ℕ) + 1) % q, Nat.mod_lt _ hq.pos⟩)
      (fun j _ ↦ ⟨((j : ℕ) + (q - 1)) % q, Nat.mod_lt _ hq.pos⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by
        apply Fin.ext
        have hk := k.isLt; have hpos := hq.pos
        dsimp only
        rw [Nat.mod_add_mod, show (k : ℕ) + 1 + (q - 1) = (k : ℕ) + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk])
      (fun j _ ↦ by
        apply Fin.ext
        have hj := j.isLt; have hpos := hq.pos
        dsimp only
        rw [Nat.mod_add_mod, show (j : ℕ) + (q - 1) + 1 = (j : ℕ) + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj])
      (fun k _ ↦ by
        change Polynomial.X - Polynomial.C (TauCeti.LaurentSeries.rescale (zUnit R q hq)
            (TauCeti.LaurentSeries.rescale (zUnit R q hq ^ (k : ℕ)) G_A)) = _
        have hcomp : TauCeti.LaurentSeries.rescale (zUnit R q hq)
            (TauCeti.LaurentSeries.rescale (zUnit R q hq ^ (k : ℕ)) G_A) =
            TauCeti.LaurentSeries.rescale (zUnit R q hq ^ (((k : ℕ) + 1) % q)) G_A := by
          rw [← AlgEquiv.mul_apply, ← map_mul]
          have hu : zUnit R q hq * zUnit R q hq ^ (k : ℕ) =
              zUnit R q hq ^ (((k : ℕ) + 1) % q) := by
            apply Units.ext
            rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_zUnit,
              ← pow_succ', zRoot_pow_mod R q]
          rw [hu]
        rw [hcomp])
  have hcoeff_mem : ∀ i n, ∃ r : R, iA r = (Q_A.coeff i).coeff n := fun i n ↦ by
    refine exists_algebraMap_of_galoisEnd_eq R hq fun a ha1 ha2 ↦ ?_
    have h1 := congrArg (fun Q : Polynomial (LaurentSeries (CycOver R q)) ↦ (Q.coeff i).coeff n)
      (hgal_QA a ha1 ha2)
    simpa [Polynomial.coeff_map, HahnSeries.coeff_mapRingHom] using h1
  have hcoeff_zero_of_not_dvd : ∀ i n, ¬ ((q : ℤ) ∣ n) → (Q_A.coeff i).coeff n = 0 := by
    intro i n hndvd
    obtain ⟨r, hr⟩ := hcoeff_mem i n
    have ht := congrArg (fun Q : Polynomial (LaurentSeries (CycOver R q)) ↦ (Q.coeff i).coeff n)
      htrans_QA
    rw [Polynomial.coeff_map] at ht
    have hcoeff_t : (rescaleZ (Q_A.coeff i)).coeff n =
        ((zUnit R q hq ^ n : (CycOver R q)ˣ) : CycOver R q) * (Q_A.coeff i).coeff n :=
      TauCeti.LaurentSeries.coeff_rescale (zUnit R q hq) (Q_A.coeff i) n
    rw [hcoeff_t, zUnit_zpow_eq_mod R hq n, ← hr] at ht
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have hmod_ne : n % (q : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    have hmod_nn := Int.emod_nonneg n hqpos.ne'
    have hmod_lt := Int.emod_lt_of_pos n hqpos
    have hr0 : r = 0 := eq_zero_of_zRoot_pow_mul_eq R hq (by omega) (by omega) ht
    rw [← hr, hr0, map_zero]
  have h0lt : 0 < (cycPB R q hq).dim := by rw [cycPB_dim R hq]; have := hq.two_le; omega
  let coord0 : ZeroHom (CycOver R q) R :=
    ⟨fun x ↦ (cycPB R q hq).basis.repr x ⟨0, h0lt⟩, by simp⟩
  let cR : ℕ → LaurentSeries R := fun i ↦
    (LaurentSeries.contract dq (Q_A.coeff i) ⟨0, hq.pos⟩).map coord0
  have hQA_eq_expand : ∀ i,
      Q_A.coeff i = LaurentSeries.expand (CycOver R q) dq (HahnSeries.mapRingHom iA (cR i)) := by
    intro i
    ext n
    by_cases hdvd : ((dq : ℕ) : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      rw [LaurentSeries.coeff_expand_mul, HahnSeries.coeff_mapRingHom]
      obtain ⟨r, hr⟩ := hcoeff_mem i ((dq : ℕ) * m)
      have hcoord : (cR i).coeff m = r := by
        change coord0 ((LaurentSeries.contract dq (Q_A.coeff i) ⟨0, hq.pos⟩).coeff m) = r
        rw [LaurentSeries.coeff_contract]
        simp only [Nat.cast_zero, add_zero, coord0, ZeroHom.coe_mk, ← hr, iA,
          cycPB_repr_algebraMap R hq]
        simp
      rw [hcoord, hr]
    · rw [LaurentSeries.coeff_expand_of_not_dvd dq _ hdvd]
      exact hcoeff_zero_of_not_dvd i n (by simpa [dq] using hdvd)
  refine ⟨hmer_coeff_1, cR, ?_, ?_⟩
  · intro i
    apply LaurentSeries.expand_injective dq
    rw [← hexpand_coeff i, ← hmap_toC i, hQA_eq_expand i, LaurentSeries.mapRingHom_expand]
    congr 1
    symm
    change (HahnSeries.mapRingHom (cycToComplex R q hq)).comp (HahnSeries.mapRingHom iA) (cR i) = _
    rw [← HahnSeries.mapRingHom_comp, cycToComplex_comp]
  · intro φ i
    let G_mod : LaurentSeries (ZMod q) := HahnSeries.mapRingHom φ GSeries
    have hGA_toZ : HahnSeries.mapRingHom (cycToZMod R φ) G_A = G_mod := by
      change (HahnSeries.mapRingHom (cycToZMod R φ)).comp (HahnSeries.mapRingHom iA) GSeries = _
      rw [← HahnSeries.mapRingHom_comp, cycToZMod_comp]
    have hz_toZ : Units.map (cycToZMod R φ).toMonoidHom (zUnit R q hq) = 1 := by
      apply Units.ext
      simp [coe_zUnit, cycToZMod_zRoot]
    have hexp_card : LaurentSeries.expand (ZMod q) dq G_mod = G_mod ^ q := by
      simpa [dq, ZMod.card] using
        FiniteField.LaurentSeries.expand_card dq (by simp [dq, ZMod.card]) G_mod
    have hcharLS : CharP (LaurentSeries (ZMod q)) q := ⟨fun n ↦ by
      rw [← CharP.cast_eq_zero_iff (ZMod q) q n]
      constructor
      · intro hn
        have h0 := congrArg (fun x : LaurentSeries (ZMod q) ↦ x.coeff 0) hn
        rw [← map_natCast (HahnSeries.C : ZMod q →+* LaurentSeries (ZMod q)),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
        exact h0
      · intro hn
        rw [← map_natCast (HahnSeries.C : ZMod q →+* LaurentSeries (ZMod q)), hn, map_zero]⟩
    have hcharPoly : CharP (Polynomial (LaurentSeries (ZMod q))) q := ⟨fun n ↦ by
      rw [← CharP.cast_eq_zero_iff (LaurentSeries (ZMod q)) q n,
        ← map_natCast (Polynomial.C : LaurentSeries (ZMod q) →+* _)]
      exact Polynomial.C_eq_zero⟩
    have hpoly_toZ : Q_A.map (HahnSeries.mapRingHom (cycToZMod R φ)) =
        (Polynomial.X ^ q - Polynomial.C G_mod).map
          (LaurentSeries.expand (ZMod q) dq : LaurentSeries (ZMod q) →+* _) := by
      simp only [Q_A, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_pow, mapRingHom_rescale, hGA_toZ]
      have hprod1 : ∏ k : Fin q, (Polynomial.X -
          Polynomial.C (TauCeti.LaurentSeries.rescale
            (Units.map (cycToZMod R φ).toMonoidHom (zUnit R q hq ^ (k : ℕ))) G_mod)) =
          (Polynomial.X - Polynomial.C G_mod) ^ q := by
        have h1 : ∀ k : Fin q,
            Units.map (cycToZMod R φ).toMonoidHom (zUnit R q hq ^ (k : ℕ)) = 1 :=
          fun k ↦ by rw [map_pow, hz_toZ, one_pow]
        calc ∏ k : Fin q, (Polynomial.X -
              Polynomial.C (TauCeti.LaurentSeries.rescale
                (Units.map (cycToZMod R φ).toMonoidHom (zUnit R q hq ^ (k : ℕ))) G_mod))
            = ∏ _k : Fin q, (Polynomial.X - Polynomial.C G_mod) :=
              Finset.prod_congr rfl fun k _ ↦ by rw [h1 k, map_one, AlgEquiv.one_apply]
          _ = (Polynomial.X - Polynomial.C G_mod) ^ q := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod1, sub_pow_char, ← map_pow, ← hexp_card]
      rfl
    apply LaurentSeries.expand_injective dq
    have h1 := congrArg (fun Q ↦ Q.coeff i) hpoly_toZ
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hQA_eq_expand i,
      LaurentSeries.mapRingHom_expand] at h1
    have hcompZ :
        HahnSeries.mapRingHom (cycToZMod R φ) (HahnSeries.mapRingHom iA (cR i)) =
        HahnSeries.mapRingHom φ (cR i) := by
      change (HahnSeries.mapRingHom (cycToZMod R φ)).comp (HahnSeries.mapRingHom iA) (cR i) = _
      rw [← HahnSeries.mapRingHom_comp, cycToZMod_comp]
    rw [hcompZ] at h1
    exact h1

/-- **Kronecker congruence on `1`-periodic `q`-expansions for `cyclicIsogenyPolynomial ℓ f`**:
for any integral domain `R` of characteristic zero, any prime `ℓ`, and any holomorphic `1`-periodic
`f` with `q`-expansion `FSeries ∈ LaurentSeries R`, the coefficients of `cyclicIsogenyPolynomial ℓ f`
are meromorphic at `i∞`, have `1`-periodic `q`-expansions `cR i ∈ LaurentSeries R`, and under any
`φ : R →+* ZMod ℓ` reduce to the coefficients of
`(X - C (F_mod ^ ℓ)) * (X ^ ℓ - C F_mod)`. -/
theorem cyclicIsogenyPolynomial_laurent_descent_and_kronecker {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Algebra R ℂ] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) {f : ℍ → ℂ} (hf_hol : MDiff f)
    (hf_per : Function.Periodic (f ∘ ofComplex) 1) (hf_mer : MeromorphicAt (cuspFunction 1 f) 0)
    (FSeries : LaurentSeries R)
    (hFser : HahnSeries.mapRingHom (algebraMap R ℂ) FSeries = laurentQExpansion 1 f) :
    (∀ i, MeromorphicAt (cuspFunction 1 fun τ ↦ (cyclicIsogenyPolynomial ℓ f τ).coeff i) 0) ∧
    ∃ cR : ℕ → LaurentSeries R,
      (∀ i, HahnSeries.mapRingHom (algebraMap R ℂ) (cR i) =
        laurentQExpansion 1 (fun τ ↦ (cyclicIsogenyPolynomial ℓ f τ).coeff i)) ∧
      (∀ (φ : R →+* ZMod ℓ) (i : ℕ), HahnSeries.mapRingHom φ (cR i) =
        ((Polynomial.X - Polynomial.C (HahnSeries.mapRingHom φ FSeries ^ ℓ)) *
          (Polynomial.X ^ ℓ - Polynomial.C (HahnSeries.mapRingHom φ FSeries))).coeff i) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let dℓ : ℕ+ := ⟨ℓ, hℓ.pos⟩
  obtain ⟨hmer_sh, cSh, hcSh_C, hcSh_Z⟩ :=
    shiftProd_laurent_descent hℓ hf_hol hf_per hf_mer FSeries hFser
  obtain ⟨hmer_inf, hlau_inf⟩ := meromorphicAt_and_laurent_infMat (q := ℓ) hf_per hf_mer
  let fInf : ℍ → ℂ := fun τ ↦
    f (FixedDetMatrices.toGLReal (natCast_int_ne_zero ℓ) (infMat ℓ) • τ)
  let cInf : LaurentSeries R := LaurentSeries.expand R dℓ FSeries
  have hcInf_C : HahnSeries.mapRingHom (algebraMap R ℂ) cInf = laurentQExpansion 1 fInf := by
    rw [hlau_inf, ← hFser]
    exact LaurentSeries.mapRingHom_expand (algebraMap R ℂ) dℓ FSeries
  have hcoeff_split : ∀ i : ℕ,
      (fun τ : ℍ ↦ (cyclicIsogenyPolynomial ℓ f τ).coeff i) =
        match i with
        | 0 => -(fInf * fun τ ↦ (shiftProd ℓ f τ).coeff 0)
        | k + 1 => (fun τ ↦ (shiftProd ℓ f τ).coeff k) -
            (fInf * fun τ ↦ (shiftProd ℓ f τ).coeff (k + 1)) := fun i ↦ by
    funext τ
    rw [cyclicIsogenyPolynomial_eq_mul_shiftProd hℓ f τ, sub_mul, Polynomial.coeff_sub]
    cases i with
    | zero =>
      simp [fInf, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero]
    | succ k =>
      simp [fInf, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  let cR : ℕ → LaurentSeries R
    | 0 => -(cInf * cSh 0)
    | k + 1 => cSh k - cInf * cSh (k + 1)
  have hmer_all : ∀ i,
      MeromorphicAt (cuspFunction 1 fun τ ↦ (cyclicIsogenyPolynomial ℓ f τ).coeff i) 0 := fun i ↦ by
    rw [hcoeff_split i]
    cases i with
    | zero =>
      exact meromorphicAt_cuspFunction_neg (meromorphicAt_cuspFunction_mul hmer_inf (hmer_sh 0))
    | succ k =>
      exact meromorphicAt_cuspFunction_sub (hmer_sh k)
        (meromorphicAt_cuspFunction_mul hmer_inf (hmer_sh (k + 1)))
  refine ⟨hmer_all, cR, ?_, ?_⟩
  · intro i
    rw [hcoeff_split i]
    cases i with
    | zero =>
      dsimp only [cR]
      rw [map_neg, map_mul, hcInf_C, hcSh_C 0,
        laurentQExpansion_neg (meromorphicAt_cuspFunction_mul hmer_inf (hmer_sh 0)),
        laurentQExpansion_mul hmer_inf (hmer_sh 0)]
    | succ k =>
      dsimp only [cR]
      rw [map_sub, map_mul, hcInf_C, hcSh_C k, hcSh_C (k + 1),
        laurentQExpansion_sub (hmer_sh k) (meromorphicAt_cuspFunction_mul hmer_inf (hmer_sh (k + 1))),
        laurentQExpansion_mul hmer_inf (hmer_sh (k + 1))]
  · intro φ i
    let F_mod : LaurentSeries (ZMod ℓ) := HahnSeries.mapRingHom φ FSeries
    have hcInf_Z : HahnSeries.mapRingHom φ cInf = F_mod ^ ℓ := by
      rw [show cInf = LaurentSeries.expand R dℓ FSeries from rfl,
        LaurentSeries.mapRingHom_expand]
      simpa [dℓ, ZMod.card] using
        FiniteField.LaurentSeries.expand_card dℓ (by simp [dℓ, ZMod.card]) F_mod
    rw [sub_mul, Polynomial.coeff_sub]
    cases i with
    | zero =>
      dsimp only [cR]
      rw [map_neg, map_mul, hcInf_Z, hcSh_Z φ 0, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
        zero_mul, zero_sub, Polynomial.coeff_C_mul]
    | succ k =>
      dsimp only [cR]
      rw [map_sub, map_mul, hcInf_Z, hcSh_Z φ k, hcSh_Z φ (k + 1), Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul]

end TauTrack.HeegnerBridge.Congruence
