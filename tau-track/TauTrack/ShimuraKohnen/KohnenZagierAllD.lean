module

public import TauTrack.ShimuraKohnen.AdjointAllD
public import TauTrack.ShimuraKohnen.LiftCuspAllD
public import TauTrack.ShimuraKohnen.PoincarePairingN
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import all TauTrack.S54.Gauss32
import all TauTrack.ShimuraKohnen.LiftIntegral
import all TauTrack.ShimuraKohnen.LiftIntegralD
import all TauTrack.ShimuraKohnen.PeterssonNorms
import all TauTrack.ShimuraKohnen.PoincarePairingN
import all TauTrack.ShimuraKohnen.TwistAllD
import all TauTrack.ShimuraKohnen.TwistCentral
import all TauTrack.Siegel.JacobiBound
import all TauTrack.Siegel.JacobiDimEq
import all TauTrack.Siegel.JacobiIndexOne
import all TauTrack.Siegel.PhiTenForm

/-!
# Uniform Kohnen–Zagier for `ΔE₆` across all negative fundamental discriminants `D < 0`

Phase E of uniform Kohnen–Zagier (`docs/CS-KZ-GENERAL-D.md`), mirroring `KohnenZagierM3.lean`
uniformly for every negative fundamental discriminant `D < 0` (`hD : Int.IsFundamentalDiscr D`,
`hDneg : D < 0`), unconditionally and with no nonvanishing assumption on `hTen.coeff |D|`:

  `c(|D|)² / ⟨h, h⟩ = (8!/π⁹) |D|^{17/2} L(ΔE₆ ⊗ χ_D, 9) / ⟨ΔE₆, ΔE₆⟩`.

* **Reality of `hTen.coeff N`.** `conj_etaProd` (`conj (etaProd q) = etaProd (conj q)` on
  `|q| < 1`), `conj_iteratedDeriv_etaProd`, `im_etaCoef`, `im_phiKappa`, `im_phiCoef`, `im_phiC0`,
  **`im_hTen_coeff`**, and `conj_hTen_coeff`.
* **Reality of `L(ΔE₆ ⊗ χ_D, 9)`.** `sign_neg_allD`, `L_deltaE6_chiD_nine`,
  `summable_cvTermAllD`, `im_cvTermAllD`, and **`L_deltaE6_chiD_nine_im_eq_zero`**.
* **Pairing `P_{|D|}` with `Φ*_D(ΔE₆)`.** `rD_idx`, `nD_idx`, `four_mul_nD_sub_rD_sq`,
  `three_le_four_mul_nD_sub_rD_sq`, `compY_muD_adjPairAllD`, `bAdjAllD`, `conj_bAdjAllD`,
  `adjPairAllD_fourier`, and **`integral_fdo_uWN_adjAllD`**.
* **Headline theorem.** **`kohnenZagierAllD`** (uniform in `D < 0`, valid even when
  `hTen.coeff |D| = 0`).
* **Waldspurger / Kohnen–Zagier corollaries.** **`L_deltaE6_chiD_nine_re_eq`**,
  **`L_deltaE6_chiD_nine_nonneg`**, **`L_deltaE6_chiD_nine_pos_iff`**,
  **`L_deltaE6_chiD_nine_ne_zero_iff`**, **`L_deltaE6_chiD_nine_ratio`**, and
  **`L_deltaE6_chiD_nine_div_neg_three`**.

No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen

open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Reality of the Fourier coefficients `hTen.coeff N` -/

theorem conj_etaProd {q : ℂ} (hq : ‖q‖ < 1) : conj (etaProd q) = etaProd (conj q) := by
  have hm := ModularForm.multipliable_one_sub_pow hq
  have hp : HasProd (fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ 18) (etaProd q) := by
    rw [etaProd, hm.tprod_pow 18]
    exact hm.hasProd.pow 18
  have hpc : HasProd (fun n : ℕ ↦ conj ((1 - q ^ (n + 1)) ^ 18)) (conj (etaProd q)) :=
    hp.map (starRingEnd ℂ) Complex.continuous_conj
  have hfun : (fun n : ℕ ↦ conj ((1 - q ^ (n + 1)) ^ 18)) =
      fun n : ℕ ↦ (1 - (conj q) ^ (n + 1)) ^ 18 := by
    funext n
    simp only [map_pow, map_sub, map_one]
  rw [hfun] at hpc
  exact hpc.tprod_eq.symm

theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {L z : ℂ} (hf : HasDerivAt f L (conj z)) :
    HasDerivAt (fun w ↦ conj (f (conj w))) (conj L) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hT : Tendsto (fun t : ℂ ↦ conj t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := Complex.continuous_conj.tendsto 0
      rw [map_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have h1 := (Complex.continuous_conj.tendsto L).comp (hf.comp hT)
  refine h1.congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    Complex.conj_conj]

theorem differentiableOn_iteratedDeriv_etaProd (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j etaProd) (Metric.ball 0 1) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact ModularForm.differentiableOn_tprod_one_sub_pow_pow 18
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv Metric.isOpen_ball

theorem conj_iteratedDeriv_etaProd (j : ℕ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      conj (iteratedDeriv j etaProd (conj z)) = iteratedDeriv j etaProd z := by
  induction j with
  | zero =>
    intro z hz
    simp only [iteratedDeriv_zero]
    have hzc : ‖conj z‖ < 1 := by simpa [Complex.norm_conj] using hz
    rw [conj_etaProd hzc, Complex.conj_conj]
  | succ j ih =>
    intro z hz
    have hzc : conj z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Complex.norm_conj] using hz
    have hdiff : DifferentiableAt ℂ (iteratedDeriv j etaProd) (conj z) :=
      (differentiableOn_iteratedDeriv_etaProd j).differentiableAt (Metric.isOpen_ball.mem_nhds hzc)
    have hd := (hasDerivAt_conj_comp_conj hdiff.hasDerivAt).deriv
    have hev : (fun w ↦ conj (iteratedDeriv j etaProd (conj w))) =ᶠ[𝓝 z]
        iteratedDeriv j etaProd :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1,
        Metric.isOpen_ball.mem_nhds hz, fun w hw ↦ ih w hw⟩
    rw [iteratedDeriv_succ, ← hev.deriv_eq, hd]

theorem conj_etaCoef (j : ℕ) : conj (etaCoef j) = etaCoef j := by
  have h0 := conj_iteratedDeriv_etaProd j 0 (Metric.mem_ball_self one_pos)
  rw [map_zero] at h0
  unfold etaCoef
  rw [map_mul, map_inv₀, map_natCast, h0]

theorem im_etaCoef (j : ℕ) : (etaCoef j).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_etaCoef j)

theorem im_phiKappa (x : ℕ × ℤ × ℤ) : (phiKappa x).im = 0 := by
  unfold phiKappa
  have hexp : (cexp (π * I * ((x.2.1 : ℂ) + x.2.2 + 1))).im = 0 := by
    have h1 : π * I * ((x.2.1 : ℂ) + x.2.2 + 1) =
        ((((x.2.1 + x.2.2 + 1 : ℤ) : ℝ) * π : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [h1, Complex.exp_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero, Real.sin_int_mul_pi, mul_zero]
  rw [Complex.neg_im, Complex.mul_im, im_etaCoef, hexp]
  ring

theorem summable_phiKappa_fiber (n r : ℤ) :
    Summable fun x : {x : ℕ × ℤ × ℤ // phiIdx x = (n, r)} ↦ phiKappa x.1 := by
  have h := (hasSum_phiTen_triple (τ := I) (by simp) 0).summable.subtype
    (fun x ↦ phiIdx x = (n, r))
  set E : ℂ := cexp (2 * π * I * ((n : ℂ) * I + r * 0))
  have h1 : Summable fun c : {x : ℕ × ℤ × ℤ // phiIdx x = (n, r)} ↦ phiKappa c.1 * E :=
    h.congr fun c ↦ by simp only [Function.comp_apply, c.2, E]
  refine (h1.mul_right E⁻¹).congr fun c ↦ ?_
  rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

theorem im_phiCoef (n r : ℤ) : (phiCoef n r).im = 0 := by
  rw [phiCoef, Complex.im_tsum (summable_phiKappa_fiber n r)]
  simp_rw [im_phiKappa]
  simp

theorem im_phiC0 (N : ℤ) : (phiC0 N).im = 0 := by
  unfold phiC0 indexOneC
  split_ifs <;> simp [im_phiCoef]

/-- **Every Fourier coefficient `hTen.coeff N` of `φ_{10,1}` is real.** -/
theorem im_hTen_coeff (N : ℤ) : (hTen.coeff N).im = 0 := by
  rw [hTen_coeff]
  unfold phiTenCoeff discPart
  split_ifs <;> simp [im_phiC0]

theorem conj_hTen_coeff (N : ℤ) : conj (hTen.coeff N) = hTen.coeff N :=
  Complex.conj_eq_iff_im.mpr (im_hTen_coeff N)

/-! ## `L(ΔE₆ ⊗ χ_D, 9)` is real for every negative fundamental discriminant `D < 0` -/

theorem sign_neg_allD {D : ℤ} (hDneg : D < 0) : (-1 : ℂ) ^ (8 + 1) * (D.sign : ℂ) = 1 := by
  rw [Int.sign_eq_neg_one_of_neg hDneg]
  norm_num

/-- `L(ΔE₆ ⊗ χ_D, 9) = 2 (2π/|D|)⁹ / 8! · Σⱼ χ_D(j) τ₁₈(j) G₈(2πj/|D|)`. -/
theorem L_deltaE6_chiD_nine {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 =
      2 * (2 * (π : ℂ) / D.natAbs) ^ 9 / (Nat.factorial 8 : ℂ) *
        ∑' j : ℕ, chiD hD j * dE6 j * (Gint 8 (j * (2 * π / D.natAbs)) : ℂ) := by
  have h := L_twistOne_chiD_center hD (n := 8) deltaE6 (sign_neg_allD hDneg) eighteen_pos
  simp only [coeff_deltaE6] at h
  rw [show (9 : ℂ) = ((8 : ℕ) : ℂ) + 1 by norm_num, h]

theorem summable_cvTermAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] :
    Summable fun j : ℕ ↦ chiD hD j * dE6 j * (Gint 8 (j * (2 * π / D.natAbs)) : ℂ) := by
  have h := summable_integral_norm_axisTerm (twistOne (chiD hD) deltaE6) (n := 8) (by norm_num)
  refine Summable.of_norm ?_
  refine h.congr fun j ↦ ?_
  rw [integral_norm_axisTerm, coeff_twistOne, coeff_deltaE6, xN_sq, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Gint_nonneg 8 _)]

theorem im_cvTermAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] (j : ℕ) :
    (chiD hD j * dE6 j * (Gint 8 (j * (2 * π / D.natAbs)) : ℂ)).im = 0 := by
  simp [dE6_eq_coeff, chiD, fundamentalDiscriminantCharCast, MulChar.ringHomComp_apply]

/-- **`L(ΔE₆ ⊗ χ_D, 9)` is real for every negative fundamental discriminant `D < 0`.** -/
theorem L_deltaE6_chiD_nine_im_eq_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    (ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).im = 0 := by
  have hc : 2 * (2 * (π : ℂ) / D.natAbs) ^ 9 / (Nat.factorial 8 : ℂ) =
      ((2 * (2 * π / D.natAbs) ^ 9 / (Nat.factorial 8 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have him :
      (∑' j : ℕ, chiD hD j * dE6 j * (Gint 8 (j * (2 * π / D.natAbs)) : ℂ)).im = 0 := by
    rw [Complex.im_tsum (summable_cvTermAllD hD)]
    simp_rw [im_cvTermAllD hD]
    simp
  rw [L_deltaE6_chiD_nine hD hDneg, hc, Complex.im_ofReal_mul, him, mul_zero]

/-! ## Pairing `P_{|D|}` with `Φ*_D(ΔE₆)` -/

/-- Poincaré index `r = μ_D ∈ {0, 1}` (`0` if `4 ∣ D`, `1` if `D ≡ 1 (mod 4)`). -/
def rD_idx (D : ℤ) : ℤ := muD D

/-- Poincaré index `n = (|D| + μ_D) / 4`, satisfying `4n − r² = |D|`. -/
def nD_idx (D : ℤ) : ℤ := ((D.natAbs : ℤ) + muD D) / 4

theorem four_mul_nD_sub_rD_sq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    4 * nD_idx D - (muD D) ^ 2 = (D.natAbs : ℤ) := by
  have h4 := hD.emod_four_eq_zero_or_one
  have hD_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le
    omega
  unfold nD_idx muD
  rcases h4 with h0 | h1
  · simp only [h0, ↓reduceIte]
    omega
  · simp only [show D % 4 ≠ 0 by omega, ↓reduceIte]
    omega

theorem three_le_four_mul_nD_sub_rD_sq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    (3 : ℤ) ≤ 4 * nD_idx D - (muD D) ^ 2 := by
  rw [four_mul_nD_sub_rD_sq hD hDneg]
  exact_mod_cast three_le_natAbs_of_neg hD hDneg

theorem compY_muD_adjPairAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (τ : ℂ) :
    compY (muD D) (adjPairAllD D hD hDneg).Y0 (adjPairAllD D hD hDneg).Y1 τ =
      (kdD D hD hDneg).adjC (muD D) τ := by
  rcases muD_cases D with h0 | h1
  · simp only [h0, compY, show Even (0 : ℤ) by decide, ↓reduceIte]; rfl
  · simp only [h1, compY, show ¬Even (1 : ℤ) by decide, ↓reduceIte]; rfl

/-- `b_D = (|D|/2)⁹ · 8!/π⁹ · L(ΔE₆ ⊗ χ_D, 9)`. -/
noncomputable def bAdjAllD (D : ℤ) (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] : ℂ :=
  ((D.natAbs : ℂ) / 2) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
    ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9

theorem conj_bAdjAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] : conj (bAdjAllD D hD) = bAdjAllD D hD := by
  have hLc : conj (ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9) =
      ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 :=
    Complex.conj_eq_iff_im.mpr (L_deltaE6_chiD_nine_im_eq_zero hD hDneg)
  unfold bAdjAllD
  simp only [map_mul, map_div₀, map_pow, hLc, Complex.conj_ofReal, map_natCast, map_ofNat]

theorem adjPairAllD_fourier {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1,
        compY (muD D) (adjPairAllD D hD hDneg).Y0 (adjPairAllD D hD hDneg).Y1 (x + y * I) *
        cexp (-(2 * π * I * (((4 * nD_idx D - muD D ^ 2 : ℤ) : ℂ) * x / 4))) =
      bAdjAllD D hD * Real.exp (-(π * ((4 * nD_idx D - muD D ^ 2 : ℤ) : ℝ) * y / 2)) := by
  have h := adjFourierAllD_deltaE6 hD hDneg hy
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at h
  simp only [compY_muD_adjPairAllD, four_mul_nD_sub_rD_sq hD hDneg, Int.cast_natCast]
  exact h

/-- **`∫_{𝒟ᵒ} (v^{19/2}/2)(P_{|D|,0} Ā₀ + P_{|D|,1} Ā₁) dμ = b̄_D κ_{|D|}`**
for `A = Φ*_D(ΔE₆)`. -/
theorem integral_fdo_uWN_adjAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    ∫ τ in ModularGroup.fdo,
        uWN (adjPairAllD D hD hDneg) (nD_idx D) (muD D)
          (three_le_four_mul_nD_sub_rD_sq hD hDneg) τ =
      conj (bAdjAllD D hD) * (kappaN D.natAbs : ℂ) := by
  have hcont : Continuous fun τ : ℍ ↦
      compY (muD D) (adjPairAllD D hD hDneg).Y0 (adjPairAllD D hD hDneg).Y1 τ := by
    have heq : (fun τ : ℍ ↦
          compY (muD D) (adjPairAllD D hD hDneg).Y0 (adjPairAllD D hD hDneg).Y1 τ) =
        fun τ : ℍ ↦ (kdD D hD hDneg).adjC (muD D) τ :=
      funext fun τ ↦ compY_muD_adjPairAllD hD hDneg τ
    rw [heq]
    exact (kdD D hD hDneg).continuous_adjC (muD D)
  have h := integral_fdo_uWN (Y := adjPairAllD D hD hDneg) (n := nD_idx D) (r := muD D)
    (three_le_four_mul_nD_sub_rD_sq hD hDneg) hcont (bAdjAllD D hD)
    fun _ hy ↦ adjPairAllD_fourier hD hDneg hy
  simpa [four_mul_nD_sub_rD_sq hD hDneg] using h

/-! ## Uniform Kohnen–Zagier formula for all negative fundamental discriminants `D < 0` -/

theorem rpow_seventeen_half_mul_rD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    (((D.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) * rD D = (D.natAbs : ℂ) ^ 9 := by
  have ht : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have h : (D.natAbs : ℝ) ^ ((17 : ℝ) / 2) * Real.sqrt D.natAbs = (D.natAbs : ℝ) ^ 9 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht,
      show (17 : ℝ) / 2 + 1 / 2 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) h
  push_cast at hC
  exact hC

/-- **Uniform Kohnen–Zagier formula for `ΔE₆` across all negative fundamental discriminants
`D < 0`** (unconditional, valid even when `hTen.coeff |D| = 0`):
`c(|D|)² / ⟨h, h⟩ = (8!/π⁹) |D|^{17/2} L(ΔE₆ ⊗ χ_D, 9) / ⟨ΔE₆, ΔE₆⟩`. -/
theorem kohnenZagierAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    hTen.coeff D.natAbs ^ 2 / (plusPet hTen : ℂ) =
      (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 *
        (((D.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 / (petOne deltaE6 : ℂ) := by
  have hN := three_le_four_mul_nD_sub_rD_sq hD hDneg
  have hdisc := four_mul_nD_sub_rD_sq hD hDneg
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have h7 := integral_fdo_uWN_adjAllD hD hDneg
  obtain ⟨β, hβcomp, hβeq⟩ := pjPlusN_eq_smul (nD_idx D) (muD D) hN
  have hadj := lift_adjoint_allD D hD hDneg (lam := 9) hTen (k := ((2 * 8 + 2 : ℕ) : ℤ))
    (by norm_num) deltaE6
  have hu : ∀ τ : ℍ, uWN (adjPairAllD D hD hDneg) (nD_idx D) (muD D) hN τ = (β / 2) *
      ((hTen.hMu0 τ * conj ((kdD D hD hDneg).adjMu 9 0 deltaE6 τ) +
        hTen.hMu1 τ * conj ((kdD D hD hDneg).adjMu 9 1 deltaE6 τ)) *
        ((τ.im ^ (((9 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro τ
    obtain ⟨e0, e1⟩ := hβcomp τ
    have a0 : (adjPairAllD D hD hDneg).Y0 τ = (kdD D hD hDneg).adjMu 9 0 deltaE6 τ := rfl
    have a1 : (adjPairAllD D hD hDneg).Y1 τ = (kdD D hD hDneg).adjMu 9 1 deltaE6 τ := rfl
    unfold uWN
    rw [e0, e1, a0, a1, wv_eq τ.im_pos,
      show ((9 : ℕ) : ℝ) + 1 / 2 = (19 : ℝ) / 2 by norm_num]
    push_cast
    ring
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet (fun τ _ ↦ hu τ),
    integral_const_mul, ← hadj] at h7
  have hl : ∀ z : ℍ, (kdD D hD hDneg).shkLift hTen z *
        (conj (deltaE6 z) * ((z.im ^ (2 * 9) : ℝ) : ℂ)) =
      (1024 * rD D * hTen.coeff D.natAbs) *
        ((Complex.normSq (deltaE6 z) * z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) : ℝ) : ℂ) := by
    intro z
    have hz : z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) = z.im ^ (2 * 9) := by rw [zpow_natCast]
    rw [shkLiftAllD_hTen_eq hD hDneg, hz]
    push_cast
    rw [← Complex.mul_conj]
    ring
  simp only [hl] at h7
  rw [integral_const_mul, integral_complex_ofReal, conj_bAdjAllD hD hDneg] at h7
  change (β / 2) * (1024 * rD D * hTen.coeff D.natAbs * ((petOne deltaE6 : ℝ) : ℂ)) =
    bAdjAllD D hD * (kappaN D.natAbs : ℂ) at h7
  have h4 : (4 : ℝ) ^ (-((19 : ℝ) / 2)) = (2 ^ 19 : ℝ)⁻¹ := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * -((19 : ℝ) / 2) = -((19 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hdisc, conj_hTen_coeff, Int.cast_natCast, h4, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] at hβeq
  have hkap : (kappaN D.natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaN_pos htpos).ne'
  have hmul : (β * (plusPet hTen : ℂ)) *
        (512 * rD D * hTen.coeff D.natAbs * (petOne deltaE6 : ℂ)) =
      bAdjAllD D hD * (kappaN D.natAbs : ℂ) * (plusPet hTen : ℂ) := by
    linear_combination (plusPet hTen : ℂ) * h7
  rw [hβeq] at hmul
  have key : (2 ^ 9 : ℂ)⁻¹ * rD D * hTen.coeff D.natAbs ^ 2 * (petOne deltaE6 : ℂ) =
      bAdjAllD D hD * (plusPet hTen : ℂ) := by
    apply mul_left_cancel₀ hkap
    linear_combination hmul
  have hPh : (plusPet hTen : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr plusPet_hTen_pos.ne'
  have hPf : (petOne deltaE6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr petOne_deltaE6_pos.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_eq_div_iff hPh hPf]
  unfold bAdjAllD at key
  have hDpow := rpow_seventeen_half_mul_rD hD hDneg
  apply mul_right_cancel₀ (rD_ne_zero hD hDneg)
  calc hTen.coeff D.natAbs ^ 2 * (petOne deltaE6 : ℂ) * rD D
      = 2 ^ 9 * ((2 ^ 9 : ℂ)⁻¹ * rD D * hTen.coeff D.natAbs ^ 2 *
          (petOne deltaE6 : ℂ)) := by ring
    _ = 2 ^ 9 * ((((D.natAbs : ℂ) / 2) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
          ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9) * (plusPet hTen : ℂ)) := by
        rw [key]
    _ = ((Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * (D.natAbs : ℂ) ^ 9 *
          ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9) * (plusPet hTen : ℂ) := by
        rw [div_pow]; field_simp
    _ = ((Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 *
          ((((D.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) * rD D) *
          ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9) * (plusPet hTen : ℂ) := by
        rw [hDpow]
    _ = (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 *
          (((D.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
          ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 *
          (plusPet hTen : ℂ) * rD D := by ring

/-! ## Waldspurger / Kohnen–Zagier corollaries -/

/-- Explicit real-valued central `L`-value formula for every fundamental `D < 0`. -/
theorem L_deltaE6_chiD_nine_re_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    (ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).re =
      (π ^ 9 / (Nat.factorial 8 : ℝ)) * (D.natAbs : ℝ) ^ (-((17 : ℝ) / 2)) *
        (petOne deltaE6 / plusPet hTen) * (hTen.coeff D.natAbs).re ^ 2 := by
  have hkz := kohnenZagierAllD hD hDneg
  have hL : ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 =
      ((ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using L_deltaE6_chiD_nine_im_eq_zero hD hDneg
  have hc : hTen.coeff D.natAbs = ((hTen.coeff D.natAbs).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using im_hTen_coeff D.natAbs
  rw [hL, hc] at hkz
  have hre : (hTen.coeff D.natAbs).re ^ 2 / plusPet hTen =
      ((Nat.factorial 8 : ℝ) / π ^ 9 * (D.natAbs : ℝ) ^ ((17 : ℝ) / 2) / petOne deltaE6) *
        (ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).re := by
    have h1 := congrArg Complex.re hkz
    have hC1 : ((hTen.coeff D.natAbs).re : ℂ) ^ 2 / (plusPet hTen : ℂ) =
        (((hTen.coeff D.natAbs).re ^ 2 / plusPet hTen : ℝ) : ℂ) := by push_cast; ring
    have hC2 : (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 *
          (((D.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
          ((ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).re : ℂ) /
          (petOne deltaE6 : ℂ) =
        ((((Nat.factorial 8 : ℝ) / π ^ 9 * (D.natAbs : ℝ) ^ ((17 : ℝ) / 2) /
            petOne deltaE6) *
          (ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).re : ℝ) : ℂ) := by
      push_cast; ring
    rw [hC1, hC2, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have h8 : (Nat.factorial 8 : ℝ) ≠ 0 := by exact_mod_cast (8 : ℕ).factorial_ne_zero
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hpow : (D.natAbs : ℝ) ^ ((17 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
  have hPh : plusPet hTen ≠ 0 := plusPet_hTen_pos.ne'
  have hPf : petOne deltaE6 ≠ 0 := petOne_deltaE6_pos.ne'
  rw [Real.rpow_neg htpos.le]
  field_simp at hre ⊢
  linarith

/-- **Nonnegativity (Waldspurger / Kohnen–Zagier)**: `L(ΔE₆ ⊗ χ_D, 9) ≥ 0` for every
negative fundamental discriminant `D < 0`. -/
theorem L_deltaE6_chiD_nine_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    0 ≤ (ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).re := by
  rw [L_deltaE6_chiD_nine_re_eq hD hDneg]
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have h8 : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_pos 8
  have hpi : 0 < π ^ 9 := pow_pos Real.pi_pos 9
  have hpow : 0 < (D.natAbs : ℝ) ^ (-((17 : ℝ) / 2)) := Real.rpow_pos_of_pos htpos _
  have hP : 0 < petOne deltaE6 / plusPet hTen := div_pos petOne_deltaE6_pos plusPet_hTen_pos
  have hsq : 0 ≤ (hTen.coeff D.natAbs).re ^ 2 := sq_nonneg _
  positivity

/-- **Exact positivity criterion**: `L(ΔE₆ ⊗ χ_D, 9) > 0 ↔ hTen.coeff |D| ≠ 0`. -/
theorem L_deltaE6_chiD_nine_pos_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    0 < (ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9).re ↔
      hTen.coeff D.natAbs ≠ 0 := by
  rw [L_deltaE6_chiD_nine_re_eq hD hDneg]
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have h8 : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_pos 8
  have hpi : 0 < π ^ 9 := pow_pos Real.pi_pos 9
  have hpow : 0 < (D.natAbs : ℝ) ^ (-((17 : ℝ) / 2)) := Real.rpow_pos_of_pos htpos _
  have hP : 0 < petOne deltaE6 / plusPet hTen := div_pos petOne_deltaE6_pos plusPet_hTen_pos
  have hpre : 0 < (π ^ 9 / (Nat.factorial 8 : ℝ)) * (D.natAbs : ℝ) ^ (-((17 : ℝ) / 2)) *
      (petOne deltaE6 / plusPet hTen) := by positivity
  rw [mul_pos_iff_of_pos_left hpre, sq_pos_iff]
  constructor
  · intro hre h0
    rw [h0, Complex.zero_re] at hre
    exact hre rfl
  · intro hne hre
    apply hne
    exact Complex.ext hre (im_hTen_coeff D.natAbs)

/-- **Exact nonvanishing criterion**: `L(ΔE₆ ⊗ χ_D, 9) ≠ 0 ↔ hTen.coeff |D| ≠ 0`. -/
theorem L_deltaE6_chiD_nine_ne_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 ≠ 0 ↔
      hTen.coeff D.natAbs ≠ 0 := by
  rw [← L_deltaE6_chiD_nine_pos_iff hD hDneg]
  have hnn := L_deltaE6_chiD_nine_nonneg hD hDneg
  have him := L_deltaE6_chiD_nine_im_eq_zero hD hDneg
  constructor
  · intro hne
    refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
    exact Complex.ext h0.symm him
  · intro hpos h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos

/-- **Ratio of central `L`-values (algebraicity)**: for any two negative fundamental
discriminants `D₁, D₂ < 0` with `hTen.coeff |D₂| ≠ 0`,
`L(ΔE₆ ⊗ χ_{D₁}, 9) / L(ΔE₆ ⊗ χ_{D₂}, 9) =
  (|D₂| / |D₁|)^{17/2} · (c(|D₁|) / c(|D₂|))²`. -/
theorem L_deltaE6_chiD_nine_ratio {D₁ D₂ : ℤ}
    (hD₁ : Int.IsFundamentalDiscr D₁) (hD₁neg : D₁ < 0) [NeZero D₁.natAbs]
    (hD₂ : Int.IsFundamentalDiscr D₂) (hD₂neg : D₂ < 0) [NeZero D₂.natAbs]
    (hc₂ : hTen.coeff D₂.natAbs ≠ 0) :
    ModularForm.L eighteen_pos (twistOne (chiD hD₁) deltaE6) 9 /
        ModularForm.L eighteen_pos (twistOne (chiD hD₂) deltaE6) 9 =
      ((((D₂.natAbs : ℝ) / (D₁.natAbs : ℝ)) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
        (hTen.coeff D₁.natAbs / hTen.coeff D₂.natAbs) ^ 2 := by
  have h1 := kohnenZagierAllD hD₁ hD₁neg
  have h2 := kohnenZagierAllD hD₂ hD₂neg
  have hL₂ : ModularForm.L eighteen_pos (twistOne (chiD hD₂) deltaE6) 9 ≠ 0 :=
    (L_deltaE6_chiD_nine_ne_zero_iff hD₂ hD₂neg).mpr hc₂
  have ht₁ : (0 : ℝ) < (D₁.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD₁ hD₁neg
  have ht₂ : (0 : ℝ) < (D₂.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD₂ hD₂neg
  have hpow₁ : (((D₁.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht₁ _).ne'
  have hpow₂ : (((D₂.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht₂ _).ne'
  have hdiv : ((((D₂.natAbs : ℝ) / (D₁.natAbs : ℝ)) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) =
      (((D₂.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) /
        (((D₁.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Real.div_rpow ht₂.le ht₁.le, Complex.ofReal_div]
  have hPh : (plusPet hTen : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr plusPet_hTen_pos.ne'
  have hPf : (petOne deltaE6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr petOne_deltaE6_pos.ne'
  have h8 : ((Nat.factorial 8 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (8 : ℕ).factorial_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hdiv, div_pow]
  field_simp at h1 h2 ⊢
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hPh h8) (mul_ne_zero (pow_ne_zero 9 hpi) hPf))
  calc (plusPet hTen : ℂ) * (Nat.factorial 8 : ℂ) * ((π : ℂ) ^ 9 * (petOne deltaE6 : ℂ)) *
        ((((D₁.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
          ModularForm.L eighteen_pos (twistOne (chiD hD₁) deltaE6) 9 *
          hTen.coeff D₂.natAbs ^ 2)
      = ((plusPet hTen : ℂ) * (Nat.factorial 8 : ℂ) *
          (((D₁.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
          ModularForm.L eighteen_pos (twistOne (chiD hD₁) deltaE6) 9) *
        ((π : ℂ) ^ 9 * (petOne deltaE6 : ℂ) * hTen.coeff D₂.natAbs ^ 2) := by ring
    _ = (hTen.coeff D₁.natAbs ^ 2 * (π : ℂ) ^ 9 * (petOne deltaE6 : ℂ)) *
        ((plusPet hTen : ℂ) * (Nat.factorial 8 : ℂ) *
          (((D₂.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
          ModularForm.L eighteen_pos (twistOne (chiD hD₂) deltaE6) 9) := by rw [← h1, h2]
    _ = (plusPet hTen : ℂ) * (Nat.factorial 8 : ℂ) * ((π : ℂ) ^ 9 * (petOne deltaE6 : ℂ)) *
        (hTen.coeff D₁.natAbs ^ 2 * (((D₂.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
          ModularForm.L eighteen_pos (twistOne (chiD hD₂) deltaE6) 9) := by ring

theorem isFundamentalDiscr_neg_three_allD : Int.IsFundamentalDiscr (-3) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by decide, ?_⟩)
  exact Int.squarefree_natAbs.mp Nat.prime_three.squarefree

instance neZero_natAbs_neg_three_allD : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩

/-- **Specialization to `D₂ = −3` (`hTen.coeff 3 = 1`)**: for every negative fundamental
discriminant `D < 0`,
`L(ΔE₆ ⊗ χ_D, 9) = (3 / |D|)^{17/2} · c(|D|)² · L(ΔE₆ ⊗ χ₋₃, 9)`. -/
theorem L_deltaE6_chiD_nine_div_neg_three {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 =
      ((((3 : ℝ) / (D.natAbs : ℝ)) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
        hTen.coeff D.natAbs ^ 2 *
        ModularForm.L eighteen_pos
          (twistOne (chiD isFundamentalDiscr_neg_three_allD) deltaE6) 9 := by
  have hc3 : hTen.coeff ((-3 : ℤ).natAbs : ℤ) = 1 := by
    simpa only [show (((-3 : ℤ).natAbs : ℕ) : ℤ) = 3 by decide] using phiTenPlus_coeff_three
  have hc3ne : hTen.coeff ((-3 : ℤ).natAbs : ℤ) ≠ 0 := by rw [hc3]; exact one_ne_zero
  have hL3 : ModularForm.L eighteen_pos
      (twistOne (chiD isFundamentalDiscr_neg_three_allD) deltaE6) 9 ≠ 0 :=
    (L_deltaE6_chiD_nine_ne_zero_iff isFundamentalDiscr_neg_three_allD (by norm_num)).mpr hc3ne
  have hrat := L_deltaE6_chiD_nine_ratio hD hDneg isFundamentalDiscr_neg_three_allD
    (by norm_num) hc3ne
  rw [hc3, div_one, show (((-3 : ℤ).natAbs : ℕ) : ℝ) = 3 by norm_num, div_eq_iff hL3] at hrat
  exact hrat

end TauTrack.ShimuraKohnen
