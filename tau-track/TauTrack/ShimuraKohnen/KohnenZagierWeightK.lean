module

public import TauTrack.ShimuraKohnen.PoincareWeightK
public import TauTrack.ShimuraKohnen.KohnenZagierAllD
public import TauTrack.Siegel.PhiFourteen
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import all TauTrack.S54.Gauss32
import all TauTrack.ShimuraKohnen.KohnenZagierAllD
import all TauTrack.ShimuraKohnen.LiftCusp
import all TauTrack.ShimuraKohnen.LiftCuspAllD
import all TauTrack.ShimuraKohnen.LiftIntegral
import all TauTrack.ShimuraKohnen.LiftIntegralD
import all TauTrack.ShimuraKohnen.LiftWitnessTwelve
import all TauTrack.ShimuraKohnen.PeterssonNorms
import all TauTrack.ShimuraKohnen.PoincareWeightK
import all TauTrack.ShimuraKohnen.TwistCentral
import all TauTrack.Siegel.JacobiBound
import all TauTrack.Siegel.JacobiDimBound
import all TauTrack.Siegel.JacobiDimEq
import all TauTrack.Siegel.JacobiIndexOne
import all TauTrack.Siegel.PhiFourteen
import all TauTrack.Siegel.PhiTwelveForm
import all TauTrack.Siegel.PlusSpaceCusps

/-!
# General weight-`2m` Kohnen–Zagier across all `D < 0`, with weights 22 and 26

Combines `PoincareWeightK`, `AdjointAllD`, `LiftCuspAllD`, and `KohnenZagierAllD` to establish
the uniform Kohnen–Zagier formula across EVERY negative fundamental discriminant `D < 0` in any
one-dimensional weight-`2m` (`m ≥ 5`, `λ = 2m − 1`) space, and instantiates it unconditionally
for the remaining two one-dimensional odd-`λ` level-one cusp spaces (`S₂₂ = ℂ ΔE₄E₆` and
`S₂₆ = ℂ·ΔE₄²E₆`), completing all three (`S₁₈`, `S₂₂`, `S₂₆`):

* **General weight-`2m` Kohnen–Zagier (`m ≥ 5`).** `L_twistOne_chiD_im_eq_zero`, `bAdjK`,
  `adjPairK_allD_fourier`, `integral_fdo_uWNK_adjPairK`,
  **`kohnenZagierWeightK_of_finrank_eq_one`**, plus the generic Waldspurger corollaries
  `L_twistOne_chiD_re_eq_of_finrank_eq_one`, `L_twistOne_chiD_nonneg_of_finrank_eq_one`,
  `L_twistOne_chiD_pos_iff_of_finrank_eq_one`, `L_twistOne_chiD_ne_zero_iff_of_finrank_eq_one`,
  and `L_twistOne_chiD_ratio_of_finrank_eq_one`.
* **Weight 22 (`m = 6`, `λ = 11`, `ΔE₄E₆`, `φ_{12,1}`).** `deltaE10`, `petOne_deltaE10_pos`,
  `im_dE10`, `L_deltaE10_chiD_eleven_im_eq_zero`, `im_hTwelve_coeff`, `hTwelve_coeff_three`,
  `shkLiftAllD_hTwelve_eq`, **`kohnenZagierTwelveAllD`**, `L_deltaE10_chiD_eleven_re_eq`,
  **`L_deltaE10_chiD_eleven_nonneg`**, **`L_deltaE10_chiD_eleven_pos_iff`**,
  **`L_deltaE10_chiD_eleven_ne_zero_iff`**, **`L_deltaE10_chiD_eleven_ratio`**, and
  **`L_deltaE10_chiD_eleven_div_neg_three`**.
* **Weight 26 (`m = 7`, `λ = 13`, `ΔE₄²E₆`, `φ_{14,1} = φ_{10,1} E₄`).** `hFourteen`,
  `finrank_jacobiCuspCoeffs_fourteen`, `im_hFourteen_coeff`, `deltaE14`, `petOne_deltaE14_pos`,
  `im_dE14`, `L_deltaE14_chiD_thirteen_im_eq_zero`, `shkLiftAllD_hFourteen_eq`,
  **`kohnenZagierFourteenAllD`**, `L_deltaE14_chiD_thirteen_re_eq`,
  **`L_deltaE14_chiD_thirteen_nonneg`**, **`L_deltaE14_chiD_thirteen_pos_iff`**,
  **`L_deltaE14_chiD_thirteen_ne_zero_iff`**, **`L_deltaE14_chiD_thirteen_ratio`**, and
  **`L_deltaE14_chiD_thirteen_div_neg_three`**.

No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen

open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Section 1: General one-dimensional weight-`2m` Kohnen–Zagier (`m ≥ 5`) -/

theorem plusCuspForm_cast_coeff {k₁ k₂ : ℤ} (h : k₁ = k₂) (H : PlusCuspForm k₁) :
    (h ▸ H).coeff = H.coeff := by subst h; rfl

theorem plusCuspForm_cast_hMu0 {k₁ k₂ : ℤ} (h : k₁ = k₂) (H : PlusCuspForm k₁) :
    (h ▸ H).hMu0 = H.hMu0 := by subst h; rfl

theorem plusCuspForm_cast_hMu1 {k₁ k₂ : ℤ} (h : k₁ = k₂) (H : PlusCuspForm k₁) :
    (h ▸ H).hMu1 = H.hMu1 := by subst h; rfl

theorem plusPet_cast {k₁ k₂ : ℤ} (h : k₁ = k₂) (H : PlusCuspForm k₁) :
    plusPet (h ▸ H) = plusPet H := by subst h; rfl

theorem norm_sq_eq_sq_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    (‖z‖ : ℂ) ^ 2 = z ^ 2 := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    Complex.conj_eq_iff_im.mpr hz, sq]

theorem sign_neg_odd {m : ℕ} (hm : 1 ≤ m) {D : ℤ} (hDneg : D < 0) :
    (-1 : ℂ) ^ ((2 * m - 2) + 1) * (D.sign : ℂ) = 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Int.sign_eq_neg_one_of_neg hDneg, show (2 * (m' + 1) - 2) + 1 = 2 * m' + 1 by omega,
    pow_succ, pow_mul]
  norm_num

/-- **Reality of `L(f ⊗ χ_D, 2m − 1)`**: for any `m ≥ 1`, negative fundamental `D < 0`, and
level-one cusp form `f ∈ S_{2(2m−1)}` with real Fourier coefficients, the central value
is real. -/
theorem L_twistOne_chiD_im_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ))
    (hf_real : ∀ j : ℕ, ((qExpansion 1 f).coeff j).im = 0) :
    (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsign : (-1 : ℂ) ^ (2 * m' + 1) * (D.sign : ℂ) = 1 :=
    sign_neg_odd (m := m' + 1) hm hDneg
  have hL := L_twistOne_chiD_center hD (n := 2 * m') f hsign
    (by omega : (0 : ℤ) < ((2 * (2 * m') + 2 : ℕ) : ℤ))
  have hs : Summable fun j : ℕ ↦ chiD hD j * (qExpansion 1 f).coeff j *
      (Gint (2 * m') (j * (2 * π / D.natAbs)) : ℂ) := by
    have h := summable_integral_norm_axisTerm (twistOne (chiD hD) f) (n := 2 * m')
      (by omega)
    refine Summable.of_norm ?_
    refine h.congr fun j ↦ ?_
    rw [integral_norm_axisTerm, coeff_twistOne, xN_sq, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Gint_nonneg (2 * m') _)]
  have himTerm : ∀ j : ℕ, (chiD hD j * (qExpansion 1 f).coeff j *
      (Gint (2 * m') (j * (2 * π / D.natAbs)) : ℂ)).im = 0 := fun j ↦ by
    have hchi : (chiD hD j).im = 0 := by
      simp [chiD, fundamentalDiscriminantCharCast, MulChar.ringHomComp_apply]
    rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.mul_im, hchi, hf_real j]
    ring
  have himSum : (∑' j : ℕ, chiD hD j * (qExpansion 1 f).coeff j *
      (Gint (2 * m') (j * (2 * π / D.natAbs)) : ℂ)).im = 0 := by
    rw [Complex.im_tsum hs]
    simp_rw [himTerm]
    simp
  have hc : 2 * (2 * (π : ℂ) / D.natAbs) ^ (2 * m' + 1) / ((2 * m').factorial : ℂ) =
      ((2 * (2 * π / D.natAbs) ^ (2 * m' + 1) / ((2 * m').factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have hcast : ((2 * (m' + 1) - 1 : ℕ) : ℂ) = ((2 * m' : ℕ) : ℂ) + 1 := by
    rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega]; push_cast; ring
  rw [hcast, hL, hc, Complex.im_ofReal_mul, himSum, mul_zero]

/-- The `e(|D|τ/4)`-Fourier constant of `(Φ*_D f)_{μ_D}` at weight `2m` (`λ = 2m − 1`). -/
noncomputable def bAdjK {m : ℕ} (hm : 1 ≤ m) (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    [NeZero D.natAbs] (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) : ℂ :=
  (-1 : ℂ) ^ (m - 1) * ((D.natAbs : ℂ) / 2) ^ (2 * m - 1) *
    ((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1) *
    ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)

theorem conj_bAdjK {m : ℕ} (hm : 1 ≤ m) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    [NeZero D.natAbs] (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ))
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0) :
    conj (bAdjK hm D hD f) = bAdjK hm D hD f := by
  have hLc := Complex.conj_eq_iff_im.mpr hLim
  unfold bAdjK
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, hLc, Complex.conj_ofReal, map_natCast,
    map_ofNat]

theorem compY_muD_adjPairK {m : ℕ} (hm : 3 ≤ m) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) (τ : ℂ) :
    compY (muD D) ((kdD D hD hDneg).adjPairK m hm f).Y0
        ((kdD D hD hDneg).adjPairK m hm f).Y1 τ =
      (kdD D hD hDneg).adjCK (2 * m - 1) f (muD D) τ := by
  rcases muD_cases D with h0 | h1
  · simp only [h0, compY, show Even (0 : ℤ) by decide, ↓reduceIte]; rfl
  · simp only [h1, compY, show ¬Even (1 : ℤ) by decide, ↓reduceIte]; rfl

theorem neg_I_mul_I_pow_odd (m' : ℕ) : (-I) * I ^ (2 * m' + 1) = (-1 : ℂ) ^ m' := by
  rw [pow_succ, pow_mul, I_sq]
  linear_combination (-((-1 : ℂ) ^ m')) * I_sq

theorem adjPairK_allD_fourier {m : ℕ} (hm : 3 ≤ m) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ))
    {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1,
        compY (muD D) ((kdD D hD hDneg).adjPairK m hm f).Y0
          ((kdD D hD hDneg).adjPairK m hm f).Y1 (x + y * I) *
        cexp (-(2 * π * I * (((4 * nD_idx D - muD D ^ 2 : ℤ) : ℂ) * x / 4))) =
      bAdjK (by omega) D hD f *
        Real.exp (-(π * ((4 * nD_idx D - muD D ^ 2 : ℤ) : ℝ) * y / 2)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := adjFourierAllD_cuspForm hD hDneg (n := 2 * m') f hy
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at h
  simp only [compY_muD_adjPairK, four_mul_nD_sub_rD_sq hD hDneg, Int.cast_natCast]
  have hLhs : ∀ x : ℝ, (kdD D hD hDneg).adjCK (2 * (m' + 1) - 1) f (muD D) ((x : ℂ) + y * I) =
      (kdD D hD hDneg).adjMu (2 * m' + 1) (muD D) f (ptUV x hy) := fun _ ↦ rfl
  simp only [hLhs]
  rw [h, bAdjK, neg_I_mul_I_pow_odd]
  have he1 : (2 * (m' + 1) - 1 : ℕ) = 2 * m' + 1 := by omega
  have he2 : (2 * (m' + 1) - 2 : ℕ) = 2 * m' := by omega
  have he3 : (m' + 1 - 1 : ℕ) = m' := by omega
  have he4 : ((2 * m' + 1 : ℕ) : ℂ) = ((2 * m' : ℕ) : ℂ) + 1 := by push_cast; ring
  simp only [he1, he2, he3, he4]

theorem integral_fdo_uWNK_adjPairK {m : ℕ} (hm : 5 ≤ m) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) :
    ∫ τ in ModularGroup.fdo,
        uWNK hm ((kdD D hD hDneg).adjPairK m (by omega) f) (nD_idx D) (muD D)
          (three_le_four_mul_nD_sub_rD_sq hD hDneg) τ =
      conj (bAdjK (by omega) D hD f) * (kappaNK m D.natAbs : ℂ) := by
  have hcont : Continuous fun τ : ℍ ↦
      compY (muD D) ((kdD D hD hDneg).adjPairK m (by omega) f).Y0
        ((kdD D hD hDneg).adjPairK m (by omega) f).Y1 τ := by
    have heq : (fun τ : ℍ ↦
          compY (muD D) ((kdD D hD hDneg).adjPairK m (by omega) f).Y0
            ((kdD D hD hDneg).adjPairK m (by omega) f).Y1 τ) =
        fun τ : ℍ ↦ (kdD D hD hDneg).adjCK (2 * m - 1) f (muD D) τ :=
      funext fun τ ↦ compY_muD_adjPairK (by omega) hD hDneg f τ
    rw [heq]
    exact (kdD D hD hDneg).continuous_adjCK (2 * m - 1) (by positivity) f (muD D)
  have h := integral_fdo_uWNK hm (Y := (kdD D hD hDneg).adjPairK m (by omega) f)
    (n := nD_idx D) (r := muD D) (three_le_four_mul_nD_sub_rD_sq hD hDneg) hcont
    (bAdjK (by omega) D hD f) fun _ hy ↦ adjPairK_allD_fourier (by omega) hD hDneg f hy
  simpa [four_mul_nD_sub_rD_sq hD hDneg] using h

theorem rpow_two_mul_sub_three_half_mul_rD {m : ℕ} (hm : 1 ≤ m)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    (((D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) * rD D =
      (D.natAbs : ℂ) ^ (2 * m - 1) := by
  have ht : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hexp : (2 * m : ℝ) - 3 / 2 + 1 / 2 = ((2 * m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h : (D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) * Real.sqrt D.natAbs =
      (D.natAbs : ℝ) ^ (2 * m - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht, hexp, Real.rpow_natCast]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) h
  push_cast at hC
  exact hC

/-- **General one-dimensional weight-`2m` Kohnen–Zagier theorem (`m ≥ 5`) across every negative
fundamental discriminant `D < 0`** (unconditional, valid even when `H.coeff |D| = 0`):
`|c_H(|D|)|² / ⟨H, H⟩ =
  ((2m−2)!/π^{2m−1}) |D|^{2m−3/2} L(f ⊗ χ_D, 2m−1) / ⟨f, f⟩`. -/
theorem kohnenZagierWeightK_of_finrank_eq_one {m : ℕ} (hm : 5 ≤ m)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (H : PlusCuspForm (((2 * m - 1 : ℕ) : ℤ) + 1))
    (hH : H.coeff ≠ 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ))
    (hf : f ≠ 0)
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0)
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs (2 * m - 1) * H.coeff D.natAbs * f z) :
    (‖H.coeff D.natAbs‖ : ℂ) ^ 2 / (plusPet H : ℂ) =
      ((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1) *
        (((D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ) / (petOne f : ℂ) := by
  have hkH : (((2 * m - 1 : ℕ) : ℤ) + 1) = ((2 * m : ℕ) : ℤ) := by omega
  set H' : PlusCuspForm ((2 * m : ℕ) : ℤ) := hkH ▸ H with hH'def
  have hH'c : H'.coeff = H.coeff := plusCuspForm_cast_coeff hkH H
  have hH'0 : H'.hMu0 = H.hMu0 := plusCuspForm_cast_hMu0 hkH H
  have hH'1 : H'.hMu1 = H.hMu1 := plusCuspForm_cast_hMu1 hkH H
  have hH'p : plusPet H' = plusPet H := plusPet_cast hkH H
  have hH'ne : H'.coeff ≠ 0 := hH'c.symm ▸ hH
  have hfin1 : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) = 1 := by
    have hkm : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    set v : jacobiCuspCoeffs ((2 * m : ℕ) : ℤ) :=
      ⟨H'.coeff, (mem_jacobiCuspCoeffs_iff_plus hkm (by omega) _).mpr ⟨H', rfl⟩⟩
    have hv : v ≠ 0 := fun h ↦ hH'ne (congrArg Subtype.val h)
    have hpos : 0 < Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩
    omega
  have hN := three_le_four_mul_nD_sub_rD_sq hD hDneg
  have hdisc := four_mul_nD_sub_rD_sq hD hDneg
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have h7 := integral_fdo_uWNK_adjPairK hm hD hDneg f
  obtain ⟨β, hβcomp, hβeq⟩ := pjPlusK_eq_smul_of_finrank_eq_one hm hfin1 hH'ne
    (nD_idx D) (muD D) hN
  have hadj := lift_adjoint_allD D hD hDneg (lam := 2 * m - 1) H
    (k := ((2 * (2 * m - 1) : ℕ) : ℤ)) (by positivity) f
  have hexp : ((2 * m - 1 : ℕ) : ℝ) + 1 / 2 = (2 * m : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hu : ∀ τ : ℍ,
      uWNK hm ((kdD D hD hDneg).adjPairK m (by omega) f) (nD_idx D) (muD D) hN τ =
      (β / 2) * ((H.hMu0 τ * conj ((kdD D hD hDneg).adjMu (2 * m - 1) 0 f τ) +
        H.hMu1 τ * conj ((kdD D hD hDneg).adjMu (2 * m - 1) 1 f τ)) *
        ((τ.im ^ (((2 * m - 1 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro τ
    obtain ⟨e0, e1⟩ := hβcomp τ
    rw [hH'0] at e0
    rw [hH'1] at e1
    have a0 : ((kdD D hD hDneg).adjPairK m (by omega) f).Y0 τ =
        (kdD D hD hDneg).adjMu (2 * m - 1) 0 f τ := rfl
    have a1 : ((kdD D hD hDneg).adjPairK m (by omega) f).Y1 τ =
        (kdD D hD hDneg).adjMu (2 * m - 1) 1 f τ := rfl
    rw [uWNK_eq_mul_rpow, e0, e1, a0, a1, hexp]
    push_cast
    ring
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet (fun τ _ ↦ hu τ),
    integral_const_mul, ← hadj] at h7
  have hl : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z *
        (conj (f z) * ((z.im ^ (2 * (2 * m - 1)) : ℝ) : ℂ)) =
      (liftCD D.natAbs (2 * m - 1) * H.coeff D.natAbs) *
        ((Complex.normSq (f z) * z.im ^ ((2 * (2 * m - 1) : ℕ) : ℤ) : ℝ) : ℂ) := by
    intro z
    have hz : z.im ^ ((2 * (2 * m - 1) : ℕ) : ℤ) = z.im ^ (2 * (2 * m - 1)) := by
      rw [zpow_natCast]
    rw [hlift z, hz]
    push_cast
    rw [← Complex.mul_conj]
    ring
  simp only [hl] at h7
  rw [integral_const_mul, integral_complex_ofReal, conj_bAdjK (by omega) hD f hLim] at h7
  change (β / 2) * (liftCD D.natAbs (2 * m - 1) * H.coeff D.natAbs * ((petOne f : ℝ) : ℂ)) =
    bAdjK (by omega) D hD f * (kappaNK m D.natAbs : ℂ) at h7
  have h4 : (4 : ℝ) ^ (-((2 * m : ℝ) - 1 / 2)) = ((2 : ℝ) ^ (4 * m - 1))⁻¹ := by
    have he4 : (2 : ℝ) * -((2 * m : ℝ) - 1 / 2) = -((4 * m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), he4,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [plusPetK, hH'p, hH'c, hdisc, Int.cast_natCast, h4, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] at hβeq
  have hkap : (kappaNK m D.natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaNK_pos (by omega) htpos).ne'
  have hliftC : liftCD D.natAbs (2 * m - 1) =
      (-1 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (2 * m) * rD D := by
    have ho : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [ho, liftCD_two_mul_add_one, show (-4 : ℂ) = (-1 : ℂ) * 2 ^ 2 by norm_num, mul_pow,
      ← pow_mul]
    have h2 : (4 : ℂ) * (2 : ℂ) ^ (2 * (m - 1)) = (2 : ℂ) ^ (2 * m) := by
      rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + 2 * (m - 1) = 2 * m by omega]
    calc (4 : ℂ) * (Real.sqrt D.natAbs : ℂ) * ((-1 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (2 * (m - 1)))
        = (-1 : ℂ) ^ (m - 1) * ((4 : ℂ) * (2 : ℂ) ^ (2 * (m - 1))) * rD D := by
            unfold rD; ring
      _ = _ := by rw [h2]
  have h2pow : (2 : ℂ) * ((2 : ℂ) ^ (4 * m - 1))⁻¹ * ((2 : ℂ) ^ (2 * m) / 2) =
      ((2 : ℂ) ^ (2 * m - 1))⁻¹ := by
    have h4m : (2 : ℂ) ^ (4 * m - 1) = (2 : ℂ) ^ (2 * m) * (2 : ℂ) ^ (2 * m - 1) := by
      rw [← pow_add, show 2 * m + (2 * m - 1) = 4 * m - 1 by omega]
    rw [h4m]
    field_simp
  have hnormC : H.coeff D.natAbs * conj (H.coeff D.natAbs) =
      (‖H.coeff D.natAbs‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hmul : (β * (plusPet H : ℂ)) *
        (liftCD D.natAbs (2 * m - 1) / 2 * H.coeff D.natAbs * (petOne f : ℂ)) =
      bAdjK (by omega) D hD f * (kappaNK m D.natAbs : ℂ) * (plusPet H : ℂ) := by
    linear_combination (plusPet H : ℂ) * h7
  rw [hβeq, hliftC] at hmul
  have key : (-1 : ℂ) ^ (m - 1) * ((2 : ℂ) ^ (2 * m - 1))⁻¹ * rD D *
        (‖H.coeff D.natAbs‖ : ℂ) ^ 2 * (petOne f : ℂ) =
      bAdjK (by omega) D hD f * (plusPet H : ℂ) := by
    apply mul_left_cancel₀ hkap
    calc (kappaNK m D.natAbs : ℂ) * ((-1 : ℂ) ^ (m - 1) * ((2 : ℂ) ^ (2 * m - 1))⁻¹ *
          rD D * (‖H.coeff D.natAbs‖ : ℂ) ^ 2 * (petOne f : ℂ))
        = (kappaNK m D.natAbs : ℂ) * ((-1 : ℂ) ^ (m - 1) *
            ((2 : ℂ) * ((2 : ℂ) ^ (4 * m - 1))⁻¹ * ((2 : ℂ) ^ (2 * m) / 2)) * rD D *
            (H.coeff D.natAbs * conj (H.coeff D.natAbs)) * (petOne f : ℂ)) := by
          rw [h2pow, hnormC]
      _ = 2 * ((2 : ℂ) ^ (4 * m - 1))⁻¹ * (kappaNK m D.natAbs : ℂ) *
            conj (H.coeff D.natAbs) *
            ((-1 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (2 * m) * rD D / 2 * H.coeff D.natAbs *
              (petOne f : ℂ)) := by ring
      _ = bAdjK (by omega) D hD f * (kappaNK m D.natAbs : ℂ) * (plusPet H : ℂ) := hmul
      _ = (kappaNK m D.natAbs : ℂ) * (bAdjK (by omega) D hD f * (plusPet H : ℂ)) := by ring
  have hPh : (plusPet H : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (plusPet_pos H ⟨m, by omega⟩ hH).ne'
  have hPf : (petOne f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (petOne_pos hf).ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsignNe : (-1 : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_eq_div_iff hPh hPf]
  unfold bAdjK at key
  have hDpow := rpow_two_mul_sub_three_half_mul_rD (by omega : 1 ≤ m) hD hDneg
  apply mul_right_cancel₀ (rD_ne_zero hD hDneg)
  apply mul_left_cancel₀ hsignNe
  calc (-1 : ℂ) ^ (m - 1) * ((‖H.coeff D.natAbs‖ : ℂ) ^ 2 * (petOne f : ℂ) * rD D)
      = (2 : ℂ) ^ (2 * m - 1) * ((-1 : ℂ) ^ (m - 1) * ((2 : ℂ) ^ (2 * m - 1))⁻¹ * rD D *
          (‖H.coeff D.natAbs‖ : ℂ) ^ 2 * (petOne f : ℂ)) := by
        field_simp
    _ = (2 : ℂ) ^ (2 * m - 1) * (((-1 : ℂ) ^ (m - 1) * ((D.natAbs : ℂ) / 2) ^ (2 * m - 1) *
          ((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1) *
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)) * (plusPet H : ℂ)) := by rw [key]
    _ = (-1 : ℂ) ^ (m - 1) * (((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1) *
          (D.natAbs : ℂ) ^ (2 * m - 1) *
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ) * (plusPet H : ℂ)) := by
        rw [div_pow]; field_simp
    _ = (-1 : ℂ) ^ (m - 1) * (((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1) *
          ((((D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) * rD D) *
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ) * (plusPet H : ℂ)) := by rw [hDpow]
    _ = (-1 : ℂ) ^ (m - 1) * (((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1) *
          (((D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) *
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ) * (plusPet H : ℂ) * rD D) := by ring

/-- Generic real-valued central `L`-value formula from `kohnenZagierWeightK_of_finrank_eq_one`. -/
theorem L_twistOne_chiD_re_eq_of_finrank_eq_one {m : ℕ} (hm : 5 ≤ m)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (H : PlusCuspForm (((2 * m - 1 : ℕ) : ℤ) + 1)) (hH : H.coeff ≠ 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0)
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs (2 * m - 1) * H.coeff D.natAbs * f z) :
    (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
        (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).re =
      (π ^ (2 * m - 1) / ((2 * m - 2).factorial : ℝ)) *
        (D.natAbs : ℝ) ^ (-((2 * m : ℝ) - 3 / 2)) *
        (petOne f / plusPet H) * ‖H.coeff D.natAbs‖ ^ 2 := by
  have hkz := kohnenZagierWeightK_of_finrank_eq_one hm hD hDneg H hH hdim f hf hLim hlift
  set L := ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
    (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)
  have hL : L = (L.re : ℂ) := Complex.ext rfl (by simpa using hLim)
  rw [hL] at hkz
  have hre : ‖H.coeff D.natAbs‖ ^ 2 / plusPet H =
      (((2 * m - 2).factorial : ℝ) / π ^ (2 * m - 1) *
        (D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) / petOne f) * L.re := by
    have h1 := congrArg Complex.re hkz
    have hC1 : (‖H.coeff D.natAbs‖ : ℂ) ^ 2 / (plusPet H : ℂ) =
        ((‖H.coeff D.natAbs‖ ^ 2 / plusPet H : ℝ) : ℂ) := by push_cast; ring
    have hC2 : ((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1) *
          (((D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) * (L.re : ℂ) /
          (petOne f : ℂ) =
        (((((2 * m - 2).factorial : ℝ) / π ^ (2 * m - 1) *
            (D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) / petOne f) * L.re : ℝ) : ℂ) := by
      push_cast; ring
    rw [hC1, hC2, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hfac : ((2 * m - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * m - 2).factorial_ne_zero
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hpow : (D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
  have hPh : plusPet H ≠ 0 := (plusPet_pos H ⟨m, by omega⟩ hH).ne'
  have hPf : petOne f ≠ 0 := (petOne_pos hf).ne'
  rw [Real.rpow_neg htpos.le]
  field_simp at hre ⊢
  linarith

/-- Generic nonnegativity of `L(f ⊗ χ_D, 2m − 1)` on one-dimensional spaces. -/
theorem L_twistOne_chiD_nonneg_of_finrank_eq_one {m : ℕ} (hm : 5 ≤ m)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (H : PlusCuspForm (((2 * m - 1 : ℕ) : ℤ) + 1)) (hH : H.coeff ≠ 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0)
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs (2 * m - 1) * H.coeff D.natAbs * f z) :
    0 ≤ (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).re := by
  rw [L_twistOne_chiD_re_eq_of_finrank_eq_one hm hD hDneg H hH hdim f hf hLim hlift]
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hfac : (0 : ℝ) < ((2 * m - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * m - 2)
  have hpi : 0 < π ^ (2 * m - 1) := pow_pos Real.pi_pos _
  have hpow : 0 < (D.natAbs : ℝ) ^ (-((2 * m : ℝ) - 3 / 2)) := Real.rpow_pos_of_pos htpos _
  have hPh : 0 < plusPet H := plusPet_pos H ⟨m, by omega⟩ hH
  have hPf : 0 < petOne f := petOne_pos hf
  positivity

/-- Generic positivity criterion `L(f ⊗ χ_D, 2m − 1) > 0 ↔ H.coeff |D| ≠ 0`. -/
theorem L_twistOne_chiD_pos_iff_of_finrank_eq_one {m : ℕ} (hm : 5 ≤ m)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (H : PlusCuspForm (((2 * m - 1 : ℕ) : ℤ) + 1)) (hH : H.coeff ≠ 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0)
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs (2 * m - 1) * H.coeff D.natAbs * f z) :
    0 < (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
        (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).re ↔
      H.coeff D.natAbs ≠ 0 := by
  rw [L_twistOne_chiD_re_eq_of_finrank_eq_one hm hD hDneg H hH hdim f hf hLim hlift]
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hfac : (0 : ℝ) < ((2 * m - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * m - 2)
  have hpi : 0 < π ^ (2 * m - 1) := pow_pos Real.pi_pos _
  have hpow : 0 < (D.natAbs : ℝ) ^ (-((2 * m : ℝ) - 3 / 2)) := Real.rpow_pos_of_pos htpos _
  have hPh : 0 < plusPet H := plusPet_pos H ⟨m, by omega⟩ hH
  have hPf : 0 < petOne f := petOne_pos hf
  have hpre : 0 < (π ^ (2 * m - 1) / ((2 * m - 2).factorial : ℝ)) *
      (D.natAbs : ℝ) ^ (-((2 * m : ℝ) - 3 / 2)) * (petOne f / plusPet H) := by positivity
  rw [mul_pos_iff_of_pos_left hpre, sq_pos_iff, norm_ne_zero_iff]

/-- Generic nonvanishing criterion `L(f ⊗ χ_D, 2m − 1) ≠ 0 ↔ H.coeff |D| ≠ 0`. -/
theorem L_twistOne_chiD_ne_zero_iff_of_finrank_eq_one {m : ℕ} (hm : 5 ≤ m)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (H : PlusCuspForm (((2 * m - 1 : ℕ) : ℤ) + 1)) (hH : H.coeff ≠ 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0)
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs (2 * m - 1) * H.coeff D.natAbs * f z) :
    ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
        (twistOne (chiD hD) f) ((2 * m - 1 : ℕ) : ℂ) ≠ 0 ↔
      H.coeff D.natAbs ≠ 0 := by
  rw [← L_twistOne_chiD_pos_iff_of_finrank_eq_one hm hD hDneg H hH hdim f hf hLim hlift]
  have hnn := L_twistOne_chiD_nonneg_of_finrank_eq_one hm hD hDneg H hH hdim f hf hLim hlift
  constructor
  · intro hne
    refine lt_of_le_of_ne hnn fun h0 ↦ hne (Complex.ext h0.symm hLim)
  · intro hpos h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos

/-- Generic ratio of central `L`-values on a one-dimensional space. -/
theorem L_twistOne_chiD_ratio_of_finrank_eq_one {m : ℕ} (hm : 5 ≤ m)
    {D₁ D₂ : ℤ}
    (hD₁ : Int.IsFundamentalDiscr D₁) (hD₁neg : D₁ < 0) [NeZero D₁.natAbs]
    (hD₂ : Int.IsFundamentalDiscr D₂) (hD₂neg : D₂ < 0) [NeZero D₂.natAbs]
    (H : PlusCuspForm (((2 * m - 1 : ℕ) : ℤ) + 1)) (hH : H.coeff ≠ 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hLim₁ : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD₁) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0)
    (hLim₂ : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD₂) f) ((2 * m - 1 : ℕ) : ℂ)).im = 0)
    (hlift₁ : ∀ z : ℍ, (kdD D₁ hD₁ hD₁neg).shkLift H z =
      liftCD D₁.natAbs (2 * m - 1) * H.coeff D₁.natAbs * f z)
    (hlift₂ : ∀ z : ℍ, (kdD D₂ hD₂ hD₂neg).shkLift H z =
      liftCD D₂.natAbs (2 * m - 1) * H.coeff D₂.natAbs * f z)
    (hc₂ : H.coeff D₂.natAbs ≠ 0) :
    ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
        (twistOne (chiD hD₁) f) ((2 * m - 1 : ℕ) : ℂ) /
      ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
        (twistOne (chiD hD₂) f) ((2 * m - 1 : ℕ) : ℂ) =
      ((((D₂.natAbs : ℝ) / (D₁.natAbs : ℝ)) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) *
        ((‖H.coeff D₁.natAbs‖ : ℂ) / (‖H.coeff D₂.natAbs‖ : ℂ)) ^ 2 := by
  have h1 := kohnenZagierWeightK_of_finrank_eq_one hm hD₁ hD₁neg H hH hdim f hf hLim₁ hlift₁
  have h2 := kohnenZagierWeightK_of_finrank_eq_one hm hD₂ hD₂neg H hH hdim f hf hLim₂ hlift₂
  have hL₂ : ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
      (twistOne (chiD hD₂) f) ((2 * m - 1 : ℕ) : ℂ) ≠ 0 :=
    (L_twistOne_chiD_ne_zero_iff_of_finrank_eq_one hm hD₂ hD₂neg H hH hdim f hf hLim₂
      hlift₂).mpr hc₂
  have ht₁ : (0 : ℝ) < (D₁.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD₁ hD₁neg
  have ht₂ : (0 : ℝ) < (D₂.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD₂ hD₂neg
  have hpow₁ : (((D₁.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht₁ _).ne'
  have hpow₂ : (((D₂.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht₂ _).ne'
  have hdiv :
      ((((D₂.natAbs : ℝ) / (D₁.natAbs : ℝ)) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) =
      (((D₂.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) /
        (((D₁.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) := by
    rw [Real.div_rpow ht₂.le ht₁.le, Complex.ofReal_div]
  have hPh : (plusPet H : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (plusPet_pos H ⟨m, by omega⟩ hH).ne'
  have hPf : (petOne f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (petOne_pos hf).ne'
  have hfac : ((2 * m - 2).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (2 * m - 2).factorial_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn₂ : (‖H.coeff D₂.natAbs‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc₂)
  rw [hdiv, div_pow]
  generalize ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
    (twistOne (chiD hD₁) f) ((2 * m - 1 : ℕ) : ℂ) = L₁ at h1 ⊢
  generalize ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
    (twistOne (chiD hD₂) f) ((2 * m - 1 : ℕ) : ℂ) = L₂ at h2 hL₂ ⊢
  generalize (((D₁.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) = P₁ at h1 hpow₁ ⊢
  generalize (((D₂.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) = P₂ at h2 hpow₂ ⊢
  generalize (‖H.coeff D₁.natAbs‖ : ℂ) = C₁ at h1 ⊢
  generalize (‖H.coeff D₂.natAbs‖ : ℂ) = C₂ at h2 hn₂ ⊢
  generalize ((2 * m - 2).factorial : ℂ) = F at h1 h2 hfac
  have hQ : (π : ℂ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ hpi
  generalize (π : ℂ) ^ (2 * m - 1) = Q at h1 h2 hQ
  generalize (plusPet H : ℂ) = Ph at h1 h2 hPh
  generalize (petOne f : ℂ) = Pf at h1 h2 hPf
  field_simp at h1 h2 ⊢
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hPh hfac) (mul_ne_zero hQ hPf))
  calc Ph * F * (Q * Pf) * (P₁ * L₁ * C₂ ^ 2)
      = (Ph * F * P₁ * L₁) * (Q * Pf * C₂ ^ 2) := by ring
    _ = (C₁ ^ 2 * Q * Pf) * (Ph * F * P₂ * L₂) := by rw [← h1, h2]
    _ = Ph * F * (Q * Pf) * (C₁ ^ 2 * P₂ * L₂) := by ring

/-! ## Section 2: Weight 22 (`ΔE₄E₆`, `m = 6`, `λ = 11`, `φ_{12,1}`) across all `D < 0` -/

theorem twentyTwo_pos : (0 : ℤ) < ((2 * 10 + 2 : ℕ) : ℤ) := by norm_num

/-- Normalised weight-22 eigenform
`ΔE₄E₆ = Σ τ₂₂(n) qⁿ = −Φ(h₁₂)/81920 ∈ S₂₂`. -/
noncomputable def deltaE10 : CuspForm 𝒮ℒ ((2 * 10 + 2 : ℕ) : ℤ) :=
  (-(81920 : ℂ))⁻¹ • shkCusp hTwelve even_eleven_add_one

theorem deltaE10_apply (z : ℍ) :
    deltaE10 z = ModularForm.discriminant z * (E₄ z * E₆ z) := by
  rw [deltaE10, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, shkCusp_hTwelve_apply]
  field_simp

theorem coeff_deltaE10 (j : ℕ) : (qExpansion 1 deltaE10).coeff j = dE10 j := by
  rw [deltaE10, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, qExpansion_coeff_shkCusp, liftCoeff_hTwelve, smul_eq_mul]
  field_simp

theorem deltaE10_ne_zero : deltaE10 ≠ 0 := by
  rw [deltaE10]
  exact smul_ne_zero (inv_ne_zero (by norm_num)) shkCusp_hTwelve_ne_zero

theorem petOne_deltaE10_pos : 0 < petOne deltaE10 := petOne_pos deltaE10_ne_zero

theorem dE10_eq_coeff (j : ℕ) :
    dE10 j =
      ((PowerSeries.coeff j ((serA ^ 3 - serB ^ 2) * (serA * serB)) : ℤ) : ℂ) / 1728 := by
  rw [dE10, CuspForm.coe_discriminant,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq,
    qExpansion_E₄_eq_map, qExpansion_E₆_eq_map, smul_mul_assoc, PowerSeries.coeff_smul,
    ← map_pow, ← map_pow, ← map_sub, ← map_mul, ← map_mul, PowerSeries.coeff_map,
    smul_eq_mul]
  simp only [eq_intCast]
  ring

theorem im_dE10 (j : ℕ) : (dE10 j).im = 0 := by
  rw [dE10_eq_coeff]
  simp

theorem L_deltaE10_chiD_eleven_im_eq_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    (ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11).im = 0 := by
  have h := L_twistOne_chiD_im_eq_zero (m := 6) (by norm_num) hD hDneg deltaE10
    fun j ↦ by rw [coeff_deltaE10]; exact im_dE10 j
  simpa using h

theorem im_cexp_pi_I_int (k : ℤ) : (cexp (π * I * k)).im = 0 := by
  have h1 : π * I * (k : ℂ) = (((k : ℝ) * π : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, Complex.exp_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, zero_mul, add_zero, Real.sin_int_mul_pi, mul_zero]

theorem im_kappaA (x : I7) : (kappaA x).im = 0 := by
  unfold kappaA
  rw [Complex.mul_im, im_cexp_pi_I_int, mul_zero, Complex.mul_im, im_etaCoef, im_cexp_pi_I_int]
  ring

theorem im_kappaB (x : I7) : (kappaB x).im = 0 := by
  unfold kappaB
  rw [Complex.mul_im, im_cexp_pi_I_int, mul_zero, Complex.mul_im, im_etaCoef, im_cexp_pi_I_int]
  ring

theorem im_kappaC (x : I7) : (kappaC x).im = 0 := by
  unfold kappaC
  rw [Complex.mul_im, im_cexp_pi_I_int, mul_zero, Complex.mul_im, im_etaCoef, im_cexp_pi_I_int]
  ring

theorem im_fiberCoef_of_hasSum {ι : Type*} {κ : ι → ℂ} {idx : ι → ℤ × ℤ} {s : ℂ}
    (h : HasSum (fun i ↦ eTerm (κ i) (idx i).1 (idx i).2 I 0) s)
    (hκ : ∀ i, (κ i).im = 0) (y : ℤ × ℤ) : (fiberCoef κ idx y).im = 0 := by
  set E : ℂ := cexp (2 * π * I * (y.1 * I / 8 + y.2 * 0 / 2))
  have hs : Summable fun c : {x // idx x = y} ↦ κ c.1 * E :=
    (h.summable.subtype _).congr fun c ↦ by simp only [Function.comp_apply, eTerm, c.2, E]
  have hsκ : Summable fun c : {x // idx x = y} ↦ κ c.1 :=
    (hs.mul_right E⁻¹).congr fun c ↦ by
      rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
  rw [fiberCoef, Complex.im_tsum hsκ]
  simp_rw [hκ]
  simp

theorem im_phiTwelveE (y : ℤ × ℤ) : (phiTwelveE y).im = 0 := by
  unfold phiTwelveE
  rw [Complex.add_im, Complex.add_im,
    im_fiberCoef_of_hasSum (hasSum_termA (τ := I) (by simp) 0) im_kappaA y,
    im_fiberCoef_of_hasSum (hasSum_termB (τ := I) (by simp) 0) im_kappaB y,
    im_fiberCoef_of_hasSum (hasSum_termC (τ := I) (by simp) 0) im_kappaC y]
  ring

theorem im_phiTwelveCoef (n r : ℤ) : (phiTwelveCoef n r).im = 0 :=
  im_phiTwelveE (8 * n, 2 * r)

theorem im_phiTwelveC0 (N : ℤ) : (phiTwelveC0 N).im = 0 := by
  unfold phiTwelveC0 indexOneC
  split_ifs <;> simp [im_phiTwelveCoef]

/-- **Every Fourier coefficient `hTwelve.coeff N` of `φ_{12,1}` is real.** -/
theorem im_hTwelve_coeff (N : ℤ) : (hTwelve.coeff N).im = 0 := by
  rw [hTwelve_coeff]
  unfold phiTwelveCoeff discPart
  split_ifs <;> simp [im_phiTwelveC0]

theorem hTwelve_coeff_three : hTwelve.coeff 3 = 1 := by
  rw [hTwelve_coeff]
  simp [phiTwelveCoeff, discPart, phiTwelveC0_three]

theorem shkLiftAllD_hTwelve_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (z : ℍ) :
    (kdD D hD hDneg).shkLift hTwelve z =
      liftCD D.natAbs 11 * hTwelve.coeff D.natAbs * deltaE10 z := by
  rw [shkLiftAllD_hTwelve_apply, liftCD_eleven, deltaE10_apply]

/-- **Uniform Kohnen–Zagier formula at weight 22 (`ΔE₄E₆`, `φ_{12,1}`) across every negative
fundamental discriminant `D < 0`** (unconditional, valid even when `hTwelve.coeff |D| = 0`):
`c₁₂(|D|)² / ⟨h₁₂, h₁₂⟩ =
  (10!/π¹¹) |D|^{21/2} L(ΔE₄E₆ ⊗ χ_D, 11) / ⟨ΔE₄E₆, ΔE₄E₆⟩`. -/
theorem kohnenZagierTwelveAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    hTwelve.coeff D.natAbs ^ 2 / (plusPetK (m := 6) hTwelve : ℂ) =
      (Nat.factorial 10 : ℂ) / (π : ℂ) ^ 11 *
        (((D.natAbs : ℝ) ^ ((21 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11 /
          (petOne deltaE10 : ℂ) := by
  have h := kohnenZagierWeightK_of_finrank_eq_one (m := 6) (by norm_num) hD hDneg hTwelve
    hTwelve_coeff_ne_zero finrank_jacobiCuspCoeffs_twelve.le deltaE10 deltaE10_ne_zero
    (L_deltaE10_chiD_eleven_im_eq_zero hD hDneg) (shkLiftAllD_hTwelve_eq hD hDneg)
  rw [norm_sq_eq_sq_of_im_eq_zero (im_hTwelve_coeff D.natAbs),
    show (2 : ℝ) * (6 : ℕ) - 3 / 2 = (21 : ℝ) / 2 by norm_num,
    show ((2 * 6 - 1 : ℕ) : ℂ) = 11 by norm_num] at h
  exact h

theorem L_deltaE10_chiD_eleven_re_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    (ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11).re =
      (π ^ 11 / (Nat.factorial 10 : ℝ)) * (D.natAbs : ℝ) ^ (-((21 : ℝ) / 2)) *
        (petOne deltaE10 / plusPetK (m := 6) hTwelve) * (hTwelve.coeff D.natAbs).re ^ 2 := by
  have h := L_twistOne_chiD_re_eq_of_finrank_eq_one (m := 6) (by norm_num) hD hDneg hTwelve
    hTwelve_coeff_ne_zero finrank_jacobiCuspCoeffs_twelve.le deltaE10 deltaE10_ne_zero
    (L_deltaE10_chiD_eleven_im_eq_zero hD hDneg) (shkLiftAllD_hTwelve_eq hD hDneg)
  have hnsq : ‖hTwelve.coeff D.natAbs‖ ^ 2 = (hTwelve.coeff D.natAbs).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, im_hTwelve_coeff, mul_zero,
      add_zero, sq]
  rw [hnsq, show (2 : ℝ) * (6 : ℕ) - 3 / 2 = (21 : ℝ) / 2 by norm_num,
    show ((2 * 6 - 1 : ℕ) : ℂ) = 11 by norm_num] at h
  exact h

/-- **Nonnegativity at weight 22**:
`L(ΔE₄E₆ ⊗ χ_D, 11) ≥ 0` for all fundamental `D < 0`. -/
theorem L_deltaE10_chiD_eleven_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    0 ≤ (ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11).re := by
  have h := L_twistOne_chiD_nonneg_of_finrank_eq_one (m := 6) (by norm_num) hD hDneg hTwelve
    hTwelve_coeff_ne_zero finrank_jacobiCuspCoeffs_twelve.le deltaE10 deltaE10_ne_zero
    (L_deltaE10_chiD_eleven_im_eq_zero hD hDneg) (shkLiftAllD_hTwelve_eq hD hDneg)
  simpa using h

/-- **Positivity at weight 22**: `L(ΔE₄E₆ ⊗ χ_D, 11) > 0 ↔ hTwelve.coeff |D| ≠ 0`. -/
theorem L_deltaE10_chiD_eleven_pos_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    0 < (ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11).re ↔
      hTwelve.coeff D.natAbs ≠ 0 := by
  have h := L_twistOne_chiD_pos_iff_of_finrank_eq_one (m := 6) (by norm_num) hD hDneg hTwelve
    hTwelve_coeff_ne_zero finrank_jacobiCuspCoeffs_twelve.le deltaE10 deltaE10_ne_zero
    (L_deltaE10_chiD_eleven_im_eq_zero hD hDneg) (shkLiftAllD_hTwelve_eq hD hDneg)
  simpa using h

/-- **Nonvanishing at weight 22**:
`L(ΔE₄E₆ ⊗ χ_D, 11) ≠ 0 ↔ hTwelve.coeff |D| ≠ 0`. -/
theorem L_deltaE10_chiD_eleven_ne_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11 ≠ 0 ↔
      hTwelve.coeff D.natAbs ≠ 0 := by
  have h := L_twistOne_chiD_ne_zero_iff_of_finrank_eq_one (m := 6) (by norm_num) hD hDneg hTwelve
    hTwelve_coeff_ne_zero finrank_jacobiCuspCoeffs_twelve.le deltaE10 deltaE10_ne_zero
    (L_deltaE10_chiD_eleven_im_eq_zero hD hDneg) (shkLiftAllD_hTwelve_eq hD hDneg)
  simpa using h

/-- **Ratio of central `L`-values at weight 22**:
`L(ΔE₄E₆ ⊗ χ_{D₁}, 11) / L(ΔE₄E₆ ⊗ χ_{D₂}, 11) =
  (|D₂| / |D₁|)^{21/2} · (c₁₂(|D₁|) / c₁₂(|D₂|))²`. -/
theorem L_deltaE10_chiD_eleven_ratio {D₁ D₂ : ℤ}
    (hD₁ : Int.IsFundamentalDiscr D₁) (hD₁neg : D₁ < 0) [NeZero D₁.natAbs]
    (hD₂ : Int.IsFundamentalDiscr D₂) (hD₂neg : D₂ < 0) [NeZero D₂.natAbs]
    (hc₂ : hTwelve.coeff D₂.natAbs ≠ 0) :
    ModularForm.L twentyTwo_pos (twistOne (chiD hD₁) deltaE10) 11 /
        ModularForm.L twentyTwo_pos (twistOne (chiD hD₂) deltaE10) 11 =
      ((((D₂.natAbs : ℝ) / (D₁.natAbs : ℝ)) ^ ((21 : ℝ) / 2) : ℝ) : ℂ) *
        (hTwelve.coeff D₁.natAbs / hTwelve.coeff D₂.natAbs) ^ 2 := by
  have h := L_twistOne_chiD_ratio_of_finrank_eq_one (m := 6) (by norm_num) hD₁ hD₁neg hD₂
    hD₂neg hTwelve hTwelve_coeff_ne_zero finrank_jacobiCuspCoeffs_twelve.le deltaE10
    deltaE10_ne_zero (L_deltaE10_chiD_eleven_im_eq_zero hD₁ hD₁neg)
    (L_deltaE10_chiD_eleven_im_eq_zero hD₂ hD₂neg)
    (shkLiftAllD_hTwelve_eq hD₁ hD₁neg) (shkLiftAllD_hTwelve_eq hD₂ hD₂neg) hc₂
  rw [div_pow, norm_sq_eq_sq_of_im_eq_zero (im_hTwelve_coeff D₁.natAbs),
    norm_sq_eq_sq_of_im_eq_zero (im_hTwelve_coeff D₂.natAbs), ← div_pow,
    show (2 : ℝ) * (6 : ℕ) - 3 / 2 = (21 : ℝ) / 2 by norm_num,
    show ((2 * 6 - 1 : ℕ) : ℂ) = 11 by norm_num] at h
  exact h

/-- **Specialization of weight 22 to `D₂ = −3` (`hTwelve.coeff 3 = 1`)**:
`L(ΔE₄E₆ ⊗ χ_D, 11) = (3/|D|)^{21/2} c₁₂(|D|)² L(ΔE₄E₆ ⊗ χ₋₃, 11)`. -/
theorem L_deltaE10_chiD_eleven_div_neg_three {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] :
    ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11 =
      ((((3 : ℝ) / (D.natAbs : ℝ)) ^ ((21 : ℝ) / 2) : ℝ) : ℂ) *
        hTwelve.coeff D.natAbs ^ 2 *
        ModularForm.L twentyTwo_pos
          (twistOne (chiD isFundamentalDiscr_neg_three_allD) deltaE10) 11 := by
  have hc3 : hTwelve.coeff ((-3 : ℤ).natAbs : ℤ) = 1 := by
    simpa only [show (((-3 : ℤ).natAbs : ℕ) : ℤ) = 3 by decide] using hTwelve_coeff_three
  have hc3ne : hTwelve.coeff ((-3 : ℤ).natAbs : ℤ) ≠ 0 := by rw [hc3]; exact one_ne_zero
  have hL3 : ModularForm.L twentyTwo_pos
      (twistOne (chiD isFundamentalDiscr_neg_three_allD) deltaE10) 11 ≠ 0 :=
    (L_deltaE10_chiD_eleven_ne_zero_iff isFundamentalDiscr_neg_three_allD (by norm_num)).mpr hc3ne
  have hrat := L_deltaE10_chiD_eleven_ratio hD hDneg isFundamentalDiscr_neg_three_allD
    (by norm_num) hc3ne
  rw [hc3, div_one, show (((-3 : ℤ).natAbs : ℕ) : ℝ) = 3 by norm_num, div_eq_iff hL3] at hrat
  exact hrat

/-! ## Section 3: Weight 26 (`ΔE₄²E₆`, `m = 7`, `λ = 13`, `φ_{14,1}`) across all `D < 0` -/

theorem twentySix_pos : (0 : ℤ) < ((2 * 12 + 2 : ℕ) : ℤ) := by norm_num

theorem even_thirteen_add_one : Even (((13 : ℕ) : ℤ) + 1) := ⟨7, by norm_num⟩

theorem finrank_jacobiCuspCoeffs_fourteen :
    Module.finrank ℂ (jacobiCuspCoeffs ((14 : ℕ) : ℤ)) = 1 := by
  rw [finrank_jacobiCuspCoeffs ⟨7, rfl⟩]; decide

/-- `φ_{14,1} = φ_{10,1} E₄` as a plus cusp form in `S⁺_{27/2}`. -/
noncomputable def phiFourteenPlus : PlusCuspForm 14 :=
  toPlusCuspForm (m := 7) (by norm_num) (by norm_num) phiC14_nonpos phiFourteenForm
    hasSum_jc_phiC14

/-- The witness at `λ = 13` (`m = 7`). -/
noncomputable abbrev hFourteen : PlusCuspForm (((13 : ℕ) : ℤ) + 1) := phiFourteenPlus

theorem hFourteen_coeff_three : hFourteen.coeff 3 = 1 := by
  show discPart phiC14 3 = 1
  simp [discPart, phiC14_three]

theorem hFourteen_coeff_ne_zero : hFourteen.coeff ≠ 0 := fun h ↦ by
  have := hFourteen_coeff_three
  rw [h] at this
  norm_num at this

theorem plusPetK_hFourteen_pos : 0 < plusPetK (m := 7) hFourteen :=
  plusPetK_pos hFourteen_coeff_ne_zero

theorem im_e4Coef (j : ℕ) : (e4Coef j).im = 0 := by
  rw [e4Coef, qExpansion_E₄_eq_map, PowerSeries.coeff_map]
  simp

theorem im_phiC14 (N : ℤ) : (phiC14 N).im = 0 := by
  rw [phiC14, Complex.im_tsum (summable_phiC14_terms N)]
  have ht : ∀ m : ℕ, (phiC0 (N - 4 * m) * e4Coef m).im = 0 := fun m ↦ by
    rw [Complex.mul_im, im_phiC0, im_e4Coef]; ring
  simp_rw [ht]
  simp

/-- **Every Fourier coefficient `hFourteen.coeff N` of `φ_{14,1}` is real.** -/
theorem im_hFourteen_coeff (N : ℤ) : (hFourteen.coeff N).im = 0 := by
  show (discPart phiC14 N).im = 0
  unfold discPart
  split_ifs <;> simp [im_phiC14]

/-- `E₄² E₆` as a modular form of weight `14` on `SL(2, ℤ)`. -/
noncomputable def E₁₄_prod : ModularForm 𝒮ℒ 14 :=
  ModularForm.mcast (by norm_num) (E₄.mul (E₄.mul E₆))

theorem E₁₄_prod_apply (z : ℍ) : E₁₄_prod z = E₄ z ^ 2 * E₆ z := by
  change (E₄.mul (E₄.mul E₆)) z = E₄ z ^ 2 * E₆ z
  simp only [ModularForm.coe_mul, Pi.mul_apply]
  ring

/-- The normalised weight-26 eigenform `ΔE₄²E₆ ∈ S₂₆(SL(2, ℤ))`. -/
noncomputable def deltaE14 : CuspForm 𝒮ℒ ((2 * 12 + 2 : ℕ) : ℤ) :=
  CuspForm.discriminantEquiv.symm (ModularForm.mcast (by norm_num) E₁₄_prod)

theorem deltaE14_apply (z : ℍ) :
    deltaE14 z = ModularForm.discriminant z * (E₄ z ^ 2 * E₆ z) := by
  have h := CuspForm.discriminantEquiv_apply deltaE14 z
  have heq : CuspForm.discriminantEquiv deltaE14 = ModularForm.mcast (by norm_num) E₁₄_prod :=
    LinearEquiv.apply_symm_apply _ _
  rw [heq] at h
  have h1 : (ModularForm.mcast (by norm_num) E₁₄_prod : ModularForm 𝒮ℒ (26 - 12)) z =
      E₄ z ^ 2 * E₆ z := E₁₄_prod_apply z
  rw [h1, eq_div_iff (discriminant_ne_zero z)] at h
  rw [← h]
  ring

/-- The Fourier coefficients of `ΔE₄²E₆ = q − 48q² + ⋯`. -/
noncomputable def dE14 (j : ℕ) : ℂ :=
  (qExpansion 1 CuspForm.discriminant *
    (qExpansion 1 E₄ * (qExpansion 1 E₄ * qExpansion 1 E₆))).coeff j

theorem coeff_eq_of_eq_smul_E₁₄ {k : ℤ} (f : CuspForm 𝒮ℒ k) {c : ℂ}
    (hc : ∀ z : ℍ, f z = c * (ModularForm.discriminant z * (E₄ z ^ 2 * E₆ z))) (j : ℕ) :
    (qExpansion 1 f).coeff j = c * dE14 j := by
  have hfun : (f : ℍ → ℂ) =
      ⇑(c • CuspForm.discriminant) * ⇑(E₄.mul (E₄.mul E₆)) :=
    funext fun z ↦ by
      rw [hc z, Pi.mul_apply, smul_apply, smul_eq_mul, CuspForm.coe_discriminant,
        ModularForm.coe_mul, ModularForm.coe_mul, Pi.mul_apply, Pi.mul_apply]
      ring
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, ModularForm.coe_mul,
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, ModularForm.coe_mul,
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    show ⇑(c • CuspForm.discriminant) = c • ⇑CuspForm.discriminant from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, smul_mul_assoc,
    PowerSeries.coeff_smul, smul_eq_mul, dE14]

theorem coeff_deltaE14 (j : ℕ) : (qExpansion 1 deltaE14).coeff j = dE14 j := by
  have h := coeff_eq_of_eq_smul_E₁₄ deltaE14 (c := 1)
    (fun z ↦ by rw [one_mul]; exact deltaE14_apply z) j
  simpa only [one_mul] using h

theorem dE14_eq_coeff (j : ℕ) :
    dE14 j =
      ((PowerSeries.coeff j ((serA ^ 3 - serB ^ 2) * (serA ^ 2 * serB)) : ℤ) : ℂ) / 1728 := by
  rw [dE14, CuspForm.coe_discriminant,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq,
    qExpansion_E₄_eq_map, qExpansion_E₆_eq_map, smul_mul_assoc, PowerSeries.coeff_smul,
    ← map_pow, ← map_pow, ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    show serA * (serA * serB) = serA ^ 2 * serB by ring, PowerSeries.coeff_map, smul_eq_mul]
  simp only [eq_intCast]
  ring

theorem im_dE14 (j : ℕ) : (dE14 j).im = 0 := by
  rw [dE14_eq_coeff]
  simp

theorem dE14_one : dE14 1 = 1 := by
  obtain ⟨e0, -, -, -, -, -, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  obtain ⟨d0, d1, -, -⟩ := coeffs_discriminant
  have h0 : (qExpansion 1 E₄ * (qExpansion 1 E₄ * qExpansion 1 E₆)).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    have hf0 : (qExpansion 1 E₆).coeff 0 = 1 :=
      (TauTrack.S55.coeffs_E₄E₆).2.2.2.1
    rw [e0, hf0]
    norm_num
  rw [dE14, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
    Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add]
  rw [d0, d1, h0]
  norm_num

theorem deltaE14_ne_zero : deltaE14 ≠ 0 := fun h ↦ by
  have h1 := coeff_deltaE14 1
  rw [h, dE14_one] at h1
  have h0 : (qExpansion 1 (0 : CuspForm 𝒮ℒ ((2 * 12 + 2 : ℕ) : ℤ))).coeff 1 = 0 := by
    have : (⇑(0 : CuspForm 𝒮ℒ ((2 * 12 + 2 : ℕ) : ℤ)) : ℍ → ℂ) =
        (0 : ℂ) • ⇑deltaE14 := by
      funext z; simp
    rw [this, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, zero_smul]
  rw [h0] at h1
  exact zero_ne_one h1

theorem petOne_deltaE14_pos : 0 < petOne deltaE14 := petOne_pos deltaE14_ne_zero

theorem E₁₄_prod_ne_zero : E₁₄_prod ≠ 0 := fun h ↦ deltaE14_ne_zero <| by
  apply DFunLike.ext
  intro z
  rw [deltaE14_apply, ← E₁₄_prod_apply, h]
  simp

theorem rank_modularForm_fourteen : Module.rank ℂ (ModularForm 𝒮ℒ 14) = 1 := by
  have h := ModularForm.dimension_level_one 14 ⟨7, rfl⟩
  rw [ite_eq_left (by decide)] at h
  simpa using h

/-- **`S₂₆ = ℂ · ΔE₄²E₆`**: `f/Δ ∈ M₁₄ = ℂ · E₄²E₆`. -/
theorem exists_eq_smul_discriminant_mul_E₁₄ (f : CuspForm 𝒮ℒ 26) :
    ∃ c : ℂ, ∀ z : ℍ, f z = c * (ModularForm.discriminant z * (E₄ z ^ 2 * E₆ z)) := by
  set g : ModularForm 𝒮ℒ 14 := ModularForm.mcast (by norm_num) (CuspForm.discriminantEquiv f)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E₁₄_prod = g :=
    (finrank_eq_one_iff_of_ne_zero' E₁₄_prod E₁₄_prod_ne_zero).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp rank_modularForm_fourteen) g
  refine ⟨c, fun z ↦ ?_⟩
  have h1 : g z = f z / ModularForm.discriminant z := CuspForm.discriminantEquiv_apply f z
  have h2 : g z = c * (E₄ z ^ 2 * E₆ z) := by
    rw [← hc]
    change c * E₁₄_prod z = _
    rw [E₁₄_prod_apply]
  rw [h2, eq_div_iff (discriminant_ne_zero z)] at h1
  rw [← h1]
  ring

theorem shkLiftAllD_hFourteen_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (z : ℍ) :
    (kdD D hD hDneg).shkLift hFourteen z =
      liftCD D.natAbs 13 * hFourteen.coeff D.natAbs * deltaE14 z := by
  obtain ⟨c, hc⟩ := exists_eq_smul_discriminant_mul_E₁₄
    (shkCuspAllD hD hDneg hFourteen even_thirteen_add_one : CuspForm 𝒮ℒ 26)
  have h1 := (qExpansion_coeff_shkCuspAllD hD hDneg hFourteen even_thirteen_add_one 1).symm.trans
    (coeff_eq_of_eq_smul_E₁₄ _ hc 1)
  rw [Nat.cast_one, liftCoeffAllD_one hD hDneg hFourteen even_thirteen_add_one, dE14_one] at h1
  have hc1 : c = liftCD D.natAbs 13 * hFourteen.coeff D.natAbs := by linear_combination -h1
  rw [← shkCuspAllD_apply hD hDneg hFourteen even_thirteen_add_one, hc z, hc1, deltaE14_apply]

theorem L_deltaE14_chiD_thirteen_im_eq_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] :
    (ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13).im = 0 := by
  have h := L_twistOne_chiD_im_eq_zero (m := 7) (by norm_num) hD hDneg deltaE14
    fun j ↦ by rw [coeff_deltaE14]; exact im_dE14 j
  simpa using h

/-- **Uniform Kohnen–Zagier formula at weight 26 (`ΔE₄²E₆`, `φ_{14,1}`) across every
negative fundamental discriminant `D < 0`** (unconditional, even when `hFourteen.coeff |D| = 0`):
`c₁₄(|D|)² / ⟨h₁₄, h₁₄⟩ =
  (12!/π¹³) |D|^{25/2} L(ΔE₄²E₆ ⊗ χ_D, 13) / ⟨ΔE₄²E₆, ΔE₄²E₆⟩`. -/
theorem kohnenZagierFourteenAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    hFourteen.coeff D.natAbs ^ 2 / (plusPetK (m := 7) hFourteen : ℂ) =
      (Nat.factorial 12 : ℂ) / (π : ℂ) ^ 13 *
        (((D.natAbs : ℝ) ^ ((25 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13 /
          (petOne deltaE14 : ℂ) := by
  have h := kohnenZagierWeightK_of_finrank_eq_one (m := 7) (by norm_num) hD hDneg hFourteen
    hFourteen_coeff_ne_zero finrank_jacobiCuspCoeffs_fourteen.le deltaE14 deltaE14_ne_zero
    (L_deltaE14_chiD_thirteen_im_eq_zero hD hDneg) (shkLiftAllD_hFourteen_eq hD hDneg)
  rw [norm_sq_eq_sq_of_im_eq_zero (im_hFourteen_coeff D.natAbs),
    show (2 : ℝ) * (7 : ℕ) - 3 / 2 = (25 : ℝ) / 2 by norm_num,
    show ((2 * 7 - 1 : ℕ) : ℂ) = 13 by norm_num] at h
  exact h

theorem L_deltaE14_chiD_thirteen_re_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    (ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13).re =
      (π ^ 13 / (Nat.factorial 12 : ℝ)) * (D.natAbs : ℝ) ^ (-((25 : ℝ) / 2)) *
        (petOne deltaE14 / plusPetK (m := 7) hFourteen) * (hFourteen.coeff D.natAbs).re ^ 2 := by
  have h := L_twistOne_chiD_re_eq_of_finrank_eq_one (m := 7) (by norm_num) hD hDneg hFourteen
    hFourteen_coeff_ne_zero finrank_jacobiCuspCoeffs_fourteen.le deltaE14 deltaE14_ne_zero
    (L_deltaE14_chiD_thirteen_im_eq_zero hD hDneg) (shkLiftAllD_hFourteen_eq hD hDneg)
  have hnsq : ‖hFourteen.coeff D.natAbs‖ ^ 2 = (hFourteen.coeff D.natAbs).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, im_hFourteen_coeff, mul_zero,
      add_zero, sq]
  rw [hnsq, show (2 : ℝ) * (7 : ℕ) - 3 / 2 = (25 : ℝ) / 2 by norm_num,
    show ((2 * 7 - 1 : ℕ) : ℂ) = 13 by norm_num] at h
  exact h

/-- **Nonnegativity at weight 26**:
`L(ΔE₄²E₆ ⊗ χ_D, 13) ≥ 0` for all fundamental `D < 0`. -/
theorem L_deltaE14_chiD_thirteen_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    0 ≤ (ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13).re := by
  have h := L_twistOne_chiD_nonneg_of_finrank_eq_one (m := 7) (by norm_num) hD hDneg hFourteen
    hFourteen_coeff_ne_zero finrank_jacobiCuspCoeffs_fourteen.le deltaE14 deltaE14_ne_zero
    (L_deltaE14_chiD_thirteen_im_eq_zero hD hDneg) (shkLiftAllD_hFourteen_eq hD hDneg)
  simpa using h

/-- **Positivity at weight 26**:
`L(ΔE₄²E₆ ⊗ χ_D, 13) > 0 ↔ hFourteen.coeff |D| ≠ 0`. -/
theorem L_deltaE14_chiD_thirteen_pos_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] :
    0 < (ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13).re ↔
      hFourteen.coeff D.natAbs ≠ 0 := by
  have h := L_twistOne_chiD_pos_iff_of_finrank_eq_one (m := 7) (by norm_num) hD hDneg hFourteen
    hFourteen_coeff_ne_zero finrank_jacobiCuspCoeffs_fourteen.le deltaE14 deltaE14_ne_zero
    (L_deltaE14_chiD_thirteen_im_eq_zero hD hDneg) (shkLiftAllD_hFourteen_eq hD hDneg)
  simpa using h

/-- **Nonvanishing at weight 26**:
`L(ΔE₄²E₆ ⊗ χ_D, 13) ≠ 0 ↔ hFourteen.coeff |D| ≠ 0`. -/
theorem L_deltaE14_chiD_thirteen_ne_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] :
    ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13 ≠ 0 ↔
      hFourteen.coeff D.natAbs ≠ 0 := by
  have h := L_twistOne_chiD_ne_zero_iff_of_finrank_eq_one (m := 7) (by norm_num) hD hDneg
    hFourteen hFourteen_coeff_ne_zero finrank_jacobiCuspCoeffs_fourteen.le deltaE14
    deltaE14_ne_zero (L_deltaE14_chiD_thirteen_im_eq_zero hD hDneg)
    (shkLiftAllD_hFourteen_eq hD hDneg)
  simpa using h

/-- **Ratio of central `L`-values at weight 26**:
`L(ΔE₄²E₆ ⊗ χ_{D₁}, 13) / L(ΔE₄²E₆ ⊗ χ_{D₂}, 13) =
  (|D₂| / |D₁|)^{25/2} · (c₁₄(|D₁|) / c₁₄(|D₂|))²`. -/
theorem L_deltaE14_chiD_thirteen_ratio {D₁ D₂ : ℤ}
    (hD₁ : Int.IsFundamentalDiscr D₁) (hD₁neg : D₁ < 0) [NeZero D₁.natAbs]
    (hD₂ : Int.IsFundamentalDiscr D₂) (hD₂neg : D₂ < 0) [NeZero D₂.natAbs]
    (hc₂ : hFourteen.coeff D₂.natAbs ≠ 0) :
    ModularForm.L twentySix_pos (twistOne (chiD hD₁) deltaE14) 13 /
        ModularForm.L twentySix_pos (twistOne (chiD hD₂) deltaE14) 13 =
      ((((D₂.natAbs : ℝ) / (D₁.natAbs : ℝ)) ^ ((25 : ℝ) / 2) : ℝ) : ℂ) *
        (hFourteen.coeff D₁.natAbs / hFourteen.coeff D₂.natAbs) ^ 2 := by
  have h := L_twistOne_chiD_ratio_of_finrank_eq_one (m := 7) (by norm_num) hD₁ hD₁neg hD₂
    hD₂neg hFourteen hFourteen_coeff_ne_zero finrank_jacobiCuspCoeffs_fourteen.le deltaE14
    deltaE14_ne_zero (L_deltaE14_chiD_thirteen_im_eq_zero hD₁ hD₁neg)
    (L_deltaE14_chiD_thirteen_im_eq_zero hD₂ hD₂neg)
    (shkLiftAllD_hFourteen_eq hD₁ hD₁neg) (shkLiftAllD_hFourteen_eq hD₂ hD₂neg) hc₂
  rw [div_pow, norm_sq_eq_sq_of_im_eq_zero (im_hFourteen_coeff D₁.natAbs),
    norm_sq_eq_sq_of_im_eq_zero (im_hFourteen_coeff D₂.natAbs), ← div_pow,
    show (2 : ℝ) * (7 : ℕ) - 3 / 2 = (25 : ℝ) / 2 by norm_num,
    show ((2 * 7 - 1 : ℕ) : ℂ) = 13 by norm_num] at h
  exact h

/-- **Specialization of weight 26 to `D₂ = −3` (`hFourteen.coeff 3 = 1`)**:
`L(ΔE₄²E₆ ⊗ χ_D, 13) = (3/|D|)^{25/2} c₁₄(|D|)² L(ΔE₄²E₆ ⊗ χ₋₃, 13)`. -/
theorem L_deltaE14_chiD_thirteen_div_neg_three {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] :
    ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13 =
      ((((3 : ℝ) / (D.natAbs : ℝ)) ^ ((25 : ℝ) / 2) : ℝ) : ℂ) *
        hFourteen.coeff D.natAbs ^ 2 *
        ModularForm.L twentySix_pos
          (twistOne (chiD isFundamentalDiscr_neg_three_allD) deltaE14) 13 := by
  have hc3 : hFourteen.coeff ((-3 : ℤ).natAbs : ℤ) = 1 := by
    simpa only [show (((-3 : ℤ).natAbs : ℕ) : ℤ) = 3 by decide] using hFourteen_coeff_three
  have hc3ne : hFourteen.coeff ((-3 : ℤ).natAbs : ℤ) ≠ 0 := by rw [hc3]; exact one_ne_zero
  have hL3 : ModularForm.L twentySix_pos
      (twistOne (chiD isFundamentalDiscr_neg_three_allD) deltaE14) 13 ≠ 0 :=
    (L_deltaE14_chiD_thirteen_ne_zero_iff isFundamentalDiscr_neg_three_allD (by norm_num)).mpr
      hc3ne
  have hrat := L_deltaE14_chiD_thirteen_ratio hD hDneg isFundamentalDiscr_neg_three_allD
    (by norm_num) hc3ne
  rw [hc3, div_one, show (((-3 : ℤ).natAbs : ℕ) : ℝ) = 3 by norm_num, div_eq_iff hL3] at hrat
  exact hrat

end TauTrack.ShimuraKohnen
