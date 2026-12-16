import TauTrack.ShimuraKohnen.KohnenZagierAveraged
import TauTrack.ShimuraKohnen.KohnenZagierWeightK

/-!
# The averaged Kohnen–Zagier formula in every dimension (`D < 0`, weight `2(2m − 1)`)

The companion of `KohnenZagierAveraged.lean` for odd `λ = 2m − 1` (`m ≥ 5`) and fundamental
discriminants `D < 0`, where the plus space is the Jacobi-side model `PlusCuspForm` and the
`|D|`-th Poincaré series is `pjPlusK m (n_D, μ_D)`.

* `peterssonInnerFd_shkCuspAllD_pjPlusK` (**the pairing form**): for every cusp form `f` of weight
  `2(2m − 1)`, `⟨f, Φ_D(P_{|D|})⟩ = 2 κ conj(b_D(f))` with
  `b_D(f) = (−1)^{m−1} (|D|/2)^{2m−1} ((2m−2)!/π^{2m−1}) L(f ⊗ χ_D, 2m − 1)`.
* `pjPlusK_coeff_eq_sum_L` (**the averaged formula**): the `|D|`-th coefficient of `P_{|D|}` is
  `κ · 2^{−(4m−2)} ((2m−2)!/π^{2m−1}) |D|^{2m−3/2} Σ_f L(f ⊗ χ_D, 2m − 1)/⟨f, f⟩`, the sum over
  the normalised Hecke eigenforms of level one and weight `2(2m − 1)`.

Both statements hold whatever the dimension of the two spaces.  No named inputs.
-/

open Complex Filter Topology Set MeasureTheory ModularForm
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen.Averaged

open TauCeti HeckeRing.GL2
open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace

theorem plusWeight_cast (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m : ℕ) : ℤ) = ((2 * m - 1 : ℕ) : ℤ) + 1 := by omega

/-- The `|D|`-th Poincaré series of the plus space of weight `2m − 1/2`, read at the weight
index `λ + 1` with `λ = 2m − 1` that the lift uses. -/
noncomputable def poincareNegK {m : ℕ} (hm : 5 ≤ m) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) : PlusCuspForm (((2 * m - 1 : ℕ) : ℤ) + 1) :=
  plusWeight_cast m (by omega) ▸
    pjPlusK m hm (nD_idx D) (muD D) (three_le_four_mul_nD_sub_rD_sq hD hDneg)

theorem poincareNegK_coeff {m : ℕ} (hm : 5 ≤ m) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) :
    (poincareNegK hm hD hDneg).coeff =
      (pjPlusK m hm (nD_idx D) (muD D) (three_le_four_mul_nD_sub_rD_sq hD hDneg)).coeff :=
  plusCuspForm_cast_coeff _ _

theorem even_plusWeight (m : ℕ) (hm : 1 ≤ m) : Even (((2 * m - 1 : ℕ) : ℤ) + 1) :=
  ⟨m, by omega⟩

/-- **The pairing form of the averaged formula, `D < 0`.** For every cusp form `f` of weight
`2(2m − 1)`, `⟨f, Φ_D(P_{|D|})⟩ = 2 conj(b_D(f)) κ`. -/
theorem peterssonInnerFd_shkCuspAllD_pjPlusK {m : ℕ} (hm : 5 ≤ m) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) :
    CuspForm.peterssonInnerFd f
        (shkCuspAllD hD hDneg (poincareNegK hm hD hDneg) (even_plusWeight m (by omega))) =
      2 * conj (bAdjK (by omega) D hD f) * (kappaNK m D.natAbs : ℂ) := by
  set P := pjPlusK m hm (nD_idx D) (muD D) (three_le_four_mul_nD_sub_rD_sq hD hDneg) with hP
  have hP0 : (poincareNegK hm hD hDneg).hMu0 = P.hMu0 := plusCuspForm_cast_hMu0 _ _
  have hP1 : (poincareNegK hm hD hDneg).hMu1 = P.hMu1 := plusCuspForm_cast_hMu1 _ _
  have hadj := lift_adjoint_allD D hD hDneg (lam := 2 * m - 1) (poincareNegK hm hD hDneg)
    (k := ((2 * (2 * m - 1) : ℕ) : ℤ)) (by positivity) f
  have hexp : ((2 * m - 1 : ℕ) : ℝ) + 1 / 2 = (2 * m : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h7 := integral_fdo_uWNK_adjPairK hm hD hDneg f
  have hu : ∀ τ : ℍ,
      ((poincareNegK hm hD hDneg).hMu0 τ * conj ((kdD D hD hDneg).adjMu (2 * m - 1) 0 f τ) +
        (poincareNegK hm hD hDneg).hMu1 τ * conj ((kdD D hD hDneg).adjMu (2 * m - 1) 1 f τ)) *
        ((τ.im ^ (((2 * m - 1 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) =
      2 * uWNK hm ((kdD D hD hDneg).adjPairK m (by omega) f) (nD_idx D) (muD D)
        (three_le_four_mul_nD_sub_rD_sq hD hDneg) τ := by
    intro τ
    have a0 : ((kdD D hD hDneg).adjPairK m (by omega) f).Y0 τ =
        (kdD D hD hDneg).adjMu (2 * m - 1) 0 f τ := rfl
    have a1 : ((kdD D hD hDneg).adjPairK m (by omega) f).Y1 τ =
        (kdD D hD hDneg).adjMu (2 * m - 1) 1 f τ := rfl
    rw [uWNK_eq_mul_rpow, a0, a1, hexp, hP0, hP1]
    push_cast
    ring
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet (fun τ _ ↦ hu τ),
    integral_const_mul, h7] at hadj
  rw [CuspForm.peterssonInnerFd_def, UpperHalfPlane.peterssonInner_fd_eq_fdo,
    UpperHalfPlane.peterssonInner_def, mul_assoc, ← hadj]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  rw [UpperHalfPlane.petersson, shkCuspAllD_apply, zpow_natCast]
  push_cast
  ring

/-- **The averaged formula, raw constants, `D < 0`.**
`C_λ c_{P_{|D|}}(|D|) = 2 κ Σ_f conj(b_D(f))/⟨f, f⟩`. -/
theorem liftCD_mul_pjPlusK_coeff {m : ℕ} (hm : 5 ≤ m) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs] :
    liftCD D.natAbs (2 * m - 1) *
        (pjPlusK m hm (nD_idx D) (muD D)
          (three_le_four_mul_nD_sub_rD_sq hD hDneg)).coeff (D.natAbs : ℤ) =
      2 * (kappaNK m D.natAbs : ℂ) *
        ∑ f : Newform 1 ((2 * (2 * m - 1) : ℕ) : ℤ),
          conj (bAdjK (by omega) D hD (levelOneNewformBasis _ f)) /
            (petOne (levelOneNewformBasis _ f) : ℂ) := by
  have h1 := qExpansion_coeff_shkCuspAllD hD hDneg (poincareNegK hm hD hDneg)
    (even_plusWeight m (by omega)) 1
  rw [Nat.cast_one, liftCoeffAllD_one hD hDneg _ (even_plusWeight m (by omega)),
    poincareNegK_coeff] at h1
  rw [← h1, coeff_one_eq_sum_petersson, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [peterssonInnerFd_shkCuspAllD_pjPlusK hm hD hDneg]
  ring

/-- **The averaged Kohnen–Zagier formula, Poincaré form, in every dimension (`D < 0`).** For
`m ≥ 5` and every fundamental `D < 0`, the `|D|`-th coefficient of the `|D|`-th Poincaré series
of `S⁺_{2m−1/2}` is
`κ · 2^{−(4m−2)} · ((2m−2)!/π^{2m−1}) · |D|^{2m−3/2} · Σ_f L(f ⊗ χ_D, 2m − 1)/⟨f, f⟩`,
the sum over the normalised Hecke eigenforms `f` of level one and weight `2(2m − 1)`. -/
theorem pjPlusK_coeff_eq_sum_L {m : ℕ} (hm : 5 ≤ m) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs] :
    (pjPlusK m hm (nD_idx D) (muD D)
        (three_le_four_mul_nD_sub_rD_sq hD hDneg)).coeff (D.natAbs : ℤ) =
      (kappaNK m D.natAbs : ℂ) * ((2 : ℂ) ^ (4 * m - 2))⁻¹ *
        (((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1)) *
        (((D.natAbs : ℝ) ^ ((2 * m : ℝ) - 3 / 2) : ℝ) : ℂ) *
        ∑ f : Newform 1 ((2 * (2 * m - 1) : ℕ) : ℤ),
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
            (twistOne (chiD hD) (levelOneNewformBasis _ f)) ((2 * m - 1 : ℕ) : ℂ) /
            (petOne (levelOneNewformBasis _ f) : ℂ) := by
  have hraw := liftCD_mul_pjPlusK_coeff hm hD hDneg
  set c := (pjPlusK m hm (nD_idx D) (muD D)
    (three_le_four_mul_nD_sub_rD_sq hD hDneg)).coeff (D.natAbs : ℤ) with hc
  have hsum : ∑ f : Newform 1 ((2 * (2 * m - 1) : ℕ) : ℤ),
        conj (bAdjK (by omega) D hD (levelOneNewformBasis _ f)) /
          (petOne (levelOneNewformBasis _ f) : ℂ) =
      (-1 : ℂ) ^ (m - 1) * ((D.natAbs : ℂ) / 2) ^ (2 * m - 1) *
        (((2 * m - 2).factorial : ℂ) / (π : ℂ) ^ (2 * m - 1)) *
        ∑ f : Newform 1 ((2 * (2 * m - 1) : ℕ) : ℤ),
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * m - 1) : ℕ) : ℤ))
            (twistOne (chiD hD) (levelOneNewformBasis _ f)) ((2 * m - 1 : ℕ) : ℂ) /
            (petOne (levelOneNewformBasis _ f) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [conj_bAdjK (by omega) hD _
      (L_twistOne_chiD_im_eq_zero (by omega) hD hDneg _ (im_coeff_newformBasis f)), bAdjK]
    ring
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
  rw [hsum, hliftC] at hraw
  have hsignNe : (-1 : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrD := rD_ne_zero hD hDneg
  have h2a : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2b : (2 : ℂ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hDpow := rpow_two_mul_sub_three_half_mul_rD (by omega : 1 ≤ m) hD hDneg
  have h2split : (2 : ℂ) ^ (4 * m - 2) = (2 : ℂ) ^ (2 * m - 1) * (2 : ℂ) ^ (2 * m - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2succ : (2 : ℂ) ^ (2 * m) = 2 * (2 : ℂ) ^ (2 * m - 1) := by
    rw [← pow_succ']; congr 1; omega
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hsignNe h2a) hrD)
  rw [hraw, div_pow, h2split, ← hDpow, h2succ]
  field_simp

end TauTrack.ShimuraKohnen.Averaged
