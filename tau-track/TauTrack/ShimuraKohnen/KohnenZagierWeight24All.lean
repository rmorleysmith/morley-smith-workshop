import TauTrack.ShimuraKohnen.KohnenZagierWeight24Five
import TauTrack.ShimuraKohnen.ShimuraHeckeFour

/-!
# Kohnen–Zagier in dimension two at every fundamental discriminant `D > 0`

For the two normalised Hecke eigenforms `f` of weight `24` and their Kohnen forms
`g ∈ S⁺_{25/2}` (`KohnenZagierWeight24.lean`), with Kohnen's operator `T(4)` of
`PlusHeckeFour.lean`:

* `heckeFour_kohnenForm`: `T(4) g = a_f(2) g`.  The space is two-dimensional and a form in it is
  determined by `c(1)`, `c(4)`; the two coefficients of `T(4) g` are `c_g(4) + 2¹¹` and
  `c_g(16) + 2²³`, and the identities needed are `c_g(4) = a − 2¹¹` and the quadratic equation
  of `a`; `heckeFour_kohnenForm_of_lift` is a second derivation, from `T₂ Φ₁ = Φ₁ T(4)` and the
  injectivity of `Φ₁`;
* `kohnen_relation`: Kohnen's relation `c_g(4D) + χ_D(2) 2¹¹ c_g(D) = a_f(2) c_g(D)` at every
  fundamental discriminant `D > 0` — the `D`-th coefficient of `T(4) g = a g`;
* `shkLinPos_kohnenForm`: the `D`-th Shimura lift sends `g` to a multiple of `f`,
  `Φ_D g = C_D c_g(D) f`;
* **`kohnenZagier_weight24_fundamental`**:
  `|c_g(D)|²/⟨g, g⟩ = (11!/π¹²) D^{23/2} L(f ⊗ χ_D, 12)/⟨f, f⟩` for every fundamental
  discriminant `D > 0` and both eigenforms;
* `L_weight24_twist_central_value`: the central values `L(f ⊗ χ_D, 12)` are real and
  non-negative, and vanish exactly when `c_g(D) = 0`.

No hypotheses.
-/

open Complex Filter Topology Set MeasureTheory ModularForm
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen.Weight24

open TauCeti HeckeRing.GL2
open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.PoincarePos
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.AdjointPosAllD
open TauTrack.ShimuraKohnen.Averaged
open TauTrack.ShimuraKohnen.PlusHeckeFour

/-- **The Kohnen forms are eigenforms of `T(4)`**: `T(4) g = a_f(2) g`. -/
theorem heckeFour_kohnenForm (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    heckeFour (even_two_mul 6) (kohnenForm f) = a2 f • kohnenForm f := by
  refine eq_of_coeff_one_four ?_ ?_
  · refine (heckeFour_coeff_four_mul_add_one (even_two_mul 6) (kohnenForm f) 0).trans ?_
    change (kohnenForm f).coeff 4 + (-1) ^ 0 * (2 ^ (2 * 6) / 2) * (kohnenForm f).coeff 1 =
      a2 f * (kohnenForm f).coeff 1
    rw [kohnenForm_coeff_four, kohnenForm_coeff_one]
    norm_num
  · refine (heckeFour_coeff_four_mul (even_two_mul 6) (kohnenForm f) 1).trans ?_
    change (kohnenForm f).coeff 16 + 2 ^ (2 * (2 * 6)) / 2 * (kohnenForm f).coeff 1 =
      a2 f * (kohnenForm f).coeff 4
    rw [kohnenForm_coeff_sixteen, kohnenForm_coeff_four, kohnenForm_coeff_one]
    linear_combination (-1 : ℂ) * a2_sq f

/-- The same eigenform property from the intertwining relation `T₂ Φ₁ = Φ₁ T(4)` and the
injectivity of `Φ₁`; this derivation uses neither `c_g(16)` nor the quadratic equation of `a`. -/
theorem heckeFour_kohnenForm_of_lift (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    heckeFour (even_two_mul 6) (kohnenForm f) = a2 f • kohnenForm f :=
  heckeFour_eq_smul_of_lift Int.isFundamentalDiscr_one zero_lt_one (by norm_num)
    (even_two_mul 6) S1_injective (heckeT_two_nf f) (S1_kohnenForm f)

/-- **Kohnen's relation at every fundamental discriminant `D > 0`**:
`c_g(4D) + χ_D(2) 2¹¹ c_g(D) = a_f(2) c_g(D)`. -/
theorem kohnen_relation {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (kohnenForm f).coeff (D.natAbs * 2 ^ 2) +
        ((fundamentalDiscriminantChar D hD (2 : ZMod D.natAbs) : ℤ) : ℂ) * 2 ^ 11 *
          (kohnenForm f).coeff D.natAbs =
      a2 f * (kohnenForm f).coeff D.natAbs := by
  have h := heckeFour_coeff_fundamental (even_two_mul 6) (kohnenForm f) hD hDpos
  rw [heckeFour_kohnenForm, PosPlusCuspForm.smul_coeff] at h
  have e : D.natAbs * 2 ^ 2 = 4 * D.natAbs := by ring
  rw [e]
  linear_combination -h

/-- **Every Shimura lift is diagonal on the Kohnen forms**: `Φ_D g = C_D c_g(D) f` for every
fundamental discriminant `D > 0`. -/
theorem shkLinPos_kohnenForm {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    shkLinPos hD hDpos (by norm_num) (even_two_mul 6) (kohnenForm f) =
      (liftCDPos D.natAbs (2 * 6) * (kohnenForm f).coeff D.natAbs) • nf f :=
  shkLinPos_kohnenForm_of_relation hD hDpos f (kohnen_relation hD hDpos f)

/-- **Kohnen–Zagier in dimension two at every fundamental discriminant `D > 0`.**  For each of
the two normalised Hecke eigenforms `f` of weight `24`, with Kohnen form `g ∈ S⁺_{25/2}`
(`c_g(1) = 1`):
`|c_g(D)|²/⟨g, g⟩ = (11!/π¹²) D^{23/2} L(f ⊗ χ_D, 12)/⟨f, f⟩`. -/
theorem kohnenZagier_weight24_fundamental {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ((‖(kohnenForm f).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPosNorm (kohnenForm f) : ℂ) =
      (((2 * 6 - 1).factorial : ℂ) / (π : ℂ) ^ (2 * 6)) *
        (((D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ))
          (twistOne (chiD hD) (nf f)) ((2 * 6 : ℕ) : ℂ) / (petOne (nf f) : ℂ) :=
  kohnenZagier_weight24_of_relation hD hDpos (fun f' ↦ kohnen_relation hD hDpos f') f

/-- **The central values of the quadratic twists are real and non-negative**: for every
fundamental discriminant `D > 0` and both eigenforms `f` of weight `24`,
`L(f ⊗ χ_D, 12) = (π¹²/11!) D^{-23/2} ⟨f, f⟩ |c_g(D)|²/⟨g, g⟩`. -/
theorem L_weight24_twist_central_value {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ))
        (twistOne (chiD hD) (nf f)) ((2 * 6 : ℕ) : ℂ) =
      ((π ^ (2 * 6) / ((2 * 6 - 1).factorial : ℝ) /
        (D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) * petOne (nf f) *
          (‖(kohnenForm f).coeff D.natAbs‖ ^ 2 / plusPetPosNorm (kohnenForm f)) : ℝ) : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := kohnenZagier_weight24_fundamental hD hDpos f
  have hg : 0 < plusPetPosNorm (kohnenForm f) :=
    plusPetPosNorm_pos_of_ne_zero (kohnenForm_ne_zero f)
  have hf : 0 < petOne (nf f) := petOne_newformBasis_pos f
  have hDn : (0 : ℝ) < (D.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hDpos.ne'
  have hDp : 0 < (D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hDn _
  have hfac : (((2 * 6 - 1).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero _)
  have hpi : (π : ℂ) ^ (2 * 6) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hgC : (plusPetPosNorm (kohnenForm f) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hfC : (petOne (nf f) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
  have hDC : (((D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hDp.ne'
  generalize ((D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) : ℝ) = P at h hDC ⊢
  generalize ModularForm.L _ (twistOne (chiD hD) (nf f)) ((2 * 6 : ℕ) : ℂ) = L at h ⊢
  push_cast
  field_simp at h ⊢
  linear_combination -h

/-- `L(f ⊗ χ_D, 12) ≥ 0` for every fundamental discriminant `D > 0`. -/
theorem L_weight24_twist_central_value_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 ≤ (ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ))
        (twistOne (chiD hD) (nf f)) ((2 * 6 : ℕ) : ℂ)).re := by
  have hg : 0 < plusPetPosNorm (kohnenForm f) :=
    plusPetPosNorm_pos_of_ne_zero (kohnenForm_ne_zero f)
  have hf : 0 < petOne (nf f) := petOne_newformBasis_pos f
  rw [L_weight24_twist_central_value hD hDpos f, Complex.ofReal_re]
  positivity

/-- `L(f ⊗ χ_D, 12) = 0` exactly when the `D`-th coefficient of the Kohnen form vanishes. -/
theorem L_weight24_twist_central_value_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ))
        (twistOne (chiD hD) (nf f)) ((2 * 6 : ℕ) : ℂ) = 0 ↔
      (kohnenForm f).coeff D.natAbs = 0 := by
  have hg : 0 < plusPetPosNorm (kohnenForm f) :=
    plusPetPosNorm_pos_of_ne_zero (kohnenForm_ne_zero f)
  have hf : 0 < petOne (nf f) := petOne_newformBasis_pos f
  have hDn : (0 : ℝ) < (D.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hDpos.ne'
  have hDp : 0 < (D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hDn _
  rw [L_weight24_twist_central_value hD hDpos f, Complex.ofReal_eq_zero]
  have hc : 0 < π ^ (2 * 6) / ((2 * 6 - 1).factorial : ℝ) /
      (D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) * petOne (nf f) := by positivity
  rw [mul_eq_zero, or_iff_right hc.ne', div_eq_zero_iff, or_iff_left hg.ne', pow_eq_zero_iff
    (by norm_num), norm_eq_zero]

end TauTrack.ShimuraKohnen.Weight24
