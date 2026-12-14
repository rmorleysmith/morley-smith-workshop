import TauTrack.ShimuraKohnen.AdjointFourierFour

/-!
# Kohnen–Zagier in dimension two at the discriminant `5`

For the two normalised Hecke eigenforms `f` of weight `24` and their Kohnen forms
`g ∈ S⁺_{25/2}` (`KohnenZagierWeight24.lean`):

* `a2_sq`: the eigenvalue `a = a_f(2)` satisfies `a² = 1080 a + 20468736`, so
  `a = 540 ± 12 √144169`; the equation is read off the Shimura lift of the Kohnen form
  (`a₄(f) = a² − 2²³` against `a₄(Φ₁ g) = C (c_g(16) + 2¹¹ c_g(4) + 2²²)`);
* `kohnenForm_coeff_five`, `kohnenForm_coeff_twenty`: `c_g(5) = 2a − 4368` and
  `c_g(20) = 1888 a + 31991808`, from the coefficients of `E₄ h₈` and `E₆ h₆`;
* `kohnen_relation_five`: Kohnen's relation `c_g(20) + χ₅(2) 2¹¹ c_g(5) = a c_g(5)` — it is the
  quadratic equation of `a`;
* **`kohnenZagier_weight24_five`**:
  `|c_g(5)|²/⟨g, g⟩ = (11!/π¹²) · 5^{23/2} · L(f ⊗ χ₅, 12)/⟨f, f⟩`, for both eigenforms.

No hypotheses.
-/

open Complex Filter Topology Set MeasureTheory ModularForm
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm ArithmeticFunction.sigma

namespace TauTrack.ShimuraKohnen.Weight24

open TauCeti HeckeRing.GL2
open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.PoincarePos
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.AdjointPosAllD
open TauTrack.ShimuraKohnen.Averaged

open private hEightZ hSixZ hEightNum0Z hSixNum0Z convZ convC e2Z e4Z e6Z theta0Z thetaDeriv0Z
  e2Z_low e4Z_low e6Z_low theta0Z_low nat_sqrt_eq_of_bounds
  from TauTrack.ShimuraKohnen.PosPlusSpace

/-! ### More coefficients of `h₈` and `h₆` -/

private theorem sigma_one_values' : σ 1 4 = 7 ∧ σ 1 5 = 6 := by
  refine ⟨?_, ?_⟩ <;> simp [ArithmeticFunction.sigma_apply] <;> decide

private theorem sigma_three_values' : σ 3 4 = 73 ∧ σ 3 5 = 126 := by
  refine ⟨?_, ?_⟩ <;> simp [ArithmeticFunction.sigma_apply] <;> decide

private theorem sigma_five_values' : σ 5 4 = 1057 ∧ σ 5 5 = 3126 := by
  refine ⟨?_, ?_⟩ <;> simp [ArithmeticFunction.sigma_apply] <;> decide

private theorem e2Z_high : e2Z 4 = -168 ∧ e2Z 5 = -144 := by
  obtain ⟨s4, s5⟩ := sigma_one_values'
  simp [e2Z, s4, s5]

private theorem e4Z_high : e4Z 4 = 17520 ∧ e4Z 5 = 30240 := by
  obtain ⟨s4, s5⟩ := sigma_three_values'
  simp [e4Z, s4, s5]

private theorem e6Z_high : e6Z 4 = -532728 ∧ e6Z 5 = -1575504 := by
  obtain ⟨s4, s5⟩ := sigma_five_values'
  simp [e6Z, s4, s5]

private theorem theta0Z_high : theta0Z 4 = 2 ∧ theta0Z 5 = 0 := by
  have h4 : Nat.sqrt 4 = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
  have h5 : Nat.sqrt 5 = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
  simp [theta0Z, h4, h5]

theorem hEight_coeff_twelve : hEight.coeff 12 = 6048 := by
  obtain ⟨a0, a1, a2, a3⟩ := e2Z_low
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨t0, t1, t2, t3⟩ := theta0Z_low
  change (hEightZ 12 : ℂ) = 6048
  have hZ : hEightZ 12 = 6048 := by
    simp [hEightZ, hEightNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, a3, b0, b1,
      b2, b3, c0, c1, c2, c3, t0, t1, t2, t3]
  rw [hZ]; norm_num

theorem hEight_coeff_sixteen : hEight.coeff 16 = -13760 := by
  obtain ⟨a0, a1, a2, a3⟩ := e2Z_low
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨t0, t1, t2, t3⟩ := theta0Z_low
  obtain ⟨a4, -⟩ := e2Z_high
  obtain ⟨b4, -⟩ := e4Z_high
  obtain ⟨c4, -⟩ := e6Z_high
  obtain ⟨t4, -⟩ := theta0Z_high
  change (hEightZ 16 : ℂ) = -13760
  have hZ : hEightZ 16 = -13760 := by
    simp [hEightZ, hEightNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, a3, a4,
      b0, b1, b2, b3, b4, c0, c1, c2, c3, c4, t0, t1, t2, t3, t4]
  rw [hZ]; norm_num

theorem hEight_coeff_twenty : hEight.coeff 20 = -115584 := by
  obtain ⟨a0, a1, a2, a3⟩ := e2Z_low
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨t0, t1, t2, t3⟩ := theta0Z_low
  obtain ⟨a4, a5⟩ := e2Z_high
  obtain ⟨b4, b5⟩ := e4Z_high
  obtain ⟨c4, c5⟩ := e6Z_high
  obtain ⟨t4, t5⟩ := theta0Z_high
  change (hEightZ 20 : ℂ) = -115584
  have hZ : hEightZ 20 = -115584 := by
    simp [hEightZ, hEightNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, a3, a4, a5,
      b0, b1, b2, b3, b4, b5, c0, c1, c2, c3, c4, c5, t0, t1, t2, t3, t4, t5]
  rw [hZ]; norm_num

theorem hSix_coeff_sixteen : hSix.coeff 16 = -704 := by
  obtain ⟨a0, a1, a2, a3⟩ := e2Z_low
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨t0, t1, t2, t3⟩ := theta0Z_low
  obtain ⟨a4, -⟩ := e2Z_high
  obtain ⟨b4, -⟩ := e4Z_high
  obtain ⟨c4, -⟩ := e6Z_high
  obtain ⟨t4, -⟩ := theta0Z_high
  change (hSixZ 16 : ℂ) = -704
  have hZ : hSixZ 16 = -704 := by
    simp [hSixZ, hSixNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, a3, a4,
      b0, b1, b2, b3, b4, c0, c1, c2, c3, c4, t0, t1, t2, t3, t4]
  rw [hZ]; norm_num

theorem hSix_coeff_twenty : hSix.coeff 20 = 960 := by
  obtain ⟨a0, a1, a2, a3⟩ := e2Z_low
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨t0, t1, t2, t3⟩ := theta0Z_low
  obtain ⟨a4, a5⟩ := e2Z_high
  obtain ⟨b4, b5⟩ := e4Z_high
  obtain ⟨c4, c5⟩ := e6Z_high
  obtain ⟨t4, t5⟩ := theta0Z_high
  change (hSixZ 20 : ℂ) = 960
  have hZ : hSixZ 20 = 960 := by
    simp [hSixZ, hSixNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, a3, a4, a5,
      b0, b1, b2, b3, b4, b5, c0, c1, c2, c3, c4, c5, t0, t1, t2, t3, t4, t5]
  rw [hZ]; norm_num

/-! ### The coefficients `5` and `20` of `E₄ h₈` and `E₆ h₆` -/

theorem mulE4_coeff_five {lam : ℕ} (F : PosPlusCuspForm lam) :
    (mulE4 F).coeff 5 = F.coeff 5 + 240 * F.coeff 1 := by
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ F.coeff (4 * j + 1)) 1 = _
  simp [convC, Finset.sum_range_succ, b0, b1]

theorem mulE6_coeff_five {lam : ℕ} (F : PosPlusCuspForm lam) :
    (mulE6 F).coeff 5 = F.coeff 5 - 504 * F.coeff 1 := by
  obtain ⟨c0, c1, -, -⟩ := e6Z_low
  change convC (fun i ↦ (e6Z i : ℂ)) (fun j ↦ F.coeff (4 * j + 1)) 1 = _
  simp [convC, Finset.sum_range_succ, c0, c1]
  ring

theorem mulE4_coeff_twenty {lam : ℕ} (F : PosPlusCuspForm lam) :
    (mulE4 F).coeff 20 = F.coeff 20 + 240 * F.coeff 16 + 2160 * F.coeff 12 + 6720 * F.coeff 8 +
      17520 * F.coeff 4 := by
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨b4, b5⟩ := e4Z_high
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) 5 = _
  simp [convC, Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, F.coeff_zero]

theorem mulE6_coeff_twenty {lam : ℕ} (F : PosPlusCuspForm lam) :
    (mulE6 F).coeff 20 = F.coeff 20 - 504 * F.coeff 16 - 16632 * F.coeff 12 -
      122976 * F.coeff 8 - 532728 * F.coeff 4 := by
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨c4, c5⟩ := e6Z_high
  change convC (fun i ↦ (e6Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) 5 = _
  simp [convC, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, F.coeff_zero]
  ring

theorem gA_coeff_five : gA.coeff 5 = -96 := by
  rw [gA, mulE4_coeff_five, hEight_coeff_five, hEight_coeff_one]; norm_num

theorem gB_coeff_five : gB.coeff 5 = -384 := by
  rw [gB, mulE6_coeff_five, hSix_coeff_five, hSix_coeff_one]; norm_num

theorem gA_coeff_twenty : gA.coeff 20 = 36024576 := by
  rw [gA, mulE4_coeff_twenty, hEight_coeff_twenty, hEight_coeff_sixteen, hEight_coeff_twelve,
    hEight_coeff_eight, hEight_coeff_four]
  norm_num

theorem gB_coeff_twenty : gB.coeff 20 = 35752704 := by
  rw [gB, mulE6_coeff_twenty, hSix_coeff_twenty, hSix_coeff_sixteen, hSix_coeff_twelve,
    hSix_coeff_eight, hSix_coeff_four]
  norm_num

theorem mulE4_coeff_sixteen {lam : ℕ} (F : PosPlusCuspForm lam) :
    (mulE4 F).coeff 16 = F.coeff 16 + 240 * F.coeff 12 + 2160 * F.coeff 8 + 6720 * F.coeff 4 := by
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨b4, -⟩ := e4Z_high
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) 4 = _
  simp [convC, Finset.sum_range_succ, b0, b1, b2, b3, b4, F.coeff_zero]

theorem mulE6_coeff_sixteen {lam : ℕ} (F : PosPlusCuspForm lam) :
    (mulE6 F).coeff 16 = F.coeff 16 - 504 * F.coeff 12 - 16632 * F.coeff 8 -
      122976 * F.coeff 4 := by
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨c4, -⟩ := e6Z_high
  change convC (fun i ↦ (e6Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) 4 = _
  simp [convC, Finset.sum_range_succ, c0, c1, c2, c3, c4, F.coeff_zero]
  ring

theorem gA_coeff_sixteen : gA.coeff 16 = 10012480 := by
  rw [gA, mulE4_coeff_sixteen, hEight_coeff_sixteen, hEight_coeff_twelve, hEight_coeff_eight,
    hEight_coeff_four]
  norm_num

theorem gB_coeff_sixteen : gB.coeff 16 = 10151872 := by
  rw [gB, mulE6_coeff_sixteen, hSix_coeff_sixteen, hSix_coeff_twelve, hSix_coeff_eight,
    hSix_coeff_four]
  norm_num

/-! ### The eigenvalue equation, from the Shimura lift -/

/-- The fourth coefficient of the first Shimura lift: `a₄(Φ₁ H) = C (c(16) + 2¹¹ c(4) + 2²² c(1))`. -/
theorem coeff_four_S1 (H : PosPlusCuspForm (2 * 6)) :
    (qExpansion 1 (S1 H)).coeff 4 =
      liftC * (H.coeff 16 + 2 ^ 11 * H.coeff 4 + 2 ^ 22 * H.coeff 1) := by
  have h : (qExpansion 1 (S1 H)).coeff 4 =
      liftCoeffPos 1 Int.isFundamentalDiscr_one H ((4 : ℕ) : ℤ) :=
    coeff_shkLinPos Int.isFundamentalDiscr_one zero_lt_one (lam := 2 * 6) (by norm_num)
      (even_two_mul 6) H 4
  have hda : (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} := by decide
  have hpos : (0 : ℤ) < ((4 : ℕ) : ℤ) := by norm_num
  rw [h, liftCoeffPos]
  simp only [hpos, ↓reduceIte]
  rw [show (((4 : ℕ) : ℤ)).toNat = 4 from rfl, hda, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [chiOne_eq_one]
  change liftC * _ = _
  norm_num
  left
  ring

/-- `c_g(16) = −968 a_f(2) + 12080128`. -/
theorem kohnenForm_coeff_sixteen (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (kohnenForm f).coeff 16 = -968 * a2 f + 12080128 := by
  simp only [kohnenForm, ofCoeffs, PosPlusCuspForm.add_coeff, PosPlusCuspForm.smul_coeff,
    gA_coeff_sixteen, gB_coeff_sixteen]
  ring

/-- **The eigenvalues of `T₂` on `S₂₄`**: `a² = 1080 a + 20468736`, i.e. `a = 540 ± 12√144169`.
The equation is read off the Shimura lift: `a₄(f) = a² − 2²³` for an eigenform, and
`a₄(Φ₁ g) = C (c_g(16) + 2¹¹ c_g(4) + 2²²)` with `c_g(16)` and `c_g(4)` linear in `a`. -/
theorem a2_sq (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    a2 f ^ 2 = 1080 * a2 f + 20468736 := by
  have h4 : (qExpansion 1 (nf f)).coeff (2 * (2 * 1)) =
      a2 f * (qExpansion 1 (nf f)).coeff (2 * 1) - 2 ^ (2 * 11 + 1) * (qExpansion 1 (nf f)).coeff 1 :=
    AdjointFourierFour.coeff_two_mul_even (n := 11) (nf f) (a2 f) (heckeT_two_nf f) 1
  have h1 : (qExpansion 1 (nf f)).coeff 1 = 1 := coeff_one_newformBasis f
  have h2 : (qExpansion 1 (nf f)).coeff (2 * 1) = a2 f := rfl
  rw [h1, h2] at h4
  have hl := congrArg (fun F : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ) ↦ (qExpansion 1 F).coeff 4)
    (S1_kohnenForm f)
  beta_reduce at hl
  rw [coeff_four_S1, kohnenForm_coeff_sixteen, kohnenForm_coeff_four, kohnenForm_coeff_one,
    ← coeffₗ_apply, map_smul, coeffₗ_apply, smul_eq_mul] at hl
  have hl' := mul_left_cancel₀ liftC_ne_zero hl
  have h4' : (qExpansion 1 (nf f)).coeff 4 = a2 f * a2 f - 2 ^ (2 * 11 + 1) * 1 := h4
  rw [h4'] at hl'
  linear_combination -hl'

/-! ### Kohnen's relation at `D = 5` and the formula -/

/-- `c_g(5) = 2 a_f(2) − 4368`. -/
theorem kohnenForm_coeff_five (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (kohnenForm f).coeff 5 = 2 * a2 f - 4368 := by
  simp only [kohnenForm, ofCoeffs, PosPlusCuspForm.add_coeff, PosPlusCuspForm.smul_coeff,
    gA_coeff_five, gB_coeff_five]
  ring

/-- `c_g(20) = 1888 a_f(2) + 31991808`. -/
theorem kohnenForm_coeff_twenty (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (kohnenForm f).coeff 20 = 1888 * a2 f + 31991808 := by
  simp only [kohnenForm, ofCoeffs, PosPlusCuspForm.add_coeff, PosPlusCuspForm.smul_coeff,
    gA_coeff_twenty, gB_coeff_twenty]
  ring

theorem isFundamentalDiscr_five : Int.IsFundamentalDiscr 5 :=
  Int.isFundamentalDiscr_iff_squarefree.mpr
    (Or.inl ⟨rfl, Int.squarefree_natAbs.mp Nat.prime_five.squarefree⟩)

theorem chiFive_two :
    fundamentalDiscriminantChar 5 isFundamentalDiscr_five (2 : ZMod (5 : ℤ).natAbs) = -1 := by
  have h := fundamentalDiscriminantChar_intCast isFundamentalDiscr_five 2
  rw [kroneckerSym_two_right] at h
  have h8 : ZMod.χ₈ ((5 : ℤ) : ZMod 8) = -1 := by decide
  rw [h8] at h
  rw [← h]
  congr 1

/-- **Kohnen's relation at `D = 5`**: `c_g(20) + χ₅(2) 2¹¹ c_g(5) = a_f(2) c_g(5)`. -/
theorem kohnen_relation_five (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (kohnenForm f).coeff ((5 : ℤ).natAbs * 2 ^ 2) +
        ((fundamentalDiscriminantChar 5 isFundamentalDiscr_five
          (2 : ZMod (5 : ℤ).natAbs) : ℤ) : ℂ) * 2 ^ 11 * (kohnenForm f).coeff (5 : ℤ).natAbs =
      a2 f * (kohnenForm f).coeff (5 : ℤ).natAbs := by
  rw [chiFive_two]
  change (kohnenForm f).coeff 20 + ((-1 : ℤ) : ℂ) * 2 ^ 11 * (kohnenForm f).coeff 5 =
    a2 f * (kohnenForm f).coeff 5
  rw [kohnenForm_coeff_five, kohnenForm_coeff_twenty]
  push_cast
  linear_combination (-2 : ℂ) * a2_sq f

/-- **Kohnen–Zagier in dimension two at `D = 5`.**  For each of the two normalised Hecke
eigenforms `f` of weight `24`, with `a = a_f(2) = 540 ± 12√144169` and Kohnen form
`g ∈ S⁺_{25/2}` (`c_g(1) = 1`, `c_g(5) = 2a − 4368`):
`|c_g(5)|²/⟨g, g⟩ = (11!/π¹²) · 5^{23/2} · L(f ⊗ χ₅, 12)/⟨f, f⟩`. -/
theorem kohnenZagier_weight24_five (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    ((‖2 * a2 f - 4368‖ : ℂ) ^ 2) / (plusPetPosNorm (kohnenForm f) : ℂ) =
      (((2 * 6 - 1).factorial : ℂ) / (π : ℂ) ^ (2 * 6)) *
        ((((5 : ℕ) : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ))
          (twistOne (chiD isFundamentalDiscr_five) (nf f)) ((2 * 6 : ℕ) : ℂ) /
            (petOne (nf f) : ℂ) := by
  have h := kohnenZagier_weight24_of_relation isFundamentalDiscr_five (by norm_num)
    kohnen_relation_five f
  rw [← kohnenForm_coeff_five]
  exact h

end TauTrack.ShimuraKohnen.Weight24
