import TauTrack.S73.LevelTwoAtkinLehner
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Sign
import TauCeti.NumberTheory.ModularForms.LFunction.Sign
import TauCeti.NumberTheory.ModularForms.LFunction.Parity
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct

/-!
# S73 round 11: `f₂` as a TauCeti newform of level `2` and weight `10`

Rounds 9 and 10 (`TauTrack.S73.LevelTwoNewform`, `TauTrack.S73.LevelTwoAtkinLehner`) built
`f₂ = η⁸(z) η⁸(2z) Θ_{D₄}` on `Γ₀(2)`, proved `S₁₀(Γ₀(2)) = ℂ f₂`, the Fricke sign `w₂ = −1`
and `a₂ = −2⁴ w₂ = 16`. This file packages `f₂` as a `HeckeRing.GL2.Newform 2 10` of TauCeti
(Miyake's primitive form: a normalised good Hecke eigenform in the new subspace), so that the
whole TauCeti newform API applies to it.

## The four fields

* **Character.** `f₂`, read on `Γ₁(2)`, lies in the trivial-character space
  (`cuspFormCharSpaceOneEquiv`); this is `f2χ`.
* **Eigen.** The trivial-character space is the line `ℂ f2χ` (`charSpace_eq_smul_f2χ`), since it
  is `S₁₀(Γ₀(2)) = ℂ f₂` (round 10). So every Hecke operator acts on `f2χ` by a scalar; we take
  the scalar to be the first coefficient of the image.
* **New.** The only proper divisor level is `M = 1`, and `S₁₀(SL(2, ℤ)) = 0` (weight below
  `12`), so the old space is `0` and every form is Petersson-orthogonal to it.
* **Normalised.** `a₁(f₂) = 1` (`coeff_f2_one`).

## What the newform API gives

* `frickeSign_newformF2`: TauCeti's Fricke sign is `−1`
  (round 9's `normalizedFrickeOperatorCusp_f2`).
* `atkinLehnerSign_two_newformF2`: the Atkin–Lehner sign `ε₂ = −1` (`atkinLehnerSign_self`).
* `atkinLehner_calibration`: TauCeti's `a_p = −ε_p (√p)^{k−2}` at `p = 2` returns `16`, the
  value round 10 found by the trace to level one (Atkin–Lehner 1970, Theorem 3, twice).
* `frickeCompletedL_newformF2_ten_sub`, `rootNumber_newformF2`: `Λ(10 − s) = Λ(s)`, root number
  `i^{10} · (−1) = 1`, now from TauCeti's general functional equation of a newform.
* `even_analyticRank_newformF2`: the analytic rank of `L(f₂, s)` at `s = 5` is even.
* `L_eulerProduct_newformF2`, `L_newformF2_ne_zero`: Mathlib's `ModularForm.L` of `f₂` is the
  Euler product `∏_p (1 − a_p p^{−s} + 𝟙_{p odd} p^{9−2s})⁻¹` for `Re s > 6`, and does not vanish
  there.
* `coeff_mul_newformF2`, `coeff_prime_pow_add_two_newformF2`, `eigenvalue_newformF2`: the Hecke
  relations at odd indices, and the ring eigenvalues are the coefficients.
* `analyticConductor_newformF2`: the central analytic conductor `2 · 8 · 9 = 144`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970).
* T. Miyake, *Modular forms*, §4.6 (primitive forms).
* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975).
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 Filter
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.S73.LevelTwo

/-! ## Part A: the trivial-character line -/

/-- `f₂` in the trivial-character space `S₁₀(Γ₁(2), 1)`. -/
def f2χ : cuspFormCharSpace (N := 2) 10 (1 : (ZMod 2)ˣ →* ℂˣ) :=
  (cuspFormCharSpaceOneEquiv 2 10).symm f2

theorem f2χ_val : (f2χ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10) = toΓ₁ f2 := rfl

theorem f2χ_val_eq_f2₁ : (f2χ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10) = f2₁ := rfl

theorem coe_f2χ : ⇑(f2χ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10) = ⇑f2 := rfl

/-- **The trivial-character space of level `2` and weight `10` is the line `ℂ f2χ`**: it is
`S₁₀(Γ₀(2))` (`cuspFormCharSpaceOneEquiv`), which is `ℂ f₂` (round 10). -/
theorem charSpace_eq_smul_f2χ (y : cuspFormCharSpace (N := 2) 10 (1 : (ZMod 2)ˣ →* ℂˣ)) :
    y = (qExpansion 1 (cuspFormCharSpaceOneEquiv 2 10 y)).coeff 1 • f2χ := by
  conv_lhs => rw [← (cuspFormCharSpaceOneEquiv 2 10).symm_apply_apply y,
    cuspForm_eq_smul_f2 (cuspFormCharSpaceOneEquiv 2 10 y)]
  rw [map_smul]
  rfl

theorem f2χ_ne_zero : (f2χ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10) ≠ 0 := fun h ↦
  f2_ne_zero <| CuspForm.ext fun τ ↦ by
    have h' := congrArg (fun F : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10 ↦ F τ) h
    exact h'

theorem coeff_f2χ_one :
    (qExpansion 1 (f2χ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10)).coeff 1 = 1 := by
  rw [coe_f2χ]
  exact coeff_f2_one

/-! ## Part B: there are no oldforms -/

/-- At level one and weight `10` every cusp form vanishes (Mathlib's dimension formula, read on
`Γ₁(1)`). -/
theorem cuspForm_levelOne_ten_eq_zero (g : CuspForm ((Gamma1 1).map (mapGL ℝ)) 10) : g = 0 := by
  have h0 : CuspForm.restrict Gamma1_one_map_eq_SL.ge g = 0 :=
    (rank_zero_iff.1 (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))).elim _ _
  ext τ
  exact congrArg (fun F : CuspForm 𝒮ℒ 10 ↦ F τ) h0

/-- **`f₂` is new**: the only proper divisor level is `1`, where there are no cusp forms of
weight `10`, so every level-raise is `0`. -/
theorem f2χ_mem_cuspFormsNew :
    (f2χ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10) ∈ cuspFormsNew 2 10 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := cuspForm_levelOne_ten_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 2) _ using 2
  ext τ
  simp

/-! ## Part C: the newform -/

/-- The eigenvalue of `heckeTCompositeGamma0 2 n` on the line `ℂ f2χ`. -/
def eigenvalueF2 (n : ℕ+) (_hn : Nat.Coprime n.val 2) : ℂ :=
  (qExpansion 1 (cuspFormCharSpaceOneEquiv 2 10
    (heckeRingHomCuspCharSpace (k := 10) (χ := (1 : (ZMod 2)ˣ →* ℂˣ))
      (heckeTCompositeGamma0 2 n.val) f2χ))).coeff 1

/-- **`f₂` as a TauCeti newform of level `2`, weight `10`, trivial nebentypus.** -/
def newformF2 : Newform 2 10 where
  toCuspForm := (f2χ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10)
  χ := 1
  mem_charSpace := f2χ.property
  eigenvalue := eigenvalueF2
  isEigen _ _ := charSpace_eq_smul_f2χ _
  ne_zero := f2χ_ne_zero
  isNew := f2χ_mem_cuspFormsNew
  isNorm := coeff_f2χ_one

theorem newformF2_toCuspForm : newformF2.toCuspForm = toΓ₁ f2 := rfl

theorem newformF2_toCuspForm_eq_f2₁ : newformF2.toCuspForm = f2₁ := rfl

theorem coe_newformF2 : ⇑newformF2.toCuspForm = ⇑f2 := rfl

theorem newformF2_χ : newformF2.χ = 1 := rfl

theorem qExpansion_newformF2 : qExpansion 1 newformF2.toCuspForm = qExpansion 1 f2 := by
  rw [coe_newformF2]

theorem dirichletLift_newformF2 : newformF2.dirichletLift = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [Newform.dirichletLift_def, newformF2_χ, MulChar.ofUnitHom_coe, MulChar.one_apply_coe]
  rfl

/-! ## Part D: Fricke and Atkin–Lehner -/

/-- **TauCeti's Fricke sign of `f₂` is `−1`** (round 9: `W₂ f₂ = −f₂`). -/
theorem frickeSign_newformF2 : newformF2.frickeSign newformF2_χ = -1 :=
  newformF2.frickeSign_eq_of_normalizedFrickeOperatorCusp_eq_smul newformF2_χ W2_f2

/-- **The Atkin–Lehner sign `ε₂(f₂) = −1`**: at `Q = N = 2` it is the Fricke sign. -/
theorem atkinLehnerSign_two_newformF2 (h : TauCeti.Nat.IsExactDivisor 2 2) :
    newformF2.atkinLehnerSign newformF2_χ h = -1 := by
  rw [Newform.atkinLehnerSign_self, frickeSign_newformF2]

theorem sqrt_two_zpow_eight : ((Real.sqrt ((2 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((10 : ℤ) - 2) = 16 := by
  rw [show (10 : ℤ) - 2 = ((2 * 4 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
    ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- **Calibration.** TauCeti's bad-prime formula `a_p = −ε_p (√p)^{k−2}` at `p = 2` gives `16`,
which is round 10's `a₂ = −2⁴ w₂` from the trace to level one: two derivations of Atkin–Lehner's
Theorem 3 for `f₂` agree. -/
theorem atkinLehner_calibration :
    (qExpansion 1 newformF2.toCuspForm).coeff 2 = 16 ∧
      (qExpansion 1 f2).coeff 2 = -2 ^ 4 * newformF2.frickeSign newformF2_χ := by
  refine ⟨?_, ?_⟩
  · rw [newformF2.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newformF2_χ Nat.prime_two
      dvd_rfl (by norm_num), atkinLehnerSign_two_newformF2, sqrt_two_zpow_eight]
    norm_num
  · rw [frickeSign_newformF2]
    exact atkinLehner_f2

/-! ## Part E: the functional equation and the analytic rank -/

/-- The root number of `L(f₂, s)`: `i^{10} ε₂ = (−1)(−1) = 1`. -/
theorem rootNumber_newformF2 : Complex.I ^ (10 : ℤ) * newformF2.frickeSign newformF2_χ = 1 := by
  rw [frickeSign_newformF2, show (10 : ℤ) = ((2 * 5 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
    Complex.I_sq]
  norm_num

/-- **`Λ(f₂, 10 − s) = Λ(f₂, s)`**, from TauCeti's functional equation of a newform of trivial
nebentypus (Li 1975). Round 9 proved it directly as `frickeCompletedL_f2_ten_sub`. -/
theorem frickeCompletedL_newformF2_ten_sub (s : ℂ) :
    CuspForm.frickeCompletedL newformF2.toCuspForm ((2 : ℕ).toPNat (NeZero.pos 2)) (10 - s) =
      CuspForm.frickeCompletedL newformF2.toCuspForm ((2 : ℕ).toPNat (NeZero.pos 2)) s := by
  have h := newformF2.frickeCompletedL_sub_eq newformF2_χ s
  rw [rootNumber_newformF2, one_mul] at h
  exact_mod_cast h

/-- **The analytic rank of `L(f₂, s)` is even**: `(−1)^{rank} = i^{10} ε₂ = 1`. -/
theorem even_analyticRank_newformF2 : Even (newformF2.analyticRank (by norm_num)) := by
  have h := newformF2.neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign newformF2_χ
    (by norm_num)
  rw [rootNumber_newformF2] at h
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h

/-! ## Part F: the Euler product and the Hecke relations -/

/-- **The Euler product of `L(f₂, s)`** for `Re s > 6`, in Mathlib's `ModularForm.L`
normalisation; the factor at `p = 2` is `(1 − 16 · 2^{−s})⁻¹` since `𝟙(2) = 0` modulo `2`. -/
theorem L_eulerProduct_newformF2 {s : ℂ} (hs : 6 < s.re) :
    (∏' p : Nat.Primes,
        (1 - (qExpansion 1 f2).coeff p.val * (p.val : ℂ) ^ (-s) +
          (1 : DirichletCharacter ℂ 2) p.val *
            (p.val : ℂ) ^ ((10 : ℤ) - 1) * (p.val : ℂ) ^ (-2 * s))⁻¹) =
      ModularForm.L (by norm_num) newformF2.toCuspForm s := by
  have h := newformF2.L_eulerProduct_tprod (by norm_num) (s := s) (by norm_num; linarith)
  rwa [dirichletLift_newformF2, qExpansion_newformF2] at h

/-- **`L(f₂, s) ≠ 0` for `Re s > 6`.** -/
theorem L_newformF2_ne_zero {s : ℂ} (hs : 6 < s.re) :
    ModularForm.L (by norm_num) newformF2.toCuspForm s ≠ 0 :=
  newformF2.L_ne_zero_of_lt_re (by norm_num) (by norm_num; linarith)

/-- The coefficient L-series of `f₂` does not vanish for `Re s > 11/2`. -/
theorem LSeries_f2_ne_zero {s : ℂ} (hs : 11 / 2 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 f2).coeff n) s ≠ 0 := by
  have h := newformF2.LSeries_ne_zero_of_lt_re (s := s) (by norm_num; linarith)
  rwa [qExpansion_newformF2] at h

/-- The ring eigenvalues of `newformF2` are the Fourier coefficients of `f₂`. -/
theorem eigenvalue_newformF2 (n : ℕ+) (hn : Nat.Coprime n.val 2) :
    newformF2.eigenvalue n hn = (qExpansion 1 f2).coeff n := by
  rw [← newformF2.qExpansion_coeff_eq_eigenvalue n hn, qExpansion_newformF2]

/-- **Multiplicativity at odd indices**: `a_{mn} = a_m a_n` for coprime odd `m, n`. -/
theorem coeff_mul_newformF2 {m n : ℕ+} (hmn : Nat.Coprime m.val n.val)
    (hm : Nat.Coprime m.val 2) (hn : Nat.Coprime n.val 2) :
    (qExpansion 1 f2).coeff (m.val * n.val) =
      (qExpansion 1 f2).coeff m.val * (qExpansion 1 f2).coeff n.val := by
  have h := newformF2.toEigenformAwayFromLevel.qExpansion_coeff_mul newformF2.isNorm hmn hm hn
  rwa [show newformF2.toEigenformAwayFromLevel.toCuspForm = newformF2.toCuspForm from rfl,
    qExpansion_newformF2] at h

/-- **The prime-power recurrence at an odd prime**:
`a_{p^{r+2}} = a_p a_{p^{r+1}} − p⁹ a_{p^r}`. -/
theorem coeff_prime_pow_add_two_newformF2 {p : ℕ+} (hp : (p : ℕ).Prime)
    (hp2 : Nat.Coprime (p : ℕ) 2) (r : ℕ) :
    (qExpansion 1 f2).coeff ((p : ℕ) ^ (r + 2)) =
      (qExpansion 1 f2).coeff (p : ℕ) * (qExpansion 1 f2).coeff ((p : ℕ) ^ (r + 1)) -
        (p : ℂ) ^ ((10 : ℤ) - 1) * (qExpansion 1 f2).coeff ((p : ℕ) ^ r) := by
  have h := newformF2.toEigenformAwayFromLevel.qExpansion_coeff_prime_pow_add_two
    newformF2.isNorm hp hp2 r
  rw [show newformF2.toEigenformAwayFromLevel.toCuspForm = newformF2.toCuspForm from rfl,
    qExpansion_newformF2] at h
  rw [h, show newformF2.toEigenformAwayFromLevel.χ = 1 from rfl]
  simp

/-- The central analytic conductor of `f₂`: `2 · (5 + 3) · (6 + 3) = 144`. -/
theorem analyticConductor_newformF2 : newformF2.analyticConductor = 144 := by
  rw [Newform.analyticConductor_eq]
  norm_num

end TauTrack.S73.LevelTwo
