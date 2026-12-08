import TauTrack.Szpiro.MontgomeryBoxes
import TauTrack.Szpiro.FaltingsHeight

/-!
# Montgomery's theorem: the value at `ρ` and Deligne's minimum

The consequences of the hexagonal minimum (`TauTrack.Szpiro.MontgomeryBoxes`) that need the
Chowla–Selberg value of `η` at `ρ` or the Faltings height (`TauTrack.Szpiro.FaltingsHeight`):

* `im_pow_six_mul_norm_discriminant_le_rho`: `y⁶|Δ(τ)| ≤ (3Γ(1/3)⁶/(32π⁴))⁶` for every `τ ∈ ℍ`;
* `stableFaltingsHeight_E27Q_minimal`: **Deligne's minimum** (Deligne, *Preuve des conjectures
  de Tate et Shafarevitch*, Sém. Bourbaki 616, 1984), the stable Faltings height of an elliptic
  curve over `ℚ` is at least that of `27a3`, which has `j = 0`;
* the same two statements under the earlier named inputs (`MontgomeryCompact`, Montgomery's two
  steps, `SixTermFar`, `ThetaReToHalf`) and in the cusp `Im τ ≥ 3/2`, kept for the record of the
  reduction (1.159, 1.165).

The hexagonal minimum itself needs neither: `TauTrack.Szpiro.MontgomeryBoxes` proves
`y⁶|Δ(τ)| ≤ (Im ρ)⁶|Δ(ρ)|` (`im_pow_six_mul_norm_discriminant_max`) from
`TauTrack.Szpiro.ArchimedeanTerm`.
-/

open Complex Filter Topology UpperHalfPlane MeasureTheory Set
open scoped Real MatrixGroups

namespace TauTrack.Szpiro

/-! ### Under the earlier inputs -/

/-- Under `MontgomeryCompact`: **the global maximum of `y⁶|Δ(τ)|` is `(3Γ(1/3)⁶/(32π⁴))⁶`**. -/
theorem im_pow_six_mul_norm_discriminant_le_of_compact (h : MontgomeryCompact) (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤ (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) ^ 6 :=
  im_pow_six_mul_norm_discriminant_le (epsteinMinimalAtRho_of_compact h) τ

/-- Under `MontgomeryCompact`: **Deligne's minimum** `h_st(27a3) ≤ h_st(E)` for every `E/ℚ`. -/
theorem stableFaltingsHeight_E27Q_le_of_compact (h : MontgomeryCompact)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    stableFaltingsHeight S56.E27Q ≤ stableFaltingsHeight E :=
  stableFaltingsHeight_E27Q_le (epsteinMinimalAtRho_of_compact h) E

/-- **Deligne's minimum from Montgomery's two steps.** -/
theorem stableFaltingsHeight_E27Q_le_of_steps (h1 : ThetaReToHalf) (h2 : ThetaHalfLineMinimal)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    stableFaltingsHeight S56.E27Q ≤ stableFaltingsHeight E :=
  stableFaltingsHeight_E27Q_le_of_compact (montgomeryCompact_of_steps h1 h2) E

/-- Under `SixTermFar`: **the maximum of `y⁶|Δ(τ)|` is at `ρ`** (Kronecker limit formula). -/
theorem im_pow_six_mul_norm_discriminant_le_of_sixTermFar (h : SixTermFar) (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤ (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) ^ 6 :=
  im_pow_six_mul_norm_discriminant_le_of_compact (montgomeryCompact_of_sixTermFar h) τ

/-- Under `SixTermFar`: **Deligne's minimum** `h_st(27a3) ≤ h_st(E)` for every `E/ℚ`. -/
theorem stableFaltingsHeight_E27Q_le_of_sixTermFar (h : SixTermFar)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    stableFaltingsHeight S56.E27Q ≤ stableFaltingsHeight E :=
  stableFaltingsHeight_E27Q_le_of_compact (montgomeryCompact_of_sixTermFar h) E

/-- Under Montgomery's first step alone: **Deligne's minimum**. -/
theorem stableFaltingsHeight_E27Q_le_of_reToHalf (h : ThetaReToHalf)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    stableFaltingsHeight S56.E27Q ≤ stableFaltingsHeight E :=
  stableFaltingsHeight_E27Q_le_of_compact (montgomeryCompact_of_reToHalf h) E

/-! ### In the cusp, unconditionally -/

/-- **`y⁶|Δ(τ)| ≤ y⁶|Δ(ρ)|` whenever the orbit of `τ` meets `Im ≥ 3/2`**, unconditionally. -/
theorem im_pow_six_mul_norm_discriminant_le_of_three_halves_le_im {τ : ℍ} (γ : SL(2, ℤ))
    (hτ : 3 / 2 ≤ (γ • τ).im) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤ (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) ^ 6 := by
  have hE : ∀ s : ℝ, 1 < s → epsteinZeta UpperHalfPlane.ρ s ≤ epsteinZeta (γ • τ) s := by
    intro s hs
    rw [epsteinZeta_eq_realEisenstein _ (by linarith),
      epsteinZeta_eq_realEisenstein _ (by linarith)]
    exact realEisenstein_rho_le_of_three_halves_le_im hτ hs
  have h1 := logPeriod_le_logPeriod_ρ_of_epsteinZeta_le hE
  have h2 : archimedeanTerm UpperHalfPlane.ρ ≤ archimedeanTerm τ := by
    rw [← archimedeanTerm_smul γ τ, archimedeanTerm_eq_logPeriod, archimedeanTerm_eq_logPeriod]
    linarith
  rw [archimedeanTerm, archimedeanTerm] at h2
  rw [← im_pow_six_mul_norm_discriminant_ρ]
  exact (Real.log_le_log_iff (im_pow_six_mul_norm_discriminant_pos τ)
    (im_pow_six_mul_norm_discriminant_pos _)).1 (by linarith)

/-! ### With no named input -/

/-- **The maximum of `y⁶|Δ(τ)|` is at `ρ`**: `y⁶|Δ(τ)| ≤ (3Γ(1/3)⁶/(32π⁴))⁶` for every `τ ∈ ℍ`
(Kronecker limit formula and the Chowla–Selberg value at `ρ`). -/
theorem im_pow_six_mul_norm_discriminant_le_rho (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤ (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) ^ 6 :=
  im_pow_six_mul_norm_discriminant_le epsteinMinimalAtRho τ

/-- **Deligne's minimum** (Deligne, *Preuve des conjectures de Tate et Shafarevitch*, Sém.
Bourbaki 616, 1984): the stable Faltings height of an elliptic curve over `ℚ` is at least that of
`27a3`, which has `j = 0`. -/
theorem stableFaltingsHeight_E27Q_minimal (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    stableFaltingsHeight S56.E27Q ≤ stableFaltingsHeight E :=
  stableFaltingsHeight_E27Q_le epsteinMinimalAtRho E

end TauTrack.Szpiro
