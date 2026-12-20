module

public import TauTrack.Corners.ShaAmplitude.Level11
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement

/-!
# The order of `Ш` of a quadratic twist as a squared amplitude: the package

Let `E/ℚ` be an elliptic curve of prime conductor `N` with `L(E, 1) ≠ 0`, `f` its newform, and
`D < 0` a fundamental discriminant with `χ_D(N) = −1`. Five inputs combine:

1. **Gross's formula** (B. Gross, *Heights and the special values of L-series*, 1987, Prop. 11.2;
   corpus STRUCTURES 1.315): `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 2π² ⟨f, f⟩ · t_D² / P`, with
   `t_D = Σ ψ_i e_i(D)` the amplitude of Gross's point and `P = ⟨ψ, ψ⟩ = Σ w_i ψ_i²`.
2. **The Petersson norm and the modular degree** (D. Zagier, *Modular parametrizations of elliptic
   curves*, Canad. Math. Bull. 28 (1985), with Manin constant `1`):
   `4π² ⟨f, f⟩ = deg φ · vol(ℂ/Λ_E)`, and `vol(ℂ/Λ_E) = Ω Ω⁻ / 2` when `Δ(E) < 0`.
3. **`⟨ψ, ψ⟩ = deg φ · #E(ℚ)_tors`** at the eight curves of `sha_amplitude.py` (checked there in
   exact arithmetic; the modular degree is computed from the Brandt eigenvector by Mestre's method
   of graphs, J.-F. Mestre, *La méthode des graphes. Exemples et applications*, 1986).
4. **BSD for `E` itself**: `L(E, 1) = Ω · Q_E`, `Q_E = #Ш(E) ∏ c_p(E) / #E(ℚ)_tors²`.
5. **The period relation for the twist** (`TwistPeriod`): `√|D| · Ω(E^D) = |u_D| · Ω⁻(E)`.

**Theorem** (`GrossTwistInputs.L_twist_eq`). Under 1–5,

  `L(E^D, 1) / Ω(E^D) = κ_E · t_D² · λ(D)`,  `κ_E = 1 / (2 #E(ℚ)_tors Q_E)`,  `λ(D) = 1 / (2|u_D|)`.

So, if `E^D` has rank `0` and the Birch–Swinnerton-Dyer formula holds for it (TauCeti's
`bsdQuotient`, regulator `1`),

  `#Ш(E^D) · ∏ c_p(E^D) / #E^D(ℚ)_tors² = κ_E · t_D² · λ(D)`        (`bsdQuotient_eq_iff`).

This is STRUCTURES 1.251 for the family `{E^D}`: the lattice side (the amplitude `t_D`, a sum of
representation numbers of the ternary forms of the maximal orders) and Tate's side (`#Ш`,
Tamagawa numbers, torsion) describe one quantity. At all eight curves of `sha_amplitude.py`
`κ_E = 1/2`; `|u_D| = 2` exactly when `8 | D` and `a₂(E)` is even, otherwise `1`; for
`|D| ≤ 3000` the identity holds with PARI's `#Ш_an` at the 2949 pairs `(E, D)` with `t_D ≠ 0`, and
PARI's analytic rank is `2` at the 554 pairs with `t_D = 0`.

* `GrossTwistInputs`: the five inputs as equations between numbers.
* `GrossTwistInputs.L_twist_eq`: the twisted central value in units of `Ω(E^D)`.
* `shaQuotient`, `bsdQuotient_eq_of_finrank_eq_zero`, `GrossTwistInputs.bsdQuotient_eq_iff`.
* `inputs11`: the package at `11a1` for every `D` and every minimalising `C`, every field proved
  from the corpus (Gross's formula `gross_definite_formula_11`, `⟨f, f⟩ = 5κ Re w`,
  `Ω = 10πκ = 5 L(f, 1)`, `Ω⁻ = 4π Re w`); `inputs11_m67`: at `D = −67`, `κ t² λ = 9`.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples
open TauTrack.Manin TauTrack.S48 TauTrack.S51
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude

/-! ### Tate's side -/

/-- `#Ш(E) · ∏ c_p(E) / #E(ℚ)_tors²`: the BSD quotient without the period and the regulator. -/
noncomputable def shaQuotient (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℝ :=
  Nat.card E.sha * E.tamagawaProduct (R := ℤ) / Nat.card (AddCommGroup.torsion E.toAffine.Point) ^ 2

/-- At rank `0` the BSD quotient is `Ω(E) · #Ш · ∏ c_p / #E(ℚ)_tors²` (regulator `1`). -/
theorem bsdQuotient_eq_of_finrank_eq_zero (E : WeierstrassCurve ℚ) [E.IsElliptic] [Finite E.sha]
    (hrank : Module.finrank ℤ E.toAffine.Point = 0) :
    E.bsdQuotient = E.minimalRealPeriod * shaQuotient E := by
  have hreg : E.toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero (W := E.toAffine) ?_
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E.toAffine.Point)
    rw [hrank] at hle
    exact Nat.le_zero.1 hle
  rw [bsdQuotient_def, hreg, shaQuotient]
  ring

/-! ### The package -/

/-- **The five inputs**, as equations between numbers: `r = √|D|`, `Lf = L(f, 1)`,
`LD = L(f ⊗ χ_D, 1)`, `pet = ⟨f, f⟩`, `Ω = Ω(E)`, `Ωm = Ω⁻(E)`, `ΩD = Ω(E^D)`, `t = t_D`,
`P = ⟨ψ, ψ⟩`, `deg = deg φ_E`, `tors = #E(ℚ)_tors`, `QE = L(E, 1)/Ω(E)`, `u = |u_D|`. -/
structure GrossTwistInputs where
  r : ℝ
  Lf : ℂ
  LD : ℂ
  pet : ℂ
  Ω : ℝ
  Ωm : ℝ
  ΩD : ℝ
  t : ℤ
  P : ℕ
  deg : ℕ
  tors : ℕ
  QE : ℚ
  u : ℝ
  r_pos : 0 < r
  Ω_ne : Ω ≠ 0
  QE_ne : QE ≠ 0
  deg_ne : deg ≠ 0
  tors_ne : tors ≠ 0
  u_pos : 0 < u
  /-- Gross's formula (Gross 1987, Prop. 11.2). -/
  gross : (r : ℂ) * Lf * LD = 2 * (π : ℂ) ^ 2 * pet * (((t : ℚ) ^ 2 / P : ℚ) : ℂ)
  /-- `8π² ⟨f, f⟩ = deg φ · Ω · Ω⁻`, i.e. `4π² ⟨f, f⟩ = deg φ · vol` with `vol = ΩΩ⁻/2`
  (Zagier 1985, Manin constant `1`, `Δ(E) < 0`). -/
  petersson : 8 * (π : ℂ) ^ 2 * pet = ((deg * Ω * Ωm : ℝ) : ℂ)
  /-- `⟨ψ, ψ⟩ = deg φ · #E(ℚ)_tors` (Mestre's method of graphs, 1986; exact at the eight curves of
  the numerics). -/
  mestre : P = deg * tors
  /-- `L(E, 1) = Ω(E) · Q_E`: the Birch–Swinnerton-Dyer formula for `E`. -/
  bsd_E : Lf = ((Ω * QE : ℝ) : ℂ)
  /-- `√|D| · Ω(E^D) = |u_D| · Ω⁻(E)` (`sqrt_mul_minimalRealPeriod_quadraticTwistOf`). -/
  period : r * ΩD = u * Ωm

namespace GrossTwistInputs

variable (G : GrossTwistInputs)

/-- `κ_E = 1 / (2 #E(ℚ)_tors Q_E)`, a constant of the curve. -/
def kappa : ℚ := 1 / (2 * G.tors * G.QE)

/-- `λ(D) = 1 / (2|u_D|)`, the `2`-adic factor of the twist. -/
noncomputable def lambda : ℝ := 1 / (2 * G.u)

/-- **The twisted central value in units of `Ω(E^D)`**:
`L(f ⊗ χ_D, 1) = Ω(E^D) · κ_E · t_D² · λ(D)`. -/
theorem L_twist_eq :
    G.LD = (G.ΩD : ℂ) * ((G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ)) := by
  have hr : (G.r : ℂ) ≠ 0 := by exact_mod_cast G.r_pos.ne'
  have hΩ : (G.Ω : ℂ) ≠ 0 := by exact_mod_cast G.Ω_ne
  have hQ : (G.QE : ℂ) ≠ 0 := by exact_mod_cast G.QE_ne
  have hdeg : (G.deg : ℂ) ≠ 0 := by exact_mod_cast G.deg_ne
  have htors : (G.tors : ℂ) ≠ 0 := by exact_mod_cast G.tors_ne
  have hu : (G.u : ℂ) ≠ 0 := by exact_mod_cast G.u_pos.ne'
  have hP : (G.P : ℂ) = G.deg * G.tors := by exact_mod_cast G.mestre
  have hP0 : (G.P : ℂ) ≠ 0 := by rw [hP]; exact mul_ne_zero hdeg htors
  have hg : (G.r : ℂ) * ((G.Ω : ℂ) * G.QE) * G.LD * G.P = 2 * (π : ℂ) ^ 2 * G.pet * G.t ^ 2 := by
    have h := G.gross
    rw [G.bsd_E] at h
    push_cast at h
    rw [h]
    field_simp
  have hpet := G.petersson
  push_cast at hpet
  have hper : (G.r : ℂ) * G.ΩD = G.u * G.Ωm := by exact_mod_cast G.period
  have h1 : (4 * G.deg * G.tors * G.r * G.Ω * G.QE * G.u : ℂ) * G.LD =
      (G.deg * G.Ω * G.r : ℂ) * (G.t ^ 2 * G.ΩD) := by
    linear_combination (4 * (G.u : ℂ)) * hg - (4 * (G.u : ℂ) * G.r * G.Ω * G.QE * G.LD) * hP
      + ((G.u : ℂ) * G.t ^ 2) * hpet - ((G.deg : ℂ) * G.Ω * G.t ^ 2) * hper
  have hA : (4 * G.deg * G.tors * G.r * G.Ω * G.QE * G.u : ℂ) ≠ 0 := by
    have : (4 : ℂ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero this hdeg)
      htors) hr) hΩ) hQ) hu
  apply mul_left_cancel₀ hA
  rw [h1, kappa, lambda]
  push_cast
  field_simp
  ring

/-- **Tate's side at rank `0`.** If `E^D` has rank `0`, finite `Ш` and real period `Ω(E^D)`, the
Birch–Swinnerton-Dyer formula `L(E^D, 1) = bsdQuotient(E^D)` holds exactly when
`#Ш(E^D) · ∏ c_p(E^D) / #E^D(ℚ)_tors² = κ_E · t_D² · λ(D)`. -/
theorem bsdQuotient_eq_iff (ED : WeierstrassCurve ℚ) [ED.IsElliptic] [Finite ED.sha]
    (hrank : Module.finrank ℤ ED.toAffine.Point = 0) (hΩ : ED.minimalRealPeriod = G.ΩD) :
    (ED.bsdQuotient : ℂ) = G.LD ↔ shaQuotient ED = G.kappa * G.t ^ 2 * G.lambda := by
  rw [G.L_twist_eq, bsdQuotient_eq_of_finrank_eq_zero ED hrank, hΩ]
  have hΩ0 : G.ΩD ≠ 0 := hΩ ▸ ED.minimalRealPeriod_pos.ne'
  constructor
  · intro h
    have h' : ((G.ΩD * shaQuotient ED : ℝ) : ℂ) = ((G.ΩD * (G.kappa * G.t ^ 2 * G.lambda) : ℝ) : ℂ) := by
      push_cast at h ⊢; exact h
    exact mul_left_cancel₀ hΩ0 (Complex.ofReal_injective h')
  · intro h
    rw [h]
    push_cast
    ring

end GrossTwistInputs

/-! ### The package at `11a1` -/

namespace Level11

/-- **The package at `11a1`**, every field from the corpus: Gross's formula
(`gross_definite_formula_11`, `P = 5`, `t_D = m₁₁(D)`), `⟨f, f⟩ = 5κ Re w`
(`peterssonInnerCosets_eta11Form`), `deg φ = 1`, `#E(ℚ)_tors = 5`, `Ω = 10πκ = 5 L(f, 1)`
(`realPeriod_E11Q`, `minimalRealPeriod_E11Q_eq_five_mul_Lf_one`), `Ω⁻ = 4π Re w`
(`negOnePeriod_E11Q`) and the period relation for any minimalising `C`. -/
noncomputable def inputs11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E11Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E11Q.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos TauTrack.eta11Form 1
  LD := ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1
  pet := peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form)
  Ω := E11Q.minimalRealPeriod
  Ωm := 4 * π * (x 3).re
  ΩD := (E11Q.quadraticTwistOf t n).minimalRealPeriod
  t := grossM11 D
  P := 5
  deg := 1
  tors := 5
  QE := 1 / 5
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := (E11Q.minimalRealPeriod_pos).ne'
  QE_ne := by norm_num
  deg_ne := one_ne_zero
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [gross_definite_formula_11 hD_neg hD_fund hχ11]
    push_cast
    ring
  petersson := by
    rw [Linkups.GrossPeriods.peterssonInnerCosetsMF_eta11Form, peterssonInnerCosets_eta11Form,
      Szpiro.minimalRealPeriod_E11Q, Szpiro.realPeriod_E11Q]
    push_cast
    ring
  mestre := rfl
  bsd_E := by
    have h := Szpiro.minimalRealPeriod_E11Q_eq_five_mul_Lf_one
    push_cast
    rw [h, Lf]
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E11Q hDℚ hC
    rw [negOnePeriod_E11Q] at h2
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

/-- At `11a1`, `κ_E = 1/2`. -/
theorem kappa_inputs11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E11Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E11Q.quadraticTwistOf t n)) :
    (inputs11 hD_neg hD_fund hχ11 htn hC).kappa = 1 / 2 := by
  simp only [GrossTwistInputs.kappa, inputs11]
  norm_num

/-- **The package at `11a1 ⊗ χ₋₆₇`**: `κ_E t_D² λ(D) = (1/2) · 36 · (1/2) = 9`. -/
noncomputable def inputs11_m67 : GrossTwistInputs :=
  inputs11 (D := -67) (by norm_num) GrossPrime.Q11.fund_m67
    (by simpa using GrossPrime.Q11.chi11_m67) (t := 1) (n := 17) (by norm_num)
    isGlobalMinimal_twist_m67

theorem kappa_t_sq_lambda_inputs11_m67 :
    inputs11_m67.kappa * inputs11_m67.t ^ 2 * inputs11_m67.lambda = 9 := by
  simp only [inputs11_m67, inputs11, GrossTwistInputs.kappa, GrossTwistInputs.lambda, grossM11_m67,
    VariableChange.one_def, Units.val_one, Rat.cast_one, abs_one]
  norm_num

set_option linter.concreteInstances false in
/-- **`11a1 ⊗ χ₋₆₇` and the Birch–Swinnerton-Dyer formula.** For the twist `E^{−67}` of rank `0`
with finite `Ш`, `L(f₁₁ ⊗ χ₋₆₇, 1) = bsdQuotient(E^{−67})` holds exactly when
`#Ш(E^{−67}) · ∏ c_p / #E^{−67}(ℚ)_tors² = 9`. Finiteness of `Ш` is a hypothesis. -/
theorem bsdQuotient_m67_iff [Finite (E11Q.quadraticTwistOf 1 17).sha]
    (hrank : Module.finrank ℤ (E11Q.quadraticTwistOf 1 17).toAffine.Point = 0) :
    ((E11Q.quadraticTwistOf 1 17).bsdQuotient : ℂ) =
        ModularForm.L two_pos (twistChiD 11 GrossPrime.Q11.fund_m67 TauTrack.eta11Form) 1 ↔
      shaQuotient (E11Q.quadraticTwistOf 1 17) = 9 := by
  rw [← kappa_t_sq_lambda_inputs11_m67]
  exact inputs11_m67.bsdQuotient_eq_iff _ hrank rfl

end Level11

end TauTrack.Corners.ShaAmplitude
