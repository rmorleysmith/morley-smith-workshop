/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Corner
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Quotient
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauTrack.BSDBridge.Statements
import all TauTrack.Corners.ShaAmplitude.Package
import all TauTrack.GrossZagier.GrossPoints11
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.LevelEleven.CuspForm
import all TauTrack.Manin.LevelN
import all TauTrack.Szpiro.SelmerDual11

/-!
# The 2-adic factor `|u_D| = 2` at `11a1` when `8 ∣ D`

For `D = 8k` (`k` odd), the twist model `E.quadraticTwistOf 0 (−2k)` of `E = 11a1` is
`y² = x³ − 8k x² − 640k² x − 10112k³`, and the scaling `x = 4x'`, `y = 8y'` (`u = 2`) gives the
integral equation

  `W₈(k) : y² = x³ − 2k x² − 40k² x − 158k³`,   `Δ(W₈(k)) = −2⁶ · 11⁵ · k⁶`,

which is globally minimal for squarefree odd `k` (every valuation of `Δ` is at most `11`). So the
period relation `√|D| Ω(E^D) = |u_D| Ω⁻(E)` holds with `|u_D| = 2`:

* `smul_twist11_eight`: `C₂ • E.quadraticTwistOf 0 (−2k) = W₈(k)` over `ℚ`.
* `isGlobalMinimal_twist11_eight`: **`W₈(k)` is globally minimal.**
* `eight_mul_L_twist_eta11_eight`: **`8 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`** for
  `D = 8k < 0` fundamental with `χ_D(11) = −1`.
* `bsdQuotient_twist11_eight_iff`: the package: at rank `0` with finite `Ш`,
  `bsdQuotient(E^D) = L(f₁₁ ⊗ χ_D, 1)` exactly when `#Ш · ∏ c_p / #tors² = m₁₁(D)²/8`.
* Instance `D = −56`: `m₁₁(−56) = −4`, `#Ш · ∏ c_p / #tors² = 2` (PARI: `#Ш = 1`, `c₇ = 2`).

With `four_mul_L_twist_eta11_odd` (odd `D`, `|u_D| = 1`) this is the direction
`8 ∣ D ⇒ |u_D| = 2` of the rule `|u_D| = 2 ⟺ 8 ∣ D` at `11a1`. The remaining case `D = 4m`,
`m ≡ 3 (mod 4)`, where the twist model has `v₂(Δ) = 12` and is nevertheless minimal, and the rule
itself, are in `TwoAdicIff11` (through TauCeti's Step 11 of Tate's algorithm). For even `D` the
twist rule `LFunction_twist_odd` does not apply (the twist is additive at `2`), so the statements
here are the value identity and the package, not the BSD equivalence of `EveryD11`.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauCeti.Multiquadratic
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude

/-- `p¹² ∤ D⁶ Δ` from `p² ∤ D`, `p⁶ ∤ Δ` when `p ∣ D`, and `p¹² ∤ Δ`. -/
theorem not_pow_twelve_dvd_mul' {p : ℤ} (hp : Prime p) {D Δ : ℤ} (hD : ¬ p ^ 2 ∣ D)
    (h6 : p ∣ D → ¬ p ^ 6 ∣ Δ) (h12 : ¬ p ^ 12 ∣ Δ) : ¬ p ^ 12 ∣ D ^ 6 * Δ := by
  intro h
  by_cases hpD : p ∣ D
  · exact not_pow_twelve_dvd_mul hp hD (h6 hpD) h
  · have hcop : IsCoprime (p ^ 12) (D ^ 6) :=
      ((Irreducible.coprime_iff_not_dvd hp.irreducible).2 hpD).pow
    exact h12 (hcop.dvd_of_dvd_mul_left h)

namespace Level11

/-- `W₈(k) : y² = x³ − 2k x² − 40k² x − 158k³`. -/
def W8 (k : ℤ) : WeierstrassCurve ℤ := ⟨0, -2 * k, 0, -40 * k ^ 2, -158 * k ^ 3⟩

theorem Δ_W8 (k : ℤ) : (W8 k).Δ = k ^ 6 * -((2 : ℤ) ^ 6 * 11 ^ 5) := by
  simp only [W8, Δ, b₂, b₄, b₆, b₈]
  ring

/-- The scaling `u = 2`. -/
noncomputable def C2 : VariableChange ℚ := ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩

theorem smul_twist11_eight (k : ℤ) :
    C2 • E11Q.quadraticTwistOf 0 (-2 * (k : ℚ)) = (W8 k).baseChange ℚ := by
  ext <;> simp [C2, W8, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, E11Q, curve11a2] <;> ring

/-- `p¹² ∤ 2⁶ 11⁵`, and `p⁶ ∤ 2⁶ 11⁵` for odd `p`. -/
theorem pow_dvd_two_six_eleven_five {p : ℤ} (hp : Prime p) {j : ℕ}
    (h : p ^ j ∣ -((2 : ℤ) ^ 6 * 11 ^ 5)) (hj : 6 ≤ j) : p.natAbs = 2 ∧ j ≤ 6 := by
  have hq : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp
  have h' : p.natAbs ^ j ∣ 2 ^ 6 * 11 ^ 5 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  have h1 : p.natAbs ∣ 2 ^ 6 * 11 ^ 5 := (dvd_pow_self _ (by omega)).trans h'
  rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
  · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    refine ⟨e, ?_⟩
    rw [e] at h'
    by_contra hj7
    have : 2 ^ 7 ∣ 2 ^ 6 * 11 ^ 5 := (pow_dvd_pow 2 (by omega)).trans h'
    norm_num at this
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    rw [e] at h'
    have : 11 ^ 6 ∣ 2 ^ 6 * 11 ^ 5 := (pow_dvd_pow 11 hj).trans h'
    norm_num at this

/-- **`W₈(k)` is globally minimal** for odd `k` with `p² ∤ k` at every prime. -/
theorem isGlobalMinimal_W8 {k : ℤ} (hk : k % 2 = 1) (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ k)
    [((W8 k).baseChange ℚ).IsElliptic] : IsGlobalMinimal ℤ ((W8 k).baseChange ℚ) := by
  refine isGlobalMinimal_of_forall_not_pow_twelve_dvd _ fun p hp ↦ ?_
  rw [Δ_W8]
  refine not_pow_twelve_dvd_mul' hp (hsq p hp) (fun hpk h6 ↦ ?_) (fun h12 ↦ ?_)
  · obtain ⟨h2, -⟩ := pow_dvd_two_six_eleven_five hp h6 le_rfl
    have : (2 : ℤ) ∣ k := by
      have := Int.natAbs_dvd_natAbs.mpr hpk
      rw [h2] at this
      exact Int.natCast_dvd.mpr this
    omega
  · have := (pow_dvd_two_six_eleven_five hp h12 (by norm_num)).2
    omega

theorem isElliptic_twist11_eight {k : ℤ} (hk : k ≠ 0) :
    (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).IsElliptic :=
  E11Q.isElliptic_quadraticTwistOf _ _ (by
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    intro h
    apply this
    linarith)

/-- **The twist model by `D = 8k` is made minimal by `u = 2`.** -/
theorem isGlobalMinimal_twist11_eight {k : ℤ} (hk : k % 2 = 1)
    (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ k)
    [(E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).IsElliptic] :
    IsGlobalMinimal ℤ (C2 • E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))) := by
  have : ((W8 k).baseChange ℚ).IsElliptic := by
    rw [← smul_twist11_eight]; infer_instance
  have h := isGlobalMinimal_W8 hk hsq
  convert h using 1
  exact smul_twist11_eight k

theorem abs_C2 : |(((C2.u : ℚ)) : ℝ)| = 2 := by
  simp [C2]

/-- `k` is odd and squarefree when `D = 8k` is a fundamental discriminant. -/
theorem odd_sq_of_eight {D k : ℤ} (hD : Int.IsFundamentalDiscr D) (hDk : D = 8 * k) :
    k % 2 = 1 ∧ ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ k := by
  subst hDk
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h4, -⟩ | ⟨-, hsq, h24⟩
  · omega
  have e : 8 * k / 4 = 2 * k := by omega
  rw [e] at hsq h24
  refine ⟨by omega, fun p hp hpk ↦ ?_⟩
  have hu := hsq p (dvd_mul_of_dvd_right (by rw [← sq]; exact hpk) 2)
  exact hp.not_isUnit hu

/-- **The twisted central values of `11a1` when `8 ∣ D`**:
`8 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²` (`|u_D| = 2`). -/
theorem eight_mul_L_twist_eta11_eight {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {k : ℤ} (hDk : D = 8 * k) [(E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).IsElliptic] :
    8 * ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      ((E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).minimalRealPeriod : ℂ) *
        (grossM11 D : ℂ) ^ 2 := by
  obtain ⟨hk, hsq⟩ := odd_sq_of_eight hD_fund hDk
  have h := four_mul_L_twist_eta11 hD_neg hD_fund hχ11 (t := 0) (n := -2 * (k : ℚ))
    (by rw [hDk]; push_cast; ring) (isGlobalMinimal_twist11_eight hk hsq)
  rw [abs_C2] at h
  push_cast at h
  linear_combination h

/-- **The package at `11a1 ⊗ χ_D`, `8 ∣ D`**: at rank `0` with finite `Ш`,
`bsdQuotient(E^D) = L(f₁₁ ⊗ χ_D, 1)` exactly when `#Ш · ∏ c_p / #tors² = m₁₁(D)²/8`. -/
theorem bsdQuotient_twist11_eight_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {k : ℤ} (hDk : D = 8 * k) [(E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).IsElliptic]
    [Finite (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).sha]
    (hrank : Module.finrank ℤ (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).toAffine.Point = 0) :
    ((E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))).bsdQuotient : ℂ) =
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 ↔
      shaQuotient (E11Q.quadraticTwistOf 0 (-2 * (k : ℚ))) = (grossM11 D : ℝ) ^ 2 / 8 := by
  obtain ⟨hk, hsq⟩ := odd_sq_of_eight hD_fund hDk
  set G := inputs11 hD_neg hD_fund hχ11 (t := 0) (n := -2 * (k : ℚ))
    (by rw [hDk]; push_cast; ring) (isGlobalMinimal_twist11_eight hk hsq)
  have hval : G.kappa * G.t ^ 2 * G.lambda = (grossM11 D : ℝ) ^ 2 / 8 := by
    simp only [G, inputs11, GrossTwistInputs.kappa, GrossTwistInputs.lambda, abs_C2]
    push_cast
    ring
  rw [← hval]
  exact G.bsdQuotient_eq_iff _ hrank rfl

/-! ### `D = −56` -/

instance instNeZero_m56 : NeZero (-56 : ℤ).natAbs := ⟨by decide⟩

theorem fund_m56 : Int.IsFundamentalDiscr (-56) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by norm_num, ?_, by norm_num⟩)
  rw [show (-56 : ℤ) / 4 = -14 by norm_num, ← Int.squarefree_natAbs,
    show (-14 : ℤ).natAbs = 2 * 7 from rfl, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, Nat.prime_two.squarefree, (by norm_num : Nat.Prime 7).squarefree⟩

theorem chi11_m56 : chiD fund_m56 (11 : ZMod (-56 : ℤ).natAbs) = -1 :=
  chiD_eleven_of_legendreSym fund_m56 (legendreSym_eleven_of_mod (k := 10) (by norm_num) (by decide))

theorem grossM11_m56 : grossM11 (-56) = -4 := by
  change grossM11 (-((56 : ℕ) : ℤ)) = -4
  rw [grossM11, emb1_eq (by decide) (by decide), emb2_eq (by decide) (by decide)]
  decide

instance isElliptic_twist_m56 : (E11Q.quadraticTwistOf 0 14).IsElliptic :=
  E11Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

/-- **`11a1 ⊗ χ₋₅₆`** (`E^{−56} = E.quadraticTwistOf 0 14`): `L(f₁₁ ⊗ χ₋₅₆, 1) = 2 · Ω(E^{−56})`,
i.e. `L(E^{−56}, 1)/Ω(E^{−56}) = 2 = m₁₁(−56)²/8` with `|u_D| = 2`. -/
theorem L_twist_eta11_m56 :
    ModularForm.L two_pos (twistChiD 11 fund_m56 TauTrack.eta11Form) 1 =
      2 * ((E11Q.quadraticTwistOf 0 14).minimalRealPeriod : ℂ) := by
  have := isElliptic_twist11_eight (k := -7) (by norm_num)
  have h := eight_mul_L_twist_eta11_eight (D := -56) (by norm_num) fund_m56 chi11_m56
    (k := -7) (by norm_num)
  have e : (-2 * ((-7 : ℤ) : ℚ)) = 14 := by norm_num
  simp only [e] at h
  rw [grossM11_m56] at h
  push_cast at h
  linear_combination h / 8

end Level11

end TauTrack.Corners.ShaAmplitude
