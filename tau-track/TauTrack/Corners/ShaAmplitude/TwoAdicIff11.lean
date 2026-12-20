/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.TwoAdic11
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Quotient
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
import all TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Reduced
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauTrack.BSDBridge.Statements
import all TauTrack.Corners.ShaAmplitude.Package
import all TauTrack.GrossZagier.GrossPoints11
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.LevelEleven.CuspForm
import all TauTrack.S62.WeilFrobenius
import all TauTrack.S73.RibetWalk
import all TauTrack.Siegel.Form
import all TauTrack.Szpiro.SelmerDual11

/-!
# The 2-adic rule `|u_D| = 2 ⟺ 8 ∣ D` at `11a1`

For a fundamental discriminant `D`, the twist model `E.quadraticTwistOf t n` (`t² − 4n = D`,
`t ∈ {0, 1}`) of `E = 11a1` is made globally minimal by a change of variables `C`, and `|u(C)|`
does not depend on the choice of `C` (`abs_u_eq_of_isGlobalMinimal`, from TauCeti's reduced minimal
model). There are three cases:

* `D ≡ 1 (mod 4)`: the model is globally minimal (`Minimal.isGlobalMinimal_twist11`), `|u| = 1`;
* `D = 8k`: the model scaled by `u = 2` is the minimal equation `W₈(k)` (`TwoAdic11`), `|u| = 2`;
* `D = 4m`, `m ≡ 3 (mod 4)`: the model `W₄(m) : y² = x³ − 4m x² − 160m² x − 1264m³` has
  `v₂(Δ) = 12`, and it is nevertheless minimal at `2` (`isMinimal_W4_two`), so `|u| = 1`.

The third case uses TauCeti's form of Step 11 of Tate's algorithm
(`isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆`): an equation is minimal at `ϖ`
unless some integral `(r, s, t)` gives `ϖ ∣ a₁, ϖ² ∣ a₂, ϖ³ ∣ a₃, ϖ⁴ ∣ a₄, ϖ⁶ ∣ a₆`. For `W₄(m)`
the conditions on `a₃`, `a₆`, `a₂` force `4 ∣ t`, `2 ∣ r`, `2 ∣ s`, `4 ∣ r`, and then
`2⁶ ∣ a₆` reads `(t/4)² ≡ m³ ≡ 3 (mod 4)`, which has no solution (`two_adic_obstruction`).

* `abs_u_twist11_eq_two_iff`: **`|u_D| = 2 ⟺ 8 ∣ D`** for every fundamental `D`
  (`a₂(11a1) = −1`; the curve needs no condition at `11` or on the sign of `D`).
* `four_mul_L_twist_eta11_four`: `4 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²` for `D = 4m < 0`,
  `m ≡ 3 (mod 4)`, `χ_D(11) = −1`; `bsdQuotient_twist11_four_iff`, the package with right side
  `m₁₁(D)²/4`; instance `D = −20` (`m₁₁(−20) = −2`, `L(f₁₁ ⊗ χ₋₂₀, 1) = Ω(E^{−20})`).
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauCeti.Multiquadratic
open IsDedekindDomain
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)

namespace TauTrack.Corners.ShaAmplitude

/-- **The 2-adic obstruction.** In a domain where `2` is prime, no `(r, s, t)` satisfies
`2² ∣ −4M + 3r − s²`, `2³ ∣ 2t`, `2⁶ ∣ −1264M³ − 160M²r − 4Mr² + r³ − t²` when `M³ ≡ 3 (mod 4)`. -/
theorem two_adic_obstruction {R : Type*} [CommRing R] [IsDomain R] (h2 : Prime (2 : R))
    {M r s t j : R} (hM : M ^ 3 = 3 + 4 * j)
    (h₂ : (2 : R) ^ 2 ∣ -4 * M + 3 * r - s ^ 2) (h₃ : (2 : R) ^ 3 ∣ 2 * t)
    (h₆ : (2 : R) ^ 6 ∣ -1264 * M ^ 3 - 160 * M ^ 2 * r - 4 * M * r ^ 2 + r ^ 3 - t ^ 2) :
    False := by
  have h20 : (2 : R) ≠ 0 := h2.ne_zero
  have h16 : (16 : R) ≠ 0 := by
    have := pow_ne_zero 4 h20
    norm_num at this
    exact this
  obtain ⟨a, ha⟩ := h₃
  obtain rfl : t = 4 * a := mul_left_cancel₀ h20 (by linear_combination ha)
  obtain ⟨b, hb⟩ := h₆
  obtain ⟨r1, rfl⟩ : (2 : R) ∣ r := h2.dvd_of_dvd_pow (n := 3)
    ⟨32 * b + 632 * M ^ 3 + 80 * M ^ 2 * r + 2 * M * r ^ 2 + 8 * a ^ 2, by linear_combination hb⟩
  obtain ⟨c, hc⟩ := h₂
  obtain ⟨s1, rfl⟩ : (2 : R) ∣ s := h2.dvd_of_dvd_pow (n := 2)
    ⟨-2 * M + 3 * r1 - 2 * c, by linear_combination -hc⟩
  obtain ⟨r2, rfl⟩ : (2 : R) ∣ r1 :=
    ⟨c + M + s1 ^ 2 - r1, mul_left_cancel₀ h20 (by linear_combination hc)⟩
  set e := b + 20 * M ^ 3 + 10 * M ^ 2 * r2 + M * r2 ^ 2 - r2 ^ 3 - j
  have he : 3 - a ^ 2 = 4 * e :=
    mul_left_cancel₀ h16 (by simp only [e]; linear_combination hb - 16 * hM)
  have hprod : (2 : R) ∣ (1 - a) * (1 + a) := ⟨2 * e - 1, by linear_combination he⟩
  have hunit : ¬ (2 : R) ∣ 1 := fun h ↦ h2.not_unit (isUnit_of_dvd_one h)
  rcases h2.dvd_or_dvd hprod with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact hunit ⟨e - y + y ^ 2,
      mul_left_cancel₀ h20 (by linear_combination he + (-(a + 1 - 2 * y)) * hy)⟩
  · exact hunit ⟨e - y + y ^ 2,
      mul_left_cancel₀ h20 (by linear_combination he + (a + 2 * y - 1) * hy)⟩

/-- **`|u|` of a minimalising change of variables is unique**: two globally minimal equations of
one curve over `ℚ` have the same `|Δ|` (TauCeti's reduced minimal model). -/
theorem abs_u_eq_of_isGlobalMinimal {E E' : WeierstrassCurve ℚ} [E.IsElliptic] [E'.IsElliptic]
    (hE : E = E') {C C' : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E))
    (hC' : IsGlobalMinimal ℤ (C' • E')) : |(C.u : ℚ)| = |(C'.u : ℚ)| := by
  subst hE
  have h1 : |(reducedMinimalModel (C • E)).Δ| = |(C • E).Δ| := by
    have := hC.isIntegral
    exact (abs_Δ_reducedMinimalModel_eq_iff _).mpr hC
  have h2 : |(reducedMinimalModel (C' • E)).Δ| = |(C' • E).Δ| := by
    have := hC'.isIntegral
    exact (abs_Δ_reducedMinimalModel_eq_iff _).mpr hC'
  rw [VariableChange.reducedMinimalModel_smul] at h1 h2
  rw [h1, variableChange_Δ, variableChange_Δ, abs_mul, abs_mul] at h2
  have hΔ : |E.Δ| ≠ 0 := abs_ne_zero.mpr E.isUnit_Δ.ne_zero
  have h3 := mul_right_cancel₀ hΔ h2
  simp only [abs_pow, Units.val_inv_eq_inv_val, abs_inv] at h3
  have h4 := (pow_left_inj₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg _))
    (by norm_num : (12 : ℕ) ≠ 0)).mp h3
  exact inv_inj.mp h4

namespace Level11

/-- `W₄(m) : y² = x³ − 4m x² − 160m² x − 1264m³`, the twist model of `11a1` by `D = 4m`. -/
def W4 (m : ℤ) : WeierstrassCurve ℤ := ⟨0, -4 * m, 0, -160 * m ^ 2, -1264 * m ^ 3⟩

theorem Δ_W4 (m : ℤ) : (W4 m).Δ = m ^ 6 * -((2 : ℤ) ^ 12 * 11 ^ 5) := by
  simp only [W4, Δ, b₂, b₄, b₆, b₈]
  ring

theorem twist_eq_W4 (m : ℤ) : curve11a2.quadraticTwistOf 0 (-m) = W4 m := by
  ext <;> simp [quadraticTwistOf, W4, curve11a2] <;> ring

theorem baseChange_W4 (m : ℤ) : (W4 m).baseChange ℚ = E11Q.quadraticTwistOf 0 (-(m : ℚ)) := by
  rw [← twist_eq_W4, baseChange_twist11]
  push_cast
  rfl

/-- A prime `p` with `p⁶ ∣ 2¹² · 11⁵` is `±2`. -/
theorem dvd_two_of_pow_dvd {p : ℤ} (hp : Prime p) {j : ℕ}
    (h : p ^ j ∣ -((2 : ℤ) ^ 12 * 11 ^ 5)) (hj : 6 ≤ j) : p ∣ 2 := by
  have hq : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp
  have h' : p.natAbs ^ j ∣ 2 ^ 12 * 11 ^ 5 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  have h1 : p.natAbs ∣ 2 ^ 12 * 11 ^ 5 := (dvd_pow_self _ (by omega)).trans h'
  rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
  · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    exact Int.natAbs_dvd_natAbs.mp (by rw [e]; norm_num)
  · exfalso
    have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    rw [e] at h'
    have : 11 ^ 6 ∣ 2 ^ 12 * 11 ^ 5 := (pow_dvd_pow 11 hj).trans h'
    norm_num at this

/-- **`W₄(m)` is minimal at `2`** for `m ≡ 3 (mod 4)`, although `2¹² ∣ Δ`. -/
theorem isMinimal_W4_two {m : ℤ} (hm : m % 4 = 3) [((W4 m).baseChange ℚ).IsElliptic]
    (v : HeightOneSpectrum ℤ) (hv : (2 : ℤ) ∈ v.asIdeal) :
    IsMinimal (Localization.AtPrime v.asIdeal) ((W4 m).baseChange ℚ) := by
  set R := Localization.AtPrime v.asIdeal
  have hϖ : Irreducible (2 : R) := by
    exact_mod_cast HeightOneSpectrum.irreducible_natCast_localizationAtPrime v (p := 2) Nat.prime_two
      (by exact_mod_cast hv)
  have hW : ((W4 m).map (algebraMap ℤ R)).baseChange ℚ = (W4 m).baseChange ℚ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_map,
      ← IsScalarTower.algebraMap_eq]
  have hΔ : ((W4 m).map (algebraMap ℤ R)).Δ ≠ 0 := by
    intro h0
    have h1 : (((W4 m).map (algebraMap ℤ R)).baseChange ℚ).Δ = 0 := by
      rw [WeierstrassCurve.baseChange, map_Δ, h0, map_zero]
    rw [hW] at h1
    exact ((W4 m).baseChange ℚ).isUnit_Δ.ne_zero h1
  rw [← hW, isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆ hϖ _ hΔ]
  rintro C ⟨-, h₂, h₃, -, h₆⟩
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hM : (m : R) ^ 3 = 3 + 4 * ((16 * q ^ 3 + 36 * q ^ 2 + 27 * q + 6 : ℤ) : R) := by
    rw [hq]; push_cast; ring
  have e₂ : (C • (W4 m).map (algebraMap ℤ R)).a₂ =
      ((C.u⁻¹ : Rˣ) : R) ^ 2 * (-4 * (m : R) + 3 * C.r - C.s ^ 2) := by
    rw [variableChange_a₂]; simp [W4] <;> ring
  have e₃ : (C • (W4 m).map (algebraMap ℤ R)).a₃ = ((C.u⁻¹ : Rˣ) : R) ^ 3 * (2 * C.t) := by
    rw [variableChange_a₃]; simp [W4]
  have e₆ : (C • (W4 m).map (algebraMap ℤ R)).a₆ = ((C.u⁻¹ : Rˣ) : R) ^ 6 *
      (-1264 * (m : R) ^ 3 - 160 * (m : R) ^ 2 * C.r - 4 * (m : R) * C.r ^ 2 + C.r ^ 3 -
        C.t ^ 2) := by
    rw [variableChange_a₆]; simp [W4] <;> ring
  rw [e₂, ((C.u⁻¹).isUnit.pow 2).dvd_mul_left] at h₂
  rw [e₃, ((C.u⁻¹).isUnit.pow 3).dvd_mul_left] at h₃
  rw [e₆, ((C.u⁻¹).isUnit.pow 6).dvd_mul_left] at h₆
  exact two_adic_obstruction hϖ.prime hM h₂ h₃ h₆

/-- **`W₄(m)` is minimal at every odd prime** when `m` is squarefree. -/
theorem isMinimal_W4_odd {m : ℤ} (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m)
    (v : HeightOneSpectrum ℤ) (hv : (2 : ℤ) ∉ v.asIdeal) :
    IsMinimal (Localization.AtPrime v.asIdeal) ((W4 m).baseChange ℚ) := by
  refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hg' : v.asIdeal = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simpa using hg')
  have hpg : Prime g := (Ideal.span_singleton_prime hg0).mp (hg' ▸ v.isPrime)
  have hg2 : ¬ g ∣ 2 := fun h ↦ hv (hg' ▸ Ideal.mem_span_singleton.mpr h)
  rw [hg', Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd, Δ_W4]
  exact not_pow_twelve_dvd_mul' hpg (hsq g hpg) (fun _ h6 ↦ hg2 (dvd_two_of_pow_dvd hpg h6 le_rfl))
    (fun h12 ↦ hg2 (dvd_two_of_pow_dvd hpg h12 (by norm_num)))

/-- **`W₄(m)` is globally minimal** for squarefree `m ≡ 3 (mod 4)`. -/
theorem isGlobalMinimal_W4 {m : ℤ} (hm : m % 4 = 3) (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m)
    [((W4 m).baseChange ℚ).IsElliptic] : IsGlobalMinimal ℤ ((W4 m).baseChange ℚ) :=
  IsGlobalMinimal.of_forall_isMinimal fun v ↦ by
    by_cases hv : (2 : ℤ) ∈ v.asIdeal
    · exact isMinimal_W4_two hm v hv
    · exact isMinimal_W4_odd hsq v hv

theorem isElliptic_twist11_four {m : ℤ} (hm : m ≠ 0) :
    (E11Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic :=
  E11Q.isElliptic_quadraticTwistOf _ _ (by
    have : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    intro h
    apply this
    linarith)

/-- **The twist model by `D = 4m`, `m ≡ 3 (mod 4)`, is globally minimal** (`u = 1`). -/
theorem isGlobalMinimal_twist11_four {m : ℤ} (hm : m % 4 = 3)
    (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m) [(E11Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E11Q.quadraticTwistOf 0 (-(m : ℚ))) := by
  have : ((W4 m).baseChange ℚ).IsElliptic := by
    rw [baseChange_W4]; infer_instance
  have h := isGlobalMinimal_W4 hm hsq
  convert h using 1
  rw [one_smul, baseChange_W4]

/-- `m ≡ 3 (mod 4)` and squarefree when `D = 4m` is fundamental with `m` odd. -/
theorem sq_of_four {D m : ℤ} (hD : Int.IsFundamentalDiscr D) (hDm : D = 4 * m)
    (hodd : m % 2 = 1) : m % 4 = 3 ∧ ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m := by
  subst hDm
  obtain ⟨hsq, h23⟩ := Int.isFundamentalDiscr_four_mul.mp hD
  exact ⟨by omega, fun p hp hpm ↦ hp.not_isUnit (hsq p (by rw [← sq]; exact hpm))⟩

theorem abs_one_u : |(((1 : VariableChange ℚ).u : ℚ))| = 1 := by
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl, abs_one]

theorem abs_C2_rat : |((C2.u : ℚ))| = 2 := by
  simp [C2]

/-- **The 2-adic rule at `11a1`: `|u_D| = 2 ⟺ 8 ∣ D`.** For a fundamental discriminant `D` and
any change of variables `C` making the twist model `E.quadraticTwistOf t n` (`t² − 4n = D`,
`t ∈ {0, 1}`) globally minimal, `|u(C)| = 2` exactly when `8 ∣ D`, and `|u(C)| = 1` otherwise. -/
theorem abs_u_twist11_eq_two_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) {t n : ℤ}
    (htn : t ^ 2 - 4 * n = D) (ht : t = 0 ∨ t = 1)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] {C : VariableChange ℚ}
    (hC : IsGlobalMinimal ℤ (C • E11Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    |(C.u : ℚ)| = 2 ↔ 8 ∣ D := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, -⟩ | ⟨h0, -, h23⟩
  · have h := isGlobalMinimal_twist11 (t := t) (n := n)
      (fun p hp ↦ by rw [htn]; exact not_sq_dvd_of_isFundamentalDiscr hD h1 p hp)
    rw [abs_u_eq_of_isGlobalMinimal rfl hC h, abs_one_u]
    constructor
    · intro h; norm_num at h
    · intro h; omega
  · obtain rfl : t = 0 := by
      rcases ht with rfl | rfl
      · rfl
      · exfalso; norm_num at htn; omega
    have hn : n = -(D / 4) := by norm_num at htn; omega
    rcases h23 with h2 | h3
    · obtain ⟨hk, hsq⟩ := odd_sq_of_eight hD (k := D / 8) (by omega)
      have := isElliptic_twist11_eight (k := D / 8) (by omega)
      have h := isGlobalMinimal_twist11_eight hk hsq
      have h48 : D / 4 = 2 * (D / 8) := by omega
      rw [abs_u_eq_of_isGlobalMinimal (by rw [hn, h48]; push_cast; congr 1; ring) hC h,
        abs_C2_rat]
      exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    · obtain ⟨hm, hsq⟩ := sq_of_four hD (m := D / 4) (by omega) (by omega)
      have := isElliptic_twist11_four (m := D / 4) (by omega)
      have h := isGlobalMinimal_twist11_four hm hsq
      rw [abs_u_eq_of_isGlobalMinimal (by rw [hn]; push_cast; rfl) hC h, abs_one_u]
      constructor
      · intro h; norm_num at h
      · intro h; omega

/-- **The twisted central values of `11a1` when `D = 4m`, `m ≡ 3 (mod 4)`**:
`4 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²` (`|u_D| = 1`). -/
theorem four_mul_L_twist_eta11_four {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1)
    [(E11Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] :
    4 * ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      ((E11Q.quadraticTwistOf 0 (-(m : ℚ))).minimalRealPeriod : ℂ) * (grossM11 D : ℂ) ^ 2 := by
  obtain ⟨hm, hsq⟩ := sq_of_four hD_fund hDm hodd
  have h := four_mul_L_twist_eta11 hD_neg hD_fund hχ11 (t := 0) (n := -(m : ℚ))
    (by rw [hDm]; push_cast; ring) (isGlobalMinimal_twist11_four hm hsq)
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl] at h
  simpa using h

/-- **The package at `11a1 ⊗ χ_D`, `D = 4m`, `m ≡ 3 (mod 4)`**: at rank `0` with finite `Ш`,
`bsdQuotient(E^D) = L(f₁₁ ⊗ χ_D, 1)` exactly when `#Ш · ∏ c_p / #tors² = m₁₁(D)²/4`. -/
theorem bsdQuotient_twist11_four_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1)
    [(E11Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    [Finite (E11Q.quadraticTwistOf 0 (-(m : ℚ))).sha]
    (hrank : Module.finrank ℤ (E11Q.quadraticTwistOf 0 (-(m : ℚ))).toAffine.Point = 0) :
    ((E11Q.quadraticTwistOf 0 (-(m : ℚ))).bsdQuotient : ℂ) =
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 ↔
      shaQuotient (E11Q.quadraticTwistOf 0 (-(m : ℚ))) = (grossM11 D : ℝ) ^ 2 / 4 := by
  obtain ⟨hm, hsq⟩ := sq_of_four hD_fund hDm hodd
  set G := inputs11 hD_neg hD_fund hχ11 (t := 0) (n := -(m : ℚ))
    (by rw [hDm]; push_cast; ring) (isGlobalMinimal_twist11_four hm hsq)
  have hval : G.kappa * G.t ^ 2 * G.lambda = (grossM11 D : ℝ) ^ 2 / 4 := by
    simp only [G, inputs11, GrossTwistInputs.kappa, GrossTwistInputs.lambda,
      show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl]
    push_cast
    ring
  rw [← hval]
  exact G.bsdQuotient_eq_iff _ hrank rfl

/-! ### `D = −20` -/

instance instNeZero_m20 : NeZero (-20 : ℤ).natAbs := ⟨by decide⟩

theorem fund_m20 : Int.IsFundamentalDiscr (-20) := by
  rw [show (-20 : ℤ) = 4 * -5 by norm_num, Int.isFundamentalDiscr_four_mul]
  refine ⟨?_, Or.inr (by norm_num)⟩
  rw [← Int.squarefree_natAbs, show (-5 : ℤ).natAbs = 5 from rfl]
  exact Nat.prime_five.squarefree

theorem chi11_m20 : chiD fund_m20 (11 : ZMod (-20 : ℤ).natAbs) = -1 :=
  chiD_eleven_of_legendreSym fund_m20 (legendreSym_eleven_of_mod (k := 2) (by norm_num) (by decide))

theorem grossM11_m20 : grossM11 (-20) = -2 := by
  change grossM11 (-((20 : ℕ) : ℤ)) = -2
  rw [grossM11, emb1_eq (by decide) (by decide), emb2_eq (by decide) (by decide)]
  decide

instance isElliptic_twist_m20 : (E11Q.quadraticTwistOf 0 5).IsElliptic :=
  E11Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

/-- **`11a1 ⊗ χ₋₂₀`** (`E^{−20} = E.quadraticTwistOf 0 5`): `L(f₁₁ ⊗ χ₋₂₀, 1) = Ω(E^{−20})`,
i.e. `L(E^{−20}, 1)/Ω(E^{−20}) = 1 = m₁₁(−20)²/4` with `|u_D| = 1`, although `2¹² ∣ Δ`. -/
theorem L_twist_eta11_m20 :
    ModularForm.L two_pos (twistChiD 11 fund_m20 TauTrack.eta11Form) 1 =
      ((E11Q.quadraticTwistOf 0 5).minimalRealPeriod : ℂ) := by
  have := isElliptic_twist11_four (m := -5) (by norm_num)
  have h := four_mul_L_twist_eta11_four (D := -20) (by norm_num) fund_m20 chi11_m20
    (m := -5) (by norm_num) (by norm_num)
  have e : (-((-5 : ℤ) : ℚ)) = 5 := by norm_num
  simp only [e] at h
  rw [grossM11_m20] at h
  push_cast at h
  linear_combination h / 4

end Level11

end TauTrack.Corners.ShaAmplitude
