/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.TwistEven11
public import TauTrack.Corners.ShaAmplitude.Package1719
public import TauTrack.GrossPrime.Q19GrossSmall
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauTrack.BSDLadder.Curve17a1
import all TauTrack.BSDLadder.Curve19a1
import all TauTrack.Braiding.Parity
import all TauTrack.Corners.ShaAmplitude.Package
import all TauTrack.Corners.ShaAmplitude.Package1719
import all TauTrack.Corners.Twists.RankZero
import all TauTrack.GrossPrime.Formula
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S73.RibetWalk
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Szpiro.SelmerDual11
import all TauTrack.TernarySplit.Q17Eigen
import all TauTrack.TernarySplit.Q17Spec
import all TauTrack.TernarySplit.Q19Eigen
import all TauTrack.TernarySplit.Q19Spec

/-!
# The package at `17a1` and `19a1` for `D ≡ 4 (mod 8)`

For a negative fundamental discriminant `D = 4m` (`m ≡ 3 mod 4`, squarefree) the twist model
`E.quadraticTwistOf 0 (−m)` of `E = 17a1` or `19a1` is

  `W₄¹⁷(m) : y² = x³ − 3m x² − 8m² x − 880m³`,   `Δ = −2¹² · 17⁴ · m⁶`,
  `W₄¹⁹(m) : y² = x³ + 4m x² − 144m² x − 944m³`,  `Δ = −2¹² · 19³ · m⁶`.

Both are **minimal at `2`** although `2¹² ∣ Δ`. A change of variables with `u = 2` would need
`4 ∣ a₂'`, `8 ∣ a₃'` and `64 ∣ a₆'`, and these three conditions are incompatible
(`two_adic_obstruction17`, `two_adic_obstruction19`; the analogue at `11a1` is
`two_adic_obstruction`). So the twist model is globally minimal (`u = 1`, `λ(D) = 1/2`), its
reduction at `2` is additive, and `a_{2^{e+1}}(E^D) = 0` (TauCeti's `LFunction_rat_of_isMinimal`).
With `LFunction_twist_of_two` this gives `aₙ(E^D) = χ_D(n) aₙ(E)` for every `n`.

The inputs of `GrossTwistInputs` (`inputs17`, `inputs19` of `Package1719`) do not depend on the
parity of `D`. So:

* `birchSwinnertonDyer_twist17_four_iff`, `birchSwinnertonDyer_twist19_four_iff`: for every
  negative fundamental `D = 4m`, `m` odd, with `χ_D(N) = −1` and `t_D ≠ 0`, given Gross's
  Proposition 6.4 for `c_D`:

    `BSD(E^D) ∧ Ш finite ⟺ rank E^D(ℚ) = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = t_D²/4`.

* `birchSwinnertonDyer_19_neg_four_iff`: at `D = −4` (`E^{−4} = E.quadraticTwistOf 0 1`) Prop. 6.4
  is a kernel check (`GrossPrime.Q19.prop64_19_neg_four`) and `t_{−4} = 2`, so with no hypothesis:
  BSD for `19a1 ⊗ χ_{−4}` with finite `Ш` holds exactly when the rank is `0`, `Ш` is finite and
  `#Ш · ∏ c_p / #tors² = 1`.

The case `8 ∣ D` (where the twist model has `v₂(Δ) = 18` and is not minimal) is not treated here.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauCeti.Multiquadratic
open IsDedekindDomain NumberField Rat.HeightOneSpectrum ArithmeticFunction
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossPrime (GrossProp64)
open TauTrack.Corners.Twists (AnalyticRankZeroTwist)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude

/-! ### The two 2-adic obstructions -/

/-- **The 2-adic obstruction for `W₄¹⁹(m)`**, `m³ ≡ 3 (mod 4)`: no `r, s, t` give `4 ∣ a₂'`,
`8 ∣ a₃'` and `64 ∣ a₆'`. -/
theorem two_adic_obstruction19 {R : Type*} [CommRing R] [IsDomain R] (h2 : Prime (2 : R))
    {M r s t j : R} (hM : M ^ 3 = 3 + 4 * j)
    (h₂ : (2 : R) ^ 2 ∣ 4 * M + 3 * r - s ^ 2) (h₃ : (2 : R) ^ 3 ∣ 2 * t)
    (h₆ : (2 : R) ^ 6 ∣ -944 * M ^ 3 - 144 * M ^ 2 * r + 4 * M * r ^ 2 + r ^ 3 - t ^ 2) :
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
    ⟨32 * b + 472 * M ^ 3 + 72 * M ^ 2 * r - 2 * M * r ^ 2 + 8 * a ^ 2, by linear_combination hb⟩
  obtain ⟨c, hc⟩ := h₂
  obtain ⟨s1, rfl⟩ : (2 : R) ∣ s := h2.dvd_of_dvd_pow (n := 2)
    ⟨2 * M + 3 * r1 - 2 * c, by linear_combination -hc⟩
  obtain ⟨r2, rfl⟩ : (2 : R) ∣ r1 :=
    ⟨c - M + s1 ^ 2 - r1, mul_left_cancel₀ h20 (by linear_combination hc)⟩
  set e := b + 45 + 59 * j + 9 * M ^ 2 * r2 - M * r2 ^ 2 - r2 ^ 3
  have he : 3 - a ^ 2 = 4 * e :=
    mul_left_cancel₀ h16 (by simp only [e]; linear_combination hb + 944 * hM)
  have hprod : (2 : R) ∣ (1 - a) * (1 + a) := ⟨2 * e - 1, by linear_combination he⟩
  have hunit : ¬ (2 : R) ∣ 1 := fun h ↦ h2.not_unit (isUnit_of_dvd_one h)
  rcases h2.dvd_or_dvd hprod with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact hunit ⟨e - y + y ^ 2,
      mul_left_cancel₀ h20 (by linear_combination he + (-(a + 1 - 2 * y)) * hy)⟩
  · exact hunit ⟨e - y + y ^ 2,
      mul_left_cancel₀ h20 (by linear_combination he + (a + 2 * y - 1) * hy)⟩

/-- **The 2-adic obstruction for `W₄¹⁷(m)`**, `m ≡ 3 (mod 4)`: no `r, s, t` give `4 ∣ a₂'`,
`8 ∣ a₃'` and `64 ∣ a₆'`. Either `2 ∣ r`, and then `4 ∣ r` and `s² ≡ 3 (mod 4)`; or
`2 ∣ r − 3m`, and then `r ≡ m (mod 4)` and `2 ∣ 445 m³`. -/
theorem two_adic_obstruction17 {R : Type*} [CommRing R] [IsDomain R] (h2 : Prime (2 : R))
    {M r s t q : R} (hM : M = 3 + 4 * q)
    (h₂ : (2 : R) ^ 2 ∣ -3 * M + 3 * r - s ^ 2) (h₃ : (2 : R) ^ 3 ∣ 2 * t)
    (h₆ : (2 : R) ^ 6 ∣ -880 * M ^ 3 - 8 * M ^ 2 * r - 3 * M * r ^ 2 + r ^ 3 - t ^ 2) :
    False := by
  have h20 : (2 : R) ≠ 0 := h2.ne_zero
  have hunit : ¬ (2 : R) ∣ 1 := fun h ↦ h2.not_unit (isUnit_of_dvd_one h)
  have hM2 : ¬ (2 : R) ∣ M := fun ⟨x, hx⟩ ↦ hunit ⟨x - 1 - 2 * q, by linear_combination hx - hM⟩
  have h3 : ¬ (2 : R) ∣ 3 := fun ⟨x, hx⟩ ↦ hunit ⟨x - 1, by linear_combination hx⟩
  obtain ⟨a, ha⟩ := h₃
  obtain rfl : t = 4 * a := mul_left_cancel₀ h20 (by linear_combination ha)
  obtain ⟨b, hb⟩ := h₆
  obtain ⟨c, hc⟩ := h₂
  have hr : (2 : R) ∣ r ^ 2 * (r - 3 * M) :=
    ⟨32 * b + 440 * M ^ 3 + 4 * M ^ 2 * r + 8 * a ^ 2, by linear_combination hb⟩
  rcases h2.dvd_or_dvd hr with hr | hr
  · -- `2 ∣ r`, then `4 ∣ r`, then `s² ≡ 3 (mod 4)`
    obtain ⟨ρ, rfl⟩ := h2.dvd_of_dvd_pow hr
    have h3ρ : (2 : R) ∣ 3 * M * ρ ^ 2 :=
      ⟨ρ ^ 3 - 2 * M ^ 2 * ρ - 110 * M ^ 3 - 2 * a ^ 2 - 8 * b,
        mul_left_cancel₀ (pow_ne_zero 2 h20) (by linear_combination -hb)⟩
    have hρ : (2 : R) ∣ ρ := by
      rcases h2.dvd_or_dvd h3ρ with h | h
      · rcases h2.dvd_or_dvd h with h | h
        · exact (h3 h).elim
        · exact (hM2 h).elim
      · exact h2.dvd_of_dvd_pow h
    obtain ⟨σ, rfl⟩ := hρ
    set e := 3 * σ - 3 - 3 * q - c
    have he : s ^ 2 = 3 + 4 * e := by simp only [e]; linear_combination -hc - 3 * hM
    have hprod : (2 : R) ∣ (1 - s) * (1 + s) := ⟨-1 - 2 * e, by linear_combination -he⟩
    rcases h2.dvd_or_dvd hprod with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact hunit ⟨y ^ 2 - y - e,
        mul_left_cancel₀ h20 (by linear_combination -he - (s + 1 - 2 * y) * hy)⟩
    · exact hunit ⟨y ^ 2 - y - e,
        mul_left_cancel₀ h20 (by linear_combination -he + (s + 2 * y - 1) * hy)⟩
  · -- `2 ∣ r − 3m`, then `2 ∣ s`, `r ≡ m (mod 4)` and `2 ∣ 445 m³`
    obtain ⟨ρ, hρ⟩ := hr
    obtain ⟨σ, rfl⟩ : (2 : R) ∣ s := h2.dvd_of_dvd_pow (n := 2)
      ⟨3 * M + 3 * ρ - 2 * c, by linear_combination -hc + 3 * hρ⟩
    have h3M : (2 : R) ∣ 3 * (M + ρ) :=
      ⟨σ ^ 2 + c, mul_left_cancel₀ h20 (by linear_combination hc - 3 * hρ)⟩
    obtain ⟨τ, hτ⟩ : (2 : R) ∣ M + ρ := by
      rcases h2.dvd_or_dvd h3M with h | h
      · exact (h3 h).elim
      · exact h
    obtain rfl : r = M + 4 * τ := by linear_combination hρ + 2 * hτ
    have h445 : (2 : R) ∣ 445 * M ^ 3 :=
      ⟨-11 * M ^ 2 * τ + 16 * τ ^ 3 - 4 * a ^ 2 - 16 * b,
        mul_left_cancel₀ h20 (by linear_combination -hb)⟩
    rcases h2.dvd_or_dvd h445 with ⟨x, hx⟩ | h
    · exact hunit ⟨x - 222, by linear_combination hx⟩
    · exact hM2 (h2.dvd_of_dvd_pow h)

/-! ### `19a1` -/

namespace Level19

open TauTrack.BSDLadder.Level19
open TauTrack.TernarySplit.Q19 (psi19_0 w19 latAll19)
open TauTrack.GrossPrime.Q19 (emb19)

/-- `W₄¹⁹(m) : y² = x³ + 4m x² − 144m² x − 944m³`, the twist model of `19a1` by `D = 4m`. -/
def W4 (m : ℤ) : WeierstrassCurve ℤ := ⟨0, 4 * m, 0, -144 * m ^ 2, -944 * m ^ 3⟩

theorem Δ_W4 (m : ℤ) : (W4 m).Δ = m ^ 6 * -((2 : ℤ) ^ 12 * 19 ^ 3) := by
  simp only [W4, Δ, b₂, b₄, b₆, b₈]
  ring

theorem c₄_W4 (m : ℤ) : (W4 m).c₄ = 2 ^ 10 * 7 * m ^ 2 := by
  simp only [W4, c₄, b₂, b₄]
  ring

theorem twist_eq_W4 (m : ℤ) : curve19a1.quadraticTwistOf 0 (-m) = W4 m := by
  ext <;> simp [quadraticTwistOf, W4, curve19a1] <;> ring

theorem baseChange_W4 (m : ℤ) : (W4 m).baseChange ℚ = E19Q.quadraticTwistOf 0 (-(m : ℚ)) := by
  rw [← twist_eq_W4, baseChange_twist19]
  push_cast
  rfl

/-- A prime `p` with `p⁶ ∣ 2¹² · 19³` divides `2`. -/
theorem dvd_two_of_pow_dvd {p : ℤ} (hp : Prime p) {j : ℕ}
    (h : p ^ j ∣ -((2 : ℤ) ^ 12 * 19 ^ 3)) (hj : 6 ≤ j) : p ∣ 2 := by
  have hq : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp
  have h' : p.natAbs ^ j ∣ 2 ^ 12 * 19 ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  have h1 : p.natAbs ∣ 2 ^ 12 * 19 ^ 3 := (dvd_pow_self _ (by omega)).trans h'
  rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
  · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    exact Int.natAbs_dvd_natAbs.mp (by rw [e]; norm_num)
  · exfalso
    have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    rw [e] at h'
    have : 19 ^ 6 ∣ 2 ^ 12 * 19 ^ 3 := (pow_dvd_pow 19 hj).trans h'
    norm_num at this

/-- **`W₄¹⁹(m)` is minimal at `2`** for `m ≡ 3 (mod 4)`, although `2¹² ∣ Δ`. -/
theorem isMinimal_W4_two {m : ℤ} (hm : m % 4 = 3) [((W4 m).baseChange ℚ).IsElliptic]
    (v : HeightOneSpectrum ℤ) (hv : (2 : ℤ) ∈ v.asIdeal) :
    IsMinimal (Localization.AtPrime v.asIdeal) ((W4 m).baseChange ℚ) := by
  set R := Localization.AtPrime v.asIdeal
  have hϖ : Irreducible (2 : R) := by
    exact_mod_cast HeightOneSpectrum.irreducible_natCast_localizationAtPrime v (p := 2)
      Nat.prime_two (by exact_mod_cast hv)
  have hW : ((W4 m).map (algebraMap ℤ R)).baseChange ℚ = (W4 m).baseChange ℚ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_map,
      ← IsScalarTower.algebraMap_eq]
  have hΔ : ((W4 m).map (algebraMap ℤ R)).Δ ≠ 0 := by
    intro h0
    have h1 : (((W4 m).map (algebraMap ℤ R)).baseChange ℚ).Δ = 0 := by
      rw [WeierstrassCurve.baseChange, map_Δ, h0, _root_.map_zero]
    rw [hW] at h1
    exact ((W4 m).baseChange ℚ).isUnit_Δ.ne_zero h1
  rw [← hW, isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆ hϖ _ hΔ]
  rintro C ⟨-, h₂, h₃, -, h₆⟩
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hM : (m : R) ^ 3 = 3 + 4 * ((16 * q ^ 3 + 36 * q ^ 2 + 27 * q + 6 : ℤ) : R) := by
    rw [hq]; push_cast; ring
  have e₂ : (C • (W4 m).map (algebraMap ℤ R)).a₂ =
      ((C.u⁻¹ : Rˣ) : R) ^ 2 * (4 * (m : R) + 3 * C.r - C.s ^ 2) := by
    rw [variableChange_a₂]; simp [W4] <;> ring
  have e₃ : (C • (W4 m).map (algebraMap ℤ R)).a₃ = ((C.u⁻¹ : Rˣ) : R) ^ 3 * (2 * C.t) := by
    rw [variableChange_a₃]; simp [W4]
  have e₆ : (C • (W4 m).map (algebraMap ℤ R)).a₆ = ((C.u⁻¹ : Rˣ) : R) ^ 6 *
      (-944 * (m : R) ^ 3 - 144 * (m : R) ^ 2 * C.r + 4 * (m : R) * C.r ^ 2 + C.r ^ 3 -
        C.t ^ 2) := by
    rw [variableChange_a₆]; simp [W4] <;> ring
  rw [e₂, ((C.u⁻¹).isUnit.pow 2).dvd_mul_left] at h₂
  rw [e₃, ((C.u⁻¹).isUnit.pow 3).dvd_mul_left] at h₃
  rw [e₆, ((C.u⁻¹).isUnit.pow 6).dvd_mul_left] at h₆
  exact two_adic_obstruction19 hϖ.prime hM h₂ h₃ h₆

/-- **`W₄¹⁹(m)` is minimal at every odd prime** when `m` is squarefree. -/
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
  exact not_pow_twelve_dvd_mul' hpg (hsq g hpg)
    (fun _ h6 ↦ hg2 (dvd_two_of_pow_dvd hpg h6 le_rfl))
    (fun h12 ↦ hg2 (dvd_two_of_pow_dvd hpg h12 (by norm_num)))

/-- **`W₄¹⁹(m)` is globally minimal** for squarefree `m ≡ 3 (mod 4)`. -/
theorem isGlobalMinimal_W4 {m : ℤ} (hm : m % 4 = 3) (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m)
    [((W4 m).baseChange ℚ).IsElliptic] : IsGlobalMinimal ℤ ((W4 m).baseChange ℚ) :=
  IsGlobalMinimal.of_forall_isMinimal fun v ↦ by
    by_cases hv : (2 : ℤ) ∈ v.asIdeal
    · exact isMinimal_W4_two hm v hv
    · exact isMinimal_W4_odd hsq v hv

theorem isElliptic_twist19_four {m : ℤ} (hm : m ≠ 0) :
    (E19Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by
    have : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    intro h
    apply this
    linarith)

/-- **The twist model of `19a1` by `D = 4m`, `m ≡ 3 (mod 4)`, is globally minimal** (`u = 1`). -/
theorem isGlobalMinimal_twist19_four {m : ℤ} (hm : m % 4 = 3)
    (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m) [(E19Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E19Q.quadraticTwistOf 0 (-(m : ℚ))) := by
  have : ((W4 m).baseChange ℚ).IsElliptic := by rw [baseChange_W4]; infer_instance
  have h := isGlobalMinimal_W4 hm hsq
  convert h using 1
  rw [one_smul, baseChange_W4]

/-- **`W₄¹⁹(m)` is minimal over the `2`-adic integers** for `m ≡ 3 (mod 4)`. -/
theorem isMinimal_W4_adic_two {m : ℤ} (hm : m % 4 = 3) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((primesEquiv v : Nat.Primes) : ℕ) = 2) :
    IsMinimal (v.adicCompletionIntegers ℚ)
      (((W4 m).map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange
        (v.adicCompletion ℚ)) := by
  set R := v.adicCompletionIntegers ℚ
  have hϖ : Irreducible (2 : R) := by
    have h := irreducible_algebraMap_integers v
    rw [hv] at h
    simpa using h
  by_contra hmin
  obtain ⟨r, s, t, -, h₂, h₃, -, h₆⟩ :=
    exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal
      (irreducible_algebraMap_integers v) _ hmin
  have e2 : algebraMap ℤ R (((primesEquiv v : Nat.Primes) : ℕ) : ℤ) = 2 := by
    rw [hv]; simp
  rw [e2] at h₂ h₃ h₆
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hM : (m : R) ^ 3 = 3 + 4 * ((16 * q ^ 3 + 36 * q ^ 2 + 27 * q + 6 : ℤ) : R) := by
    rw [hq]; push_cast; ring
  have e₂ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₂ =
      4 * (m : R) + 3 * r - s ^ 2 := by
    rw [variableChange_a₂]; simp [W4]
  have e₃ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₃ = 2 * t := by
    rw [variableChange_a₃]; simp [W4]
  have e₆ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₆ =
      -944 * (m : R) ^ 3 - 144 * (m : R) ^ 2 * r + 4 * (m : R) * r ^ 2 + r ^ 3 - t ^ 2 := by
    rw [variableChange_a₆]; simp [W4]; ring
  rw [e₂] at h₂
  rw [e₃] at h₃
  rw [e₆] at h₆
  exact two_adic_obstruction19 hϖ.prime hM h₂ h₃ h₆

/-- **`a_{2^{e+1}}(W₄¹⁹(m)) = 0`** for `m ≡ 3 (mod 4)`: minimal at `2`, `2 ∣ Δ`, `2 ∣ c₄`. -/
theorem LFunction_W4_two_pow_succ {m : ℤ} (hm : m % 4 = 3) (e : ℕ) :
    ((W4 m).baseChange ℚ).LFunction (2 ^ (e + 1)) = 0 := by
  obtain ⟨v, hv⟩ := exists_place_of_prime 2 Nat.prime_two
  have hm0 : m ≠ 0 := by omega
  have hΔ0 : (W4 m).Δ ≠ 0 := by
    rw [Δ_W4]
    exact mul_ne_zero (pow_ne_zero _ hm0) (by norm_num)
  have h := WeierstrassCurve.LFunction_rat_of_isMinimal (W4 m) v hΔ0
    (isMinimal_W4_adic_two hm v hv)
    (by rw [hv, Δ_W4]; exact ⟨m ^ 6 * -(2 ^ 11 * 19 ^ 3), by push_cast; ring⟩)
    (by rw [hv, c₄_W4]; exact ⟨2 ^ 9 * 7 * m ^ 2, by push_cast; ring⟩) e
  rwa [hv] at h

/-- **`aₙ(E^D) = χ_D(n) aₙ(19a1)` for `D = 4m`, `m` odd.** -/
theorem LFunction_twist19_four {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h19 : ¬ ((19 : ℕ) : ℤ) ∣ D) {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) (j : ℕ) :
    ((curve19a1.quadraticTwistOf 0 (-m)).baseChange ℚ).LFunction j =
      chiZ hD j * (curve19a1.baseChange ℚ).LFunction j := by
  obtain ⟨hm, -⟩ := Level11.sq_of_four hD hDm hodd
  refine LFunction_twist_of_two curve19a1 hD (N := 19) h19 (by rw [hDm]; ring)
    (fun _ hp h ↦ not_dvd_Δ_curve19a1 hp h) (by rw [Δ_curve19a1]; norm_num)
    (by rw [Δ_curve19a1]; norm_num)
    (twist_two_pow_of_even curve19a1 hD ⟨2 * m, by omega⟩ fun e ↦ ?_) j
  rw [twist_eq_W4]
  exact LFunction_W4_two_pow_succ hm e

theorem hcoeff_twist19_four {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h19 : ¬ ((19 : ℕ) : ℤ) ∣ D) {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) (j : ℕ) :
    ((E19Q.quadraticTwistOf 0 (-(m : ℚ))).LFunction j : ℂ) =
      chiD hD j * (UpperHalfPlane.qExpansion 1 cusp19).coeff j := by
  rw [← baseChange_W4, ← twist_eq_W4]
  exact hcoeff_twist_odd hD (fun k ↦ modularity19 k) (LFunction_twist19_four hD h19 hDm hodd) j

theorem kappa_t_sq_lambda_inputs19_four {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {m : ℤ} (htn : (0 : ℚ) ^ 2 - 4 * (-(m : ℚ)) = D)
    [(E19Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E19Q.quadraticTwistOf 0 (-(m : ℚ)))) :
    let G := inputs19 hD_neg hD_fund hχ hP htn hC
    G.kappa * G.t ^ 2 * G.lambda = (amp19 D : ℝ) ^ 2 / 4 := by
  simp only [inputs19, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

theorem htn_four {D m : ℤ} (hDm : D = 4 * m) : (0 : ℚ) ^ 2 - 4 * (-(m : ℚ)) = D := by
  rw [hDm]; push_cast; ring

/-- **The rank-zero twist datum of `19a1 ⊗ χ_D`, `D = 4m`, `m` odd**, when `t_D ≠ 0`. -/
noncomputable def analytic19_four {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1)
    [(E19Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    (hm : amp19 D ≠ 0) : AnalyticRankZeroTwist where
  N := 19
  f := cusp19
  D := D
  hD := hD_fund
  hL := by
    obtain ⟨hm4, hsq⟩ := Level11.sq_of_four hD_fund hDm hodd
    have hC := isGlobalMinimal_twist19_four hm4 hsq
    set G := inputs19 hD_neg hD_fund hχ hP (htn_four hDm) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp19 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs19_four hD_neg hD_fund hχ hP (htn_four hDm) hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp19 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 19 hD_fund cusp19) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E19Q.quadraticTwistOf 0 (-(m : ℚ))).minimalRealPeriod_pos.ne'
    have hm' : ((amp19 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp19 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E19Q.quadraticTwistOf 0 (-(m : ℚ))
  hcoeff := hcoeff_twist19_four hD_fund (not_dvd_of_chiD_19 hD_fund hχ) hDm hodd

/-- **Tate's side of `19a1 ⊗ χ_D` for `D = 4m`, `m` odd, given Gross's Proposition 6.4 for
`c_D`**: BSD for `E^D = E.quadraticTwistOf 0 (−m)` with `Ш` finite holds exactly when
`rank E^D(ℚ) = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = t_D²/4`. -/
theorem birchSwinnertonDyer_twist19_four_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1)
    [(E19Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] (hm : amp19 D ≠ 0) :
    (E19Q.quadraticTwistOf 0 (-(m : ℚ))).BirchSwinnertonDyer ∧
        Finite (E19Q.quadraticTwistOf 0 (-(m : ℚ))).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf 0 (-(m : ℚ))).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf 0 (-(m : ℚ))).sha,
          shaQuotient (E19Q.quadraticTwistOf 0 (-(m : ℚ))) = (amp19 D : ℝ) ^ 2 / 4 := by
  obtain ⟨hm4, hsq⟩ := Level11.sq_of_four hD_fund hDm hodd
  have hC := isGlobalMinimal_twist19_four hm4 hsq
  set G := inputs19 hD_neg hD_fund hχ hP (htn_four hDm) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp19 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs19_four hD_neg hD_fund hχ hP (htn_four hDm) hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic19_four hD_neg hD_fund hχ hP hDm hodd hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E19Q.quadraticTwistOf 0 (-(m : ℚ))).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E19Q.quadraticTwistOf 0 (-(m : ℚ))) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E19Q.quadraticTwistOf 0 (-(m : ℚ))) h0 rfl).mpr hs

/-! #### `D = −4` -/

instance isElliptic_twist19_neg_four : (E19Q.quadraticTwistOf 0 1).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp19_neg_four : amp19 (-4) = 2 := by
  rw [amp19_of_emb TauTrack.GrossPrime.Q19.emb19_neg_four]
  norm_num

set_option linter.concreteInstances false in
/-- **`19a1 ⊗ χ_{−4}`** (`E^{−4} = E.quadraticTwistOf 0 1`): BSD with finite `Ш` holds exactly
when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = t_{−4}²/4 = 1`. No hypothesis. -/
theorem birchSwinnertonDyer_19_neg_four_iff :
    (E19Q.quadraticTwistOf 0 1).BirchSwinnertonDyer ∧ Finite (E19Q.quadraticTwistOf 0 1).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf 0 1).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf 0 1).sha,
          shaQuotient (E19Q.quadraticTwistOf 0 1) = 1 := by
  have key : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E19Q.quadraticTwistOf 0 (-((-1 : ℤ) : ℚ)) = E →
      (E.BirchSwinnertonDyer ∧ Finite E.sha ↔ Module.finrank ℤ E.toAffine.Point = 0 ∧
        ∃ _ : Finite E.sha, shaQuotient E = (amp19 (-4) : ℝ) ^ 2 / 4) := by
    intro E _ hE
    subst hE
    exact birchSwinnertonDyer_twist19_four_iff (D := -4) (by norm_num)
      TauTrack.CentralValue32.isFundamentalDiscr_neg_four
      (TauTrack.GrossPrime.chiD_neg_four_of_mod (M := 19) (by norm_num))
      TauTrack.GrossPrime.Q19.prop64_19_neg_four (m := -1) (by norm_num) (by norm_num)
      (by rw [amp19_neg_four]; norm_num)
  rw [key _ (by norm_num), amp19_neg_four]
  norm_num

end Level19

/-! ### `17a1` -/

namespace Level17

open TauTrack.BSDLadder.Level17
open TauTrack.TernarySplit.Q17 (psi17_0 w17 latAll17)
open TauTrack.GrossPrime.Q17 (emb17)

/-- `W₄¹⁷(m) : y² = x³ − 3m x² − 8m² x − 880m³`, the twist model of `17a1` by `D = 4m`. -/
def W4 (m : ℤ) : WeierstrassCurve ℤ := ⟨0, -3 * m, 0, -8 * m ^ 2, -880 * m ^ 3⟩

theorem Δ_W4 (m : ℤ) : (W4 m).Δ = m ^ 6 * -((2 : ℤ) ^ 12 * 17 ^ 4) := by
  simp only [W4, Δ, b₂, b₄, b₆, b₈]
  ring

theorem c₄_W4 (m : ℤ) : (W4 m).c₄ = 2 ^ 4 * 33 * m ^ 2 := by
  simp only [W4, c₄, b₂, b₄]
  ring

theorem twist_eq_W4 (m : ℤ) : curve17a1.quadraticTwistOf 0 (-m) = W4 m := by
  ext <;> simp [quadraticTwistOf, W4, curve17a1] <;> ring

theorem baseChange_W4 (m : ℤ) : (W4 m).baseChange ℚ = E17Q.quadraticTwistOf 0 (-(m : ℚ)) := by
  rw [← twist_eq_W4, baseChange_twist17]
  push_cast
  rfl

/-- A prime `p` with `p⁶ ∣ 2¹² · 17⁴` divides `2`. -/
theorem dvd_two_of_pow_dvd {p : ℤ} (hp : Prime p) {j : ℕ}
    (h : p ^ j ∣ -((2 : ℤ) ^ 12 * 17 ^ 4)) (hj : 6 ≤ j) : p ∣ 2 := by
  have hq : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp
  have h' : p.natAbs ^ j ∣ 2 ^ 12 * 17 ^ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  have h1 : p.natAbs ∣ 2 ^ 12 * 17 ^ 4 := (dvd_pow_self _ (by omega)).trans h'
  rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
  · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    exact Int.natAbs_dvd_natAbs.mp (by rw [e]; norm_num)
  · exfalso
    have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    rw [e] at h'
    have : 17 ^ 6 ∣ 2 ^ 12 * 17 ^ 4 := (pow_dvd_pow 17 hj).trans h'
    norm_num at this

/-- **`W₄¹⁷(m)` is minimal at `2`** for `m ≡ 3 (mod 4)`, although `2¹² ∣ Δ`. -/
theorem isMinimal_W4_two {m : ℤ} (hm : m % 4 = 3) [((W4 m).baseChange ℚ).IsElliptic]
    (v : HeightOneSpectrum ℤ) (hv : (2 : ℤ) ∈ v.asIdeal) :
    IsMinimal (Localization.AtPrime v.asIdeal) ((W4 m).baseChange ℚ) := by
  set R := Localization.AtPrime v.asIdeal
  have hϖ : Irreducible (2 : R) := by
    exact_mod_cast HeightOneSpectrum.irreducible_natCast_localizationAtPrime v (p := 2)
      Nat.prime_two (by exact_mod_cast hv)
  have hW : ((W4 m).map (algebraMap ℤ R)).baseChange ℚ = (W4 m).baseChange ℚ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_map,
      ← IsScalarTower.algebraMap_eq]
  have hΔ : ((W4 m).map (algebraMap ℤ R)).Δ ≠ 0 := by
    intro h0
    have h1 : (((W4 m).map (algebraMap ℤ R)).baseChange ℚ).Δ = 0 := by
      rw [WeierstrassCurve.baseChange, map_Δ, h0, _root_.map_zero]
    rw [hW] at h1
    exact ((W4 m).baseChange ℚ).isUnit_Δ.ne_zero h1
  rw [← hW, isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆ hϖ _ hΔ]
  rintro C ⟨-, h₂, h₃, -, h₆⟩
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hM : (m : R) = 3 + 4 * ((q : ℤ) : R) := by
    rw [hq]; push_cast; ring
  have e₂ : (C • (W4 m).map (algebraMap ℤ R)).a₂ =
      ((C.u⁻¹ : Rˣ) : R) ^ 2 * (-3 * (m : R) + 3 * C.r - C.s ^ 2) := by
    rw [variableChange_a₂]; simp [W4] <;> ring
  have e₃ : (C • (W4 m).map (algebraMap ℤ R)).a₃ = ((C.u⁻¹ : Rˣ) : R) ^ 3 * (2 * C.t) := by
    rw [variableChange_a₃]; simp [W4]
  have e₆ : (C • (W4 m).map (algebraMap ℤ R)).a₆ = ((C.u⁻¹ : Rˣ) : R) ^ 6 *
      (-880 * (m : R) ^ 3 - 8 * (m : R) ^ 2 * C.r - 3 * (m : R) * C.r ^ 2 + C.r ^ 3 -
        C.t ^ 2) := by
    rw [variableChange_a₆]; simp [W4] <;> ring
  rw [e₂, ((C.u⁻¹).isUnit.pow 2).dvd_mul_left] at h₂
  rw [e₃, ((C.u⁻¹).isUnit.pow 3).dvd_mul_left] at h₃
  rw [e₆, ((C.u⁻¹).isUnit.pow 6).dvd_mul_left] at h₆
  exact two_adic_obstruction17 hϖ.prime hM h₂ h₃ h₆

/-- **`W₄¹⁷(m)` is minimal at every odd prime** when `m` is squarefree. -/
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
  exact not_pow_twelve_dvd_mul' hpg (hsq g hpg)
    (fun _ h6 ↦ hg2 (dvd_two_of_pow_dvd hpg h6 le_rfl))
    (fun h12 ↦ hg2 (dvd_two_of_pow_dvd hpg h12 (by norm_num)))

/-- **`W₄¹⁷(m)` is globally minimal** for squarefree `m ≡ 3 (mod 4)`. -/
theorem isGlobalMinimal_W4 {m : ℤ} (hm : m % 4 = 3) (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m)
    [((W4 m).baseChange ℚ).IsElliptic] : IsGlobalMinimal ℤ ((W4 m).baseChange ℚ) :=
  IsGlobalMinimal.of_forall_isMinimal fun v ↦ by
    by_cases hv : (2 : ℤ) ∈ v.asIdeal
    · exact isMinimal_W4_two hm v hv
    · exact isMinimal_W4_odd hsq v hv

theorem isElliptic_twist17_four {m : ℤ} (hm : m ≠ 0) :
    (E17Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by
    have : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    intro h
    apply this
    linarith)

/-- **The twist model of `17a1` by `D = 4m`, `m ≡ 3 (mod 4)`, is globally minimal** (`u = 1`). -/
theorem isGlobalMinimal_twist17_four {m : ℤ} (hm : m % 4 = 3)
    (hsq : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ m) [(E17Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E17Q.quadraticTwistOf 0 (-(m : ℚ))) := by
  have : ((W4 m).baseChange ℚ).IsElliptic := by rw [baseChange_W4]; infer_instance
  have h := isGlobalMinimal_W4 hm hsq
  convert h using 1
  rw [one_smul, baseChange_W4]

/-- **`W₄¹⁷(m)` is minimal over the `2`-adic integers** for `m ≡ 3 (mod 4)`. -/
theorem isMinimal_W4_adic_two {m : ℤ} (hm : m % 4 = 3) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((primesEquiv v : Nat.Primes) : ℕ) = 2) :
    IsMinimal (v.adicCompletionIntegers ℚ)
      (((W4 m).map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange
        (v.adicCompletion ℚ)) := by
  set R := v.adicCompletionIntegers ℚ
  have hϖ : Irreducible (2 : R) := by
    have h := irreducible_algebraMap_integers v
    rw [hv] at h
    simpa using h
  by_contra hmin
  obtain ⟨r, s, t, -, h₂, h₃, -, h₆⟩ :=
    exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal
      (irreducible_algebraMap_integers v) _ hmin
  have e2 : algebraMap ℤ R (((primesEquiv v : Nat.Primes) : ℕ) : ℤ) = 2 := by
    rw [hv]; simp
  rw [e2] at h₂ h₃ h₆
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hM : (m : R) = 3 + 4 * ((q : ℤ) : R) := by
    rw [hq]; push_cast; ring
  have e₂ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₂ =
      -3 * (m : R) + 3 * r - s ^ 2 := by
    rw [variableChange_a₂]; simp [W4]
  have e₃ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₃ = 2 * t := by
    rw [variableChange_a₃]; simp [W4]
  have e₆ : (VariableChange.mk 1 r s t • (W4 m).map (algebraMap ℤ R)).a₆ =
      -880 * (m : R) ^ 3 - 8 * (m : R) ^ 2 * r - 3 * (m : R) * r ^ 2 + r ^ 3 - t ^ 2 := by
    rw [variableChange_a₆]; simp [W4]; ring
  rw [e₂] at h₂
  rw [e₃] at h₃
  rw [e₆] at h₆
  exact two_adic_obstruction17 hϖ.prime hM h₂ h₃ h₆

/-- **`a_{2^{e+1}}(W₄¹⁷(m)) = 0`** for `m ≡ 3 (mod 4)`: minimal at `2`, `2 ∣ Δ`, `2 ∣ c₄`. -/
theorem LFunction_W4_two_pow_succ {m : ℤ} (hm : m % 4 = 3) (e : ℕ) :
    ((W4 m).baseChange ℚ).LFunction (2 ^ (e + 1)) = 0 := by
  obtain ⟨v, hv⟩ := exists_place_of_prime 2 Nat.prime_two
  have hm0 : m ≠ 0 := by omega
  have hΔ0 : (W4 m).Δ ≠ 0 := by
    rw [Δ_W4]
    exact mul_ne_zero (pow_ne_zero _ hm0) (by norm_num)
  have h := WeierstrassCurve.LFunction_rat_of_isMinimal (W4 m) v hΔ0
    (isMinimal_W4_adic_two hm v hv)
    (by rw [hv, Δ_W4]; exact ⟨m ^ 6 * -(2 ^ 11 * 17 ^ 4), by push_cast; ring⟩)
    (by rw [hv, c₄_W4]; exact ⟨2 ^ 3 * 33 * m ^ 2, by push_cast; ring⟩) e
  rwa [hv] at h

/-- **`aₙ(E^D) = χ_D(n) aₙ(17a1)` for `D = 4m`, `m` odd.** -/
theorem LFunction_twist17_four {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h17 : ¬ ((17 : ℕ) : ℤ) ∣ D) {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) (j : ℕ) :
    ((curve17a1.quadraticTwistOf 0 (-m)).baseChange ℚ).LFunction j =
      chiZ hD j * (curve17a1.baseChange ℚ).LFunction j := by
  obtain ⟨hm, -⟩ := Level11.sq_of_four hD hDm hodd
  refine LFunction_twist_of_two curve17a1 hD (N := 17) h17 (by rw [hDm]; ring)
    (fun _ hp h ↦ not_dvd_Δ_curve17a1 hp h) (by rw [Δ_curve17a1]; norm_num)
    (by rw [Δ_curve17a1]; norm_num)
    (twist_two_pow_of_even curve17a1 hD ⟨2 * m, by omega⟩ fun e ↦ ?_) j
  rw [twist_eq_W4]
  exact LFunction_W4_two_pow_succ hm e

theorem hcoeff_twist17_four {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h17 : ¬ ((17 : ℕ) : ℤ) ∣ D) {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1) (j : ℕ) :
    ((E17Q.quadraticTwistOf 0 (-(m : ℚ))).LFunction j : ℂ) =
      chiD hD j * (UpperHalfPlane.qExpansion 1 cusp17).coeff j := by
  rw [← baseChange_W4, ← twist_eq_W4]
  exact hcoeff_twist_odd hD (fun k ↦ modularity17 k) (LFunction_twist17_four hD h17 hDm hodd) j

theorem kappa_t_sq_lambda_inputs17_four {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {m : ℤ} (htn : (0 : ℚ) ^ 2 - 4 * (-(m : ℚ)) = D)
    [(E17Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E17Q.quadraticTwistOf 0 (-(m : ℚ)))) :
    let G := inputs17 hD_neg hD_fund hχ hP htn hC
    G.kappa * G.t ^ 2 * G.lambda = (amp17 D : ℝ) ^ 2 / 4 := by
  simp only [inputs17, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

theorem htn_four {D m : ℤ} (hDm : D = 4 * m) : (0 : ℚ) ^ 2 - 4 * (-(m : ℚ)) = D := by
  rw [hDm]; push_cast; ring

/-- **The rank-zero twist datum of `17a1 ⊗ χ_D`, `D = 4m`, `m` odd**, when `t_D ≠ 0`. -/
noncomputable def analytic17_four {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1)
    [(E17Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic]
    (hm : amp17 D ≠ 0) : AnalyticRankZeroTwist where
  N := 17
  f := cusp17
  D := D
  hD := hD_fund
  hL := by
    obtain ⟨hm4, hsq⟩ := Level11.sq_of_four hD_fund hDm hodd
    have hC := isGlobalMinimal_twist17_four hm4 hsq
    set G := inputs17 hD_neg hD_fund hχ hP (htn_four hDm) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp17 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs17_four hD_neg hD_fund hχ hP (htn_four hDm) hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp17 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 17 hD_fund cusp17) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E17Q.quadraticTwistOf 0 (-(m : ℚ))).minimalRealPeriod_pos.ne'
    have hm' : ((amp17 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp17 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E17Q.quadraticTwistOf 0 (-(m : ℚ))
  hcoeff := hcoeff_twist17_four hD_fund (not_dvd_of_chiD_17 hD_fund hχ) hDm hodd

/-- **Tate's side of `17a1 ⊗ χ_D` for `D = 4m`, `m` odd, given Gross's Proposition 6.4 for
`c_D`**: BSD for `E^D = E.quadraticTwistOf 0 (−m)` with `Ш` finite holds exactly when
`rank E^D(ℚ) = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = t_D²/4`. -/
theorem birchSwinnertonDyer_twist17_four_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {m : ℤ} (hDm : D = 4 * m) (hodd : m % 2 = 1)
    [(E17Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] (hm : amp17 D ≠ 0) :
    (E17Q.quadraticTwistOf 0 (-(m : ℚ))).BirchSwinnertonDyer ∧
        Finite (E17Q.quadraticTwistOf 0 (-(m : ℚ))).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 0 (-(m : ℚ))).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 0 (-(m : ℚ))).sha,
          shaQuotient (E17Q.quadraticTwistOf 0 (-(m : ℚ))) = (amp17 D : ℝ) ^ 2 / 4 := by
  obtain ⟨hm4, hsq⟩ := Level11.sq_of_four hD_fund hDm hodd
  have hC := isGlobalMinimal_twist17_four hm4 hsq
  set G := inputs17 hD_neg hD_fund hχ hP (htn_four hDm) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp17 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs17_four hD_neg hD_fund hχ hP (htn_four hDm) hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic17_four hD_neg hD_fund hχ hP hDm hodd hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E17Q.quadraticTwistOf 0 (-(m : ℚ))).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E17Q.quadraticTwistOf 0 (-(m : ℚ))) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E17Q.quadraticTwistOf 0 (-(m : ℚ))) h0 rfl).mpr hs

end Level17

end TauTrack.Corners.ShaAmplitude
