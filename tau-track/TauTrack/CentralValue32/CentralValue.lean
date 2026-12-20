module

public import TauTrack.CentralValue32.Mellin
public import TauTrack.GrossZagier.SiegelMetaplecticBSD
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod

/-!
# The central value of `32a2`: `L(η(4z)²η(8z)², 1) = ϖ/4 = Ω/8`

With `f = η(4z)²η(8z)²` (`eta32FormGamma0`), the newform of the congruent-number curve
`E : y² = x³ − x` (`E32Q`, conductor 32), `ϖ` the lemniscate constant
(`TauCeti.Real.lemniscateConstant = 2∫₀¹ dt/√(1 − t⁴) = Β(1/4, 1/2)/2`) and `Ω` the real period of
`E` (`E32Q.minimalRealPeriod`):

* **`centralValue32`**: `L(f, 1) = ϖ/4`.
* `isGlobalMinimal_E32Q`: `y² = x³ − x` is a global minimal equation (`Δ = 2⁶`).
* **`realPeriod32`**: `Ω = 2ϖ`. The real points have two components; the roots of `4x³ − 4x` are
  `1, 0, −1`, so `Ω = 4K(1/√2)/√2` (TauCeti's `realPeriod_eq_of_three_real_roots`) and
  `ϖ = √2·K(1/√2)`.
* **`centralValue32_period`**: `L(f, 1) = Ω/8`.
* `datum32a2_Q_aut`, `datum32a2_Q_aut_period`: the leading invariant of `datum32a2`
  (`GrossZagier/SiegelMetaplecticBSD.lean`) is `ϖ/4 = Ω/8`.
* `L_E32Q_one`: every analytic continuation of the `L`-series of `E32Q` to a neighbourhood of `1`
  takes the value `Ω/8` at `1`.

The chain for `centralValue32`: the Mellin side
`L(f, 1) = 2π∫₀^∞ f(iy) dy = (1/2)∫₀¹ w^{−1/2}·P(w²)²P(w⁴)² dw`, `w = e^{−4πy}` (`mellinSide`); the
substitution `X = φ(−w)/φ(w)` of the theta functions `φ(w) = Σ w^{n²}`, which carries this
integral to `∫₀¹ dX/√(1 − X⁴)`, the integral of the invariant differential `dX/Y²` of the quartic
`X⁴ + Y⁴ = 1` along its real arc (`lemniscateSide`; the inputs are Jacobi's quartic identity
`φ(w)⁴ = φ(−w)⁴ + 16w·ψ(w²)⁴` and the derivative `w·X′ = −4w·ψ(w²)⁴·X`, `JacobiQuartic.lean`); the
definition of `ϖ`.

The value `Ω/8` is the Birch–Swinnerton-Dyer value `Ω·c₂·#Ш/#E(ℚ)_tors²` with `c₂ = 2`,
`#E(ℚ)_tors = 4`, `#Ш = 1`; the Tamagawa number, the torsion order and `Ш` of `E32Q` are not
computed here. The same theorem at conductor 27 is `S56/CentralValue27Final.lean`.
-/

@[expose] public section

open MeasureTheory Set
open Real TauCeti TauCeti.Real
open scoped Real

namespace TauTrack.CentralValue32

open TauTrack TauTrack.S56 TauTrack.GrossZagier.TunnellQuaternions WeierstrassCurve
  IsDedekindDomain

/-! ### The central value -/

/-- **The central value**: `L(η(4z)²η(8z)², 1) = ϖ/4`, `ϖ` the lemniscate constant. -/
theorem centralValue32 :
    ModularForm.L two_pos eta32FormGamma0 1 = ((lemniscateConstant / 4 : ℝ) : ℂ) := by
  have h := lemniscateSide
  unfold LemniscateSide at h
  rw [mellinSide, h, lemniscateConstant_def]
  congr 1
  ring

/-! ### The real period of `y² = x³ − x` -/

/-- `y² = x³ − x` is a global minimal equation: its discriminant is `64 = 2⁶`. -/
theorem isGlobalMinimal_E32Q : IsGlobalMinimal ℤ E32Q := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  by_cases h2 : (2 : ℤ) ∈ v.asIdeal
  · have hv : v.asIdeal = Ideal.span {2} :=
      (((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two).isMaximal (by simp)).eq_of_le
        v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h2) |>.symm
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
    rw [hv, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      Δ_curve32Int]
    norm_num
  · refine isMinimal_baseChange_of_Δ_notMem_or_c₄_notMem _ (Or.inl ?_)
    rw [Δ_curve32Int]
    intro h
    have h64 : (2 : ℤ) ^ 6 ∈ v.asIdeal := by
      norm_num
      exact h
    exact h2 (v.isPrime.mem_of_pow_mem 6 h64)

theorem eval_Ψ₂Sq_E32Q (x : ℝ) :
    (E32Q.baseChange ℝ).Ψ₂Sq.eval x = 4 * (x - 1) * (x - 0) * (x - -1) := by
  simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.baseChange, WeierstrassCurve.map]
  ring

/-- **The real period of `32a2`**: `Ω = 2ϖ`. -/
theorem realPeriod32 : E32Q.minimalRealPeriod = 2 * lemniscateConstant := by
  rw [isGlobalMinimal_E32Q.minimalRealPeriod_eq,
    WeierstrassCurve.realPeriod_eq_of_three_real_roots _ (by norm_num) (by norm_num)
      eval_Ψ₂Sq_E32Q, lemniscateConstant_eq_sqrt_two_mul_legendreK]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hk : √(((0 : ℝ) - -1) / (1 - -1)) = 1 / √2 := by
    rw [show ((0 : ℝ) - -1) / (1 - -1) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  rw [hk, show (1 : ℝ) - -1 = 2 by norm_num]
  field_simp
  linear_combination (-2 * legendreK (1 / √2)) * hs

/-- **The central value in terms of the real period**: `L(η(4z)²η(8z)², 1) = Ω/8`. -/
theorem centralValue32_period :
    ModularForm.L two_pos eta32FormGamma0 1 = ((E32Q.minimalRealPeriod / 8 : ℝ) : ℂ) := by
  rw [centralValue32, realPeriod32]
  congr 1
  ring

/-! ### The leading invariant of `datum32a2` -/

open TauTrack.GrossZagier.SiegelMetaplecticBSD in
/-- The leading invariant of `datum32a2` is `ϖ/4`. -/
theorem datum32a2_Q_aut : datum32a2.Q_aut = lemniscateConstant / 4 := by
  show (ModularForm.L two_pos eta32FormGamma0 1).re = _
  rw [centralValue32, Complex.ofReal_re]

open TauTrack.GrossZagier.SiegelMetaplecticBSD in
/-- The leading invariant of `datum32a2` is `Ω/8`. -/
theorem datum32a2_Q_aut_period : datum32a2.Q_aut = E32Q.minimalRealPeriod / 8 := by
  rw [datum32a2_Q_aut, realPeriod32]
  ring

open TauTrack.GrossZagier.SiegelMetaplecticBSD in
/-- **`L(E, 1) = Ω/8`** for `E : y² = x³ − x`: every analytic continuation `F` of the `L`-series
of `E32Q` to an open set containing `1` has `F 1 = Ω/8`. -/
theorem L_E32Q_one ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E32Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((E32Q.minimalRealPeriod / 8 : ℝ) : ℂ) := by
  have hev := datum32a2.eventuallyEq_L_at_one hF h₁
  rw [hev.eq_of_nhds]
  exact centralValue32_period

end TauTrack.CentralValue32
