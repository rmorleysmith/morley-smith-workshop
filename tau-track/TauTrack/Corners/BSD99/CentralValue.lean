import TauTrack.Corners.BSD99.Period
import TauTrack.Corners.Twists.WeakBSD99
import TauTrack.Linkups.GrossPeriods

/-!
# The central value `L(E₉₉, 1) = Ω(E₉₉)`, read off the hexagonal corner of level 11

Let `f = f₁₁`, `w = ∫_{−1/3}^0 f(z) dz` and `a = Re w`. At the hexagonal corner `ρ` (`D = −3`) of
level 11, Gross's formula and the Riemann bilinear relation `⟨f, f⟩ = 5κa` give the Birch–Manin form
(`Linkups.GrossPeriods.sqrt_mul_L_twist_eta11`)

  `√3 · L(f ⊗ χ₋₃, 1) = π a · m₁₁(−3)²`,

where `m₁₁(−3) = −2` is the corner amplitude: the coefficient of the Gross point of discriminant
`−3` against the Brandt eigenvector `ψ = (1, −1)` (`GrossDefiniteFormula.grossM11_neg_three`). The
period file gives `Ω(E₉₉) = 4πa/√3` (`minimalRealPeriod_E99`). Hence

* `bsdQuotient_eq_cornerAmplitude_sq`: **`L(E₉₉, 1)/Ω(E₉₉) = m₁₁(−3)²/4`**, an identity in which
  both the central value and the period are written through the same Manin period `a`;
* `L_twist_neg_three_one`: **`L(f ⊗ χ₋₃, 1) = Ω(E₉₉)`**, the case `m₁₁(−3)² = 4`;
* `continuation_one_eq_minimalRealPeriod`: **every continuation of `L(E₉₉, s)` to an open set
  containing `1` takes the value `Ω(E₉₉)` at `s = 1`** (`aₙ(E₉₉) = χ₋₃(n) aₙ(f)`,
  `Twist99.hcoeff_curve99`, and the identity theorem, `RankZero.continuation_eq_L`).

With `#E₉₉(ℚ)_tors = ∏ c_p = 1` this is the exact form `L(E₉₉, 1)/Ω(E₉₉) = 1 = #Ш_an` of the
Birch–Swinnerton-Dyer quotient.

Classical sources: Gross, *Heights and the special values of L-series* (1987), Prop. 11.2 and
Cor. 11.6, for the formula at the corner; Birch, *Elliptic curves over ℚ: a progress report* (1971),
and Manin, *Parabolic points and zeta functions of modular curves* (1972), for the twisted modular
symbol form. Numerically `L(E₉₉, 1) = Ω(E₉₉) = 1.68449…`
(`scripts/numerics/corners/bsd99/bsd99_invariants.py`); the numbers are not used.

## Relation to STRUCTURES 1.251

Conjecture 1.251 (`GrossZagier.SiegelMetaplecticTateEquivalenceConjecture`) asks for the
Birch–Swinnerton-Dyer quotient of every curve to be read off a Siegel–metaplectic datum. The
identity `L(E₉₉, 1)/Ω(E₉₉) = m₁₁(−3)²/4` is the rank-zero content of that reading for `E₉₉`: the
amplitude `m₁₁(−3)` is the corner coefficient of the Böcherer package of `11a1`
(`yoshidaCoeff11_principalMat`). A `SiegelMetaplecticBSDDatum E₉₉` itself would need `f ⊗ χ₋₃` as a
form on `Γ₀(99)` and a Böcherer package at level 99; neither is constructed here.
-/

open Complex WeierstrassCurve
open scoped Real

namespace TauTrack.Corners.BSD99

open TauTrack.Manin (x)
open TauTrack.GrossZagier (grossM11)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.Corners.Twists TauTrack.Corners.Twists.Twist99 TauTrack.Corners.Twists.WeakBSD99

/-- **The corner amplitude at `ρ`**: `m₁₁(−3) = −2`. -/
theorem cornerAmplitude_rho : grossM11 (-3) = -2 :=
  TauTrack.GrossZagier.GrossDefiniteFormula.grossM11_neg_three

/-- **Birch–Manin at the corner `ρ`**: `√3 · L(f₁₁ ⊗ χ₋₃, 1) = π · Re w · m₁₁(−3)²`. -/
theorem sqrt_three_mul_L_twist_neg_three :
    (Real.sqrt 3 : ℂ) * ModularForm.L two_pos
        (twistChiD 11 TauTrack.GrossPrime.isFundamentalDiscr_neg_three TauTrack.eta11Form) 1 =
      π * ((x 3).re : ℂ) * (grossM11 (-3) : ℂ) ^ 2 := by
  have h := TauTrack.Linkups.GrossPeriods.sqrt_mul_L_twist_eta11 (D := -3) (by norm_num)
    TauTrack.GrossPrime.isFundamentalDiscr_neg_three
    (TauTrack.GrossZagier.GrossDefiniteFormula.chiD_11_neg_three _)
  have h3 : (((-3 : ℤ).natAbs : ℕ) : ℝ) = 3 := by norm_num
  rwa [h3] at h

theorem sqrt_three_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem sqrt_three_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- **The Birch–Swinnerton-Dyer quotient of `E₉₉` is the squared corner amplitude over 4**:
`L(f₁₁ ⊗ χ₋₃, 1) / Ω(E₉₉) = m₁₁(−3)² / 4`. -/
theorem bsdQuotient_eq_cornerAmplitude_sq :
    ModularForm.L two_pos
        (twistChiD 11 TauTrack.GrossPrime.isFundamentalDiscr_neg_three TauTrack.eta11Form) 1 /
        (E99.minimalRealPeriod : ℂ) =
      (grossM11 (-3) : ℂ) ^ 2 / 4 := by
  have hΩ : (E99.minimalRealPeriod : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (minimalRealPeriod_E99 ▸ omega99_pos).ne'
  rw [div_eq_iff hΩ, minimalRealPeriod_E99, omega99]
  apply mul_left_cancel₀ sqrt_three_ne_zero
  push_cast
  linear_combination sqrt_three_mul_L_twist_neg_three +
    (-((grossM11 (-3) : ℂ) ^ 2 * π * ((x 3).re : ℂ) / 3)) * sqrt_three_sq

/-- **`L(f₁₁ ⊗ χ₋₃, 1) = Ω(E₉₉) = 4π Re w/√3`.** -/
theorem L_twist_neg_three_one :
    ModularForm.L two_pos
        (twistChiD 11 TauTrack.GrossPrime.isFundamentalDiscr_neg_three TauTrack.eta11Form) 1 =
      (E99.minimalRealPeriod : ℂ) := by
  have h := bsdQuotient_eq_cornerAmplitude_sq
  have hΩ : (E99.minimalRealPeriod : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (minimalRealPeriod_E99 ▸ omega99_pos).ne'
  rw [cornerAmplitude_rho, div_eq_iff hΩ] at h
  rw [h]
  push_cast
  ring

/-- The twisted form of the rank-zero data `analytic99` has `L(F, 1) = Ω(E₉₉)`. -/
theorem L_F_analytic99 :
    ModularForm.L two_pos analytic99.F 1 = (E99.minimalRealPeriod : ℂ) :=
  L_twist_neg_three_one

/-- **`L(E₉₉, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ_E99 :
    ∃ G, LSeries.IsContinuationOn ((↑) ∘ E99.LFunction) G Set.univ :=
  analytic99.exists_isContinuationOn_univ

/-- **`L(E₉₉, 1) = Ω(E₉₉)`**: every continuation of `L(E₉₉, s)` to an open set containing `1`
takes the value `Ω(E₉₉)` at `s = 1`. -/
theorem continuation_one_eq_minimalRealPeriod {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ E99.LFunction) G U) (h₁ : (1 : ℂ) ∈ U) :
    G 1 = (E99.minimalRealPeriod : ℂ) := by
  rw [analytic99.continuation_eq_L hG h₁]
  exact L_F_analytic99

end TauTrack.Corners.BSD99
