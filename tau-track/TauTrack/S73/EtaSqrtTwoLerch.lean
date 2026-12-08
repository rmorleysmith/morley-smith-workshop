import TauTrack.S73.EtaSqrtTwoClassMean
import TauTrack.Zeros.LerchStirling
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.NumberTheory.LSeries.HurwitzZeta.Values
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# `η(√−2)` the second way, on its own: Lerch, the functional equation and the class mean

`EtaSqrtTwo.lean` evaluates `η(√−2)` by theta functions, `K(√2 − 1)` and the AGM.
`EtaSqrtTwoClassMean.lean` instantiates Tau Ceti's class-mean Chowla–Selberg formula at `D = 8`
and used the theta value to read off `L′(1, χ₋₈)/L(1, χ₋₈)`. This file runs the second way
without the first: the value of `L′/L(1, χ₋₈)` comes from the Hurwitz zeta function, and the
class mean then gives `η(√−2)`.

* `logDeriv_LFunction_one_add_zero`: for a primitive odd character `χ` mod `N` with `χ⁻¹ = χ`,
  **`L′/L(1, χ) + L′/L(0, χ) = γ + log(2π/N)`**, from Mathlib's functional equation
  `Λ(1 − s) = ε N^{s − 1/2} Λ(s)` (the root number `ε` drops out of logarithmic derivatives) and
  `Γℝ′/Γℝ` at `1` and `2` (Tau Ceti's `logDeriv_Gammaℝ`, `ψ(1/2) = −γ − 2 log 2`, `ψ(1) = −γ`).
* `LFunction_eq_hz`, `LFunction_zero`, `hasDerivAt_LFunction_zero`: at level `8`, Mathlib's
  `L(s, χ₋₈) = 8^{−s}(ζ(s, 1/8) + ζ(s, 3/8) − ζ(s, 5/8) − ζ(s, 7/8))`, so **`L(0, χ₋₈) = 1`**
  (Tau Ceti's `ζ(0, a) = 1/2 − a`) and **`L′(0, χ₋₈) = −log 8 + S`** with
  `S = log Γ(1/8) + log Γ(3/8) − log Γ(5/8) − log Γ(7/8)`, by Lerch's formula
  `∂ₛζ(0, a) = log Γ(a) − ½ log 2π`, proved in `Zeros/LerchStirling.lean` from Tau Ceti's
  Stirling remainder.
* `logDeriv_LFunction_one_eq`: hence **`L′/L(1, χ₋₈) = γ + log 2π − S`** for `χ_K`, `K = ℚ(√−2)`.
* `Q2`, `θ2`, `minpoly_θ2`, `adjoin_θ2`: Tau Ceti's model `QuadraticAlgebra ℚ (−2) 0` of `ℚ(√−2)`
  meets the hypotheses of `EtaSqrtTwoClassMean`, so the class mean holds unconditionally.
* `logPeriod_ω_eq`, `norm_eta_ω_pow_four`: `log(4π√2 |η(√−2)|⁴) = S − log √8`, so
  `|η(√−2)|⁴ = (Γ(1/8) Γ(3/8))²/(32√2 π³)` (reflection: `Γ(1/8)Γ(3/8)Γ(5/8)Γ(7/8) = 2√2 π²`).
* `eta_I_mul`: `η(iy)` is a positive real for `y > 0`, from the product.
* `eta_ω_eq_classMean`: **`η(√−2) = (Γ(1/8) Γ(3/8))^{1/2}/(2^{11/8} π^{3/4})`**, the value of
  `EtaSqrtTwo.eta_ω_eq`, now by a second proof.

The dependency closure of `eta_ω_eq_classMean` contains no constant of `EtaSqrtTwo`, `ThetaAGM`
or `BolzaThetaRatio` and nothing about `K(k)`. Its other theta-named constants are Mathlib's
construction of the odd Hurwitz zeta function as a Mellin transform of Jacobi's theta kernel,
the big-Θ lemmas of asymptotics, and `BolzaThetaNull.ω_im_pos` (`Im √−2 > 0`, by positivity)
(checked on 6 Dec 2026 and again on 8 Dec 2026, after Lerch's formula moved to
`Zeros/LerchStirling.lean`, by walking the closure). So the two evaluations share no step.

Classical: Lerch (1897) for `L′/L(1, χ) = γ + log 2π − (w/2h) Σ χ(a) log Γ(a/|D|)`; Chowla and
Selberg (1949, 1967) for the period of a CM elliptic curve as a product of Gamma values; the
functional equation is Dirichlet's and Hurwitz's.
-/

open Complex
open scoped Real

namespace TauTrack.S73.EtaSqrtTwoLerch

section FunctionalEquation

/-- `Γℝ′/Γℝ(1) = ψ(1/2)/2 − (log π)/2 = −log 2 − γ/2 − (log π)/2`. -/
theorem logDeriv_Gammaℝ_one :
    logDeriv Gammaℝ 1 = -((Real.log 2 : ℝ) : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2 -
      ((Real.log π : ℝ) : ℂ) / 2 := by
  have hs : ∀ n : ℕ, (1 : ℂ) ≠ -(2 * n) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [logDeriv_Gammaℝ hs, digamma_one_half, h2]
  ring

/-- `Γℝ′/Γℝ(2) = ψ(1)/2 − (log π)/2 = −γ/2 − (log π)/2`. -/
theorem logDeriv_Gammaℝ_two :
    logDeriv Gammaℝ 2 = -(Real.eulerMascheroniConstant : ℂ) / 2 -
      ((Real.log π : ℝ) : ℂ) / 2 := by
  have hs : ∀ n : ℕ, (2 : ℂ) ≠ -(2 * n) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [logDeriv_Gammaℝ hs, show (2 : ℂ) / 2 = 1 by norm_num, digamma_one]

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

omit [NeZero N] in
/-- An odd character is not the trivial character. -/
theorem ne_one_of_odd (hodd : χ.Odd) : χ ≠ 1 := by
  rintro rfl
  have h : (1 : DirichletCharacter ℂ N) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  rw [DirichletCharacter.Odd] at hodd
  rw [hodd] at h
  norm_num at h

/-- **The functional equation from `s = 0` to `s = 1`, in logarithmic derivatives.** For a
primitive odd character `χ` mod `N` with `χ⁻¹ = χ` and `L(0, χ) ≠ 0`,
`L′/L(1, χ) + L′/L(0, χ) = γ + log(2π/N)`. The root number drops out: it is a constant factor of
`Λ(1 − s) = ε N^{s − 1/2} Λ(s)`, so it leaves the logarithmic derivative alone. -/
theorem logDeriv_LFunction_one_add_zero (hprim : χ.IsPrimitive) (hodd : χ.Odd)
    (hquad : χ⁻¹ = χ) (hL0 : χ.LFunction 0 ≠ 0) :
    logDeriv χ.LFunction 1 + logDeriv χ.LFunction 0 =
      ((Real.eulerMascheroniConstant + Real.log (2 * π / N) : ℝ) : ℂ) := by
  have hne : χ ≠ 1 := ne_one_of_odd hodd
  have hN1 : N ≠ 1 := mt hprim.eq_one_iff.mpr hne
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set Λ := χ.completedLFunction with hΛdef
  set G := χ.gammaFactor with hGdef
  have hΛd : Differentiable ℂ Λ := DirichletCharacter.differentiable_completedLFunction hne
  have hG : ∀ s, G s = Gammaℝ (s + 1) := fun s => hodd.gammaFactor_def s
  have hGne : ∀ x : ℂ, 0 ≤ x.re → G x ≠ 0 := by
    intro x hx
    rw [hG]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGd : ∀ x : ℂ, 0 ≤ x.re → DifferentiableAt ℂ G x := by
    intro x hx
    have hfun : G = fun s => Gammaℝ (s + 1) := funext hG
    rw [hfun]
    have h1 : Gammaℝ (x + 1) ≠ 0 := by rw [← hG]; exact hGne x hx
    exact (differentiableAt_Gammaℝ h1).comp x (differentiableAt_id.add_const 1)
  have hLfun : χ.LFunction = Λ / G := funext fun s => by
    rw [Pi.div_apply]
    exact DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inr hN1)
  have hΛ0 : Λ 0 ≠ 0 := by
    intro h; apply hL0; rw [hLfun, Pi.div_apply, h, zero_div]
  have hΛ1 : Λ 1 ≠ 0 := by
    intro h; apply DirichletCharacter.LFunction_apply_one_ne_zero hne
    rw [hLfun, Pi.div_apply, h, zero_div]
  have hl0 : logDeriv χ.LFunction 0 = logDeriv Λ 0 - logDeriv Gammaℝ 1 := by
    rw [hLfun, logDeriv_div 0 hΛ0 (hGne 0 (by simp)) (hΛd 0) (hGd 0 (by simp)), hGdef,
      hodd.logDeriv_gammaFactor, zero_add]
  have hl1 : logDeriv χ.LFunction 1 = logDeriv Λ 1 - logDeriv Gammaℝ 2 := by
    rw [hLfun, logDeriv_div 1 hΛ1 (hGne 1 (by simp)) (hΛd 1) (hGd 1 (by simp)), hGdef,
      hodd.logDeriv_gammaFactor, one_add_one_eq_two]
  -- the functional equation `Λ(1 − s) = N^{s − 1/2} ε Λ(s)`
  have hfe : ∀ s, Λ (1 - s) = (N : ℂ) ^ (s - 1 / 2) * χ.rootNumber * Λ s := by
    intro s
    have h := hprim.completedLFunction_one_sub s
    rwa [hquad] at h
  have hd1 : HasDerivAt (fun s => Λ (1 - s)) (-deriv Λ 1) 0 := by
    have h := (hΛd (1 - 0)).hasDerivAt.comp_const_sub 1 0
    rwa [sub_zero] at h
  have hd2 : HasDerivAt (fun s => (N : ℂ) ^ (s - 1 / 2) * χ.rootNumber * Λ s)
      ((N : ℂ) ^ ((0 : ℂ) - 1 / 2) * Complex.log N * 1 * χ.rootNumber * Λ 0 +
        (N : ℂ) ^ ((0 : ℂ) - 1 / 2) * χ.rootNumber * deriv Λ 0) 0 := by
    have hc := ((hasDerivAt_id (0 : ℂ)).sub_const (1 / 2)).const_cpow (c := (N : ℂ)) (.inl hN0)
    exact (hc.mul_const χ.rootNumber).mul (hΛd 0).hasDerivAt
  rw [show (fun s => Λ (1 - s)) = fun s => (N : ℂ) ^ (s - 1 / 2) * χ.rootNumber * Λ s from
    funext hfe] at hd1
  have hu := hd1.unique hd2
  have hv := hfe 0
  rw [sub_zero] at hv
  set k := (N : ℂ) ^ ((0 : ℂ) - 1 / 2) * χ.rootNumber with hk
  have hk0 : k ≠ 0 := by
    intro h; apply hΛ1; rw [hv, h, zero_mul]
  rw [hl0, hl1, logDeriv_Gammaℝ_one, logDeriv_Gammaℝ_two, logDeriv_apply, logDeriv_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [Real.log_div (x := 2 * π) (by positivity) hNpos.ne',
    Real.log_mul (x := 2) (by norm_num) Real.pi_ne_zero]
  have hrel : deriv Λ 1 / Λ 1 = -((Real.log N : ℝ) : ℂ) - deriv Λ 0 / Λ 0 := by
    rw [Complex.natCast_log] at *
    rw [hv]
    field_simp
    linear_combination -hu
  rw [hrel]
  push_cast
  ring

end FunctionalEquation

section LevelEight

/-- A sum over `ZMod 8`, written out. -/
theorem sum_zmod_eight {M : Type*} [AddCommMonoid M] (f : ZMod 8 → M) :
    ∑ j : ZMod 8, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 :=
  Fin.sum_univ_eight f

/-- The Hurwitz zeta function `ζ(s, a)` as a function of `s`. -/
noncomputable abbrev hz (a : ℝ) : ℂ → ℂ := HurwitzZeta.hurwitzZeta (a : UnitAddCircle)

/-- **Lerch's sum at `D = 8`**: `log Γ(1/8) + log Γ(3/8) − log Γ(5/8) − log Γ(7/8)`. -/
noncomputable def lerchSum : ℝ :=
  Real.log (Real.Gamma (1 / 8)) + Real.log (Real.Gamma (3 / 8)) -
    Real.log (Real.Gamma (5 / 8)) - Real.log (Real.Gamma (7 / 8))

theorem toAddCircle_eight (n : ℕ) :
    ZMod.toAddCircle ((n : ℕ) : ZMod 8) = ((n / 8 : ℝ) : UnitAddCircle) := by
  simpa using ZMod.toAddCircle_natCast (N := 8) n

variable (χ : DirichletCharacter ℂ 8)

/-- **`L(s, χ)` for a character mod `8` with values `+1, +1, −1, −1` at `1, 3, 5, 7`, as a Hurwitz
sum**: `L(s, χ) = 8^{−s} (ζ(s, 1/8) + ζ(s, 3/8) − ζ(s, 5/8) − ζ(s, 7/8))` (Mathlib's definition
of `L(s, χ)` for every `s`). -/
theorem LFunction_eq_hz (h1 : χ 1 = 1) (h3 : χ 3 = 1) (h5 : χ 5 = -1) (h7 : χ 7 = -1) :
    χ.LFunction = fun s =>
      (8 : ℂ) ^ (-s) * (hz (1 / 8) s + hz (3 / 8) s - hz (5 / 8) s - hz (7 / 8) s) := by
  have hnu : ∀ n : ℕ, ¬ Nat.Coprime n 8 → χ (n : ZMod 8) = 0 := fun n hn =>
    MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
  have h0 : χ 0 = 0 := by simpa using hnu 0 (by decide)
  have h2 : χ 2 = 0 := by simpa using hnu 2 (by decide)
  have h4 : χ 4 = 0 := by simpa using hnu 4 (by decide)
  have h6 : χ 6 = 0 := by simpa using hnu 6 (by decide)
  have t1 : ZMod.toAddCircle (1 : ZMod 8) = ((1 / 8 : ℝ) : UnitAddCircle) := by
    simpa using toAddCircle_eight 1
  have t3 : ZMod.toAddCircle (3 : ZMod 8) = ((3 / 8 : ℝ) : UnitAddCircle) := by
    simpa using toAddCircle_eight 3
  have t5 : ZMod.toAddCircle (5 : ZMod 8) = ((5 / 8 : ℝ) : UnitAddCircle) := by
    simpa using toAddCircle_eight 5
  have t7 : ZMod.toAddCircle (7 : ZMod 8) = ((7 / 8 : ℝ) : UnitAddCircle) := by
    simpa using toAddCircle_eight 7
  funext s
  rw [DirichletCharacter.LFunction, ZMod.LFunction, sum_zmod_eight, h0, h1, h2, h3, h4, h5, h6,
    h7, t1, t3, t5, t7]
  simp only [hz, Nat.cast_ofNat]
  ring

/-- The Hurwitz values at `s = 0` that occur: `ζ(0, a) = 1/2 − a`. -/
theorem hz_zero {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) : hz a 0 = 1 / 2 - a :=
  HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioc ha

/-- **`L(0, χ₋₈) = 1`**: `(3 + 1 + 1 + 3)/8`. -/
theorem LFunction_zero (h1 : χ 1 = 1) (h3 : χ 3 = 1) (h5 : χ 5 = -1) (h7 : χ 7 = -1) :
    χ.LFunction 0 = 1 := by
  rw [LFunction_eq_hz χ h1 h3 h5 h7]
  simp only [neg_zero, cpow_zero, one_mul]
  rw [hz_zero ⟨by norm_num, by norm_num⟩, hz_zero ⟨by norm_num, by norm_num⟩,
    hz_zero ⟨by norm_num, by norm_num⟩, hz_zero ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

/-- **`L′(0, χ₋₈) = −log 8 + Σ χ₋₈(a) log Γ(a/8)`**, by Lerch's formula
`∂ₛζ(0, a) = log Γ(a) − ½ log 2π` (the `½ log 2π` cancel, since `Σ χ(a) = 0`) and the derivative
`−log 8` of `8^{−s}` at `0`, times `L(0) = 1`. -/
theorem hasDerivAt_LFunction_zero (h1 : χ 1 = 1) (h3 : χ 3 = 1) (h5 : χ 5 = -1)
    (h7 : χ 7 = -1) :
    HasDerivAt χ.LFunction (-((Real.log 8 : ℝ) : ℂ) + (lerchSum : ℂ)) 0 := by
  have hd : ∀ a : ℝ, a ∈ Set.Ioc (0 : ℝ) 1 →
      HasDerivAt (hz a) (((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ)) 0 := by
    intro a ha
    have h := (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle)
      (zero_ne_one (α := ℂ))).hasDerivAt
    rwa [TauTrack.Zeros.LerchStirling.deriv_hurwitzZeta_zero ha] at h
  have m1 : (1 / 8 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m3 : (3 / 8 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m5 : (5 / 8 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m7 : (7 / 8 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hS := (((hd _ m1).add (hd _ m3)).sub (hd _ m5)).sub (hd _ m7)
  have hc := (hasDerivAt_id' (0 : ℂ)).neg.const_cpow (c := (8 : ℂ)) (.inl (by norm_num))
  have hP := hc.mul hS
  rw [LFunction_eq_hz χ h1 h3 h5 h7]
  convert hP using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_zero, cpow_zero, one_mul]
  rw [hz_zero m1, hz_zero m3, hz_zero m5, hz_zero m7]
  have h8 : Complex.log 8 = ((Real.log 8 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [h8, lerchSum]
  push_cast
  ring

/-- `L′/L(0, χ₋₈) = −log 8 + Σ χ₋₈(a) log Γ(a/8)`. -/
theorem logDeriv_LFunction_zero (h1 : χ 1 = 1) (h3 : χ 3 = 1) (h5 : χ 5 = -1)
    (h7 : χ 7 = -1) :
    logDeriv χ.LFunction 0 = -((Real.log 8 : ℝ) : ℂ) + (lerchSum : ℂ) := by
  rw [logDeriv_apply, (hasDerivAt_LFunction_zero χ h1 h3 h5 h7).deriv,
    LFunction_zero χ h1 h3 h5 h7, div_one]

end LevelEight

section ClassMean

open Polynomial NumberField
open scoped NumberField ModularForm
open TauTrack.S73.EtaSqrtTwoClassMean

/-- Transport from level `N = 8` to the level `|d_K|` of `χ_K`: `L(0) = 1` and the value of
`L′/L(0)`. -/
theorem LFunction_zero_of_eq_eight {N : ℕ} [NeZero N] (hN : N = 8) (χ : DirichletCharacter ℂ N)
    (h1 : χ ((1 : ℕ) : ZMod N) = 1) (h3 : χ ((3 : ℕ) : ZMod N) = 1)
    (h5 : χ ((5 : ℕ) : ZMod N) = -1) (h7 : χ ((7 : ℕ) : ZMod N) = -1) :
    χ.LFunction 0 = 1 ∧
      logDeriv χ.LFunction 0 = -((Real.log 8 : ℝ) : ℂ) + (lerchSum : ℂ) := by
  subst hN
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h5 h7
  exact ⟨LFunction_zero χ h1 h3 h5 h7, logDeriv_LFunction_zero χ h1 h3 h5 h7⟩

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

theorem χK_isPrimitive (hK : Module.finrank ℚ K = 2) : (χK hK).IsPrimitive :=
  TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast (R := ℂ) _

theorem χK_inv (hK : Module.finrank ℚ K = 2) : (χK hK)⁻¹ = χK hK :=
  (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) _).inv

/-- `χ₋₈` is odd: `χ_K(−1) = sign(d_K) = −1`. -/
theorem χK_odd (hmin : minpoly ℤ θ = X ^ 2 + 2) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (χK (finrank_eq_two hmin hgen)).Odd := by
  rw [DirichletCharacter.Odd, MulChar.ringHomComp_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one, discr_eq_neg_eight hmin hgen]
  simp

/-- **Lerch's formula at `D = 8` from the Hurwitz side**:
`L′(1, χ₋₈)/L(1, χ₋₈) = γ + log 2π − Σ χ₋₈(a) log Γ(a/8)`, by Lerch's
`∂ₛζ(0, a) = log Γ(a) − ½ log 2π` at `s = 0` and the functional equation from `0` to `1`. No
value of `η` enters. -/
theorem logDeriv_LFunction_one_eq (hmin : minpoly ℤ θ = X ^ 2 + 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    deriv (χK (finrank_eq_two hmin hgen)).LFunction 1 /
        (χK (finrank_eq_two hmin hgen)).LFunction 1 =
      ((Real.eulerMascheroniConstant + Real.log (2 * π) - lerchSum : ℝ) : ℂ) := by
  have hK := finrank_eq_two hmin hgen
  obtain ⟨h1, h3, h5, h7⟩ := χK_values hmin hgen
  have hN : (discr K).natAbs = 8 := by rw [discr_eq_neg_eight hmin hgen]; rfl
  obtain ⟨hL0, hl0⟩ := LFunction_zero_of_eq_eight hN _ h1 h3 h5 h7
  have hfe := logDeriv_LFunction_one_add_zero (χK_isPrimitive hK) (χK_odd hmin hgen)
    (χK_inv hK) (by rw [hL0]; exact one_ne_zero)
  have hd : (((discr K).natAbs : ℕ) : ℝ) = 8 := by rw [hN]; rfl
  rw [hl0, hd] at hfe
  rw [← logDeriv_apply, eq_sub_of_add_eq hfe,
    Real.log_div (x := 2 * π) (by positivity) (by norm_num)]
  push_cast
  ring

/-! ### The field `ℚ(√−2)` -/

instance factNotIsSquareNegTwo : Fact (¬ IsSquare (-2 : ℤ)) :=
  ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- Tau Ceti's model `ℚ(√−2) = ℚ[ω]/(ω² + 2)`. -/
abbrev Q2 : Type := QuadraticAlgebra ℚ ((-2 : ℤ) : ℚ) 0

/-- The generator `√−2` of `ℚ(√−2)`, as an algebraic integer. -/
noncomputable abbrev θ2 : 𝓞 Q2 :=
  integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -2))

theorem minpoly_θ2 : minpoly ℤ θ2 = X ^ 2 + 2 := by
  rw [QuadraticAlgebra.minpoly_integralSqrt_omega]
  simp [sub_eq_add_neg]

theorem adjoin_θ2 : Algebra.adjoin ℚ {((θ2 : 𝓞 Q2) : Q2)} = ⊤ :=
  QuadraticAlgebra.adjoin_integralSqrt_omega

/-- **The class mean at `D = 8` with the Hurwitz side**: `log(4π√2 |η(√−2)|⁴) = S − log √8`, where
`S = log Γ(1/8) + log Γ(3/8) − log Γ(5/8) − log Γ(7/8)`. -/
theorem logPeriod_ω_eq : ωH.logPeriod = lerchSum - Real.log √8 := by
  let σ : Q2 →+* ℂ := (IsAlgClosed.lift : Q2 →ₐ[ℚ] ℂ).toRingHom
  have h := classMean_eight minpoly_θ2 adjoin_θ2 σ
  rw [logDeriv_LFunction_one_eq minpoly_θ2 adjoin_θ2] at h
  have h' : ωH.logPeriod = Real.eulerMascheroniConstant + Real.log (2 * π / √8) -
      (Real.eulerMascheroniConstant + Real.log (2 * π) - lerchSum) := by
    exact_mod_cast h
  rw [h', Real.log_div (by positivity) (by positivity)]
  ring

/-- **`|η(√−2)|⁴ = (Γ(1/8) Γ(3/8))²/(32√2 π³)` without theta**: from `logPeriod_ω_eq`, the
reflection formula `Γ(1/8)Γ(3/8)Γ(5/8)Γ(7/8) = 2√2 π²` and `√8 = 2√2`. -/
theorem norm_eta_ω_pow_four :
    ‖η BolzaPeriod.ω‖ ^ 4 =
      (Real.Gamma (1 / 8) * Real.Gamma (3 / 8)) ^ 2 / (32 * √2 * π ^ 3) := by
  have h := logPeriod_ω_eq
  rw [UpperHalfPlane.logPeriod_def] at h
  have him : ωH.im = √2 := BolzaPeriod.ω_im
  have hc : (ωH : ℂ) = BolzaPeriod.ω := rfl
  rw [him, hc] at h
  set n := ‖η BolzaPeriod.ω‖ ^ 4 with hn
  have hη : η BolzaPeriod.ω ≠ 0 :=
    ModularForm.eta_ne_zero (z := BolzaPeriod.ω) BolzaThetaNull.ω_im_pos
  have hn0 : 0 < n := by positivity
  set a := Real.Gamma (1 / 8)
  set b := Real.Gamma (3 / 8)
  set c := Real.Gamma (5 / 8)
  set e := Real.Gamma (7 / 8)
  have ha : 0 < a := Real.Gamma_pos_of_pos (by norm_num)
  have hb : 0 < b := Real.Gamma_pos_of_pos (by norm_num)
  have hc' : 0 < c := Real.Gamma_pos_of_pos (by norm_num)
  have he : 0 < e := Real.Gamma_pos_of_pos (by norm_num)
  have hp : a * b * (c * e) = 2 * √2 * π ^ 2 := gamma_eighths_prod
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hX : 0 < 4 * π * √2 * n := by positivity
  -- exponentiate: `4π√2 n = (a b/(c e))/√8`
  have hE := congrArg Real.exp h
  rw [Real.exp_log hX, lerchSum, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_add,
    Real.exp_log ha, Real.exp_log hb, Real.exp_log hc', Real.exp_log he,
    Real.exp_log (by positivity), h8] at hE
  have hE' : 4 * π * √2 * n * (2 * √2) * (c * e) = a * b := by
    rw [hE]; field_simp
  rw [eq_div_iff (by positivity)]
  linear_combination (a * b) * hE' - (8 * n * π * √2 ^ 2) * hp - (16 * n * √2 * π ^ 3) * h22

/-- **`η(iy)` is a positive real number** for `y > 0`: the factor `e^{−πy/12}` and every factor
`1 − e^{−2πny}` of the product are positive reals, and the product is a limit of its partial
products, which lie in the closed set `[0, ∞) ⊂ ℂ`; it is not `0`. -/
theorem eta_I_mul {y : ℝ} (hy : 0 < y) :
    (η (I * y)).im = 0 ∧ 0 < (η (I * y)).re := by
  set S : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re} with hSdef
  have hSc : IsClosed S :=
    (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)
  have hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
    rintro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩
    refine ⟨by simp [mul_im, hu1, hv1], ?_⟩
    simp only [mul_re, hu1, hv1, mul_zero, sub_zero]
    exact mul_nonneg hu2 hv2
  have hreal : ∀ t : ℝ, ((t : ℝ) : ℂ) ∈ S ↔ 0 ≤ t := fun t => by simp [hSdef]
  have hterm : ∀ k : ℕ, 1 - ModularForm.eta_q k (I * y) ∈ S := by
    intro k
    rw [ModularForm.eta_q_eq_cexp]
    have harg : 2 * π * I * (k + 1) * (I * y) = ((-(2 * π * (k + 1) * y) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [I_sq]
      ring
    rw [harg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, hreal, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ 2 * π * (k + 1) * y := by positivity
      linarith)
  have hprod : ∏' k, (1 - ModularForm.eta_q k (I * y)) ∈ S := by
    by_cases hm : Multipliable fun k => 1 - ModularForm.eta_q k (I * y)
    · refine hSc.mem_of_tendsto hm.hasProd (Filter.Eventually.of_forall fun t => ?_)
      exact Finset.prod_induction _ (· ∈ S) (fun u v hu hv => hmul u hu v hv)
        ((hreal 1).mpr zero_le_one)
        (fun k _ => hterm k)
    · rw [tprod_eq_one_of_not_multipliable hm]
      exact (hreal 1).mpr zero_le_one
  have hq : Function.Periodic.qParam 24 (I * y) ∈ S := by
    rw [Function.Periodic.qParam]
    have harg : 2 * π * I * (I * y) / ((24 : ℝ) : ℂ) = ((-(π * y / 12)) : ℝ) := by
      push_cast
      ring_nf
      rw [I_sq]
      ring
    rw [harg, ← ofReal_exp, hreal]
    exact (Real.exp_pos _).le
  have hη : η (I * y) ∈ S := hmul _ hq _ hprod
  have hne : η (I * y) ≠ 0 := ModularForm.eta_ne_zero (by simpa using hy)
  refine ⟨hη.1, lt_of_le_of_ne hη.2 fun h => hne (Complex.ext h.symm hη.1)⟩

/-- **`η(√−2) = (Γ(1/8) Γ(3/8))^{1/2}/(2^{11/8} π^{3/4})`, the second way**: from Tau Ceti's
class-mean Chowla–Selberg formula at `D = 8`, Lerch's formula and the functional equation of
`L(s, χ₋₈)`, with the positivity of `η` on the imaginary axis. None of the theta evaluations of
`EtaSqrtTwo.lean` enters; the value agrees with `EtaSqrtTwo.eta_ω_eq` (theta, `K(√2 − 1)` and the
AGM). -/
theorem eta_ω_eq_classMean :
    η BolzaPeriod.ω = ((Real.sqrt (Real.Gamma (1 / 8) * Real.Gamma (3 / 8)) /
      ((2 : ℝ) ^ (11 / 8 : ℝ) * π ^ (3 / 4 : ℝ)) : ℝ) : ℂ) := by
  have hω : BolzaPeriod.ω = I * ((√2 : ℝ) : ℂ) := by
    rw [BolzaPeriod.ω, mul_comm]
  obtain ⟨him, hre⟩ := eta_I_mul (y := √2) (by positivity)
  rw [← hω] at him hre
  have hreal : η BolzaPeriod.ω = (((η BolzaPeriod.ω).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  have hnorm : ‖η BolzaPeriod.ω‖ = (η BolzaPeriod.ω).re := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]
    simp
  rw [hreal]
  congr 1
  set G := Real.Gamma (1 / 8) * Real.Gamma (3 / 8) with hG
  have hG0 : 0 < G := mul_pos (Real.Gamma_pos_of_pos (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num))
  have hx4 : ((η BolzaPeriod.ω).re) ^ 4 = G ^ 2 / (32 * Real.sqrt 2 * π ^ 3) := by
    rw [← hnorm]; exact norm_eta_ω_pow_four
  have hy0 : 0 ≤ Real.sqrt G / ((2 : ℝ) ^ (11 / 8 : ℝ) * π ^ (3 / 4 : ℝ)) := by positivity
  rw [← pow_left_inj₀ hre.le hy0 (n := 4) (by norm_num), hx4]
  have hsq : Real.sqrt G ^ 4 = G ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hG0.le]
  have h2 : ((2 : ℝ) ^ (11 / 8 : ℝ)) ^ 4 = 32 * Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (11 / 8 : ℝ) * ((4 : ℕ) : ℝ) = 5 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      ← Real.sqrt_eq_rpow]
    norm_num
  have hπ : (π ^ (3 / 4 : ℝ)) ^ 4 = π ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [div_pow, hsq, mul_pow ((2 : ℝ) ^ (11 / 8 : ℝ)), h2, hπ]

end ClassMean

end TauTrack.S73.EtaSqrtTwoLerch
