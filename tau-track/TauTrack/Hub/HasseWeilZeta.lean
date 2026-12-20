module

public import TauTrack.Hub.ArithmeticZeta
public import TauTrack.S56.EulerCoeffBad
public import TauTrack.S56.Modularity32All
public import TauTrack.S56.BSD27Two
public import TauTrack.S56.BSD27Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Zeta
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Combinatorics.Configuration
import all Mathlib.Combinatorics.Enumerative.Bell
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.ZMod.Defs
import all Mathlib.FieldTheory.Finite.GaloisField
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.RingTheory.WittVector.Big.Basic
import all TauTrack.CauchyDirichlet.Bell
import all TauTrack.CauchyDirichlet.Witt
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GeneratedByY
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
import TauCeti.Data.Nat.Pow
import TauCeti.Data.ZMod.OrderOf
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.RingTheory.Multiplicity

/-!
# Hub: the Hasse–Weil zeta function of an elliptic curve over `ℚ`

An integral Weierstrass equation `E` is a scheme over `ℤ`: the projective cubic. Its fibre at `p`
is the reduction `E mod p`, singular when `p ∣ Δ`. Its local zeta at a prime of good reduction is
`(1 − a_pT + pT²)/((1 − T)(1 − pT))`, so as a Witt vector (`Hub/ArithmeticZeta.lean`)

`x_p = [1] + [p] − y_p`, with `E(y_p) = 1 − a_pX + ε_p pX²`

(`ε_p = 0` if `p ∣ Δ`, `1` otherwise; `a_p` the trace of `E mod p`, TauCeti's `frobeniusTrace`).

* `hasseWeilZeta E := ζ_x`, and `bell_hasseWeilZeta_mul`: its Euler factor at `p` is
  `(1 − a_pX + ε_p pX²)/((1 − X)(1 − pX))`.
* `hasseWeilZeta_mul_modelL`: **`ζ(E, s) · L_E(s) = ζ(s) ζ(s − 1)`**, where `L_E` is the
  Euler product of the model's local polynomials; `LFunction_eq_modelL`: if `p¹² ∤ Δ` for every
  `p`, `L_E` is Mathlib's `L`-function of `E/ℚ` (at good primes by `EulerCoeffCurve.lean`, at bad
  ones by `EulerCoeffBad.lean`), so `hasseWeilZeta_mul_LFunction` is the classical identity
  `ζ(E, s) = ζ(s)ζ(s − 1)/L(E, s)`.
* `map_bell_hasseWeilZeta`: **at a prime of good reduction the Euler factor is TauCeti's
  `zetaFunction` of `E mod p`**, `exp(Σ #E(𝔽_{pⁿ}) Tⁿ/n)`; so
  `logDeriv_hasseWeilZeta`: `(ζ_E⁻¹ ⋆ D_{v_p} ζ_E)(pⁿ) = #E(𝔽_{pⁿ})` for every `n ≥ 1`.
* `logDeriv_hasseWeilZeta_one`: at **every** prime, good or bad,
  `(ζ_E⁻¹ ⋆ D_{v_p} ζ_E)(p) = #(E mod p)(𝔽_p)`, the singular point counted: the zeta function of
  the integral model sees its singular fibres.
* `hasseWeilZeta_curve32`, `hasseWeilZeta_curve27`: for `y² = x³ − x` and `y² + y = x³`,
  `ζ(E, s) · L(f, s) = ζ(s)ζ(s − 1)` with `f = η(4z)²η(8z)²`, `η(3z)²η(9z)²`, by the all-`n`
  modularity statements `modularity_32a` and `modularity_27a3`; `hasseWeilZeta_curve11a2` with
  Mathlib's `L(E, s)` for `11a2`.

At a bad prime the singular cubic `E mod p` over `𝔽_{pⁿ}` has `pⁿ + 1 − a_pⁿ` points (split
node `a_p = 1`, non-split `a_p = −1`, cusp `a_p = 0`), so `ζ_E` is the zeta function of the scheme
at every `p` and every `n`. Here only `n = 1` is proved at bad primes
(`logDeriv_hasseWeilZeta_one`); every `n` is `S75/BadFibre.lean`
(`logDeriv_hasseWeilZeta_pow`), from TauCeti's count of a singular cubic over a finite field
(`SingularPointCount.lean`) and the splitting of the node polynomial up the tower `𝔽_p ⊂ 𝔽_{pⁿ}`.

Classical: Hasse, Weil, Deuring (`ζ(E, s) = ζ(s)ζ(s − 1)/L(E, s)` and its CM instances), Serre
(the zeta function of a scheme of finite type over `ℤ`). S75, task T1
(`docs/ZETA-TATE-CONSOLIDATION.md`).
-/

@[expose] public section

open PowerSeries ArithmeticFunction TauCeti TauCeti.BigWitt TauTrack TauTrack.CauchyDirichlet
open scoped ArithmeticFunction.zeta

namespace TauTrack.Hub

variable (E : WeierstrassCurve ℤ)

/-! ### The model's local data -/

/-- The trace of Frobenius of `E mod p`, `p + 1 − #(E mod p)(𝔽_p)`, singular point included. -/
noncomputable def modelTrace (p : ℕ) : ℤ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    (E.map (Int.castRingHom (ZMod p))).frobeniusTrace
  else 0

theorem modelTrace_eq {p : ℕ} [hp : Fact p.Prime] :
    modelTrace E p = (E.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  simp only [modelTrace, hp.out, ↓reduceDIte]

/-- `ε_p · p`: `p` at a prime of good reduction, `0` at a bad one. -/
noncomputable def modelDet (p : ℕ) : ℤ := if (p : ℤ) ∣ E.Δ then 0 else p

/-- The local polynomial of the model, `1 − a_pX + ε_p pX²`. -/
noncomputable def modelPoly (p : ℕ) : ℤ⟦X⟧ := heckePoly (modelTrace E p) (modelDet E p)

theorem constantCoeff_modelPoly (p : ℕ) : constantCoeff (modelPoly E p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, modelPoly, coeff_heckePoly]
  simp

/-- **The local Witt vector of the model**: `[1] + [p] − y_p`, `E(y_p) = 1 − a_pX + ε_p pX²`. -/
noncomputable def modelWitt (p : ℕ) : BigWittVector ⊤ ℤ :=
  teichmuller 1 + teichmuller (p : ℤ) - S73.LambdaWitt.ofSeries (modelPoly E p)

/-- The family of local Witt vectors of the model, one for each prime. -/
noncomputable def modelWittFamily (q : Nat.Primes) : BigWittVector ⊤ ℤ := modelWitt E q

/-- **The Hasse–Weil zeta function** of the integral model `E`. -/
noncomputable def hasseWeilZeta : ArithmeticFunction ℤ := arithmeticZeta (modelWittFamily E)

/-- The Euler product of the model's local polynomials, `∏_p (1 − a_p p^{−s} + ε_p p^{1−2s})⁻¹`. -/
noncomputable def modelL : ArithmeticFunction ℤ :=
  arithmeticZeta fun q : Nat.Primes ↦ S73.LambdaWitt.ofSeries (modelPoly E q)

theorem wittSeries_ofSeries_modelPoly (p : ℕ) :
    wittSeries (S73.LambdaWitt.ofSeries (modelPoly E p)).coeff = modelPoly E p :=
  S73.LambdaWitt.wittSeries_ofSeries (constantCoeff_modelPoly E p)

theorem wittSeries_modelWitt_mul (p : ℕ) :
    wittSeries (modelWitt E p).coeff * modelPoly E p = (1 - X) * (1 - C (p : ℤ) * X) := by
  have hy := wittSeries_neg_mul (S73.LambdaWitt.ofSeries (modelPoly E p))
  rw [wittSeries_ofSeries_modelPoly] at hy
  rw [modelWitt, sub_eq_add_neg, wittSeries_add, wittSeries_add, wittSeries_teichmuller,
    wittSeries_teichmuller, mul_assoc, hy, map_one, one_mul, mul_one]

theorem bell_hasseWeilZeta_mul_witt {p : ℕ} (hp : p.Prime) :
    bell p (hasseWeilZeta E) * wittSeries (modelWitt E p).coeff = 1 :=
  bell_arithmeticZeta_mul (modelWittFamily E) hp

theorem bell_hasseWeilZeta {p : ℕ} (hp : p.Prime) :
    bell p (hasseWeilZeta E) = wittSeries (-modelWitt E p).coeff :=
  bell_arithmeticZeta (modelWittFamily E) hp

/-- **The Euler factor of `ζ(E, s)` at `p`**: `bell_p(ζ_E)·(1 − X)(1 − pX) = 1 − a_pX + ε_p pX²`. -/
theorem bell_hasseWeilZeta_mul {p : ℕ} (hp : p.Prime) :
    bell p (hasseWeilZeta E) * ((1 - X) * (1 - C (p : ℤ) * X)) = modelPoly E p := by
  rw [← wittSeries_modelWitt_mul E p, ← mul_assoc, bell_hasseWeilZeta_mul_witt E hp, one_mul]

/-- **`ζ(E, s) · L_E(s) = ζ(s) ζ(s − 1)`.** -/
theorem hasseWeilZeta_mul_modelL :
    hasseWeilZeta E * modelL E =
      ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) *
        ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
  rw [hasseWeilZeta, modelL, ← arithmeticZeta_add, ← arithmeticZeta_spec_int,
    ← arithmeticZeta_affine 1, ← arithmeticZeta_add]
  congr 1
  funext q
  simp only [Pi.add_apply, modelWittFamily, modelWitt, sub_add_cancel, pow_one]

/-! ### Mathlib's `L(E, s)` -/

/-- At every prime, if `p¹² ∤ Δ`, the Bell series of Mathlib's `L(E/ℚ, s)` inverts the model's
local polynomial. -/
theorem bell_LFunction_mul_modelPoly {p : ℕ} [hp : Fact p.Prime] (h12 : ¬ (p : ℤ) ^ 12 ∣ E.Δ) :
    bell p (E.baseChange ℚ).LFunction * modelPoly E p = 1 := by
  have hm := (E.baseChange ℚ).isMultiplicative_LFunction
  rw [modelPoly, modelTrace_eq, modelDet]
  by_cases hΔ : (p : ℤ) ∣ E.Δ
  · simp only [hΔ, ↓reduceIte]
    have h := WeierstrassCurve.LFunction_baseChange_prime_pow_of_dvd E p hΔ h12
    have hp1 : (E.baseChange ℚ).LFunction p =
        (E.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
      simpa using h 1
    have := bell_mul_heckePoly_of_isMultiplicative (p := p) (c := (0 : ℤ)) hm fun e ↦ by
      rw [h, h, h, hp1]; ring
    rwa [hp1] at this
  · simp only [hΔ, ↓reduceIte]
    have hp1 := WeierstrassCurve.LFunction_baseChange_prime E p hΔ
    have := bell_mul_heckePoly_of_isMultiplicative (p := p) (c := (p : ℤ)) hm fun e ↦ by
      rw [WeierstrassCurve.LFunction_baseChange_prime_pow_add_two E p hΔ e, hp1]
    rwa [hp1] at this

/-- **If `p¹² ∤ Δ` for every `p`, `L_E` is Mathlib's `L(E/ℚ, s)`.** -/
theorem LFunction_eq_modelL (h12 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 12 ∣ E.Δ) :
    (E.baseChange ℚ).LFunction = modelL E :=
  eq_arithmeticZeta (E.baseChange ℚ).isMultiplicative_LFunction _ fun p hp ↦ by
    have : Fact p.Prime := ⟨hp⟩
    change bell p _ * wittSeries (S73.LambdaWitt.ofSeries (modelPoly E p)).coeff = 1
    rw [wittSeries_ofSeries_modelPoly]
    exact bell_LFunction_mul_modelPoly E (h12 p hp)

/-- **`ζ(E, s) · L(E, s) = ζ(s) ζ(s − 1)`** for an integral equation with `p¹² ∤ Δ` at every
`p`, with Mathlib's `L(E, s)`. -/
theorem hasseWeilZeta_mul_LFunction (h12 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 12 ∣ E.Δ) :
    hasseWeilZeta E * (E.baseChange ℚ).LFunction =
      ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) *
        ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
  rw [LFunction_eq_modelL E h12, hasseWeilZeta_mul_modelL]

/-! ### Point counts -/

theorem isElliptic_map_of_not_dvd {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ∣ E.Δ) :
    (E.map (Int.castRingHom (ZMod p))).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero, eq_intCast,
    Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

/-- **At a prime of good reduction the Euler factor of `ζ(E, s)` is TauCeti's zeta function of
`E mod p`**, `Z(E/𝔽_p, T) = exp(Σ #E(𝔽_{pⁿ}) Tⁿ/n)`. -/
theorem map_bell_hasseWeilZeta {p : ℕ} [hp : Fact p.Prime] (h : ¬ (p : ℤ) ∣ E.Δ) :
    haveI := isElliptic_map_of_not_dvd E h
    PowerSeries.map (Int.castRingHom ℚ) (bell p (hasseWeilZeta E)) =
      (E.map (Int.castRingHom (ZMod p))).zetaFunction := by
  have := isElliptic_map_of_not_dvd E h
  have hZ := (E.map (Int.castRingHom (ZMod p))).zetaFunction_mul_one_sub_X_mul_one_sub_C_mul_X
  rw [Nat.card_zmod] at hZ
  have hB := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (bell_hasseWeilZeta_mul E hp.out)
  rw [map_mul] at hB
  have hP : PowerSeries.map (Int.castRingHom ℚ) (modelPoly E p) =
      1 - C ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℚ) * X + C (p : ℚ) * X ^ 2 := by
    rw [modelPoly, modelTrace_eq, modelDet]
    simp [h, heckePoly]
  have hD : PowerSeries.map (Int.castRingHom ℚ) ((1 - X) * (1 - C (p : ℤ) * X)) =
      (1 - X) * (1 - C (p : ℚ) * X) := by
    simp
  rw [hP, hD] at hB
  have hU : IsUnit ((1 - X) * (1 - C (p : ℚ) * X) : ℚ⟦X⟧) := by
    rw [isUnit_iff_constantCoeff]
    simp
  exact hU.mul_right_cancel (hB.trans hZ.symm)

/-- **The point counts of `E mod p` over every finite extension**, at a prime of good
reduction: `(ζ_E⁻¹ ⋆ D_{v_p} ζ_E)(pⁿ) = #E(𝔽_{pⁿ})`, TauCeti's count over `GaloisField p n`. -/
theorem logDeriv_hasseWeilZeta {p : ℕ} [hp : Fact p.Prime] (h : ¬ (p : ℤ) ∣ E.Δ) {n : ℕ}
    (hn : n ≠ 0) :
    (arithmeticZeta (-modelWittFamily E) * valDerivation p (hasseWeilZeta E)) (p ^ n) =
      (((E.map (Int.castRingHom (ZMod p))).baseChange (GaloisField p n)).pointCount : ℤ) := by
  have := isElliptic_map_of_not_dvd E h
  rw [hasseWeilZeta, logDeriv_arithmeticZeta_apply _ hp.out hn]
  change ghostPolynomial n (modelWitt E p).coeff = _
  refine Int.cast_injective (α := ℚ) ?_
  set x := modelWitt E p with hx
  -- the Euler factor over `ℚ` is `E(−x)` read in `W(ℚ)`
  have hW : PowerSeries.map (Int.castRingHom ℚ) (bell p (hasseWeilZeta E)) =
      wittSeries (-(BigWittVector.map (Int.castRingHom ℚ) x)).coeff := by
    rw [bell_hasseWeilZeta E hp.out, wittSeries_map, ← map_neg]
    congr 1
  have hlog := congrArg (fun F ↦ coeff n (logOf F))
    (hW.symm.trans (map_bell_hasseWeilZeta E h))
  rw [logOf_wittSeries_neg, coeff_mk] at hlog
  have hf : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn
  have hc := (E.map (Int.castRingHom (ZMod p))).coeff_finrank_logOf_zetaFunction (GaloisField p n)
  rw [hf] at hc
  rw [← hlog] at hc
  have hg : coeff n (ghostSeries (BigWittVector.map (Int.castRingHom ℚ) x).coeff) =
      ((ghostPolynomial n x.coeff : ℤ) : ℚ) := by
    rw [ghostSeries, coeff_mk, ite_eq_right hn, ← eq_intCast (Int.castRingHom ℚ),
      map_ghostPolynomial]
    congr 1
  rw [hg, smul_eq_mul] at hc
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp at hc
  push_cast
  linarith

/-- **At every prime, good or bad**: `(ζ_E⁻¹ ⋆ D_{v_p} ζ_E)(p) = #(E mod p)(𝔽_p)`, the points of
the projective Weierstrass cubic over `𝔽_p`, singular point included. -/
theorem logDeriv_hasseWeilZeta_one (p : ℕ) [hp : Fact p.Prime] :
    (arithmeticZeta (-modelWittFamily E) * valDerivation p (hasseWeilZeta E)) p =
      ((E.map (Int.castRingHom (ZMod p))).pointCount : ℤ) := by
  have h := logDeriv_arithmeticZeta_apply (modelWittFamily E) hp.out one_ne_zero
  rw [pow_one] at h
  rw [hasseWeilZeta, h]
  change ghostPolynomial 1 (modelWitt E p).coeff = _
  -- `w₁([1] + [p] − y) = 1 + p − y₁` and `y₁ = a_p`
  have hy1 : (S73.LambdaWitt.ofSeries (modelPoly E p)).coeff 1 =
      (E.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
    have h1 := coeff_wittSeries_succ (S73.LambdaWitt.ofSeries (modelPoly E p)).coeff 0
    have hw : coeff 1 (wittProd (S73.LambdaWitt.ofSeries (modelPoly E p)).coeff 0) = 0 := by
      simp [wittProd]
    have hc : coeff 1 (modelPoly E p) = -modelTrace E p := by
      rw [modelPoly, coeff_heckePoly]
      simp
    simp only [zero_add] at h1
    rw [wittSeries_ofSeries_modelPoly, hc, hw, modelTrace_eq] at h1
    linarith
  have hg : ∀ z : BigWittVector ⊤ ℤ, ghostPolynomial 1 z.coeff = z.coeff 1 := fun z ↦ by
    rw [ghostPolynomial_eq_sum]
    simp
  have hadd := congrArg (coeff 1) (ghostSeries_add (teichmuller 1 + teichmuller (p : ℤ))
    (-(S73.LambdaWitt.ofSeries (modelPoly E p))))
  have hadd2 := congrArg (coeff 1) (ghostSeries_add (teichmuller (1 : ℤ)) (teichmuller (p : ℤ)))
  have hneg := congrArg (coeff 1) (ghostSeries_neg (S73.LambdaWitt.ofSeries
    (modelPoly E p)))
  simp only [ghostSeries, coeff_mk, one_ne_zero, ↓reduceIte, map_add, map_neg] at hadd hadd2 hneg
  rw [modelWitt, sub_eq_add_neg, hadd, hadd2, hneg, ghostPolynomial_teichmuller _ one_ne_zero,
    ghostPolynomial_teichmuller _ one_ne_zero, hg, hy1,
    WeierstrassCurve.frobeniusTrace_def, Nat.card_zmod]
  ring

/-! ### Instances -/

theorem not_pow_twelve_dvd_of_natAbs_lt {Δ : ℤ} (h0 : Δ ≠ 0) (hlt : Δ.natAbs < 4096) {p : ℕ}
    (hp : p.Prime) : ¬ (p : ℤ) ^ 12 ∣ Δ := by
  intro hd
  have h1 : p ^ 12 ∣ Δ.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_pow] using this
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
  have h3 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
  omega

/-- **`y² = x³ − x`**: `ζ(E, s) · L(η(4z)²η(8z)², s) = ζ(s) ζ(s − 1)`. -/
theorem hasseWeilZeta_curve32 :
    hasseWeilZeta S56.curve32Int * S56.eta32AF =
      ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) *
        ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
  have hL : S56.E32Q.LFunction = S56.eta32AF := by
    ext n
    rw [S56.modularity_32a, S56.eta32AF_apply]
  rw [← hL]
  exact hasseWeilZeta_mul_LFunction S56.curve32Int fun p hp ↦
    not_pow_twelve_dvd_of_natAbs_lt (by rw [S56.Δ_curve32Int]; norm_num)
      (by rw [S56.Δ_curve32Int]; norm_num) hp

/-- **`y² + y = x³`**: `ζ(E, s) · L(η(3z)²η(9z)², s) = ζ(s) ζ(s − 1)`. -/
theorem hasseWeilZeta_curve27 :
    hasseWeilZeta S52.curve27a3 * S56.c27 =
      ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) *
        ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
  have hL : S56.E27Q.LFunction = S56.c27 := by
    ext n
    rw [S56.modularity_27a3, S56.c27_apply]
  rw [← hL]
  exact hasseWeilZeta_mul_LFunction S52.curve27a3 fun p hp ↦
    not_pow_twelve_dvd_of_natAbs_lt (by rw [S56.Δ_curve27a3]; norm_num)
      (by rw [S56.Δ_curve27a3]; norm_num) hp

/-- **`11a2`**: `ζ(E, s) · L(E, s) = ζ(s) ζ(s − 1)`, Mathlib's `L(E, s)`, bad factor at `11`
included. -/
theorem hasseWeilZeta_curve11a2 :
    hasseWeilZeta WorkedExamples.curve11a2 * S48.E11Q.LFunction =
      ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) *
        ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
  refine hasseWeilZeta_mul_LFunction _ fun p hp ↦ ?_
  by_cases h11 : p = 11
  · subst h11
    rw [WorkedExamples.Δ_curve11a2]
    norm_num
  · exact fun h ↦ S56.not_dvd_Δ_curve11a2 hp h11 ((dvd_pow_self _ (by norm_num)).trans h)

end TauTrack.Hub
