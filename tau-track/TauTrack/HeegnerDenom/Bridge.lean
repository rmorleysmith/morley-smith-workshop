/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.PeriodBridge.Basic
public import TauTrack.HeegnerBridge.Rationality
public import TauTrack.HeegnerBridge.ConjJ
public import TauTrack.HeegnerBridge.SystemConj
public import TauTrack.HeegnerBridge.Congruence.AwayInt
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all TauTrack.HeegnerBridge.SystemConj
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Multiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.FormalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction

/-!
# Modular parametrisations with a denominator in the upper half-plane

A `PeriodBridge N W` (`PeriodBridge/Basic.lean`) encodes a modular parametrisation
`param = exp_W ∘ 𝓔_f : X₀(N) → W(ℂ)` at any level `N`, allowing poles of `(x, y)` inside `ℍ`.
The structure `DenomBridge N W` pairs a `PeriodBridge N W` with holomorphic weighted coordinates
`(d, A, C)` in `IsGamma0Fn N ℚ` such that `x = A / d²` and `y = C / d³` agree with `param` away
from the zeros of `d`, and satisfy the weighted Weierstrass equation on all of `ℍ`.

## Main definitions and results

* `DenomBridge N W`: a `PeriodBridge N W` together with `d, A, C` in `IsGamma0Fn N ℚ`, the
  weighted Weierstrass equation on `ℍ`, and `base.param τ = (A τ / d τ², C τ / d τ³)` wherever
  `d τ ≠ 0`.
* `DenomBridge.ofModularBridge`: every `ModularBridge N W` (with `pointC = exp_W ∘ 𝓔_f`) gives a
  `DenomBridge N W` with denominator `d = 1`.
* `isGamma0Fn_aeval_j`, `DenomBridge.ofPolyJ`: any polynomial `D ∈ ℚ[X]` evaluated at `j` is in
  `IsGamma0Fn N ℚ`, giving the polynomial-denominator constructor.
* `DenomBridge.FrickeBezout`: a Bézout certificate `u · d + v · (d ∘ w_N) = m` (`m ∈ ℚˣ`,
  `u, v ∈ IsGamma0Fn N ℚ`) relative to a `FrickeRelation ε` (`ε = ±1`). It guarantees that at
  every `τ ∈ ℍ`, at least one of `d τ` and `d (w_N τ)` is nonzero, and at every prime away from
  the denominators of `u, v, d` and the prime factors of `m`, at least one is a local unit.
* `DenomBridge.FrickeBezout.ofEtaUnit`: for an eta-quotient unit `t ∈ IsGamma0Fn N ℚ` satisfying
  `t τ · t (w_N τ) = c₀` and `d = t − a` with `c₀ − a² ≠ 0`,
  `(t ∘ w_N) · (t − a) + a · (t ∘ w_N − a) = c₀ − a²` gives `FrickeBezout` immediately.
* `DenomBridge.param_J_smul`: under `FrickeBezout`, `base.param (J • τ) = conjPointC W (base.param τ)`
  for every `τ ∈ ℍ`.
-/

@[expose] public section

open UpperHalfPlane WeierstrassCurve ComplexConjugate
open TauCeti TauCeti.ModularForm
open TauTrack.HeegnerBridge TauTrack.PeriodBridge TauTrack.EichlerFricke
open scoped MatrixGroups

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## Polynomials in `j` lie in `IsGamma0Fn` -/

/-- Any polynomial `D ∈ ℚ[X]` evaluated at `j` lies in `IsGamma0Fn N ℚ`. -/
theorem isGamma0Fn_aeval_j (N : ℕ) [NeZero N] (D : Polynomial ℚ) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦ Polynomial.aeval (j τ) D) := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun τ : ℍ ↦ Polynomial.aeval (j τ) (p + q)) =
        (fun τ : ℍ ↦ Polynomial.aeval (j τ) p) + (fun τ : ℍ ↦ Polynomial.aeval (j τ) q) := by
      funext τ
      simp [map_add]
    rw [h]
    exact hp.add hq
  | monomial n a =>
    have hj : IsGamma0Fn N ℚ TauCeti.ModularForm.j := (isGamma0Fn_j N).baseChange ℚ
    have h : (fun τ : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j τ) (Polynomial.monomial n a)) =
        (fun _ ↦ algebraMap ℚ ℂ a) * (TauCeti.ModularForm.j ^ n) := by
      funext τ
      simp [Polynomial.aeval_monomial]
    rw [h]
    exact (IsGamma0Fn.const a).mul (hj.pow n)

/-! ## The bridge with denominator -/

/-- **A modular parametrisation with weighted coordinates `(d, A, C)` in `IsGamma0Fn N ℚ`**,
valid at any level `N`, allowing poles of `(x, y)` inside `ℍ` where `d` vanishes. -/
structure DenomBridge (N : ℕ) [NeZero N] (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  /-- The underlying period bridge `X₀(N) → W`. -/
  base : PeriodBridge N W
  /-- The denominator function `d`, holomorphic on `ℍ`. -/
  d : ℍ → ℂ
  /-- The weighted `x`-coordinate `A = x · d²`, holomorphic on `ℍ`. -/
  A : ℍ → ℂ
  /-- The weighted `y`-coordinate `C = y · d³`, holomorphic on `ℍ`. -/
  C : ℍ → ℂ
  hd : IsGamma0Fn N ℚ d
  hA : IsGamma0Fn N ℚ A
  hC : IsGamma0Fn N ℚ C
  /-- Weighted Weierstrass equation on all of `ℍ`. -/
  weighted_eq : ∀ τ : ℍ,
    C τ ^ 2 + (W.a₁ : ℂ) * A τ * C τ * d τ + (W.a₃ : ℂ) * C τ * d τ ^ 3 =
      A τ ^ 3 + (W.a₂ : ℂ) * A τ ^ 2 * d τ ^ 2 + (W.a₄ : ℂ) * A τ * d τ ^ 4 +
        (W.a₆ : ℂ) * d τ ^ 6
  /-- Agreement with `base.param` away from the zeros of `d`. -/
  param_eq_some : ∀ τ : ℍ, d τ ≠ 0 →
    ∃ h : (W⁄ℂ).toAffine.Nonsingular (A τ / d τ ^ 2) (C τ / d τ ^ 3),
      base.param τ = .some (A τ / d τ ^ 2) (C τ / d τ ^ 3) h

namespace DenomBridge

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- Wherever `d τ ≠ 0`, `(A τ / d τ², C τ / d τ³)` satisfies the Weierstrass equation of `W⁄ℂ`. -/
theorem equation_div (D : DenomBridge N W) {τ : ℍ} (hd : D.d τ ≠ 0) :
    (W⁄ℂ).toAffine.Equation (D.A τ / D.d τ ^ 2) (D.C τ / D.d τ ^ 3) := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    eq_ratCast]
  have hd2 : D.d τ ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hd3 : D.d τ ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have h := D.weighted_eq τ
  field_simp [hd, hd2, hd3]
  linear_combination h

/-- Wherever `d τ ≠ 0`, `(A τ / d τ², C τ / d τ³)` is nonsingular on `W⁄ℂ`. -/
theorem nonsingular_div (D : DenomBridge N W) {τ : ℍ} (hd : D.d τ ≠ 0) :
    (W⁄ℂ).toAffine.Nonsingular (D.A τ / D.d τ ^ 2) (D.C τ / D.d τ ^ 3) :=
  (D.param_eq_some τ hd).choose

/-- `base.param τ = .some (A τ / d τ²) (C τ / d τ³) _` for any nonsingularity proof. -/
theorem param_eq_some_of_ne_zero (D : DenomBridge N W) {τ : ℍ} (hd : D.d τ ≠ 0)
    (h : (W⁄ℂ).toAffine.Nonsingular (D.A τ / D.d τ ^ 2) (D.C τ / D.d τ ^ 3)) :
    D.base.param τ = .some (D.A τ / D.d τ ^ 2) (D.C τ / D.d τ ^ 3) h :=
  (D.param_eq_some τ hd).choose_spec

/-- **Every `ModularBridge` with `pointC = exp_W ∘ 𝓔_f` is a `DenomBridge` with `d = 1`.** -/
def ofModularBridge (B : ModularBridge N W)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (coeff_eq : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 f).coeff n)
    (hexp : ∀ τ : ℍ, B.pointC τ = HeegnerBridge.Instances.expCurve W (eichler f τ)) :
    DenomBridge N W where
  base := PeriodBridge.ofModularBridge B f coeff_eq hexp
  d := 1
  A := B.x
  C := B.y
  hd := IsGamma0Fn.one
  hA := B.hx
  hC := B.hy
  weighted_eq τ := by
    have h := B.equation τ
    rw [Affine.equation_iff] at h
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      eq_ratCast] at h
    simp only [Pi.one_apply, one_pow, mul_one]
    exact h
  param_eq_some τ _ := by
    refine ⟨?_, ?_⟩
    · simpa only [Pi.one_apply, one_pow, div_one] using
        Affine.equation_iff_nonsingular.mp (B.equation τ)
    · simp only [Pi.one_apply, one_pow, div_one, PeriodBridge.ofModularBridge_param,
        ModularBridge.pointC]

/-- **Polynomial-in-`j` constructor**: builds a `DenomBridge N W` with denominator `d τ = D(j τ)`
for a polynomial `D ∈ ℚ[X]`. -/
def ofPolyJ (base : PeriodBridge N W) (D : Polynomial ℚ) (A C : ℍ → ℂ)
    (hA : IsGamma0Fn N ℚ A) (hC : IsGamma0Fn N ℚ C)
    (weighted_eq : ∀ τ : ℍ,
      C τ ^ 2 + (W.a₁ : ℂ) * A τ * C τ * Polynomial.aeval (j τ) D +
          (W.a₃ : ℂ) * C τ * Polynomial.aeval (j τ) D ^ 3 =
        A τ ^ 3 + (W.a₂ : ℂ) * A τ ^ 2 * Polynomial.aeval (j τ) D ^ 2 +
          (W.a₄ : ℂ) * A τ * Polynomial.aeval (j τ) D ^ 4 +
          (W.a₆ : ℂ) * Polynomial.aeval (j τ) D ^ 6)
    (param_eq_some : ∀ τ : ℍ, Polynomial.aeval (j τ) D ≠ 0 →
      ∃ h : (W⁄ℂ).toAffine.Nonsingular
          (A τ / Polynomial.aeval (j τ) D ^ 2) (C τ / Polynomial.aeval (j τ) D ^ 3),
        base.param τ = .some
          (A τ / Polynomial.aeval (j τ) D ^ 2) (C τ / Polynomial.aeval (j τ) D ^ 3) h) :
    DenomBridge N W where
  base := base
  d := fun τ ↦ Polynomial.aeval (j τ) D
  A := A
  C := C
  hd := isGamma0Fn_aeval_j N D
  hA := hA
  hC := hC
  weighted_eq := weighted_eq
  param_eq_some := param_eq_some

/-! ## Fricke-pair Bézout certificates and complex conjugation -/

/-- **A Fricke-pair Bézout certificate** on a `DenomBridge N W` with a `FrickeRelation ε`
(`ε ∈ {±1}`): `u, v ∈ IsGamma0Fn N ℚ` and `m ∈ ℚˣ` satisfying
`u τ · d τ + v τ · d (w_N τ) = m` on all of `ℍ`.

Consequently, at every `τ ∈ ℍ`, at least one of `d τ` and `d (w_N τ)` is nonzero, and away from
finitely many primes, at least one is a unit at every CM point modulo every prime `w ∣ ℓ`. -/
structure FrickeBezout (D : DenomBridge N W) {ε : ℤ} (fr : D.base.FrickeRelation ε) where
  hε : ε = 1 ∨ ε = -1
  u : ℍ → ℂ
  v : ℍ → ℂ
  m : ℚ
  hu : IsGamma0Fn N ℚ u
  hv : IsGamma0Fn N ℚ v
  hm : m ≠ 0
  bezout : ∀ τ : ℍ, u τ * D.d τ + v τ * D.d (fricke N τ) = (m : ℂ)

/-- **Eta-unit constructor for `FrickeBezout`**: if `t ∈ IsGamma0Fn N ℚ` satisfies
`t τ · t (w_N τ) = c₀` and `D.d τ = t τ − a` with `c₀ − a² ≠ 0`, then
`t(w_N τ) · (t τ − a) + a · (t(w_N τ) − a) = c₀ − a²`. -/
def FrickeBezout.ofEtaUnit {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hε : ε = 1 ∨ ε = -1) (t : ℍ → ℂ) (ht : IsGamma0Fn N ℚ t) (c₀ a : ℚ)
    (hfr : ∀ τ : ℍ, t τ * t (fricke N τ) = (c₀ : ℂ))
    (ha : c₀ - a ^ 2 ≠ 0) (hd_eq : ∀ τ : ℍ, D.d τ = t τ - (a : ℂ)) :
    D.FrickeBezout fr where
  hε := hε
  u := t ∘ fricke N
  v := fun _ ↦ (a : ℂ)
  m := c₀ - a ^ 2
  hu := ht.fricke
  hv := IsGamma0Fn.const a
  hm := ha
  bezout τ := by
    simp only [Function.comp_apply, hd_eq, Rat.cast_sub, Rat.cast_pow]
    linear_combination hfr τ

/-- Under `FrickeBezout`, at every `τ ∈ ℍ`, either `d τ ≠ 0` or `d (w_N τ) ≠ 0`. -/
theorem FrickeBezout.d_ne_zero_or_fricke {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr) (τ : ℍ) :
    D.d τ ≠ 0 ∨ D.d (fricke N τ) ≠ 0 := by
  by_contra h
  push Not at h
  have hb := bez.bezout τ
  rw [h.1, h.2, mul_zero, mul_zero, add_zero] at hb
  exact bez.hm (Rat.cast_eq_zero.mp hb.symm)

omit [W.IsElliptic] in
/-- Complex conjugation fixes the image of any rational point in `W(ℂ)`. -/
theorem conjPointC_ratPointC (T : W.toAffine.Point) :
    conjPointC W (ratPointC W T) = ratPointC W T := by
  cases T with
  | zero =>
    have h0 : ratPointC W Affine.Point.zero = (0 : (W⁄ℂ).toAffine.Point) := by
      rw [ratPointC]
      exact Affine.Point.mapAlong_zero (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [h0, map_zero]
  | some x y h =>
    have hns : (W⁄ℂ).toAffine.Nonsingular (algebraMap ℚ ℂ x) (algebraMap ℚ ℂ y) :=
      (Affine.map_nonsingular W.toAffine (algebraMap ℚ ℂ).injective x y).mpr h
    have e : ratPointC W (.some x y h) = .some _ _ hns := by
      rw [ratPointC, Affine.Point.mapAlong_some]
      rfl
    rw [e, conjPointC_some]
    congr 1

/-- Wherever `d τ ≠ 0`, `base.param (J • τ) = conjPointC W (base.param τ)`. -/
theorem param_J_smul_of_d_ne_zero (D : DenomBridge N W) {τ : ℍ} (hd : D.d τ ≠ 0) :
    D.base.param (J • τ) = conjPointC W (D.base.param τ) := by
  have hdJ : D.d (J • τ) ≠ 0 := by
    rw [D.hd.apply_J_smul]
    exact (map_ne_zero _).mpr hd
  obtain ⟨h₁, e₁⟩ := D.param_eq_some τ hd
  obtain ⟨h₂, e₂⟩ := D.param_eq_some (J • τ) hdJ
  rw [e₁, e₂, conjPointC_some]
  congr 1
  · rw [D.hA.apply_J_smul, D.hd.apply_J_smul]; simp [map_div₀, map_pow]
  · rw [D.hC.apply_J_smul, D.hd.apply_J_smul]; simp [map_div₀, map_pow]

/-- **Complex conjugation on `base.param` everywhere on `ℍ`**, from a `FrickeBezout` certificate:
`base.param (J • τ) = conjPointC W (base.param τ)` for every `τ ∈ ℍ`. -/
theorem FrickeBezout.param_J_smul {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr) (τ : ℍ) :
    D.base.param (J • τ) = conjPointC W (D.base.param τ) := by
  rcases bez.d_ne_zero_or_fricke τ with hd | hdf
  · exact D.param_J_smul_of_d_ne_zero hd
  · have hJ := D.param_J_smul_of_d_ne_zero hdf
    rw [← fricke_J_smul N τ, fr.param_fricke, fr.param_fricke, map_add, map_zsmul,
      conjPointC_ratPointC] at hJ
    have hε' : ε • D.base.param (J • τ) = ε • conjPointC W (D.base.param τ) :=
      add_right_cancel hJ
    rcases bez.hε with rfl | rfl
    · simpa using hε'
    · simpa using hε'

end DenomBridge

end TauTrack.HeegnerDenom
