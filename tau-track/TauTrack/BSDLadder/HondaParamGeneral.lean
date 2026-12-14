import TauTrack.BSDLadder.HondaParametrization

/-!
# Eichler–Shimura from a parametrization at the cusp, for a general Weierstrass equation

`HondaParametrization.lean` treats `y² + y = x³ + a₂x² + a₄x + a₆` (`a₁ = 0`, `a₃ = 1`). This
file removes the two conditions; the curve 17a1, `y² + xy + y = x³ − x² − x − 14`, needs it.

**Theorem** (`frobeniusTrace_eq_of_param_gen`). Let
`E : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` over `ℤ_p`, `p` an odd prime of good reduction, and
let `A, B, h ∈ ℤ_p⟦q⟧` with

* `A(0) = 1`, `B(0) = −2`,
* `θA − 2A = h·B` with `θ = q d/dq` (the differential equation `dx/(2y + a₁x + a₃) = h dq/q`),
* `B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶` (the curve, for `x = A/q²`, `2y + a₁x + a₃ = B/q³`).

If `h = ∑ b(n + 1)qⁿ` with `b(p²m) = a·b(pm) − p·b(m)` and `b(pm) = a·b(m)` for `p ∤ m`, then
`a_p(E mod p) = a`.

The argument is that of `HondaParametrization.lean` with the denominator
`2q³y = B − a₁Aq − a₃q³` in the place of `B − q³`:

1. `z = −x/y = −2Aq/(B − a₁Aq − a₃q³)` and `w = −1/y = −2q³/(B − a₁Aq − a₃q³)` lie in `ℤ_p⟦q⟧`,
   `z = q + ⋯`, and they satisfy the `w`-equation
   `w = z³ + a₁zw + a₂z²w + a₃w² + a₄zw² + a₆w³` (`wOfG_eq`, from `w_equation_gen'`);
2. `dz/dq = h·(1 − a₁z − a₂z² − 2a₃w − 2a₄zw − 3a₆w²)` (`derivative_zOfG`, from
   `deriv_identity_gen'`);
3. `log_E(z) = ∑ bₙqⁿ/n` (`subst_log_zOfG`), and Honda's theorem
   (`FormalEichlerShimura.frobeniusTrace_eq_of_subst_log`).

Classical sources: T. Honda, *Formal groups and zeta-functions*, Osaka J. Math. 5 (1968);
J. H. Silverman, *The Arithmetic of Elliptic Curves*, IV.1, for the coordinates at `∞`
(`[memory]`).
-/

open PowerSeries WeierstrassCurve TauCeti

noncomputable section

namespace TauTrack.BSDLadder.HondaParam

open TauTrack.BSDLadder.FormalES

/-! ## Two ring identities, generic in `a₁, a₂, a₃, a₄, a₆` -/

section Ring

variable {S : Type*} [CommRing S]

/-- **The `w`-equation** of `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` for `z = −2Aq·Dni`,
`w = −2q³·Dni`, `Dni = 1/(B − a₁Aq − a₃q³)`, from
`B² = 4A³ + (a₁² + 4a₂)A²q² + (4a₄ + 2a₁a₃)Aq⁴ + (a₃² + 4a₆)q⁶`. -/
theorem w_equation_gen' {a1 a2 a3 a4 a6 X A B Dni : S}
    (hD : (B - a1 * A * X - a3 * X ^ 3) * Dni = 1)
    (hc : B ^ 2 = 4 * A ^ 3 + (a1 ^ 2 + 4 * a2) * A ^ 2 * X ^ 2 +
      (4 * a4 + 2 * a1 * a3) * A * X ^ 4 + (a3 ^ 2 + 4 * a6) * X ^ 6) :
    -2 * X ^ 3 * Dni = (-2 * A * X * Dni) ^ 3 + a1 * (-2 * A * X * Dni) * (-2 * X ^ 3 * Dni) +
      a2 * (-2 * A * X * Dni) ^ 2 * (-2 * X ^ 3 * Dni) + a3 * (-2 * X ^ 3 * Dni) ^ 2 +
      a4 * (-2 * A * X * Dni) * (-2 * X ^ 3 * Dni) ^ 2 + a6 * (-2 * X ^ 3 * Dni) ^ 3 := by
  linear_combination (-2 * X ^ 3 * Dni ^ 3) * hc +
    (2 * Dni * X ^ 3 * (a1 * A * X * Dni + B * Dni + a3 * X ^ 3 * Dni + 1)) * hD

/-- **The invariant differential**, multiplied out:
`dx/(2y + a₁x + a₃) = dz/(1 − a₁z − a₂z² − 2a₃w − 2a₄zw − 3a₆w²)` for `x = A/q²`,
`2y + a₁x + a₃ = B/q³`, with `A₁ = dA/dq`, `z₁ = dz/dq`, `w₁ = dw/dq`. -/
theorem deriv_identity_gen' {a1 a2 a3 a4 a6 X A A1 B h z w z1 w1 : S} (R1 : A * w = z * X ^ 2)
    (R1d : A1 * w + A * w1 = z1 * X ^ 2 + 2 * z * X)
    (R2 : B * w = (a1 * z + a3 * w - 2) * X ^ 3)
    (R3 : w = z ^ 3 + a1 * z * w + a2 * z ^ 2 * w + a3 * w ^ 2 + a4 * z * w ^ 2 + a6 * w ^ 3)
    (R3d : w1 = 3 * z ^ 2 * z1 + a1 * (z1 * w + z * w1) + a2 * (2 * z * z1 * w + z ^ 2 * w1) +
      2 * a3 * w * w1 + a4 * (z1 * w ^ 2 + 2 * z * w * w1) + 3 * a6 * w ^ 2 * w1)
    (R4 : X * A1 - 2 * A = h * B) :
    X ^ 3 * w * (a1 * z + a3 * w - 2) *
      (z1 - h * (1 - a1 * z - a2 * z ^ 2 - 2 * a3 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2)) = 0 := by
  linear_combination (X ^ 3 * z) * R3d - (3 * X ^ 3 * z1) * R3 -
    ((1 - a1 * z - a2 * z ^ 2 - 2 * a3 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) * w * X) * R1d +
    ((1 - a1 * z - a2 * z ^ 2 - 2 * a3 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) * w ^ 2) * R4 +
    ((1 - a1 * z - a2 * z ^ 2 - 2 * a3 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) *
      (2 * w + X * w1)) * R1 +
    ((1 - a1 * z - a2 * z ^ 2 - 2 * a3 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) * w * h) * R2

end Ring

/-! ## The coordinates at `∞` over `ℤ_p` -/

section Series

variable {p : ℕ} [hp : Fact p.Prime]

/-- The denominator `2q³y = B − a₁Aq − a₃q³`. -/
def dnG (W : WeierstrassCurve ℤ_[p]) (A B : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  B - C W.a₁ * A * X - C W.a₃ * X ^ 3

/-- `1/(B − a₁Aq − a₃q³)`. -/
def dniG (W : WeierstrassCurve ℤ_[p]) (A B : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  Ring.inverse (dnG W A B)

/-- `z = −x/y = −2Aq/(B − a₁Aq − a₃q³)` for `x = A/q²`, `2y + a₁x + a₃ = B/q³`. -/
def zOfG (W : WeierstrassCurve ℤ_[p]) (A B : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  -2 * A * X * dniG W A B

/-- `w = −1/y = −2q³/(B − a₁Aq − a₃q³)`. -/
def wOfG (W : WeierstrassCurve ℤ_[p]) (A B : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  -2 * X ^ 3 * dniG W A B

variable (W : WeierstrassCurve ℤ_[p]) {A B h : PowerSeries ℤ_[p]}

theorem constantCoeff_zOfG : constantCoeff (zOfG W A B) = 0 := by
  rw [zOfG, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]

theorem constantCoeff_wOfG : constantCoeff (wOfG W A B) = 0 := by
  rw [wOfG, mul_comm, ← mul_assoc, map_mul, map_mul, map_pow, constantCoeff_X,
    zero_pow three_ne_zero, mul_zero]

theorem constantCoeff_dnG : constantCoeff (dnG W A B) = constantCoeff B := by
  simp [dnG]

/-- The curve in terms of `a₁, …, a₆`. -/
theorem curve_a_gen
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) :
    B ^ 2 = 4 * A ^ 3 + (C W.a₁ ^ 2 + 4 * C W.a₂) * A ^ 2 * X ^ 2 +
      (4 * C W.a₄ + 2 * C W.a₁ * C W.a₃) * A * X ^ 4 + (C W.a₃ ^ 2 + 4 * C W.a₆) * X ^ 6 := by
  rw [hcurve, b₂, b₄, b₆]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

variable (hp2 : p ≠ 2) (hB0 : constantCoeff B = -2)
include hp2 hB0

theorem dnG_mul_dniG : dnG W A B * dniG W A B = 1 := by
  refine Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr ?_)
  rw [constantCoeff_dnG, hB0]
  exact (EichlerShimura37.isUnit_two hp2).neg

theorem two_mul_constantCoeff_dniG : 2 * constantCoeff (dniG W A B) = -1 := by
  have h := congrArg constantCoeff (dnG_mul_dniG W hp2 hB0 (A := A))
  rw [map_mul, constantCoeff_dnG, hB0, map_one] at h
  linear_combination -h

/-- `z = q + ⋯`. -/
theorem coeff_one_zOfG (hA0 : constantCoeff A = 1) : coeff 1 (zOfG W A B) = 1 := by
  rw [show zOfG W A B = X * (-2 * A * dniG W A B) by rw [zOfG]; ring, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, hA0, map_neg, map_ofNat]
  linear_combination -(two_mul_constantCoeff_dniG W hp2 hB0)

/-- **The `w`-equation**: `(z, w)` is a point of `E` in the coordinates at `∞`. -/
theorem wOfG_eq
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) :
    wOfG W A B = wEquationRHS W (zOfG W A B) (wOfG W A B) := by
  rw [wEquationRHS_powerSeries, wOfG, zOfG]
  have hD := dnG_mul_dniG W hp2 hB0 (A := A)
  rw [dnG] at hD
  linear_combination w_equation_gen' (a1 := C W.a₁) (a2 := C W.a₂) (a3 := C W.a₃)
    (a4 := C W.a₄) (a6 := C W.a₆) hD (curve_a_gen W hcurve)

/-- **The parametrization pulls back the invariant differential to `h dq`**. -/
theorem derivative_zOfG (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) :
    d⁄dX (zOfG W A B) = h * (1 - C W.a₁ * zOfG W A B - C W.a₂ * zOfG W A B ^ 2 -
      C (2 * W.a₃) * wOfG W A B - C (2 * W.a₄) * (zOfG W A B * wOfG W A B) -
      C (3 * W.a₆) * wOfG W A B ^ 2) := by
  have hD := dnG_mul_dniG W hp2 hB0 (A := A)
  rw [dnG] at hD
  have R1 : A * wOfG W A B = zOfG W A B * X ^ 2 := by rw [wOfG, zOfG]; ring
  have R2 : B * wOfG W A B = (C W.a₁ * zOfG W A B + C W.a₃ * wOfG W A B - 2) * X ^ 3 := by
    rw [wOfG, zOfG]
    linear_combination (-2 * X ^ 3) * hD
  have R3 := wOfG_eq W hp2 hB0 hcurve
  rw [wEquationRHS_powerSeries] at R3
  have R1d := congrArg (d⁄dX) R1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul] at R1d
  have R3d := congrArg (d⁄dX) R3
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add, derivative_C,
    mul_zero, add_zero] at R3d
  have key := deriv_identity_gen' (a1 := C W.a₁) (a2 := C W.a₂) (a3 := C W.a₃) (a4 := C W.a₄)
    (a6 := C W.a₆) (z1 := d⁄dX (zOfG W A B)) (w1 := d⁄dX (wOfG W A B)) R1
    (by linear_combination R1d) R2 (by linear_combination R3) (by linear_combination R3d) hAB
  have hX : (X : PowerSeries ℤ_[p]) ^ 3 ≠ 0 := pow_ne_zero _ X_ne_zero
  have hw : wOfG W A B ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (coeff 3) h0
    rw [wOfG, show (3 : ℕ) = 0 + 3 from rfl, mul_comm, ← mul_assoc, coeff_mul_X_pow,
      map_zero, coeff_zero_eq_constantCoeff_apply, map_mul, map_neg, map_ofNat] at h1
    have h2 := two_mul_constantCoeff_dniG W hp2 hB0 (A := A)
    have : (1 : ℤ_[p]) = 0 := by linear_combination h1 + h2
    exact one_ne_zero this
  have hw2 : C W.a₁ * zOfG W A B + C W.a₃ * wOfG W A B - 2 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg constantCoeff h0
    rw [map_sub, map_add, map_mul, map_mul, constantCoeff_wOfG, constantCoeff_zOfG, map_ofNat,
      map_zero, mul_zero, mul_zero, zero_add, zero_sub, neg_eq_zero] at h1
    exact two_ne_zero h1
  have heq : d⁄dX (zOfG W A B) = h * (1 - C W.a₁ * zOfG W A B - C W.a₂ * zOfG W A B ^ 2 -
      2 * C W.a₃ * wOfG W A B - 2 * C W.a₄ * zOfG W A B * wOfG W A B -
      3 * C W.a₆ * wOfG W A B ^ 2) := by
    rcases mul_eq_zero.mp key with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        exacts [hX h, hw h]
      · exact hw2 h
    · exact sub_eq_zero.mp h
  rw [heq]
  simp only [map_mul, map_ofNat]
  ring

/-- **`log_E(z) = ∑ bₙ qⁿ/n`** when `h = ∑ b(n + 1) qⁿ`. -/
theorem subst_log_zOfG (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) {b : ℕ → ℤ_[p]} (hb : ∀ n, coeff n h = b (n + 1)) :
    PowerSeries.subst (map (PadicInt.Coe.ringHom (p := p)) (zOfG W A B))
      ((formalGroup W).map (PadicInt.Coe.ringHom (p := p))).log = lser b := by
  set ι := PadicInt.Coe.ringHom (p := p)
  rw [← map_formalGroup]
  refine EichlerShimura37.subst_log_eq_of_derivative _ (w := map ι (wOfG W A B))
    (h := map ι h) ?_ ?_ ?_ ?_ (constantCoeff_lser _) ?_
  · rw [constantCoeff_map, constantCoeff_zOfG, map_zero]
  · rw [constantCoeff_map, constantCoeff_wOfG, map_zero]
  · rw [map_wEquationRHS, ← wOfG_eq W hp2 hB0 hcurve]
  · rw [derivative_map, derivative_zOfG W hp2 hB0 hAB hcurve]
    simp only [map_mul, map_sub, map_one, map_C, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_pow,
      map_ofNat]
  · ext n
    rw [coeff_derivative, coeff_lser, coeff_map, hb]
    have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    push_cast at hn ⊢
    field_simp
    rfl

end Series

/-! ## Eichler–Shimura from the parametrization -/

section Main

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Honda's route from a parametrization at the cusp**, over `ℤ_p`, for a general Weierstrass
equation. -/
theorem frobeniusTrace_eq_of_param_gen (hp2 : p ≠ 2) (W : WeierstrassCurve ℤ_[p])
    [(W.map (PadicInt.toZMod (p := p))).IsElliptic]
    {A B h : PowerSeries ℤ_[p]} (hA0 : constantCoeff A = 1) (hB0 : constantCoeff B = -2)
    (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) {a : ℤ} {b : ℕ → ℤ_[p]} (hb : ∀ n, coeff n h = b (n + 1))
    (hecke1 : ∀ m, b (p * (p * m)) = a * b (p * m) - p * b m)
    (hecke2 : ∀ m, ¬ p ∣ m → b (p * m) = a * b m) :
    (W.map (PadicInt.toZMod (p := p))).frobeniusTrace = a :=
  frobeniusTrace_eq_of_subst_log W (constantCoeff_zOfG W) (coeff_one_zOfG W hp2 hB0 hA0) hecke1
    hecke2 (subst_log_zOfG W hp2 hB0 hAB hcurve hb)

end Main

end TauTrack.BSDLadder.HondaParam
