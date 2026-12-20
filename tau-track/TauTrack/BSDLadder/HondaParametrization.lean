module

public import TauTrack.BSDLadder.EichlerShimura37

/-!
# Eichler–Shimura from a parametrization at the cusp

**Theorem** (`frobeniusTrace_eq_of_param_int`). Let `E : y² + y = x³ + a₂x² + a₄x + a₆` over `ℤ`
(so `a₁ = 0`, `a₃ = 1`), let `p` be an odd prime of good reduction, and let `A, B, h ∈ ℤ_p⟦q⟧` with

* `A(0) = 1`, `B(0) = −2`,
* `θA − 2A = h·B` with `θ = q d/dq` (the differential equation `dx/(2y + 1) = h dq/q`),
* `B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶` (the curve, for `x = A/q²`, `2y + 1 = B/q³`).

If `h = ∑ b(n + 1)qⁿ` with `b(p²m) = a·b(pm) − p·b(m)` and `b(pm) = a·b(m)` for `p ∤ m`, then
`a_p(E mod p) = a`. No bound on `a` or on `a_p` is used.

## The argument

1. **The coordinates at `∞`**: `z = −x/y = −2Aq/(B − q³)` and `w = −1/y = −2q³/(B − q³)` lie in
   `ℤ_p⟦q⟧` (`B − q³` is a unit because `p` is odd), `z = q + ⋯` (`coeff_one_zOf`), and they
   satisfy the `w`-equation `w = z³ + a₂z²w + w² + a₄zw² + a₆w³` (`wOf_eq`, from the ring identity
   `w_equation_gen`).
2. **The invariant differential**: `dz/dq = h·(1 − a₂z² − 2w − 2a₄zw − 3a₆w²)`
   (`derivative_zOf`, from `deriv_identity_gen`): the parametrization pulls `ω = dx/(2y + 1)` back
   to `h dq`.
3. **The formal logarithm**: `log_E(z) = ∑ bₙqⁿ/n` (`subst_log_zOf`), by uniqueness of solutions
   of `dL = h dq` (`EichlerShimura37.subst_log_eq_of_derivative`).
4. **Honda**: `FormalEichlerShimura.frobeniusTrace_eq_of_subst_log` turns 3 and the Hecke relations
   into `a = a_p` (`frobeniusTrace_eq_of_param`, `frobeniusTrace_eq_of_param_int`).

The two ring identities are generic in `a₂, a₄, a₆`; for 37a1 (`a₂ = a₆ = 0`, `a₄ = −1`) they are
the identities `w_equation` and `deriv_identity` of `EichlerShimura37.lean`. The theorem applies to
11a1 (`EichlerShimura11Honda.lean`) and to any curve with `a₁ = 0`, `a₃ = 1` once `A`, `B`, `h` are
built from modular forms, as for 389a1 (`Traces389Feasibility.lean`).

## Classical links

* T. Honda, *Formal groups and zeta-functions*, Osaka J. Math. 5 (1968), and *On the theory of
  commutative formal groups*, J. Math. Soc. Japan 22 (1970): a formal group whose logarithm is
  `∑ a(n)qⁿ/n` with an Euler product has `a(p) = a_p` `[memory]`.
* The coordinates `z = −x/y`, `w = −1/y` and the `w`-equation: J. H. Silverman, *The Arithmetic of
  Elliptic Curves*, IV.1 `[memory]`.

Lane D of the 8 Dec 2026 push, round 5.
-/

@[expose] public section

open PowerSeries WeierstrassCurve TauCeti

noncomputable section

namespace TauTrack.BSDLadder.HondaParam

open TauTrack.BSDLadder.FormalES

/-! ## Two ring identities, generic in `a₂, a₄, a₆` -/

section Ring

variable {S : Type*} [CommRing S]

/-- **The `w`-equation** of `y² + y = x³ + a₂x² + a₄x + a₆` for `z = −2Aq·Dni`, `w = −2q³·Dni`,
`Dni = 1/(B − q³)`, from `B² = 4A³ + 4a₂A²q² + 4a₄Aq⁴ + (1 + 4a₆)q⁶`. -/
theorem w_equation_gen {a2 a4 a6 X A B Dni : S} (hD : (B - X ^ 3) * Dni = 1)
    (hc : B ^ 2 = 4 * A ^ 3 + 4 * a2 * A ^ 2 * X ^ 2 + 4 * a4 * A * X ^ 4 +
      (1 + 4 * a6) * X ^ 6) :
    -2 * X ^ 3 * Dni = (-2 * A * X * Dni) ^ 3 +
      a2 * (-2 * A * X * Dni) ^ 2 * (-2 * X ^ 3 * Dni) + (-2 * X ^ 3 * Dni) ^ 2 +
      a4 * (-2 * A * X * Dni) * (-2 * X ^ 3 * Dni) ^ 2 + a6 * (-2 * X ^ 3 * Dni) ^ 3 := by
  linear_combination (-2 * X ^ 3 * Dni ^ 3) * hc +
    (2 * Dni * X ^ 3 * (B * Dni + Dni * X ^ 3 + 1)) * hD

/-- **The invariant differential**, multiplied out: `dx/(2y + 1) = dz/(1 − a₂z² − 2w − 2a₄zw −
3a₆w²)` for `x = A/q²`, `2y + 1 = B/q³`, with `A₁ = dA/dq`, `z₁ = dz/dq`, `w₁ = dw/dq`. -/
theorem deriv_identity_gen {a2 a4 a6 X A A1 B h z w z1 w1 : S} (R1 : A * w = z * X ^ 2)
    (R1d : A1 * w + A * w1 = z1 * X ^ 2 + 2 * z * X) (R2 : B * w = (w - 2) * X ^ 3)
    (R3 : w = z ^ 3 + a2 * z ^ 2 * w + w ^ 2 + a4 * z * w ^ 2 + a6 * w ^ 3)
    (R3d : w1 = 3 * z ^ 2 * z1 + a2 * (2 * z * z1 * w + z ^ 2 * w1) + 2 * w * w1 +
      a4 * (z1 * w ^ 2 + 2 * z * w * w1) + 3 * a6 * w ^ 2 * w1)
    (R4 : X * A1 - 2 * A = h * B) :
    X ^ 3 * w * (w - 2) *
      (z1 - h * (1 - a2 * z ^ 2 - 2 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2)) = 0 := by
  linear_combination (X ^ 3 * z) * R3d - (3 * X ^ 3 * z1) * R3 -
    ((1 - a2 * z ^ 2 - 2 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) * w * X) * R1d +
    ((1 - a2 * z ^ 2 - 2 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) * w ^ 2) * R4 +
    ((1 - a2 * z ^ 2 - 2 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) * (2 * w + X * w1)) * R1 +
    ((1 - a2 * z ^ 2 - 2 * w - 2 * a4 * z * w - 3 * a6 * w ^ 2) * w * h) * R2

end Ring

/-! ## The coordinates at `∞` over `ℤ_p` -/

section Series

variable {p : ℕ} [hp : Fact p.Prime]

/-- `1/(B − q³)`. -/
def dni (B : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] := Ring.inverse (B - X ^ 3)

/-- `z = −x/y = −2Aq/(B − q³)` for `x = A/q²`, `2y + 1 = B/q³`. -/
def zOf (A B : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] := -2 * A * X * dni B

/-- `w = −1/y = −2q³/(B − q³)`. -/
def wOf (B : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] := -2 * X ^ 3 * dni B

variable {A B h : PowerSeries ℤ_[p]}

theorem constantCoeff_zOf : constantCoeff (zOf A B) = 0 := by
  rw [zOf, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]

theorem constantCoeff_wOf : constantCoeff (wOf B) = 0 := by
  rw [wOf, mul_comm, ← mul_assoc, map_mul, map_mul, map_pow, constantCoeff_X,
    zero_pow three_ne_zero, mul_zero]

/-- The curve with `a₁ = 0`, `a₃ = 1`: `b₂ = 4a₂`, `2b₄ = 4a₄`, `b₆ = 1 + 4a₆`. -/
theorem curve_a (W : WeierstrassCurve ℤ_[p]) (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 1)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) :
    B ^ 2 = 4 * A ^ 3 + 4 * C W.a₂ * A ^ 2 * X ^ 2 + 4 * C W.a₄ * A * X ^ 4 +
      (1 + 4 * C W.a₆) * X ^ 6 := by
  rw [hcurve, b₂, b₄, b₆, ha₁, ha₃]
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one, map_zero]
  ring

variable (hp2 : p ≠ 2) (hB0 : constantCoeff B = -2)
include hp2 hB0

theorem sub_mul_dni : (B - X ^ 3) * dni B = 1 := by
  refine Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr ?_)
  rw [map_sub, hB0, map_pow, constantCoeff_X, zero_pow three_ne_zero, sub_zero]
  exact (EichlerShimura37.isUnit_two hp2).neg

theorem two_mul_constantCoeff_dni : 2 * constantCoeff (dni B) = -1 := by
  have h := congrArg constantCoeff (sub_mul_dni hp2 hB0)
  rw [map_mul, map_sub, hB0, map_pow, constantCoeff_X, zero_pow three_ne_zero, sub_zero,
    map_one] at h
  linear_combination -h

/-- `z = q + ⋯`. -/
theorem coeff_one_zOf (hA0 : constantCoeff A = 1) : coeff 1 (zOf A B) = 1 := by
  rw [show zOf A B = X * (-2 * A * dni B) by rw [zOf]; ring, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, hA0, map_neg, map_ofNat]
  linear_combination -(two_mul_constantCoeff_dni hp2 hB0)

/-- **The `w`-equation**: `(z, w)` is a point of `E` in the coordinates at `∞`. -/
theorem wOf_eq (W : WeierstrassCurve ℤ_[p]) (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 1)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) :
    wOf B = wEquationRHS W (zOf A B) (wOf B) := by
  rw [wEquationRHS_powerSeries, ha₁, ha₃, map_zero, map_one, wOf, zOf]
  linear_combination w_equation_gen (a2 := C W.a₂) (a4 := C W.a₄) (a6 := C W.a₆)
    (sub_mul_dni hp2 hB0) (curve_a W ha₁ ha₃ hcurve)

/-- **The parametrization pulls back the invariant differential to `h dq`**. -/
theorem derivative_zOf (W : WeierstrassCurve ℤ_[p]) (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 1)
    (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) :
    d⁄dX (zOf A B) = h * (1 - C W.a₁ * zOf A B - C W.a₂ * zOf A B ^ 2 - C (2 * W.a₃) * wOf B -
      C (2 * W.a₄) * (zOf A B * wOf B) - C (3 * W.a₆) * wOf B ^ 2) := by
  have hD := sub_mul_dni hp2 hB0
  have R1 : A * wOf B = zOf A B * X ^ 2 := by rw [wOf, zOf]; ring
  have R2 : B * wOf B = (wOf B - 2) * X ^ 3 := by
    rw [wOf]
    linear_combination (-2 * X ^ 3) * hD
  have R3 := wOf_eq hp2 hB0 W ha₁ ha₃ hcurve
  rw [wEquationRHS_powerSeries, ha₁, ha₃, map_zero, map_one] at R3
  simp only [zero_mul, one_mul, add_zero] at R3
  have R1d := congrArg (d⁄dX) R1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul] at R1d
  have R3d := congrArg (d⁄dX) R3
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add, derivative_C,
    mul_zero, add_zero] at R3d
  have key := deriv_identity_gen (a2 := C W.a₂) (a4 := C W.a₄) (a6 := C W.a₆)
    (z1 := d⁄dX (zOf A B)) (w1 := d⁄dX (wOf B)) R1 (by linear_combination R1d) R2
    (by linear_combination R3) (by linear_combination R3d) hAB
  have hX : (X : PowerSeries ℤ_[p]) ^ 3 ≠ 0 := pow_ne_zero _ X_ne_zero
  have hw : wOf B ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (coeff 3) h0
    rw [wOf, show (3 : ℕ) = 0 + 3 from rfl, mul_comm, ← mul_assoc, coeff_mul_X_pow,
      map_zero, coeff_zero_eq_constantCoeff_apply, map_mul, map_neg, map_ofNat] at h1
    have h2 := two_mul_constantCoeff_dni hp2 hB0
    have : (1 : ℤ_[p]) = 0 := by linear_combination h1 + h2
    exact one_ne_zero this
  have hw2 : wOf B - 2 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg constantCoeff h0
    rw [map_sub, constantCoeff_wOf, map_ofNat, map_zero, zero_sub, neg_eq_zero] at h1
    exact two_ne_zero h1
  have heq : d⁄dX (zOf A B) = h * (1 - C W.a₂ * zOf A B ^ 2 - 2 * wOf B -
      2 * C W.a₄ * zOf A B * wOf B - 3 * C W.a₆ * wOf B ^ 2) := by
    rcases mul_eq_zero.mp key with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        exacts [hX h, hw h]
      · exact hw2 h
    · exact sub_eq_zero.mp h
  rw [heq, ha₁, ha₃]
  simp only [map_zero, map_mul, map_ofNat, mul_one, zero_mul, sub_zero]
  ring

/-- **`log_E(z) = ∑ bₙ qⁿ/n`** when `h = ∑ b(n + 1) qⁿ`. -/
theorem subst_log_zOf (W : WeierstrassCurve ℤ_[p]) (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 1)
    (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) {b : ℕ → ℤ_[p]} (hb : ∀ n, coeff n h = b (n + 1)) :
    PowerSeries.subst (map (PadicInt.Coe.ringHom (p := p)) (zOf A B))
      ((formalGroup W).map (PadicInt.Coe.ringHom (p := p))).log = lser b := by
  set ι := PadicInt.Coe.ringHom (p := p)
  rw [← map_formalGroup]
  refine EichlerShimura37.subst_log_eq_of_derivative _ (w := map ι (wOf B)) (h := map ι h) ?_ ?_
    ?_ ?_ (constantCoeff_lser _) ?_
  · rw [constantCoeff_map, constantCoeff_zOf, map_zero]
  · rw [constantCoeff_map, constantCoeff_wOf, map_zero]
  · rw [map_wEquationRHS, ← wOf_eq hp2 hB0 W ha₁ ha₃ hcurve]
  · rw [derivative_map, derivative_zOf hp2 hB0 W ha₁ ha₃ hAB hcurve]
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

/-- **Honda's route from a parametrization at the cusp**, over `ℤ_p`. -/
theorem frobeniusTrace_eq_of_param (hp2 : p ≠ 2) (W : WeierstrassCurve ℤ_[p])
    [(W.map (PadicInt.toZMod (p := p))).IsElliptic] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 1)
    {A B h : PowerSeries ℤ_[p]} (hA0 : constantCoeff A = 1) (hB0 : constantCoeff B = -2)
    (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) {a : ℤ} {b : ℕ → ℤ_[p]} (hb : ∀ n, coeff n h = b (n + 1))
    (hecke1 : ∀ m, b (p * (p * m)) = a * b (p * m) - p * b m)
    (hecke2 : ∀ m, ¬ p ∣ m → b (p * m) = a * b m) :
    (W.map (PadicInt.toZMod (p := p))).frobeniusTrace = a :=
  frobeniusTrace_eq_of_subst_log W constantCoeff_zOf (coeff_one_zOf hp2 hB0 hA0) hecke1 hecke2
    (subst_log_zOf hp2 hB0 W ha₁ ha₃ hAB hcurve hb)

theorem map_map_toZMod (W : WeierstrassCurve ℤ) :
    (W.map (Int.castRingHom ℤ_[p])).map (PadicInt.toZMod (p := p)) =
      W.map (Int.castRingHom (ZMod p)) := by
  rw [map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- **Honda's route from a parametrization at the cusp**, for a curve over `ℤ` and integer
Hecke eigenvalues: `a_p(E mod p) = a(p)`. -/
theorem frobeniusTrace_eq_of_param_int (hp2 : p ≠ 2) (W : WeierstrassCurve ℤ)
    [(W.map (Int.castRingHom (ZMod p))).IsElliptic] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 1)
    {A B h : PowerSeries ℤ_[p]} (hA0 : constantCoeff A = 1) (hB0 : constantCoeff B = -2)
    (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C (W.b₂ : ℤ_[p]) * A ^ 2 * X ^ 2 +
      C (2 * (W.b₄ : ℤ_[p])) * A * X ^ 4 + C (W.b₆ : ℤ_[p]) * X ^ 6)
    {a : ℤ} {b : ℕ → ℤ} (hb : ∀ n, coeff n h = (b (n + 1) : ℤ_[p]))
    (hecke1 : ∀ m, b (p * (p * m)) = a * b (p * m) - p * b m)
    (hecke2 : ∀ m, ¬ p ∣ m → b (p * m) = a * b m) :
    (W.map (Int.castRingHom (ZMod p))).frobeniusTrace = a := by
  have : ((W.map (Int.castRingHom ℤ_[p])).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_map_toZMod]
    infer_instance
  rw [← map_map_toZMod]
  refine frobeniusTrace_eq_of_param hp2 _ (by rw [map_a₁, ha₁, map_zero])
    (by rw [map_a₃, ha₃, map_one]) hA0 hB0 hAB ?_ (b := fun n ↦ (b n : ℤ_[p])) hb ?_ ?_
  · rw [map_b₂, map_b₄, map_b₆, eq_intCast, eq_intCast, eq_intCast]
    exact hcurve
  · intro m
    exact_mod_cast hecke1 m
  · intro m hm
    exact_mod_cast hecke2 m hm

end Main

end TauTrack.BSDLadder.HondaParam
