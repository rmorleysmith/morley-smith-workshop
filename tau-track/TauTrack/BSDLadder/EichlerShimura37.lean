module

public import TauTrack.BSDLadder.FormalEichlerShimura
public import TauTrack.BSDLadder.X0ThirtySevenCurve
public import TauTrack.BSDLadder.Rank37Clause
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential

/-!
# Eichler–Shimura for 37a1

**Theorem** (`traces37`). For every prime `p ≠ 37`, `a_p(E) = a_p(f)`, where
`E : y² + y = x³ − x` is 37a1 and `f = (θ_C − θ_D)/2 = newform37`. This is the named input
`Traces37` of `Rank37Clause.lean`, so:

* `modularity_E37Q`, `modularity37E`: **`L(E, s) = L(f, s)`**, with no input left.
* `analyticOrderAt_eq_finrank_E37Q`, `analyticOrderNatAt_eq_one_E37Q`: **the rank clause of
  BSD for 37a1**, `ord_{s=1} L(E, s) = rank E(ℚ) = 1`, for every continuation.
* `exists_isContinuationOn_univ_E37Q`: an entire continuation exists.

## The argument

1. **The parametrization of `X₀(37)⁺`** (`X0ThirtySevenCurve.lean`): with `G = x f²` of weight 4
   and `H = f ϑG − 2G ϑf`, Sturm's identity `H² = f²(4G³ − 4Gf⁴ + f⁶)`. Here, over `ℤ_p`
   (`p` odd): `A = q²x = G/h²` and `B = q³(2y + 1) = (θA − 2A)/h`, `h = f/q`, satisfy
   `B² = 4A³ − 4Aq⁴ + q⁶` (`BP_sq`, from `eight_X_BP_hP`).
2. **The coordinates at `∞`**: `z = −x/y = q + ⋯` and `w = −1/y` satisfy the `w`-equation
   `w = z³ + w² − zw²` (`wP_eq`) and `dz/dq = h (1 − 2w + 2zw)` (`derivative_zP`): the
   parametrization pulls back the invariant differential to `f(q) dq/q`.
3. **The formal logarithm**: `log_E(z) = ∑ aₙqⁿ/n` (`subst_log_zP`).
4. **Hecke**: `aₙ` is multiplicative with `a(p^{e+2}) = a(p)a(p^{e+1}) − p a(p^e)`, and
   `a(p) ∈ ℤ` because `c = 2a(p)` has `c² = 2c(p²) + 4p` (`even_c37`).
5. `FormalEichlerShimura.lean` turns 3 and 4 into `a(p) = a_p(E)`; `p = 2` is a point count.

## Classical links

* B. Mazur, P. Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent. Math. 25 (1974): the
  parametrization `X₀(37)⁺ → 37a1`, here with explicit theta-series coordinates `[memory]`.
* M. Eichler (1954), G. Shimura (1958): `T_p = F + V` on `J₀(N)`, reached here at `N = 37` by
  Honda's formal-group route instead of the congruence relation `[memory]`.
* J. Sturm, *On the congruence of modular forms* (1987): the bound for the weight-16 identity.

Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti TauCeti.WorkedExamples

noncomputable section

namespace TauTrack.BSDLadder.EichlerShimura37

open TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.FormalES

/-! ## Four ring identities -/

section Ring

variable {S : Type*} [CommRing S]

/-- `8·X·B·h⁴ = H`: the Rankin–Cohen form divided by `f⁴`, with `h = t f₁`, `f = X f₁ / 2`. -/
theorem eight_mul_B {X f1 df1 hi t g dg : S} (hf : f1 * hi = 2) (ht : 2 * t = 1) :
    8 * X * ((X * (t ^ 2 * (dg * hi ^ 2 + g * (2 * hi * -(hi ^ 2 * (t * df1))))) -
        2 * (t ^ 2 * g * hi ^ 2)) * hi) * (t * f1) ^ 4 =
      X * f1 * (X * dg) - 2 * g * (X * (f1 + X * df1)) := by
  linear_combination (-8 * X * t ^ 6 * (2 * X * df1 * f1 ^ 3 * g * hi ^ 3 * t +
      4 * X * df1 * f1 ^ 2 * g * hi ^ 2 * t + 8 * X * df1 * f1 * g * hi * t + 16 * X * df1 * g * t -
      X * dg * f1 ^ 3 * hi ^ 2 - 2 * X * dg * f1 ^ 2 * hi - 4 * X * dg * f1 +
      2 * f1 ^ 3 * g * hi ^ 2 + 4 * f1 ^ 2 * g * hi + 8 * f1 * g)) * hf +
    (-X * (128 * X * df1 * g * t ^ 6 + 64 * X * df1 * g * t ^ 5 + 32 * X * df1 * g * t ^ 4 +
      16 * X * df1 * g * t ^ 3 + 8 * X * df1 * g * t ^ 2 + 4 * X * df1 * g * t + 2 * X * df1 * g -
      32 * X * dg * f1 * t ^ 5 - 16 * X * dg * f1 * t ^ 4 - 8 * X * dg * f1 * t ^ 3 -
      4 * X * dg * f1 * t ^ 2 - 2 * X * dg * f1 * t - X * dg * f1 + 64 * f1 * g * t ^ 5 +
      32 * f1 * g * t ^ 4 + 16 * f1 * g * t ^ 3 + 8 * f1 * g * t ^ 2 + 4 * f1 * g * t +
      2 * f1 * g)) * ht

/-- `g = 4 A h²` for `A = t² g h⁻²`. -/
theorem four_mul_A {f1 hi t g : S} (hf : f1 * hi = 2) (ht : 2 * t = 1) :
    4 * (t ^ 2 * g * hi ^ 2) * (t * f1) ^ 2 = g := by
  linear_combination (4 * g * t ^ 4 * (f1 * hi + 2)) * hf + (g * (2 * t + 1) * (4 * t ^ 2 + 1)) * ht

/-- The weight-16 identity divided by `f⁸`. -/
theorem curve_of_rel {X h A B : S}
    (hrel : 4 * (8 * X * B * h ^ 4) ^ 2 = (2 * X * h) ^ 2 * (4 * (4 * A * h ^ 2) ^ 3 -
      4 * (4 * A * h ^ 2) * (2 * X * h) ^ 4 + (2 * X * h) ^ 6)) :
    256 * X ^ 2 * h ^ 8 * (B ^ 2 - (4 * A ^ 3 - 4 * A * X ^ 4 + X ^ 6)) = 0 := by
  linear_combination hrel

/-- **The `w`-equation of 37a1**, `w = z³ + w² − z w²`, for `z = −x/y`, `w = −1/y`. -/
theorem w_equation {X A B Dni : S} (hD : (B - X ^ 3) * Dni = 1)
    (hc : B ^ 2 = 4 * A ^ 3 - 4 * A * X ^ 4 + X ^ 6) :
    -2 * X ^ 3 * Dni = (-2 * A * X * Dni) ^ 3 + (-2 * X ^ 3 * Dni) ^ 2 -
      (-2 * A * X * Dni) * (-2 * X ^ 3 * Dni) ^ 2 := by
  linear_combination (-2 * X ^ 3 * Dni ^ 3) * hc +
    (2 * Dni * X ^ 3 * (B * Dni + Dni * X ^ 3 + 1)) * hD

/-- **The invariant differential**: `dx/(2y + 1) = dz/(1 − 2w + 2zw)`, multiplied out. -/
theorem deriv_identity {X A A1 B h z w z1 w1 : S} (R1 : A * w = z * X ^ 2)
    (R1d : A1 * w + A * w1 = z1 * X ^ 2 + 2 * z * X) (R2 : B * w = (w - 2) * X ^ 3)
    (R3 : w = z ^ 3 + w ^ 2 - z * w ^ 2)
    (R3d : w1 = 3 * z ^ 2 * z1 + 2 * w * w1 - z1 * w ^ 2 - 2 * z * w * w1)
    (R4 : X * A1 - 2 * A = h * B) :
    X ^ 3 * w * (w - 2) * (z1 - h * (1 - 2 * w + 2 * z * w)) = 0 := by
  linear_combination (X ^ 3 * z) * R3d - (3 * X ^ 3 * z1) * R3 -
    ((1 - 2 * w + 2 * z * w) * w * X) * R1d + ((1 - 2 * w + 2 * z * w) * w ^ 2) * R4 +
    ((1 - 2 * w + 2 * z * w) * (2 * w + X * w1)) * R1 + ((1 - 2 * w + 2 * z * w) * w * h) * R2

end Ring

/-! ## The parametrization over `ℤ_p`, `p` odd -/

section Series

variable {p : ℕ} [hp : Fact p.Prime]

/-- `1/2 ∈ ℤ_p`. -/
def half : ℤ_[p] := Ring.inverse 2

theorem isUnit_two (hp2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have h := isUnit_natCast_padicInt (p := p) (n := 2)
    fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  exact_mod_cast h

theorem two_mul_half (hp2 : p ≠ 2) : 2 * (half : ℤ_[p]) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_two hp2)

/-- `2f`, `4G` and `8H` over `ℤ_p`. -/
def phiP : PowerSeries ℤ_[p] := map (Int.castRingHom ℤ_[p]) phi2
def gP : PowerSeries ℤ_[p] := map (Int.castRingHom ℤ_[p]) g4
def hintP : PowerSeries ℤ_[p] := map (Int.castRingHom ℤ_[p]) hint

/-- `2f/q`. -/
def phi1 : PowerSeries ℤ_[p] := mk fun n ↦ coeff (n + 1) (phiP (p := p))

/-- `h = f/q = 1 − 2q − 3q² + ⋯`. -/
def hP : PowerSeries ℤ_[p] := C half * phi1

def hiP : PowerSeries ℤ_[p] := Ring.inverse (hP (p := p))

/-- `A = q²x = G/h² = 1 + 2q + 5q² + ⋯`. -/
def AP : PowerSeries ℤ_[p] := C (half ^ 2) * gP * hiP ^ 2

/-- `B = q³(2y + 1) = (θA − 2A)/h`. -/
def BP : PowerSeries ℤ_[p] := (X * d⁄dX (AP (p := p)) - 2 * AP) * hiP

def DniP : PowerSeries ℤ_[p] := Ring.inverse (BP (p := p) - X ^ 3)

/-- `z = −x/y = q + ⋯`. -/
def zP : PowerSeries ℤ_[p] := -2 * AP * X * DniP

/-- `w = −1/y = q³ + ⋯`. -/
def wP : PowerSeries ℤ_[p] := -2 * X ^ 3 * DniP

theorem X_mul_phi1 : X * phi1 = (phiP : PowerSeries ℤ_[p]) := by
  conv_rhs => rw [eq_X_mul_shift_add_const (phiP (p := p))]
  rw [phiP, constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_phi2, map_zero,
    map_zero, add_zero]
  rfl

variable (hp2 : p ≠ 2)
include hp2

theorem constantCoeff_hP : constantCoeff (hP : PowerSeries ℤ_[p]) = 1 := by
  rw [hP, map_mul, constantCoeff_C, phi1, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add,
    phiP, coeff_map, coeff_one_phi2]
  simpa [mul_comm] using two_mul_half hp2

theorem hP_mul_hiP : (hP : PowerSeries ℤ_[p]) * hiP = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_hP hp2]; simp))

theorem constantCoeff_hiP : constantCoeff (hiP : PowerSeries ℤ_[p]) = 1 := by
  have h := congrArg constantCoeff (hP_mul_hiP hp2)
  rwa [map_mul, constantCoeff_hP hp2, one_mul, map_one] at h

theorem phi1_mul_hiP : (phi1 : PowerSeries ℤ_[p]) * hiP = 2 := by
  have h := hP_mul_hiP hp2
  have ht : (2 : PowerSeries ℤ_[p]) * C half = 1 := by
    rw [← map_ofNat C 2, ← map_mul, two_mul_half hp2, map_one]
  rw [hP] at h
  linear_combination 2 * h - phi1 * hiP * ht

theorem constantCoeff_AP : constantCoeff (AP : PowerSeries ℤ_[p]) = 1 := by
  simp only [AP, map_mul, map_pow, constantCoeff_hiP hp2, constantCoeff_C, gP, constantCoeff_map,
    constantCoeff_g4, map_ofNat]
  have h := two_mul_half hp2
  linear_combination (2 * half + 1) * h

theorem two_mul_C_half : (2 : PowerSeries ℤ_[p]) * C half = 1 := by
  rw [← map_ofNat C 2, ← map_mul, two_mul_half hp2, map_one]

theorem phi1_eq : (phi1 : PowerSeries ℤ_[p]) = 2 * hP := by
  rw [hP, ← mul_assoc, two_mul_C_half hp2, one_mul]

theorem derivative_hiP : d⁄dX (hiP : PowerSeries ℤ_[p]) = -(hiP ^ 2 * d⁄dX hP) := by
  have h := congrArg (d⁄dX) (hP_mul_hiP hp2)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  linear_combination hiP * h - (d⁄dX hiP) * hP_mul_hiP hp2

omit hp2 in
theorem derivative_C_mul (c : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    d⁄dX (C c * f) = C c * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

theorem BP_eq : (BP : PowerSeries ℤ_[p]) = (X * ((C half) ^ 2 * (d⁄dX gP * hiP ^ 2 +
    gP * (2 * hiP * -(hiP ^ 2 * (C half * d⁄dX phi1))))) - 2 * ((C half) ^ 2 * gP * hiP ^ 2)) *
      hiP := by
  have hd : d⁄dX (AP : PowerSeries ℤ_[p]) =
      (C half) ^ 2 * (d⁄dX gP * hiP ^ 2 + gP * (2 * hiP * d⁄dX hiP)) := by
    rw [AP, mul_assoc, ← map_pow, derivative_C_mul, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_pow]
    ring
  rw [BP, hd, derivative_hiP hp2, hP, derivative_C_mul, AP, map_pow]

omit hp2 in
theorem hintP_eq : (hintP : PowerSeries ℤ_[p]) =
    X * phi1 * (X * d⁄dX gP) - 2 * gP * (X * (phi1 + X * d⁄dX phi1)) := by
  have hd : d⁄dX (phiP : PowerSeries ℤ_[p]) = phi1 + X * d⁄dX phi1 := by
    rw [← X_mul_phi1, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
    ring
  rw [hintP, hint, map_sub, map_mul, map_mul, map_mul, Szpiro.Cartier.map_theta,
    Szpiro.Cartier.map_theta, Szpiro.Cartier.theta, Szpiro.Cartier.theta, ← phiP, ← gP, hd,
    ← X_mul_phi1, map_ofNat]

/-- **`8·q·B·h⁴ = 8H`**: the Rankin–Cohen form is `f⁴(2y + 1)`. -/
theorem eight_X_BP_hP : 8 * X * BP * (hP : PowerSeries ℤ_[p]) ^ 4 = hintP := by
  rw [BP_eq hp2, hintP_eq, hP]
  exact eight_mul_B (phi1_mul_hiP hp2) (two_mul_C_half hp2)

theorem gP_eq : (gP : PowerSeries ℤ_[p]) = 4 * AP * hP ^ 2 := by
  rw [AP, hP, map_pow]
  exact (four_mul_A (phi1_mul_hiP hp2) (two_mul_C_half hp2)).symm

theorem phiP_eq : (phiP : PowerSeries ℤ_[p]) = 2 * X * hP := by
  rw [← X_mul_phi1, phi1_eq hp2]
  ring

/-- **The curve `y² + y = x³ − x`** in the form `B² = 4A³ − 4Aq⁴ + q⁶`. -/
theorem BP_sq : (BP : PowerSeries ℤ_[p]) ^ 2 = 4 * AP ^ 3 - 4 * AP * X ^ 4 + X ^ 6 := by
  have hrel := congrArg (map (Int.castRingHom ℤ_[p])) relZ37
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat] at hrel
  rw [← phiP, ← gP, ← hintP, ← eight_X_BP_hP hp2, gP_eq hp2, phiP_eq hp2] at hrel
  have h := curve_of_rel hrel
  have hX : (X : PowerSeries ℤ_[p]) ≠ 0 := X_ne_zero
  have hh : (hP : PowerSeries ℤ_[p]) ≠ 0 := fun h0 ↦ by
    have := hP_mul_hiP hp2
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h256 : (256 : PowerSeries ℤ_[p]) ≠ 0 := fun h0 ↦ by
    have := congrArg constantCoeff h0
    rw [map_ofNat, map_zero] at this
    exact (by norm_num : (256 : ℤ_[p]) ≠ 0) this
  rw [mul_eq_zero] at h
  rcases h with h | h
  · exfalso
    simp only [mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h
    rcases h with (h | h) | h
    exacts [h256 h, hX h, hh h]
  · exact sub_eq_zero.mp h

theorem constantCoeff_BP : constantCoeff (BP : PowerSeries ℤ_[p]) = -2 := by
  rw [BP, map_mul, map_sub, map_mul, constantCoeff_X, zero_mul, zero_sub, map_mul,
    constantCoeff_AP hp2, constantCoeff_hiP hp2, map_ofNat]
  ring

theorem BP_sub_mul_DniP : ((BP : PowerSeries ℤ_[p]) - X ^ 3) * DniP = 1 := by
  refine Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr ?_)
  rw [map_sub, constantCoeff_BP hp2, map_pow, constantCoeff_X, zero_pow three_ne_zero, sub_zero]
  exact (isUnit_two hp2).neg

theorem constantCoeff_DniP : constantCoeff (DniP : PowerSeries ℤ_[p]) = -half := by
  have h := congrArg constantCoeff (BP_sub_mul_DniP hp2)
  rw [map_mul, map_sub, constantCoeff_BP hp2, map_pow, constantCoeff_X, zero_pow three_ne_zero,
    sub_zero, map_one] at h
  linear_combination (-half) * h - constantCoeff DniP * two_mul_half hp2

omit hp2 in
theorem constantCoeff_zP : constantCoeff (zP : PowerSeries ℤ_[p]) = 0 := by
  rw [zP, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]

theorem coeff_one_zP : coeff 1 (zP : PowerSeries ℤ_[p]) = 1 := by
  rw [show (zP : PowerSeries ℤ_[p]) = X * (-2 * AP * DniP) by rw [zP]; ring, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, constantCoeff_AP hp2,
    constantCoeff_DniP hp2, map_neg, map_ofNat]
  linear_combination two_mul_half hp2

/-- **The `w`-equation**: `w = z³ + w² − z w²`, the curve 37a1 in the coordinates at `∞`. -/
theorem wP_eq : (wP : PowerSeries ℤ_[p]) = zP ^ 3 + wP ^ 2 - zP * wP ^ 2 :=
  w_equation (BP_sub_mul_DniP hp2) (BP_sq hp2)

/-- **The parametrization pulls back the invariant differential to `f(q) dq/q`**:
`dz/dq = h (1 − 2w + 2zw)`. -/
theorem derivative_zP :
    d⁄dX (zP : PowerSeries ℤ_[p]) = hP * (1 - 2 * wP + 2 * zP * wP) := by
  have hD := BP_sub_mul_DniP hp2
  have R1 : AP * wP = zP * (X : PowerSeries ℤ_[p]) ^ 2 := by rw [wP, zP]; ring
  have R2 : BP * wP = (wP - 2) * (X : PowerSeries ℤ_[p]) ^ 3 := by
    rw [wP]
    linear_combination (-2 * X ^ 3) * hD
  have R3 := wP_eq hp2
  have R4 : X * d⁄dX AP - 2 * AP = (hP : PowerSeries ℤ_[p]) * BP := by
    rw [BP]
    linear_combination (-(X * d⁄dX AP - 2 * AP)) * hP_mul_hiP hp2
  have R1d := congrArg (d⁄dX) R1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul] at R1d
  have R3d := congrArg (d⁄dX) R3
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add, map_sub] at R3d
  have h := deriv_identity (z1 := d⁄dX zP) (w1 := d⁄dX wP) R1 (by linear_combination R1d) R2 R3
    (by linear_combination R3d) R4
  have hX : (X : PowerSeries ℤ_[p]) ^ 3 ≠ 0 := pow_ne_zero _ X_ne_zero
  have hw : (wP : PowerSeries ℤ_[p]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (coeff 3) h0
    rw [wP, show (3 : ℕ) = 0 + 3 from rfl, mul_comm, ← mul_assoc, coeff_mul_X_pow,
      map_zero] at h1
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_DniP hp2, map_neg,
      map_ofNat] at h1
    have h2 := two_mul_half hp2
    have : (1 : ℤ_[p]) = 0 := by linear_combination h1 - h2
    exact one_ne_zero this
  have hw2 : (wP : PowerSeries ℤ_[p]) - 2 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg constantCoeff h0
    rw [map_sub, wP, map_mul, map_mul, map_pow, constantCoeff_X, zero_pow three_ne_zero,
      mul_zero, zero_mul, map_ofNat, map_zero, zero_sub, neg_eq_zero] at h1
    exact two_ne_zero h1
  rcases mul_eq_zero.mp h with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      exacts [hX h, hw h]
    · exact hw2 h
  · exact sub_eq_zero.mp h

end Series

/-! ## The formal logarithm of `z` -/

section Log

/-- **A formal logarithm from a differential equation.** If `z = q + ⋯` and `w` satisfy the
`w`-equation of `W` and `dz = h·(1 − a₁z − a₂z² − 2a₃w − 2a₄zw − 3a₆w²) dq`, then
`log_W(z) = ∫ h dq`. -/
theorem subst_log_eq_of_derivative {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {z w h L : PowerSeries K} (hz : constantCoeff z = 0) (hw0 : constantCoeff w = 0)
    (hw : w = wEquationRHS W z w)
    (hdz : d⁄dX z = h * (1 - C W.a₁ * z - C W.a₂ * z ^ 2 - C (2 * W.a₃) * w -
      C (2 * W.a₄) * (z * w) - C (3 * W.a₆) * w ^ 2))
    (hL0 : constantCoeff L = 0) (hdL : d⁄dX L = h) :
    PowerSeries.subst z (formalGroup W).log = L := by
  have ha : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  have hwz := W.eq_subst_formalW_of_wEquation hz hw0 hw
  apply derivative.ext
  · rw [derivative_subst ha, hdL, hdz]
    have hden := W.subst_formalInvariantDifferentialDenom ha
    have h1 := congrArg (PowerSeries.subst z)
      W.derivative_log_formalGroup_mul_formalInvariantDifferentialDenom
    rw [← coe_substAlgHom ha, map_mul, map_one, coe_substAlgHom, hden, ← hwz] at h1
    simp only [smul_eq_C_mul] at h1
    linear_combination h * h1
  · rw [hL0]
    exact constantCoeff_subst_eq_zero hz _ (FormalGroup.constantCoeff_log _)

variable {p : ℕ} [hp : Fact p.Prime]

/-- `bₙ = aₙ(f)` in `ℤ_p`. -/
def bP (n : ℕ) : ℤ_[p] := half * ((coeff n phi2 : ℤ) : ℤ_[p])

/-- 37a1 over `ℤ_p`. -/
abbrev W37 (p : ℕ) [Fact p.Prime] : WeierstrassCurve ℤ_[p] :=
  curve37a1.map (Int.castRingHom ℤ_[p])

variable (hp2 : p ≠ 2)
include hp2

/-- **`log_E(z) = ∑ aₙ qⁿ / n`**: the parametrization `X₀(37)⁺ → E` pulls the formal logarithm
of 37a1 back to the integral of `f`. -/
theorem subst_log_zP : PowerSeries.subst (map (PadicInt.Coe.ringHom (p := p)) zP)
    ((formalGroup (W37 p)).map (PadicInt.Coe.ringHom (p := p))).log = lser bP := by
  set ι := PadicInt.Coe.ringHom (p := p)
  rw [← map_formalGroup]
  have hz : constantCoeff (map ι zP) = 0 := by rw [constantCoeff_map, constantCoeff_zP, map_zero]
  have hw0 : constantCoeff (map ι wP) = 0 := by
    have : constantCoeff (wP : PowerSeries ℤ_[p]) = 0 := by
      rw [wP, mul_comm, ← mul_assoc, map_mul, map_mul, map_pow, constantCoeff_X,
        zero_pow three_ne_zero, mul_zero]
    rw [constantCoeff_map, this, map_zero]
  have ha : ((W37 p).map ι).a₁ = 0 ∧ ((W37 p).map ι).a₂ = 0 ∧ ((W37 p).map ι).a₃ = 1 ∧
      ((W37 p).map ι).a₄ = -1 ∧ ((W37 p).map ι).a₆ = 0 := by
    simp only [W37, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine subst_log_eq_of_derivative _ (h := map ι hP) hz hw0 ?_ ?_ (constantCoeff_lser _) ?_
  · have h := congrArg (map ι) (wP_eq hp2)
    simp only [map_add, map_sub, map_mul, map_pow] at h
    rw [wEquationRHS_def, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]
    simp only [map_zero, map_one, map_neg, zero_mul, add_zero, one_mul, neg_mul]
    linear_combination h
  · have h := congrArg (map ι) (derivative_zP hp2)
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat] at h
    rw [derivative_map, h, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]
    simp only [map_zero, map_neg, zero_mul, sub_zero, mul_one, mul_zero, mul_neg, map_ofNat]
    ring
  · ext n
    rw [coeff_derivative, coeff_lser, coeff_map, hP, coeff_C_mul, phi1, coeff_mk, phiP, coeff_map,
      bP]
    have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    push_cast at hn ⊢
    field_simp
    rfl

end Log

/-! ## The Hecke relations, over `ℤ` -/

section Hecke

open TauTrack.BSDLadder.Newform37 TauTrack.BSDLadder.Rank37 ArithmeticFunction

/-- `c(n) = 2aₙ(f) = r_C(2n) − r_D(2n)`. -/
abbrev c37 (n : ℕ) : ℤ := coeff n phi2

theorem c37_eq (n : ℕ) : (c37 n : ℂ) = 2 * a37 n := by
  have h := congrArg (coeff n) map_phi2
  rw [coeff_map, show (2 : ℂ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul] at h
  exact h

variable {p : ℕ} (hp : p.Prime) (h37 : p ≠ 37)
include hp h37

omit h37 in
theorem a37_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : a37 (p * m) = a37 p * a37 m :=
  isMultiplicative_a37.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

theorem a37_prime_mul_prime_mul (m : ℕ) :
    a37 (p * (p * m)) = a37 p * a37 (p * m) - p * a37 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  have e2 : p * (p * (p ^ e * m')) = p ^ (e + 2) * m' := by ring
  have e1 : p * (p ^ e * m') = p ^ (e + 1) * m' := by ring
  rw [e2, e1, isMultiplicative_a37.map_mul_of_coprime (hc _),
    isMultiplicative_a37.map_mul_of_coprime (hc _), isMultiplicative_a37.map_mul_of_coprime (hc _),
    a37_apply (p ^ (e + 2)), qExpansion_newform37_coeff_prime_pow_add_two hp h37, ← a37_apply,
    ← a37_apply, ← a37_apply]
  ring

omit h37 in
theorem c37_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : 2 * c37 (p * m) = c37 p * c37 m := by
  have h : ((2 * c37 (p * m) : ℤ) : ℂ) = ((c37 p * c37 m : ℤ) : ℂ) := by
    push_cast
    rw [c37_eq, c37_eq, c37_eq, a37_prime_mul hp hm]
    ring
  exact_mod_cast h

theorem c37_prime_mul_prime_mul (m : ℕ) :
    2 * c37 (p * (p * m)) = c37 p * c37 (p * m) - 2 * p * c37 m := by
  have h : ((2 * c37 (p * (p * m)) : ℤ) : ℂ) = ((c37 p * c37 (p * m) - 2 * p * c37 m : ℤ) : ℂ) := by
    push_cast
    rw [c37_eq, c37_eq, c37_eq, c37_eq, a37_prime_mul_prime_mul hp h37]
    ring
  exact_mod_cast h

/-- **`a_p(f)` is an integer**: `c(p)² = 2c(p²) + 4p` is even, so `c(p) = 2a_p` is even. -/
theorem even_c37 : Even (c37 p) := by
  have h := c37_prime_mul_prime_mul hp h37 1
  simp only [mul_one] at h
  have h1 : c37 1 = 2 := coeff_one_phi2
  rw [h1] at h
  have hsq : Even (c37 p * c37 p) := ⟨c37 (p * p) + 2 * p, by linear_combination -h⟩
  exact (Int.even_mul.mp hsq).elim id id

end Hecke

/-! ## Eichler–Shimura for 37a1 -/

section Main

open TauTrack.BSDLadder.Newform37 TauTrack.BSDLadder.Rank37

theorem map_W37_toZMod (p : ℕ) [Fact p.Prime] :
    (W37 p).map (PadicInt.toZMod (p := p)) = curve37a1.map (Int.castRingHom (ZMod p)) := by
  rw [W37, map_map]
  congr 1
  exact RingHom.ext_int _ _

theorem isElliptic_curve37a1_map (p : ℕ) [Fact p.Prime] (h37 : p ≠ 37) :
    (curve37a1.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve37a1 Fact.out h37

/-- **Eichler–Shimura at an odd prime `p ≠ 37`.** -/
theorem frobeniusTrace_curve37a1_of_odd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (h37 : p ≠ 37) :
    ((curve37a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform37.toCuspForm).coeff p := by
  obtain ⟨a, ha⟩ := even_c37 hp.out h37
  have hca : c37 p = 2 * a := by rw [ha]; ring
  have : ((W37 p).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_W37_toZMod]
    exact isElliptic_curve37a1_map p h37
  have h2 : (2 : ℤ_[p]) * half = 1 := two_mul_half hp2
  have hb (n : ℕ) : (bP n : ℤ_[p]) = half * (c37 n : ℤ_[p]) := rfl
  have hecke1 (m : ℕ) :
      bP (p := p) (p * (p * m)) = (a : ℤ_[p]) * bP (p * m) - (p : ℤ_[p]) * bP m := by
    have h := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (c37_prime_mul_prime_mul hp.out h37 m)
    rw [hca] at h
    push_cast at h
    rw [hb, hb, hb]
    linear_combination half ^ 2 * h - (half * c37 (p * (p * m)) - a * half * c37 (p * m) +
      p * half * c37 m) * h2
  have hecke2 (m : ℕ) (hm : ¬ p ∣ m) : bP (p := p) (p * m) = (a : ℤ_[p]) * bP m := by
    have h := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (c37_prime_mul hp.out hm)
    rw [hca] at h
    push_cast at h
    rw [hb, hb]
    linear_combination half ^ 2 * h - (half * c37 (p * m) - a * half * c37 m) * h2
  have key := frobeniusTrace_eq_of_subst_log (W37 p) (constantCoeff_zP (p := p))
    (coeff_one_zP hp2) hecke1 hecke2 (subst_log_zP hp2)
  rw [map_W37_toZMod] at key
  rw [key, ← a37_apply]
  have hc := c37_eq p
  rw [hca] at hc
  push_cast at hc
  linear_combination hc / 2

/-- **The Eichler–Shimura relation for 37a1** (Eichler 1954, Shimura 1958; for 37a1 with
Mazur–Swinnerton-Dyer 1974): `a_p(E) = a_p(f)` at every prime `p ≠ 37`. This is exactly the
named input `Traces37` of `Rank37Clause.lean`. -/
theorem traces37 : Traces37 := by
  intro p hp h37
  rcases eq_or_ne p 2 with rfl | hp2
  · exact traces37_below_41 2 (by norm_num) (by norm_num)
  · exact frobeniusTrace_curve37a1_of_odd p hp2 h37

/-- **Modularity of 37a1**: `L(E, s) = L(f, s)` coefficient by coefficient. -/
theorem modularity_E37Q (n : ℕ) :
    (TauTrack.S51.E37Q.LFunction n : ℂ) = (qExpansion 1 newform37.toCuspForm).coeff n :=
  modularity37_of_traces traces37 n

/-- S51's `Modularity37`, with no input left. -/
def modularity37E : TauTrack.S51.Modularity37 := modularity37 traces37

/-- **The rank clause of BSD for 37a1**: every continuation of `L(E, s)` to an open set
containing `1` vanishes there to order exactly `rank E(ℚ) = 1`. -/
theorem analyticOrderAt_eq_finrank_E37Q ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ TauTrack.S51.E37Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ TauTrack.S51.E37Q.toAffine.Point :=
  analyticOrderAt_eq_finrank_37a1_of_traces traces37 hF h₁

/-- The same, as a natural number: `ord_{s=1} F = 1`. -/
theorem analyticOrderNatAt_eq_one_E37Q ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ TauTrack.S51.E37Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = 1 :=
  analyticOrderNatAt_eq_one_37a1_of_traces traces37 hF h₁

/-- **`L(E, s)` for 37a1 has a continuation to all of `ℂ`**: its coefficients are those of
`f = (θ_C − θ_D)/2` (`modularity_E37Q`), whose series has an entire extension (TauCeti
`CuspForm.hasEntireExtension_qExpansion_coeff`). So the rank clause applies to at least one
continuation. -/
theorem exists_isContinuationOn_univ_E37Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ TauTrack.S51.E37Q.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff TauTrack.S52.cusp37a
  rw [show ((CongruenceSubgroup.Gamma0 37).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    ).strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 37] at h
  have ha : (fun n ↦ (qExpansion 1 TauTrack.S52.cusp37a).coeff n) =
      ((↑) ∘ TauTrack.S51.E37Q.LFunction : ℕ → ℂ) := by
    funext n
    rw [Function.comp_apply, modularity_E37Q n, coe_newform37]
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

end Main

end TauTrack.BSDLadder.EichlerShimura37
