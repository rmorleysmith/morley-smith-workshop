module

public import Mathlib

/-!
# Noether charges of a particle on `ℍ` and on the modular orbifold

S73 round 2 (`docs/S73-PLAN.md` §6), modelling only. The June corpus moved particles on the upper
half-plane by the gradient of `|F|²` (the "reservoir"). Here the particle is free: it follows
the geodesics of the hyperbolic metric `(dx² + dy²)/y²`,

  `ẍ = 2ẋẏ/y`,   `ÿ = (ẏ² − ẋ²)/y`.

The metric is invariant under `SL(2, ℝ)`, and Noether's theorem gives one conserved charge per
one-parameter subgroup. For translation `τ ↦ τ + b`, dilation `τ ↦ λτ` and the parabolic
`τ ↦ τ/(1 − bτ)` (generators `1`, `τ`, `τ²`) the charges are

  `N = ẋ/y²`,  `A = (xẋ + yẏ)/y²`,  `X = ((x² − y²)ẋ + 2xyẏ)/y²`,

the components of the moment map `T*ℍ → sl(2, ℝ)*`. Results:

* `chargeN_const`, `chargeA_const`, `chargeX_const`: conservation along a geodesic.
* `charge_form_eq_zero`: the particle lies on the zero set of `N(x² + y²) − 2Ax + X`, so its path
  is the semicircle whose endpoints are the roots of the binary quadratic form
  `Q(τ) = Nτ² − 2Aτ + X`.
* `casimir_eq`: `A² − NX = (ẋ² + ẏ²)/y²`, twice the kinetic energy (the discriminant of `Q` over 4).
* `height_sq_mul_le`: `N²y² ≤ A² − NX`. The height is bounded by the energy unless `N = 0`, when
  the particle runs into the cusp.
* `charges_T`, `charges_S`: on the orbifold `SL(2, ℤ)\ℍ` the charges are defined only up to the
  action of `SL(2, ℤ)`, which moves them as binary quadratic forms (Gauss's action).
* `casimir_T`, `casimir_S`: the energy (discriminant) is a true invariant of the orbifold.
* `angMomI_S`, `angMomRho_ST`: the angular momenta about the elliptic points, `J_i = N + X` and
  `J_ρ = N + A + X`, are fixed by the rotations of order 2 at `i` and of order 3 at `ρ`: what
  survives of Noether's rotational charge at the orbifold's cone points.

Classical: the moment map of `SL(2, ℝ)` on `ℍ` and geodesics as quadratic forms go back to Gauss's
reduction theory; the correspondence of closed geodesics on the modular surface with classes of
indefinite binary quadratic forms is in Sarnak, *Class numbers of indefinite binary quadratic
forms*, J. Number Theory 15 (1982).
-/

@[expose] public section

namespace TauTrack.SiegelNoether.NoetherOrbifold

/-- Noether charge of translations `τ ↦ τ + b`. -/
noncomputable def chargeN (_x y u _v : ℝ) : ℝ := u / y ^ 2

/-- Noether charge of dilations `τ ↦ λτ`. -/
noncomputable def chargeA (x y u v : ℝ) : ℝ := (x * u + y * v) / y ^ 2

/-- Noether charge of the parabolics `τ ↦ τ/(1 − bτ)` fixing `0`. -/
noncomputable def chargeX (x y u v : ℝ) : ℝ := ((x ^ 2 - y ^ 2) * u + 2 * x * y * v) / y ^ 2

/-- The orbit lies on the charge's quadratic form: `N(x² + y²) − 2Ax + X = 0`. -/
theorem charge_form_eq_zero (x y u v : ℝ) (hy : y ≠ 0) :
    chargeN x y u v * (x ^ 2 + y ^ 2) - 2 * chargeA x y u v * x + chargeX x y u v = 0 := by
  unfold chargeN chargeA chargeX
  field_simp
  ring

/-- The Casimir is the energy: `A² − NX = (u² + v²)/y²`. -/
theorem casimir_eq (x y u v : ℝ) (hy : y ≠ 0) :
    chargeA x y u v ^ 2 - chargeN x y u v * chargeX x y u v = (u ^ 2 + v ^ 2) / y ^ 2 := by
  unfold chargeN chargeA chargeX
  field_simp
  ring

/-- Height bound: `N² y² ≤ A² − NX`. -/
theorem height_sq_mul_le (x y u v : ℝ) (hy : y ≠ 0) :
    chargeN x y u v ^ 2 * y ^ 2 ≤
      chargeA x y u v ^ 2 - chargeN x y u v * chargeX x y u v := by
  have h := charge_form_eq_zero x y u v hy
  set N := chargeN x y u v
  set A := chargeA x y u v
  set X := chargeX x y u v
  have : A ^ 2 - N * X - N ^ 2 * y ^ 2 = (N * x - A) ^ 2 := by
    have hX : X = 2 * A * x - N * (x ^ 2 + y ^ 2) := by linarith
    rw [hX]; ring
  nlinarith [sq_nonneg (N * x - A)]

/-! ### Conservation along geodesics -/

section Geodesic

variable {x y u v : ℝ → ℝ}

/-- The geodesic equations of `(dx² + dy²)/y²`, with `u = ẋ`, `v = ẏ`. -/
structure IsGeodesic (x y u v : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < y t
  dx : ∀ t, HasDerivAt x (u t) t
  dy : ∀ t, HasDerivAt y (v t) t
  du : ∀ t, HasDerivAt u (2 * u t * v t / y t) t
  dv : ∀ t, HasDerivAt v ((v t ^ 2 - u t ^ 2) / y t) t

/-- Witness: the vertical geodesic `τ(t) = i eᵗ` (a run into the cusp, `N = 0`). -/
theorem isGeodesic_vertical :
    IsGeodesic (fun _ => 0) Real.exp (fun _ => 0) Real.exp where
  pos := Real.exp_pos
  dx _ := hasDerivAt_const _ _
  dy t := Real.hasDerivAt_exp t
  du t := by simpa using hasDerivAt_const t (0 : ℝ)
  dv t := by
    convert Real.hasDerivAt_exp t using 1
    field_simp; ring

theorem hasDerivAt_chargeN (hg : IsGeodesic x y u v) (t : ℝ) :
    HasDerivAt (fun t => chargeN (x t) (y t) (u t) (v t)) 0 t := by
  have hy := (hg.pos t).ne'
  have h := (hg.du t).div ((hg.dy t).pow 2) (pow_ne_zero 2 hy)
  convert h using 1 <;> simp only [chargeN, Pi.pow_apply, Nat.cast_ofNat] <;>
    first | rfl | (field_simp; ring)

theorem hasDerivAt_chargeA (hg : IsGeodesic x y u v) (t : ℝ) :
    HasDerivAt (fun t => chargeA (x t) (y t) (u t) (v t)) 0 t := by
  have hy := (hg.pos t).ne'
  have h := (((hg.dx t).mul (hg.du t)).add ((hg.dy t).mul (hg.dv t))).div ((hg.dy t).pow 2)
    (pow_ne_zero 2 hy)
  convert h using 1 <;>
    simp only [chargeA, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat] <;>
    first | rfl | (field_simp; ring)

theorem hasDerivAt_chargeX (hg : IsGeodesic x y u v) (t : ℝ) :
    HasDerivAt (fun t => chargeX (x t) (y t) (u t) (v t)) 0 t := by
  have hy := (hg.pos t).ne'
  have h := (((((hg.dx t).pow 2).sub ((hg.dy t).pow 2)).mul (hg.du t)).add
    ((((hg.dx t).const_mul 2).mul (hg.dy t)).mul (hg.dv t))).div ((hg.dy t).pow 2)
    (pow_ne_zero 2 hy)
  convert h using 1 <;>
    simp only [chargeX, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Nat.cast_ofNat] <;>
    first | rfl | (field_simp; ring)

private theorem const_of_hasDerivAt_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

theorem chargeN_const (hg : IsGeodesic x y u v) (t : ℝ) :
    chargeN (x t) (y t) (u t) (v t) = chargeN (x 0) (y 0) (u 0) (v 0) :=
  const_of_hasDerivAt_zero (fun s => hasDerivAt_chargeN hg s) t

theorem chargeA_const (hg : IsGeodesic x y u v) (t : ℝ) :
    chargeA (x t) (y t) (u t) (v t) = chargeA (x 0) (y 0) (u 0) (v 0) :=
  const_of_hasDerivAt_zero (fun s => hasDerivAt_chargeA hg s) t

theorem chargeX_const (hg : IsGeodesic x y u v) (t : ℝ) :
    chargeX (x t) (y t) (u t) (v t) = chargeX (x 0) (y 0) (u 0) (v 0) :=
  const_of_hasDerivAt_zero (fun s => hasDerivAt_chargeX hg s) t

/-- Along a geodesic the height is bounded by the conserved charges for all time:
`N₀² y(t)² ≤ A₀² − N₀X₀`. With `N₀ ≠ 0` the particle never reaches the cusp. -/
theorem height_bound (hg : IsGeodesic x y u v) (t : ℝ) :
    chargeN (x 0) (y 0) (u 0) (v 0) ^ 2 * y t ^ 2 ≤
      chargeA (x 0) (y 0) (u 0) (v 0) ^ 2 -
        chargeN (x 0) (y 0) (u 0) (v 0) * chargeX (x 0) (y 0) (u 0) (v 0) := by
  rw [← chargeN_const hg t, ← chargeA_const hg t, ← chargeX_const hg t]
  exact height_sq_mul_le _ _ _ _ (hg.pos t).ne'

end Geodesic

/-! ### The orbifold: `SL(2, ℤ)` acts on the charges as on binary quadratic forms -/

/-- `T : τ ↦ τ + 1` moves the charges as `Q(τ) ↦ Q(τ + 1)`. -/
theorem charges_T (x y u v : ℝ) (hy : y ≠ 0) :
    chargeN (x + 1) y u v = chargeN x y u v ∧
    chargeA (x + 1) y u v = chargeA x y u v + chargeN x y u v ∧
    chargeX (x + 1) y u v =
      chargeX x y u v + 2 * chargeA x y u v + chargeN x y u v := by
  unfold chargeN chargeA chargeX
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp <;> ring

/-- Image of `(τ, τ̇)` under `S : τ ↦ −1/τ`, in real coordinates (`τ̇ ↦ τ̇/τ²`). -/
noncomputable def sMap (x y u v : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let r := x ^ 2 + y ^ 2
  (-x / r, y / r, (u * (x ^ 2 - y ^ 2) + 2 * x * y * v) / r ^ 2,
    (v * (x ^ 2 - y ^ 2) - 2 * x * y * u) / r ^ 2)

/-- `S : τ ↦ −1/τ` moves the charges as `(N, A, X) ↦ (X, −A, N)`. -/
theorem charges_S (x y u v : ℝ) (hy : y ≠ 0) :
    let p := sMap x y u v
    chargeN p.1 p.2.1 p.2.2.1 p.2.2.2 = chargeX x y u v ∧
    chargeA p.1 p.2.1 p.2.2.1 p.2.2.2 = -chargeA x y u v ∧
    chargeX p.1 p.2.1 p.2.2.1 p.2.2.2 = chargeN x y u v := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  simp only [sMap, chargeN, chargeA, chargeX]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The energy (discriminant) is invariant under `T`. -/
theorem casimir_T (x y u v : ℝ) (hy : y ≠ 0) :
    chargeA (x + 1) y u v ^ 2 - chargeN (x + 1) y u v * chargeX (x + 1) y u v =
      chargeA x y u v ^ 2 - chargeN x y u v * chargeX x y u v := by
  obtain ⟨h1, h2, h3⟩ := charges_T x y u v hy
  rw [h1, h2, h3]; ring

/-- The energy (discriminant) is invariant under `S`. -/
theorem casimir_S (x y u v : ℝ) (hy : y ≠ 0) :
    let p := sMap x y u v
    chargeA p.1 p.2.1 p.2.2.1 p.2.2.2 ^ 2 -
        chargeN p.1 p.2.1 p.2.2.1 p.2.2.2 * chargeX p.1 p.2.1 p.2.2.1 p.2.2.2 =
      chargeA x y u v ^ 2 - chargeN x y u v * chargeX x y u v := by
  obtain ⟨h1, h2, h3⟩ := charges_S x y u v hy
  intro p
  rw [h1, h2, h3]; ring

/-- Angular momentum about `i`, `J_i = N + X`, is fixed by `S`, the rotation of order 2 at `i`. -/
theorem angMomI_S (x y u v : ℝ) (hy : y ≠ 0) :
    let p := sMap x y u v
    chargeN p.1 p.2.1 p.2.2.1 p.2.2.2 + chargeX p.1 p.2.1 p.2.2.1 p.2.2.2 =
      chargeN x y u v + chargeX x y u v := by
  obtain ⟨h1, -, h3⟩ := charges_S x y u v hy
  intro p
  rw [h1, h3]; ring

/-- Angular momentum about `ρ`, `J_ρ = N + A + X`, is fixed by `ST : τ ↦ −1/(τ + 1)`, the
rotation of order 3 at `ρ = e^{2πi/3}`. -/
theorem angMomRho_ST (x y u v : ℝ) (hy : y ≠ 0) :
    let p := sMap (x + 1) y u v
    chargeN p.1 p.2.1 p.2.2.1 p.2.2.2 + chargeA p.1 p.2.1 p.2.2.1 p.2.2.2 +
        chargeX p.1 p.2.1 p.2.2.1 p.2.2.2 =
      chargeN x y u v + chargeA x y u v + chargeX x y u v := by
  obtain ⟨h1, h2, h3⟩ := charges_S (x + 1) y u v hy
  obtain ⟨g1, g2, g3⟩ := charges_T x y u v hy
  intro p
  rw [h1, h2, h3, g1, g2, g3]; ring

end TauTrack.SiegelNoether.NoetherOrbifold
