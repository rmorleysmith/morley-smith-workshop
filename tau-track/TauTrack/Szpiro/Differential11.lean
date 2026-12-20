module

public import TauTrack.BSDLadder.Velu11

/-!
# Vélu's isogeny `11a3 → 11a1` preserves the invariant differential

**Theorem** (Vélu 1971, normalisation). Let `φ : E₃ → E₁` be Vélu's 5-isogeny from
`E₃ = 11a3 : y² + y = x³ − x²` to `E₁ = 11a1 : Y² + Y = X³ − X² − 10X − 20`
(`BSDLadder.Velu11.phi11`). Then `φ^*(dX/(2Y + 1)) = dx/(2y + 1)`
(`pullbackDifferential_phi11`): the constant `c` with `φ^*ω₁ = c·ω₃` is `1`.

## The argument

Vélu's coordinates are `X = N(x)/D(x)²`, `D = x(x − 1)`, `N = x⁵ − 2x⁴ + 3x³ − 2x + 1`, and
`Y = y − (2y + 1)(1/x³ + 1/(x − 1)³ + 1/(x − 1)²)` (S52 `veluX11`, `veluY11`). Write
`r = dX/dx`; then

`r = (x³ − 4x² + 4x − 2)(x³ + x² + x − 1) / (x³(x − 1)³)`  (`D_veluX11`),

and `2Y + 1 = (2y + 1)·r` holds as an identity of rational functions in `x` and `y`, without the
equation of the curve. Hence `dX/(2Y + 1) = r dx/((2y + 1) r) = dx/(2y + 1)`.

## Classical links

* The constant `c = 1` is the input `|α_φ| = 1` of Cassels' formula for the local Kummer ratio
  `[E₁(ℚ_v) : φE₃(ℚ_v)] / #E₃(ℚ_v)[φ] = |α_φ|_v⁻¹ · c_v(E₁)/c_v(E₃)` (Cassels 1965;
  Schaefer 1996, Lemma 3.8). The dual has `φ̂^*ω₃ = 5ω₁`, since `φ ∘ φ̂ = [5]`.
* Read on modular curves, `φ` is `X₁(11) → X₀(11)` and `ω₁ = 2πi f(z) dz` with `f = η(z)²η(11z)²`;
  that the pull-back of `ω₁` is the invariant differential of `X₁(11)` is Stevens' statement that
  `X₁(11)` is the optimal curve for the Manin constant in this isogeny class (Stevens 1989).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti Polynomial

namespace TauTrack.Szpiro.Differential

open TauTrack.S52 TauTrack.BSDLadder.Velu11

local notation "𝐱" => W3.genericX
local notation "𝐲" => W3.genericY
local notation "𝐃" => KaehlerDifferential.D ℚ W3.FunctionField

theorem aeval_genericX_ne_zero {P : ℚ[X]} (hP : P ≠ 0) : aeval 𝐱 P ≠ 0 := fun h ↦
  transcendental_genericX W3 ⟨P, hP, h⟩

/-- Vélu's `X` as a quotient of polynomials in `x`. -/
theorem veluX11_eq_aeval : veluX11 =
    aeval 𝐱 (X ^ 5 - C 2 * X ^ 4 + C 3 * X ^ 3 - C 2 * X + 1 : ℚ[X]) /
      aeval 𝐱 (X ^ 4 - C 2 * X ^ 3 + X ^ 2 : ℚ[X]) := by
  rw [veluX11, velNX11, velD11]
  simp [map_ofNat]
  ring

/-- `r = dX/dx = (x³ − 4x² + 4x − 2)(x³ + x² + x − 1)/(x³(x − 1)³)`. -/
noncomputable def veluR11 : W3.FunctionField :=
  (𝐱 ^ 3 - 4 * 𝐱 ^ 2 + 4 * 𝐱 - 2) * (𝐱 ^ 3 + 𝐱 ^ 2 + 𝐱 - 1) / (𝐱 ^ 3 * (𝐱 - 1) ^ 3)

/-- **`dX = r dx`.** -/
theorem D_veluX11 : 𝐃 veluX11 = veluR11 • 𝐃 𝐱 := by
  rw [veluX11_eq_aeval, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval,
    smul_smul, smul_smul, ← sub_smul, smul_smul, veluR11]
  congr 1
  have h0 := genericX_W3_ne_zero
  have h1 := genericX_W3_sub_one_ne_zero
  have hN : aeval 𝐱 (X ^ 5 - C 2 * X ^ 4 + C 3 * X ^ 3 - C 2 * X + 1 : ℚ[X]) =
      𝐱 ^ 5 - 2 * 𝐱 ^ 4 + 3 * 𝐱 ^ 3 - 2 * 𝐱 + 1 := by simp [map_ofNat]
  have hN' : aeval 𝐱 (derivative (X ^ 5 - C 2 * X ^ 4 + C 3 * X ^ 3 - C 2 * X + 1 : ℚ[X])) =
      5 * 𝐱 ^ 4 - 8 * 𝐱 ^ 3 + 9 * 𝐱 ^ 2 - 2 := by
    simp [map_ofNat]
    ring
  have hQ : aeval 𝐱 (X ^ 4 - C 2 * X ^ 3 + X ^ 2 : ℚ[X]) = (𝐱 * (𝐱 - 1)) ^ 2 := by
    simp [map_ofNat]
    ring
  have hQ' : aeval 𝐱 (derivative (X ^ 4 - C 2 * X ^ 3 + X ^ 2 : ℚ[X])) =
      4 * 𝐱 ^ 3 - 6 * 𝐱 ^ 2 + 2 * 𝐱 := by
    simp [map_ofNat]
    ring
  rw [hN, hN', hQ, hQ']
  field_simp
  ring

theorem veluR11_ne_zero : veluR11 ≠ 0 := by
  have h0 := genericX_W3_ne_zero
  have h1 := genericX_W3_sub_one_ne_zero
  have hA : 𝐱 ^ 3 - 4 * 𝐱 ^ 2 + 4 * 𝐱 - 2 ≠ 0 := by
    have h := aeval_genericX_ne_zero (P := X ^ 3 - C 4 * X ^ 2 + C 4 * X - C 2) (fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      simp at this)
    simpa [map_ofNat] using h
  have hB : 𝐱 ^ 3 + 𝐱 ^ 2 + 𝐱 - 1 ≠ 0 := by
    have h := aeval_genericX_ne_zero (P := X ^ 3 + X ^ 2 + X - 1) (fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      simp at this)
    simpa using h
  rw [veluR11]
  exact div_ne_zero (mul_ne_zero hA hB) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))

/-- **`2Y + 1 = (2y + 1)·r`**, an identity of rational functions. -/
theorem two_mul_veluY11_add_one : 2 * veluY11 + 1 = (2 * 𝐲 + 1) * veluR11 := by
  have h0 := genericX_W3_ne_zero
  have h1 := genericX_W3_sub_one_ne_zero
  rw [veluY11, velNY11, velD11, veluR11]
  field_simp
  ring

theorem two_mul_genericY_add_one_ne_zero : 2 * 𝐲 + 1 ≠ 0 := by
  have h := invariantDifferentialDenom_ne_zero W3
  rw [invariantDifferentialDenom_def] at h
  simpa using h

/-- **Vélu's isogeny preserves the invariant differential**: `φ^*(dX/(2Y + 1)) = dx/(2y + 1)`. -/
theorem pullbackDifferential_veluIsogeny_W3 :
    (veluIsogeny W3 Φ11).pullbackDifferential
        (invariantDifferential (veluCurve W3 Φ11).toAffine) = invariantDifferential W3 := by
  have ha₁ : (veluCurve W3 Φ11).a₁ = 0 := by rw [veluCurve_Φ11]; simp
  have ha₃ : (veluCurve W3 Φ11).a₃ = 1 := by rw [veluCurve_Φ11]; simp
  rw [invariantDifferential_def, invariantDifferential_def, Isogeny.pullbackDifferential_smul,
    Isogeny.pullbackDifferential_D, map_inv₀, invariantDifferentialDenom_def,
    invariantDifferentialDenom_def]
  simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, fieldPullback_veluIsogeny_genericX,
    fieldPullback_veluIsogeny_genericY, veluX_Φ11, veluY_Φ11]
  rw [ha₁, ha₃, D_veluX11, smul_smul]
  have hWa₁ : (W3.a₁ : ℚ) = 0 := by simp
  have hWa₃ : (W3.a₃ : ℚ) = 1 := by simp
  rw [hWa₁, hWa₃]
  congr 1
  simp only [map_zero, map_one, zero_mul, add_zero]
  rw [two_mul_veluY11_add_one, mul_inv, mul_assoc, inv_mul_cancel₀ veluR11_ne_zero, mul_one]

/-- **`φ^*ω₁ = ω₃`** for Vélu's `φ : 11a3 → 11a1`. -/
theorem pullbackDifferential_phi11 :
    phi11.pullbackDifferential (invariantDifferential W1) = invariantDifferential W3 := by
  rw [phi11, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp only [map_smul, pullbackDifferential_veluIsogeny_W3]
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl, one_smul]

end TauTrack.Szpiro.Differential
