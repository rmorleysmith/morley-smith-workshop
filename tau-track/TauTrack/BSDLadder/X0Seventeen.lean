module

public import TauTrack.BSDLadder.GenusOneTheta
public import TauTrack.BSDLadder.Theta17

/-!
# `X₀(17)` is the curve 17a1: the weight-28 identity among theta series

Let `θ_A, θ_B` be the theta series of the lattices `gA = I_1⁻¹ I_1`, `gB = I_0⁻¹ I_1` of level 17
(`Theta17.lean`), `φ = θ_A − θ_B = 2f₁₇` with `f₁₇ = q − q² − q⁴ − 2q⁵ + 4q⁷ + ⋯`, and
`W = θ_A·θ(θ_B) − θ_B·θ(θ_A)` (`θ = q d/dq`). With

  `F = φ³ = 8q³ + ⋯`,  `G = −5θ_Aφ² + 2θ_A²φ − 2W = 8q + ⋯`

(`P17`, in the notation of `GenusOneTheta.lean`), the function `x = G/F = q⁻² + q⁻¹ + 1 + q + ⋯`
on `X₀(17)` and `2y + x + 1 = h/(F²f₁₇)`, `h = F·θG − G·θF`, satisfy
`y² + xy + y = x³ − x² − x − 14` (17a1: `b₂ = −3`, `2b₄ = −2`, `b₆ = −55`) and
`q dx/dq = f₁₇·(2y + x + 1)`.

* `rel17`: **the identity `4h² = φ²·F·(4G³ − 3G²F − 2GF² − 55F³)` in `ℤ⟦q⟧`**.
* `eS_mod`, `mS_lt`: the two kernel checks of the Kronecker certificate in base `2¹⁷⁸`, for the
  coefficients `q⁰, …, q⁴²`; `42 = ⌊28·18/12⌋` is Sturm's bound for `M₂₈(Γ₀(17))`.
* `coeff_one_phiZ`, `coeff_phiZ_eq`, `coeff_one_gZ17`: `φ = 2q + ⋯`, `G = 8q + ⋯`.

The constants were found by exact linear algebra (`scripts/numerics/genus_one_theta_lean.py`,
which also checks the identity to `q³⁰⁰` in exact integers). `X₀(17)` has genus one, and classically
17a1 is the curve `X₀(17)` itself, the parametrization having degree 1 (Ligozat; the degree is
not formalised here: the identity alone is what the later files use).

Classical sources: J. Sturm (1987); G. Ligozat, *Courbes modulaires de genre 1*, Bull. Soc.
Math. France Mém. 43 (1975), for `X₀(17)` (`[memory]`).
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.Level17

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.GenusOne
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)

theorem prime_17 : Nat.Prime 17 := by norm_num

/-- The parametrization of `X₀(17)`: `G = −5θ_Aφ² + 2θ_A²φ − 2W`, and the cubic
`4x³ − 3x² − 2x − 55` of 17a1. -/
def P17 : Params := ⟨0, -5, 2, -2, -3, -2, -55⟩

/-- The evaluation base `2¹⁷⁸`. -/
def BB : ℤ := 2 ^ 178

set_option maxRecDepth 100000 in
/-- **`B⁴³` divides the evaluation of `S = 4h² − φ²·F·I`** (kernel). -/
theorem eS_mod : eS BB shA shB P17 % BB ^ (42 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The `ℓ¹` bound of `S` is below `B`** (kernel). -/
theorem mS_lt : mS BB shA shB P17 < BB := by decide +kernel

/-- **The identity `4h² = φ²·F·(4G³ − 3G²F − 2GF² − 55F³)` in `ℤ⟦q⟧`**: the curve
`y² + xy + y = x³ − x² − x − 14` (17a1) in `x = G/F`, `2y + x + 1 = h/(F²f₁₇)`, and
`q dx/dq = f₁₇·(2y + x + 1)`. Kronecker certificate to `q⁴²`, Sturm's bound in
`M₂₈(Γ₀(17))`. -/
theorem rel17 : Rel gA gB P17 :=
  rel_of_coeffs prime_17 (by norm_num)
    (coeffs_of_cert P17 agreeA agreeB length_shA length_shB eS_mod mS_lt)

/-- `φ = 2q + ⋯`. -/
theorem coeff_one_phiZ : coeff 1 (phiZ gA gB) = 2 := by
  rw [phiZ, map_sub, agreeA 1 (by norm_num), agreeB 1 (by norm_num)]
  rfl

/-- `r_A(2m) − r_B(2m) = 2aₘ` for `m ≤ 42`. -/
theorem coeff_phiZ_eq (m : ℕ) (hm : m ≤ 42) : coeff m (phiZ gA gB) = 2 * zT an m := by
  rw [phiZ, map_sub, agreeA m hm, agreeB m hm, sh_sub m hm]

theorem coeff_one_gZ17 : coeff 1 (gZ gA gB P17) = 8 := by
  rw [coeff_one_gZ P17 coeff_one_phiZ]
  rfl

end TauTrack.BSDLadder.Level17
