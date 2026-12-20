module

public import TauTrack.BSDLadder.GenusOneTheta
public import TauTrack.BSDLadder.Theta19

/-!
# `X₀(19)` is the curve 19a1: the weight-28 identity among theta series

Let `θ_A, θ_B` be the theta series of the lattices `gA = I_1⁻¹ I_1`, `gB = I_0⁻¹ I_1` of level 19
(`Theta19.lean`), `φ = θ_A − θ_B = 2f₁₉` with `f₁₉ = q − 2q³ − 2q⁴ + 3q⁵ − q⁷ + ⋯`, and
`W = θ_A·θ(θ_B) − θ_B·θ(θ_A)` (`θ = q d/dq`). With

  `F = φ³ = 8q³ + ⋯`,  `G = −φ³ − 4θ_Aφ² + 2θ_A²φ − 2W = 8q + ⋯`

(`P19`, in the notation of `GenusOneTheta.lean`), the function `x = G/F = q⁻² + 1 + q + 2q² + ⋯`
on `X₀(19)` and `2y + 1 = h/(F²f₁₉)`, `h = F·θG − G·θF`, satisfy
`y² + y = x³ + x² − 9x − 15` (19a1: `b₂ = 4`, `2b₄ = −36`, `b₆ = −59`) and
`q dx/dq = f₁₉·(2y + 1)`.

* `rel19`: **the identity `4h² = φ²·F·(4G³ + 4G²F − 36GF² − 59F³)` in `ℤ⟦q⟧`**.
* `eS_mod`, `mS_lt`: the two kernel checks of the Kronecker certificate in base `2¹⁸⁰`, for the
  coefficients `q⁰, …, q⁴⁶`; `46 = ⌊28·20/12⌋` is Sturm's bound for `M₂₈(Γ₀(19))`.
* `coeff_one_phiZ`, `coeff_zero_gZ19`, `coeff_one_gZ19`: `φ = 2q + ⋯`, `G = 8q + ⋯`.

The constants were found by exact linear algebra (`scripts/numerics/genus_one_theta_lean.py`,
which also checks the identity to `q³⁰⁰` in exact integers). `X₀(19)` has genus one, and classically
19a1 is the curve `X₀(19)` itself, the parametrization having degree 1 (Ligozat; the degree is
not formalised here: the identity alone is what the later files use).

Classical sources: J. Sturm (1987); G. Ligozat, *Courbes modulaires de genre 1*, Bull. Soc.
Math. France Mém. 43 (1975), for `X₀(19)` (`[memory]`).
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.Level19

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.GenusOne
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)

theorem prime_19 : Nat.Prime 19 := by norm_num

/-- The parametrization of `X₀(19)`: `G = −φ³ − 4θ_Aφ² + 2θ_A²φ − 2W`, and the cubic
`4x³ + 4x² − 36x − 59` of 19a1. -/
def P19 : Params := ⟨-1, -4, 2, -2, 4, -36, -59⟩

/-- The evaluation base `2¹⁸⁰`. -/
def BB : ℤ := 2 ^ 180

set_option maxRecDepth 100000 in
/-- **`B⁴⁷` divides the evaluation of `S = 4h² − φ²·F·I`** (kernel). -/
theorem eS_mod : eS BB shA shB P19 % BB ^ (46 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The `ℓ¹` bound of `S` is below `B`** (kernel). -/
theorem mS_lt : mS BB shA shB P19 < BB := by decide +kernel

/-- **The identity `4h² = φ²·F·(4G³ + 4G²F − 36GF² − 59F³)` in `ℤ⟦q⟧`**: the curve
`y² + y = x³ + x² − 9x − 15` (19a1) in `x = G/F`, `2y + 1 = h/(F²f₁₉)`, and
`q dx/dq = f₁₉·(2y + 1)`. Kronecker certificate to `q⁴⁶`, Sturm's bound in `M₂₈(Γ₀(19))`. -/
theorem rel19 : Rel gA gB P19 :=
  rel_of_coeffs prime_19 (by norm_num)
    (coeffs_of_cert P19 agreeA agreeB length_shA length_shB eS_mod mS_lt)

/-- `φ = 2q + ⋯`. -/
theorem coeff_one_phiZ : coeff 1 (phiZ gA gB) = 2 := by
  rw [phiZ, map_sub, agreeA 1 (by norm_num), agreeB 1 (by norm_num)]
  rfl

/-- `r_A(2m) − r_B(2m) = 2aₘ` for `m ≤ 46`. -/
theorem coeff_phiZ_eq (m : ℕ) (hm : m ≤ 46) : coeff m (phiZ gA gB) = 2 * zT an m := by
  rw [phiZ, map_sub, agreeA m hm, agreeB m hm, sh_sub m hm]

theorem coeff_one_gZ19 : coeff 1 (gZ gA gB P19) = 8 := by
  rw [coeff_one_gZ P19 coeff_one_phiZ]
  rfl

end TauTrack.BSDLadder.Level19
