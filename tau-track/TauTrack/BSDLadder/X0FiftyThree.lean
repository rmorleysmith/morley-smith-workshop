module

public import TauTrack.BSDLadder.Newform53
public import TauTrack.BSDLadder.ThetaParam

/-!
# `X₀(53)` and 53a1: the parametrization by theta series and its weight-20 identity

Let `θ_j = Σ r_j(2m) qᵐ ∈ ℤ⟦q⟧` be the theta series of the lattices `I_1⁻¹ I_j`, `j = 0, …, 4`, of
level 53 (`lat`), `φ = θ_1 − θ_2 = 2f₅₃` (`phi53`), and

* `F = (θ_1 − θ_2)² = 4q² − 8q³ − 20q⁴ + ⋯` (`F53`, the terms `table.cF`),
* `G = −8θ_0² + 2θ_0θ_1 + 2θ_0θ_2 − 2θ_0θ_3 + 8θ_0θ_4 − θ_1² − 2θ_1θ_2 − θ_1θ_3 + θ_1θ_4 − θ_2²
     − θ_2θ_3 + θ_2θ_4 + 6θ_3θ_4 = 4 − 4q − 16q² − 12q³ + ⋯` (`G53`, the terms `table.cG`).

With `θ = q d/dq` put `h = F·θG − G·θF` and `I = 4G³ − 3G²F + 2GF² + F³`.

* `rel53`: **the identity `4h² = φ²·F·(4G³ − 3G²F + 2GF² + F³)` in `ℤ⟦q⟧`**. For `x = G/F` and
  `2y + x + 1 = h/(F²f₅₃)` it is `(2y + x + 1)² = 4x³ − 3x² + 2x + 1`, that is
  `y² + xy + y = x³ − x²` (53a1), and `q dx/dq = f₅₃·(2y + x + 1)`.
  Here `x = q⁻² + q⁻¹ + 3 + 4q + 7q² + 10q³ + ⋯`.
* `valid`: the table of `ThetaParam` for these data is valid: the theta series up to `q⁹⁰`
  (`Theta53.lean`), and the two kernel checks of the Kronecker certificate at the base `2¹³⁹`:
  `B⁹¹` divides the evaluation of `S = 4h² − φ²·F·I`, and the `ℓ¹` bound of `S` is below `B`.
  `90 = ⌊20·54/12⌋` is Sturm's bound of `M₂₀(Γ₀(53))`.
* `coeff_zero_F53`, `coeff_one_F53`, `coeff_two_F53`, `constantCoeff_G53`, `coeff_phi53_eq`:
  `F = 4q² + ⋯`, `G = 4 + ⋯`, and the coefficients of `φ` are twice those of `newform53`.

`G` was found by exact linear algebra: `G = 4xf²` lies in the span of the products `θ_iθ_j`
(of dimension 12; `M₄(Γ₀(53))` has dimension 15), where `x` solves `θx = f·(2y + x + 1)` on the
curve; the identity was checked in exact arithmetic up to `q³⁰⁰`
(`scripts/numerics/level53_61_lean.py`).

No named inputs.

Classical sources: M. Eichler (1955) and A. Pizer (1980) for the theta series of the maximal
order of level 53; J. Sturm (1987); B. Mazur and P. Swinnerton-Dyer, *Arithmetic of Weil curves*,
Invent. Math. 25 (1974), for parametrizations by `X₀(N)` (`[memory]`). Templates:
`X0FortyThreeShells.lean`, `X0FortyThreeCurve.lean`; general statements: `ThetaParam.lean`.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.Level53

open TauTrack.Siegel TauTrack.GrossZagier.PrimeLevelDuality.Level53 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine TauTrack.BSDLadder

/-! ## The data -/

/-- The lattice `I_1⁻¹ I_k`, indexed by `ℕ` (`I_1⁻¹ I_4` past 4). -/
def lat : ℕ → EvenQuatGram 53
  | 0 => g_1_0
  | 1 => g_1_1
  | 2 => g_1_2
  | 3 => g_1_3
  | _ => g_1_4

/-- **The table of the parametrization of 53a1**: the theta series of the five lattices up to
`q⁹⁰`, `F = (θ_1 − θ_2)²`, `G`, `φ = θ_1 − θ_2`, the cubic `4x³ − 3x² + 2x + 1`, and the base
`2¹³⁹`. -/
def table : ThetaParam.Table where
  K := 5
  M := 90
  sh := fun k ↦ [sh53_0, sh53_1, sh53_2, sh53_3, sh53_4].getD k []
  cF := [(1, 1, 1), (1, 2, -2), (2, 2, 1)]
  cG := [(0, 0, -8), (0, 1, 2), (0, 2, 2), (0, 3, -2), (0, 4, 8), (1, 1, -1), (1, 2, -2),
    (1, 3, -1), (1, 4, 1), (2, 2, -1), (2, 3, -1), (2, 4, 1), (3, 4, 6)]
  i₁ := 1
  i₂ := 2
  b₂ := -3
  c₄ := 2
  b₆ := 1
  BB := 2 ^ 139

theorem agree53 : ∀ k < table.K, AgreeTo table.M (Kronecker.thetaZ (lat k)) (zN (table.sh k)) := by
  intro k hk
  change k < 5 at hk
  interval_cases k
  exacts [agree53_0, agree53_1, agree53_2, agree53_3, agree53_4]

set_option maxRecDepth 100000 in
theorem length_sh53 : ∀ k < table.K, (table.sh k).length = table.M + 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`B⁹¹` divides the evaluation of `S`** (kernel). -/
theorem eS_mod : table.eS % table.BB ^ (table.M + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The `ℓ¹` bound of `S` is below `B`** (kernel). -/
theorem mS_lt : table.mS < table.BB := by decide +kernel

/-- **The table is valid**: the Kronecker certificate of the weight-20 identity up to `q⁹⁰`. -/
theorem valid : table.Valid lat where
  agree := agree53
  length := length_sh53
  cF_lt := by decide
  cG_lt := by decide
  i₁_lt := by decide
  i₂_lt := by decide
  eS_mod := eS_mod
  mS_lt := mS_lt

/-! ## The series and the identity -/

/-- `φ = θ_1 − θ_2 = 2f₅₃`. -/
noncomputable abbrev phi53 : ℤ⟦X⟧ := ThetaParam.phiZ lat table

/-- `F = φ² = 4q² − 8q³ − 20q⁴ + ⋯`, of weight 4. -/
noncomputable abbrev F53 : ℤ⟦X⟧ := ThetaParam.FZ lat table

/-- `G = 4 − 4q − 16q² − 12q³ + ⋯`, of weight 4; `x = G/F`. -/
noncomputable abbrev G53 : ℤ⟦X⟧ := ThetaParam.GZ lat table

/-- **The weight-20 identity `4h² = φ²·F·(4G³ − 3G²F + 2GF² + F³)` in `ℤ⟦q⟧`**,
`h = F·θG − G·θF`: the equation `y² + xy + y = x³ − x²` of 53a1 for `x = G/F`,
`2y + x + 1 = h/(F²f₅₃)`. By the Kronecker certificate up to `q⁹⁰` and Sturm's bound in
`M₂₀(Γ₀(53))`. -/
theorem rel53 :
    4 * (F53 * Szpiro.Cartier.theta G53 - G53 * Szpiro.Cartier.theta F53) ^ 2 =
      phi53 ^ 2 * (F53 * (4 * G53 ^ 3 + C (-3) * G53 ^ 2 * F53 + C 2 * G53 * F53 ^ 2 +
        C 1 * F53 ^ 3)) :=
  ThetaParam.rel prime_53 valid (by decide)

/-! ## Low coefficients -/

set_option maxRecDepth 100000 in
theorem pairC_cF : ∀ n ≤ 2, table.pairC table.cF n = zT [0, 0, 4] n := by decide +kernel

set_option maxRecDepth 100000 in
theorem pairC_cG : table.pairC table.cG 0 = 4 := by decide +kernel

theorem coeff_zero_F53 : coeff 0 F53 = 0 := by
  rw [ThetaParam.coeff_FZ valid (by decide), pairC_cF 0 (by norm_num)]
  rfl

theorem coeff_one_F53 : coeff 1 F53 = 0 := by
  rw [ThetaParam.coeff_FZ valid (by decide), pairC_cF 1 (by norm_num)]
  rfl

theorem coeff_two_F53 : coeff 2 F53 = 4 := by
  rw [ThetaParam.coeff_FZ valid (by decide), pairC_cF 2 (by norm_num)]
  rfl

theorem constantCoeff_G53 : constantCoeff G53 = 4 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ThetaParam.coeff_GZ valid (by decide), pairC_cG]

/-- The coefficients of `φ = 2f₅₃` are the differences `r_1(2m) − r_2(2m)`. -/
theorem coeff_phi53 (m : ℕ) : coeff m phi53 =
    (g_1_1.lattice.representationNumber (2 * m) : ℤ) -
      g_1_2.lattice.representationNumber (2 * m) :=
  ThetaParam.coeff_phiZ lat table m

/-- `φ = 2f₅₃`: the coefficients of `φ` are twice those of the newform. -/
theorem coeff_phi53_eq (m : ℕ) : ((coeff m phi53 : ℤ) : ℂ) =
    2 * (UpperHalfPlane.qExpansion 1 newform53.toCuspForm).coeff m := by
  rw [qExpansion_newform53_coeff, coeff_phi53]
  push_cast
  ring

end TauTrack.BSDLadder.Level53
