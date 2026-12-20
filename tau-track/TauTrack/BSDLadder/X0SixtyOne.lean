module

public import TauTrack.BSDLadder.Newform61
public import TauTrack.BSDLadder.ThetaParam

/-!
# `X₀(61)` and 61a1: the parametrization by theta series and its weight-20 identity

Let `θ_j = Σ r_j(2m) qᵐ ∈ ℤ⟦q⟧` be the theta series of the lattices `I_1⁻¹ I_j`, `j = 0, …, 4`, of
level 61 (`lat`), `φ = θ_1 − θ_2 = 2f₆₁` (`phi61`), and

* `F = (θ_1 − θ_2)² = 4q² − 8q³ − 12q⁴ + ⋯` (`F61`, the terms `table.cF`),
* `G = θ_0² − θ_0θ_1 − θ_0θ_2 + 2θ_0θ_4 − θ_1θ_2 − 3θ_1θ_3 + 3θ_1θ_4 − 3θ_2θ_3 + 3θ_2θ_4 − 3θ_3²
     + 6θ_3θ_4 + θ_4² = 4 − 4q − 12q² − 8q³ + ⋯` (`G61`, the terms `table.cG`).

With `θ = q d/dq` put `h = F·θG − G·θF` and `I = 4G³ + G²F − 8GF² + 4F³`.

* `rel61`: **the identity `4h² = φ²·F·(4G³ + G²F − 8GF² + 4F³)` in `ℤ⟦q⟧`**. For `x = G/F` and
  `2y + x = h/(F²f₆₁)` it is `(2y + x)² = 4x³ + x² − 8x + 4`, that is
  `y² + xy = x³ − 2x + 1` (61a1), and `q dx/dq = f₆₁·(2y + x)`.
  Here `x = q⁻² + q⁻¹ + 2 + 3q + 6q² + 7q³ + ⋯`.
* `valid`: the table of `ThetaParam` for these data is valid: the theta series up to `q¹⁰³`
  (`Theta61.lean`), and the two kernel checks of the Kronecker certificate at the base `2¹⁴⁰`:
  `B¹⁰⁴` divides the evaluation of `S = 4h² − φ²·F·I`, and the `ℓ¹` bound of `S` is below `B`.
  `103 = ⌊20·62/12⌋` is Sturm's bound of `M₂₀(Γ₀(61))`.
* `coeff_zero_F61`, `coeff_one_F61`, `coeff_two_F61`, `constantCoeff_G61`, `coeff_phi61_eq`:
  `F = 4q² + ⋯`, `G = 4 + ⋯`, and the coefficients of `φ` are twice those of `newform61`.

`G` was found by exact linear algebra: `G = 4xf²` lies in the span of the products `θ_iθ_j`
(of dimension 12; `M₄(Γ₀(61))` has dimension 17), where `x` solves `θx = f·(2y + x)` on the
curve; the identity was checked in exact arithmetic up to `q³⁰⁰`
(`scripts/numerics/level53_61_lean.py`).

No named inputs.

Classical sources: M. Eichler (1955) and A. Pizer (1980) for the theta series of the maximal
order of level 61; J. Sturm (1987); B. Mazur and P. Swinnerton-Dyer, *Arithmetic of Weil curves*,
Invent. Math. 25 (1974), for parametrizations by `X₀(N)` (`[memory]`). Templates:
`X0FortyThreeShells.lean`, `X0FortyThreeCurve.lean`; general statements: `ThetaParam.lean`.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.Level61

open TauTrack.Siegel TauTrack.GrossZagier.PrimeLevelDuality.Level61 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine TauTrack.BSDLadder

/-! ## The data -/

/-- The lattice `I_1⁻¹ I_k`, indexed by `ℕ` (`I_1⁻¹ I_4` past 4). -/
def lat : ℕ → EvenQuatGram 61
  | 0 => g_1_0
  | 1 => g_1_1
  | 2 => g_1_2
  | 3 => g_1_3
  | _ => g_1_4

/-- **The table of the parametrization of 61a1**: the theta series of the five lattices up to
`q¹⁰³`, `F = (θ_1 − θ_2)²`, `G`, `φ = θ_1 − θ_2`, the cubic `4x³ + x² − 8x + 4`, and the base
`2¹⁴⁰`. -/
def table : ThetaParam.Table where
  K := 5
  M := 103
  sh := fun k ↦ [sh61_0, sh61_1, sh61_2, sh61_3, sh61_4].getD k []
  cF := [(1, 1, 1), (1, 2, -2), (2, 2, 1)]
  cG := [(0, 0, 1), (0, 1, -1), (0, 2, -1), (0, 4, 2), (1, 2, -1), (1, 3, -3), (1, 4, 3),
    (2, 3, -3), (2, 4, 3), (3, 3, -3), (3, 4, 6), (4, 4, 1)]
  i₁ := 1
  i₂ := 2
  b₂ := 1
  c₄ := -8
  b₆ := 4
  BB := 2 ^ 140

theorem agree61 : ∀ k < table.K, AgreeTo table.M (Kronecker.thetaZ (lat k)) (zN (table.sh k)) := by
  intro k hk
  change k < 5 at hk
  interval_cases k
  exacts [agree61_0, agree61_1, agree61_2, agree61_3, agree61_4]

set_option maxRecDepth 100000 in
theorem length_sh61 : ∀ k < table.K, (table.sh k).length = table.M + 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`B¹⁰⁴` divides the evaluation of `S`** (kernel). -/
theorem eS_mod : table.eS % table.BB ^ (table.M + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The `ℓ¹` bound of `S` is below `B`** (kernel). -/
theorem mS_lt : table.mS < table.BB := by decide +kernel

/-- **The table is valid**: the Kronecker certificate of the weight-20 identity up to `q¹⁰³`. -/
theorem valid : table.Valid lat where
  agree := agree61
  length := length_sh61
  cF_lt := by decide
  cG_lt := by decide
  i₁_lt := by decide
  i₂_lt := by decide
  eS_mod := eS_mod
  mS_lt := mS_lt

/-! ## The series and the identity -/

/-- `φ = θ_1 − θ_2 = 2f₆₁`. -/
noncomputable abbrev phi61 : ℤ⟦X⟧ := ThetaParam.phiZ lat table

/-- `F = φ² = 4q² − 8q³ − 12q⁴ + ⋯`, of weight 4. -/
noncomputable abbrev F61 : ℤ⟦X⟧ := ThetaParam.FZ lat table

/-- `G = 4 − 4q − 12q² − 8q³ + ⋯`, of weight 4; `x = G/F`. -/
noncomputable abbrev G61 : ℤ⟦X⟧ := ThetaParam.GZ lat table

/-- **The weight-20 identity `4h² = φ²·F·(4G³ + G²F − 8GF² + 4F³)` in `ℤ⟦q⟧`**,
`h = F·θG − G·θF`: the equation `y² + xy = x³ − 2x + 1` of 61a1 for `x = G/F`,
`2y + x = h/(F²f₆₁)`. By the Kronecker certificate up to `q¹⁰³` and Sturm's bound in
`M₂₀(Γ₀(61))`. -/
theorem rel61 :
    4 * (F61 * Szpiro.Cartier.theta G61 - G61 * Szpiro.Cartier.theta F61) ^ 2 =
      phi61 ^ 2 * (F61 * (4 * G61 ^ 3 + C 1 * G61 ^ 2 * F61 + C (-8) * G61 * F61 ^ 2 +
        C 4 * F61 ^ 3)) :=
  ThetaParam.rel prime_61 valid (by decide)

/-! ## Low coefficients -/

set_option maxRecDepth 100000 in
theorem pairC_cF : ∀ n ≤ 2, table.pairC table.cF n = zT [0, 0, 4] n := by decide +kernel

set_option maxRecDepth 100000 in
theorem pairC_cG : table.pairC table.cG 0 = 4 := by decide +kernel

theorem coeff_zero_F61 : coeff 0 F61 = 0 := by
  rw [ThetaParam.coeff_FZ valid (by decide), pairC_cF 0 (by norm_num)]
  rfl

theorem coeff_one_F61 : coeff 1 F61 = 0 := by
  rw [ThetaParam.coeff_FZ valid (by decide), pairC_cF 1 (by norm_num)]
  rfl

theorem coeff_two_F61 : coeff 2 F61 = 4 := by
  rw [ThetaParam.coeff_FZ valid (by decide), pairC_cF 2 (by norm_num)]
  rfl

theorem constantCoeff_G61 : constantCoeff G61 = 4 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ThetaParam.coeff_GZ valid (by decide), pairC_cG]

/-- The coefficients of `φ = 2f₆₁` are the differences `r_1(2m) − r_2(2m)`. -/
theorem coeff_phi61 (m : ℕ) : coeff m phi61 =
    (g_1_1.lattice.representationNumber (2 * m) : ℤ) -
      g_1_2.lattice.representationNumber (2 * m) :=
  ThetaParam.coeff_phiZ lat table m

/-- `φ = 2f₆₁`: the coefficients of `φ` are twice those of the newform. -/
theorem coeff_phi61_eq (m : ℕ) : ((coeff m phi61 : ℤ) : ℂ) =
    2 * (UpperHalfPlane.qExpansion 1 newform61.toCuspForm).coeff m := by
  rw [qExpansion_newform61_coeff, coeff_phi61]
  push_cast
  ring

end TauTrack.BSDLadder.Level61
