module

public import TauTrack.BSDLadder.Theta61
public import TauTrack.BSDLadder.PrimeLevelNewform
public import TauTrack.Siegel.EvenQuatGramCusp
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauTrack.BSDLadder.PrimeLevelNewform
import all TauTrack.Braiding.Parity
import all TauTrack.Hub.ConductorTower
import all TauTrack.S52.Theta37
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Siegel.EvenQuatGramCusp
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# The newform of level 61 with sign `−1` as `(θ_1 − θ_2)/2`, a TauCeti `Newform 61 2`

The quaternion algebra ramified at `61` and `∞` has class number 5; the two-sided prime above 61
exchanges the classes `I_1` and `I_2` (`PrimeLevelDuality/Level61.lean`), and the functions on
the classes that change sign under this exchange form a line. Let `θ_j` be the theta series of the
lattice `g 1 j = I_1⁻¹ I_j`, a modular form of weight 2 on `Γ₀(61)` (`EvenQuatGram.thetaForm`).
The form

  `f₆₁ = (θ_1 − θ_2)/2 = q − q² − 2q³ − q⁴ − 3q⁵ + 2q⁶ + q⁷ + 3q⁸ + q⁹ + 3q¹⁰ − 5q¹¹ + ⋯`

(`an61`, `Theta61.lean`) is the newform of the elliptic curve 61a1, `y² + xy = x³ − 2x + 1`
(`Modularity61.lean` for the comparison with the curve; nothing about the curve is used here).

* `cusp61`: `f₆₁` as a cusp form on `Γ₀(61)` (`EvenQuatGram.halfDiffCusp`: the two theta series
  have the same constant term at both cusps).
* `qExpansion_cusp61_coeff`, `qExpansion_cusp61_coeff_eq`: `aₘ = (r_1(2m) − r_2(2m))/2`, and
  `aₘ = an61[m]` for `m ≤ 103`.
* `table61 : PrimeLevel.TableEigen 61`: the table `an61` with the Hecke relations at
  `p = 2, 3, 5, 7` for the indices below `11 > ⌊2·62/12⌋` (the eigenvalues are `−1, −2, −3, 1`).
* `newform61 : Newform 61 2` (`PrimeLevel.TableEigen.newform`: Sturm's bound, multiplicity one,
  commutativity of the Hecke ring, newness), `coe_newform61`, `newform61_χ`,
  `qExpansion_newform61_coeff_eq`: its coefficients `a₀, …, a₁₀₃`; `a₆₁ = −1`.
* `frickeSign_newform61`: **the Fricke sign is `+1`** (TauCeti's `a_p = −ε_p` at `p = 61`), so
  the sign of the functional equation is `−1` (`rootNumber_newform61`), the analytic rank is odd
  (`odd_analyticRank_newform61`) and **`L(f₆₁, 1) = 0`** (`L_newform61_one`).

No named inputs.

Classical sources: M. Eichler, *Über die Darstellbarkeit von Modulformen durch Thetareihen*,
J. reine angew. Math. 195 (1955); A. Pizer, *An algorithm for computing modular forms on
`Γ₀(N)`*, J. Algebra 64 (1980); J. Sturm, *On the congruence of modular forms* (1987);
A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970) (`[memory]`).
Template: `Newform43.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.BSDLadder.Level61

open TauTrack.Siegel TauTrack.GrossZagier.PrimeLevelDuality.Level61 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

/-! ### The cusp form and its coefficients -/

theorem prime_61 : Nat.Prime 61 := by norm_num

/-- **`f₆₁ = (θ_1 − θ_2)/2`**, a cusp form of weight 2 on `Γ₀(61)`: half the difference of the
theta series of the lattices `I_1⁻¹ I_1` and `I_1⁻¹ I_2`. -/
def cusp61 : CuspForm ((Gamma0 61).map (mapGL ℝ)) 2 := g_1_1.halfDiffCusp g_1_2 prime_61

theorem coe_cusp61 : ⇑cusp61 = ⇑((g 1 1).halfDiff (g 1 2)) := rfl

/-- The coefficients of `f₆₁` are half-differences of representation numbers. -/
theorem qExpansion_cusp61_coeff (m : ℕ) :
    (qExpansion 1 cusp61).coeff m =
      ((g_1_1.lattice.representationNumber (2 * m) : ℂ) -
        g_1_2.lattice.representationNumber (2 * m)) / 2 :=
  g_1_1.qExpansion_halfDiffCusp_coeff g_1_2 prime_61 m

/-- **The coefficients `a₀, …, a₁₀₃` of `f₆₁`**: `q − q² − 2q³ − q⁴ − 3q⁵ + 2q⁶ + ⋯`. -/
theorem qExpansion_cusp61_coeff_eq (m : ℕ) (hm : m ≤ 103) :
    (qExpansion 1 cusp61).coeff m = (an61.getD m 0 : ℤ) := by
  have h1 := agree61_1 m hm
  have h2 := agree61_2 m hm
  rw [coeff_thetaZ] at h1 h2
  have hs := sh61_sub m hm
  rw [← h1, ← h2, zT] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp61_coeff]
  linear_combination hc / 2

/-! ### The table and the newform -/

/-- **The table of `f₆₁`**: the coefficients `an61` up to `q¹⁰³`, with the Hecke relations at
`p = 2, 3, 5, 7` for the indices below 11 (Sturm's bound of `S₂(Γ₀(61))` is `⌊2·62/12⌋ = 10`). -/
def table61 : PrimeLevel.TableEigen 61 where
  f := cusp61
  a := fun m ↦ an61.getD m 0
  S := 11
  M := 103
  prime := prime_61
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff := qExpansion_cusp61_coeff_eq
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide)

/-- **`f₆₁ = (θ_1 − θ_2)/2` as a TauCeti newform of level 61, weight 2, trivial nebentypus.** -/
def newform61 : Newform 61 2 := table61.newform

theorem coe_newform61 : ⇑newform61.toCuspForm = ⇑cusp61 := by rfl

theorem newform61_χ : newform61.χ = 1 := by rfl

/-- The coefficients of the newform are half-differences of representation numbers. -/
theorem qExpansion_newform61_coeff (m : ℕ) :
    (qExpansion 1 newform61.toCuspForm).coeff m =
      ((g_1_1.lattice.representationNumber (2 * m) : ℂ) -
        g_1_2.lattice.representationNumber (2 * m)) / 2 := by
  rw [coe_newform61]
  exact qExpansion_cusp61_coeff m

/-- **The coefficients `a₀, …, a₁₀₃` of the newform.** -/
theorem qExpansion_newform61_coeff_eq (m : ℕ) (hm : m ≤ 103) :
    (qExpansion 1 newform61.toCuspForm).coeff m = (an61.getD m 0 : ℤ) :=
  table61.qExpansion_newform_coeff_eq m hm

theorem qExpansion_newform61_coeff_two : (qExpansion 1 newform61.toCuspForm).coeff 2 = -1 := by
  rw [qExpansion_newform61_coeff_eq 2 (by norm_num)]
  simp [an61]

/-- **`a₆₁ = −1`.** -/
theorem qExpansion_newform61_coeff_61 : (qExpansion 1 newform61.toCuspForm).coeff 61 = -1 := by
  rw [qExpansion_newform61_coeff_eq 61 (by norm_num)]
  simp [an61]

/-! ### The Fricke sign and the central value -/

theorem table61_level_le : 61 ≤ table61.M := by decide

theorem table61_a_level : table61.a 61 = -1 := by decide

/-- **The Fricke sign of `f₆₁` is `+1`**: `a₆₁ = −ε₆₁·(√61)⁰` and `a₆₁ = −1`. -/
theorem frickeSign_newform61 : newform61.frickeSign newform61_χ = 1 :=
  table61.frickeSign_newform table61_level_le table61_a_level

/-- **The sign of the functional equation of `L(f₆₁, s)` is `i²·(+1) = −1`.** -/
theorem rootNumber_newform61 :
    Complex.I ^ (2 : ℤ) * newform61.frickeSign newform61_χ = -1 :=
  table61.rootNumber_newform table61_level_le table61_a_level

/-- **The analytic rank of `f₆₁` is odd**, from the root number `−1` (TauCeti's parity
theorem). -/
theorem odd_analyticRank_newform61 :
    Odd (newform61.analyticRank (by norm_num : (0 : ℤ) < 2)) :=
  table61.odd_analyticRank_newform table61_level_le table61_a_level

/-- **`L(f₆₁, 1) = 0`**: the entire `L`-function of the newform vanishes at the central point. -/
theorem L_newform61_one :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) newform61.toCuspForm 1 = 0 :=
  table61.L_newform_one table61_level_le table61_a_level

end TauTrack.BSDLadder.Level61
