module

public import TauTrack.BSDLadder.Theta53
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
# The newform of level 53 with sign `−1` as `(θ_1 − θ_2)/2`, a TauCeti `Newform 53 2`

The quaternion algebra ramified at `53` and `∞` has class number 5; the two-sided prime above 53
exchanges the classes `I_1` and `I_2` (`PrimeLevelDuality/Level53.lean`), and the functions on
the classes that change sign under this exchange form a line. Let `θ_j` be the theta series of the
lattice `g 1 j = I_1⁻¹ I_j`, a modular form of weight 2 on `Γ₀(53)` (`EvenQuatGram.thetaForm`).
The form

  `f₅₃ = (θ_1 − θ_2)/2 = q − q² − 3q³ − q⁴ + 3q⁶ − 4q⁷ + 3q⁸ + 6q⁹ − 3q¹² − 3q¹³ + ⋯`

(`an53`, `Theta53.lean`) is the newform of the elliptic curve 53a1, `y² + xy + y = x³ − x²`
(`Modularity53.lean` for the comparison with the curve; nothing about the curve is used here).

* `cusp53`: `f₅₃` as a cusp form on `Γ₀(53)` (`EvenQuatGram.halfDiffCusp`: the two theta series
  have the same constant term at both cusps).
* `qExpansion_cusp53_coeff`, `qExpansion_cusp53_coeff_eq`: `aₘ = (r_1(2m) − r_2(2m))/2`, and
  `aₘ = an53[m]` for `m ≤ 90`.
* `table53 : PrimeLevel.TableEigen 53`: the table `an53` with the Hecke relations at
  `p = 2, 3, 5, 7` for the indices below `10 > ⌊2·54/12⌋` (the eigenvalues are `−1, −3, 0, −4`).
* `newform53 : Newform 53 2` (`PrimeLevel.TableEigen.newform`: Sturm's bound, multiplicity one,
  commutativity of the Hecke ring, newness), `coe_newform53`, `newform53_χ`,
  `qExpansion_newform53_coeff_eq`: its coefficients `a₀, …, a₉₀`; `a₅₃ = −1`.
* `frickeSign_newform53`: **the Fricke sign is `+1`** (TauCeti's `a_p = −ε_p` at `p = 53`), so
  the sign of the functional equation is `−1` (`rootNumber_newform53`), the analytic rank is odd
  (`odd_analyticRank_newform53`) and **`L(f₅₃, 1) = 0`** (`L_newform53_one`).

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

namespace TauTrack.BSDLadder.Level53

open TauTrack.Siegel TauTrack.GrossZagier.PrimeLevelDuality.Level53 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

/-! ### The cusp form and its coefficients -/

theorem prime_53 : Nat.Prime 53 := by norm_num

/-- **`f₅₃ = (θ_1 − θ_2)/2`**, a cusp form of weight 2 on `Γ₀(53)`: half the difference of the
theta series of the lattices `I_1⁻¹ I_1` and `I_1⁻¹ I_2`. -/
def cusp53 : CuspForm ((Gamma0 53).map (mapGL ℝ)) 2 := g_1_1.halfDiffCusp g_1_2 prime_53

theorem coe_cusp53 : ⇑cusp53 = ⇑((g 1 1).halfDiff (g 1 2)) := rfl

/-- The coefficients of `f₅₃` are half-differences of representation numbers. -/
theorem qExpansion_cusp53_coeff (m : ℕ) :
    (qExpansion 1 cusp53).coeff m =
      ((g_1_1.lattice.representationNumber (2 * m) : ℂ) -
        g_1_2.lattice.representationNumber (2 * m)) / 2 :=
  g_1_1.qExpansion_halfDiffCusp_coeff g_1_2 prime_53 m

/-- **The coefficients `a₀, …, a₉₀` of `f₅₃`**: `q − q² − 3q³ − q⁴ + 3q⁶ − 4q⁷ + ⋯`. -/
theorem qExpansion_cusp53_coeff_eq (m : ℕ) (hm : m ≤ 90) :
    (qExpansion 1 cusp53).coeff m = (an53.getD m 0 : ℤ) := by
  have h1 := agree53_1 m hm
  have h2 := agree53_2 m hm
  rw [coeff_thetaZ] at h1 h2
  have hs := sh53_sub m hm
  rw [← h1, ← h2, zT] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp53_coeff]
  linear_combination hc / 2

/-! ### The table and the newform -/

/-- **The table of `f₅₃`**: the coefficients `an53` up to `q⁹⁰`, with the Hecke relations at
`p = 2, 3, 5, 7` for the indices below 10 (Sturm's bound of `S₂(Γ₀(53))` is `⌊2·54/12⌋ = 9`). -/
def table53 : PrimeLevel.TableEigen 53 where
  f := cusp53
  a := fun m ↦ an53.getD m 0
  S := 10
  M := 90
  prime := prime_53
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff := qExpansion_cusp53_coeff_eq
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide)

/-- **`f₅₃ = (θ_1 − θ_2)/2` as a TauCeti newform of level 53, weight 2, trivial nebentypus.** -/
def newform53 : Newform 53 2 := table53.newform

theorem coe_newform53 : ⇑newform53.toCuspForm = ⇑cusp53 := by rfl

theorem newform53_χ : newform53.χ = 1 := by rfl

/-- The coefficients of the newform are half-differences of representation numbers. -/
theorem qExpansion_newform53_coeff (m : ℕ) :
    (qExpansion 1 newform53.toCuspForm).coeff m =
      ((g_1_1.lattice.representationNumber (2 * m) : ℂ) -
        g_1_2.lattice.representationNumber (2 * m)) / 2 := by
  rw [coe_newform53]
  exact qExpansion_cusp53_coeff m

/-- **The coefficients `a₀, …, a₉₀` of the newform.** -/
theorem qExpansion_newform53_coeff_eq (m : ℕ) (hm : m ≤ 90) :
    (qExpansion 1 newform53.toCuspForm).coeff m = (an53.getD m 0 : ℤ) :=
  table53.qExpansion_newform_coeff_eq m hm

theorem qExpansion_newform53_coeff_two : (qExpansion 1 newform53.toCuspForm).coeff 2 = -1 := by
  rw [qExpansion_newform53_coeff_eq 2 (by norm_num)]
  simp [an53]

/-- **`a₅₃ = −1`.** -/
theorem qExpansion_newform53_coeff_53 : (qExpansion 1 newform53.toCuspForm).coeff 53 = -1 := by
  rw [qExpansion_newform53_coeff_eq 53 (by norm_num)]
  simp [an53]

/-! ### The Fricke sign and the central value -/

theorem table53_level_le : 53 ≤ table53.M := by decide

theorem table53_a_level : table53.a 53 = -1 := by decide

/-- **The Fricke sign of `f₅₃` is `+1`**: `a₅₃ = −ε₅₃·(√53)⁰` and `a₅₃ = −1`. -/
theorem frickeSign_newform53 : newform53.frickeSign newform53_χ = 1 :=
  table53.frickeSign_newform table53_level_le table53_a_level

/-- **The sign of the functional equation of `L(f₅₃, s)` is `i²·(+1) = −1`.** -/
theorem rootNumber_newform53 :
    Complex.I ^ (2 : ℤ) * newform53.frickeSign newform53_χ = -1 :=
  table53.rootNumber_newform table53_level_le table53_a_level

/-- **The analytic rank of `f₅₃` is odd**, from the root number `−1` (TauCeti's parity
theorem). -/
theorem odd_analyticRank_newform53 :
    Odd (newform53.analyticRank (by norm_num : (0 : ℤ) < 2)) :=
  table53.odd_analyticRank_newform table53_level_le table53_a_level

/-- **`L(f₅₃, 1) = 0`**: the entire `L`-function of the newform vanishes at the central point. -/
theorem L_newform53_one :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) newform53.toCuspForm 1 = 0 :=
  table53.L_newform_one table53_level_le table53_a_level

end TauTrack.BSDLadder.Level53
