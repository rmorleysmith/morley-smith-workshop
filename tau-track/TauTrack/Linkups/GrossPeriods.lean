module

public import TauTrack.GrossZagier.Gross37Twists
public import TauTrack.GrossZagier.GrossDefiniteFormula
public import TauTrack.ShimuraKohnen.GaussAllD
public import TauTrack.Manin.Level11Bilinear
public import TauTrack.Manin.Level11Integrality
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import all TauTrack.GrossZagier.Gross37Twists
import all TauTrack.GrossZagier.GrossPoints11
import all TauTrack.GrossZagier.GrossPoints37
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.Heegner.BirchManin
import all TauTrack.LevelEleven.CuspForm
import all TauTrack.Manin.LevelN
import all TauTrack.S52.Cusp37
import all TauTrack.S54.Gauss32
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# Gross's formula in two normalisations: Petersson norms as products of periods

Two forms of Gross's central-value formula are in the corpus.

* The **definite** form (`GrossDefiniteFormula`, STRUCTURES 1.244), for every negative
  fundamental discriminant `D` with `χ_D(N) = −1`:
  `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = c_N · ⟨f, f⟩ · m(D)²`, with `c_11 = 2π²/5` and
  `c_37 = 4π²/3`, the constant a Petersson norm.
* The **modular-symbol** form at `37b1` (`Gross37Twists`, STRUCTURES 1.224), for the 23 rows of
  the table: `g(χ_D) · L(f_b, 1) · L(f_b ⊗ χ_D, 1) = κ · m(D)²`, the constant
  `κ = (2πi/3) Y₂ · 2πi Ω_b` a product of two periods.

Comparing them at one discriminant with `m(D) ≠ 0` (`D = −8`, `m = 2`) identifies the constants,
and gives a **Riemann bilinear relation** for `f_b`:

  `⟨f_b, f_b⟩ = (3 / 2π) · L(f_b, 1) · Ω_b`   (`peterssonInner_cusp37b_eq`),
  `κ = i · (4π²/3) · ⟨f_b, f_b⟩`               (`kappa_eq_peterssonInner`).

At level 11 the Riemann bilinear relation `⟨f, f⟩ = 5κ Re w` is already in the corpus
(`Manin.peterssonInnerCosets_eta11Form`). Fed back into the definite form, each relation removes
the Petersson norm and the factor `L(f, 1)`, and gives **Birch–Manin formulas for every
discriminant**, with the integer `m(D)` of Gross's ternary-form construction squared:

  `√|D| · L(f_b ⊗ χ_D, 1) = 2π · Ω_b · m(D)²`        (`sqrt_mul_L_twist_cusp37b`),
  `√|D| · L(f₁₁ ⊗ χ_D, 1) = π · Re w · m₁₁(D)²`      (`sqrt_mul_L_twist_eta11`),

for every negative fundamental `D` with `χ_D(N) = −1`, not only the 23 rows of the table. This is
the shape of Waldspurger's theorem in Gross's form (Gross, *Heights and the special values of
`L`-series*, 1987): the central twisted value over a period is a square, up to the constant.

`L_eq_of_coe_eq` and `L_twistForm_chiD_eq` identify the two twists in use (the Birch–Manin twist
`Heegner.BirchManin.twistForm` on `Γ₁(N m m)` and the Rankin–Selberg twist
`RankinSelbergOne.twistChiD` on `Γ₁(N |D|²)`), which have the same function on `ℍ`.
-/

@[expose] public section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Real

namespace TauTrack.Linkups.GrossPeriods

open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)

/-! ## The two twists have the same `L`-value -/

/-- Cusp forms of weight `k` on `Γ₁(n)` and `Γ₁(n')`, `n = n'`, with the same function on `ℍ` have
the same `L`-function. -/
theorem L_eq_of_coe_eq {n n' : ℕ} [NeZero n] [NeZero n'] (hn : n = n') {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 n).map (mapGL ℝ)) k) (g : CuspForm ((Gamma1 n').map (mapGL ℝ)) k)
    (h : ⇑f = ⇑g) (s : ℂ) : ModularForm.L hk f s = ModularForm.L hk g s := by
  subst hn
  obtain rfl : f = g := DFunLike.coe_injective h
  rfl

/-- The Birch–Manin twist by `χ_D` and the Rankin–Selberg twist by `χ_D` are the same function. -/
theorem coe_twistForm_chiD {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    ⇑(Heegner.BirchManin.twistForm f (chiD hD)) = ⇑(twistChiD N hD f) := by
  funext τ
  rw [Heegner.BirchManin.twistForm, twistChiD, CuspForm.twist_apply, CuspForm.twist_apply]

/-- `L(f ⊗ χ_D, s)` is the same for the two twists. -/
theorem L_twistForm_chiD_eq {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (s : ℂ) :
    ModularForm.L two_pos (Heegner.BirchManin.twistForm f (chiD hD)) s =
      ModularForm.L two_pos (twistChiD N hD f) s :=
  L_eq_of_coe_eq (by ring) two_pos _ _ (coe_twistForm_chiD hD f) s

/-! ## Level 37: the Petersson norm of `f_b` and Gross's constant `κ` -/

section Level37

open TauTrack.GrossZagier.Gross37Twists

local notation "fb" => TauTrack.S52.cusp37b

/-- The Petersson norm `⟨f_b, f_b⟩` of the `37b1` newform, as in `GrossDefiniteFormula`. -/
local notation "Pb" => peterssonInnerCosetsMF fb (CuspForm.toModularFormₗ fb)

/-- **Riemann bilinear relation for `37b1`**: `⟨f_b, f_b⟩ = (3/2π) · L(f_b, 1) · Ω_b`, from the two
forms of Gross's formula at `D = −8`. -/
theorem peterssonInner_cusp37b_eq :
    Pb = 3 / (2 * π) * ModularForm.L two_pos fb 1 * omegaB := by
  have hD := isFundamentalDiscr_neg_eight
  -- the definite form at `D = -8`
  have hdef := gross_definite_formula_37b (by decide : (-(8 : ℤ)) < 0) hD (chiD_37_neg_eight hD)
  -- the modular-symbol form at `D = -8`
  have hr : ((-(8 : ℤ)).natAbs, 2, 0) ∈ grossTable := by decide
  have hms := gaussSum_mul_L_twist_b hr (chiD hD)
    (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD)
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD)
    (chiD_odd_of_neg (by decide) hD)
  rw [TauTrack.ShimuraKohnen.gaussSum_chiD hD (by decide), L_twistForm_chiD_eq hD fb 1] at hms
  have hm : grossM (-(((-(8 : ℤ)).natAbs : ℕ) : ℤ)) = 2 := grossM_neg_eight
  rw [hm] at hms
  rw [grossM_neg_eight] at hdef
  have h8 : (((-(8 : ℤ)).natAbs : ℕ) : ℝ) = 8 := by norm_num
  rw [h8] at hms hdef
  push_cast at hms hdef
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- `√8 · L(f_b ⊗ χ_{-8}, 1) = 2π · 4 · Ω_b`
  have hT : ((Real.sqrt 8 : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 37 hD fb) 1 =
      2 * π * (4 * omegaB) := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination hms
  have key : (16 * π ^ 2 / 3) * Pb = ModularForm.L two_pos fb 1 * (8 * π * omegaB) := by
    linear_combination -hdef + ModularForm.L two_pos fb 1 * hT
  have key2 : (Pb * (2 * π) - 3 * ModularForm.L two_pos fb 1 * omegaB) * (8 * π) = 0 := by
    linear_combination 3 * key
  have h3 : Pb * (2 * π) = 3 * ModularForm.L two_pos fb 1 * omegaB := by
    rcases mul_eq_zero.mp key2 with h | h
    · linear_combination h
    · exact absurd h (mul_ne_zero (by norm_num) hpi)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hpi)]
  exact h3

/-- The bilinear relation without division: `2π · ⟨f_b, f_b⟩ = 3 · L(f_b, 1) · Ω_b`. -/
theorem two_pi_mul_peterssonInner_cusp37b :
    2 * π * Pb = 3 * ModularForm.L two_pos fb 1 * omegaB := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [peterssonInner_cusp37b_eq]
  field_simp

/-- **Gross's constant is a Petersson norm**: `κ = i · (4π²/3) · ⟨f_b, f_b⟩`. -/
theorem kappa_eq_peterssonInner : kappa = I * (4 * π ^ 2 / 3) * Pb := by
  have hL := L_cusp37b_one
  have hP := two_pi_mul_peterssonInner_cusp37b
  simp only [kappa]
  linear_combination (-(2 * π * I * omegaB)) * hL - (2 * π * I / 3) * hP

/-- **Birch–Manin formula at `37b1` for every discriminant**: for every negative fundamental `D`
with `χ_D(37) = −1`, `√|D| · L(f_b ⊗ χ_D, 1) = 2π · Ω_b · m(D)²`. -/
theorem sqrt_mul_L_twist_cusp37b {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 37 hD_fund fb) 1 =
      2 * π * omegaB * (grossM D : ℂ) ^ 2 := by
  have h := gross_definite_formula_37b hD_neg hD_fund hχ37
  have hP := two_pi_mul_peterssonInner_cusp37b
  apply mul_left_cancel₀ L_cusp37b_one_ne_zero
  linear_combination h + (2 * π / 3 * (grossM D : ℂ) ^ 2) * hP

/-- **Gross's formula in modular-symbol form for every discriminant**: for every negative
fundamental `D` with `χ_D(37) = −1`, `g(χ_D) · L(f_b, 1) · L(f_b ⊗ χ_D, 1) = κ · m(D)²`, with the
Birch–Manin twist of `Gross37Twists`. This extends `gross_formula_37b` from the 23 rows of
`grossTable` to all such `D`. -/
theorem gross_formula_37b_of_isFundamentalDiscr {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    gaussSum (chiD hD_fund) ZMod.stdAddChar * ModularForm.L two_pos fb 1 *
      ModularForm.L two_pos (Heegner.BirchManin.twistForm fb (chiD hD_fund)) 1 =
      kappa * (grossM D : ℂ) ^ 2 := by
  rw [TauTrack.ShimuraKohnen.gaussSum_chiD hD_fund hD_neg, L_twistForm_chiD_eq hD_fund fb 1,
    kappa_eq_peterssonInner]
  have h := gross_definite_formula_37b hD_neg hD_fund hχ37
  linear_combination I * h

end Level37

/-! ## Level 11: the Birch–Manin formula for every discriminant -/

section Level11

open TauTrack.Manin (κ x)

/-- The Petersson norm `⟨f₁₁, f₁₁⟩` of `GrossDefiniteFormula` is the one of `Manin.Level11Bilinear`.
-/
theorem peterssonInnerCosetsMF_eta11Form :
    peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form) =
      CuspForm.peterssonInnerCosets TauTrack.eta11Form TauTrack.eta11Form :=
  by rfl

/-- **Riemann bilinear relation at level 11, with `L(f, 1)`**:
`2π · ⟨f₁₁, f₁₁⟩ = 5 · L(f₁₁, 1) · Re w`, from `⟨f, f⟩ = 5κ Re w` and `L(f, 1) = 2πκ`. -/
theorem two_pi_mul_peterssonInner_eta11 :
    2 * π * peterssonInnerCosetsMF TauTrack.eta11Form
        (CuspForm.toModularFormₗ TauTrack.eta11Form) =
      5 * ModularForm.L two_pos TauTrack.eta11Form 1 * ((x 3).re : ℂ) := by
  rw [peterssonInnerCosetsMF_eta11Form, TauTrack.Manin.peterssonInnerCosets_eta11Form,
    TauTrack.Manin.L_eta11Form_one]
  push_cast
  ring

/-- **Birch–Manin formula at `11a1` for every discriminant**: for every negative fundamental `D`
with `χ_D(11) = −1`, `√|D| · L(f₁₁ ⊗ χ_D, 1) = π · Re w · m₁₁(D)²`, `w = ∫_{−1/3}^0 f₁₁`. -/
theorem sqrt_mul_L_twist_eta11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      π * ((x 3).re : ℂ) * (grossM11 D : ℂ) ^ 2 := by
  have h := gross_definite_formula_11 hD_neg hD_fund hχ11
  have hP := two_pi_mul_peterssonInner_eta11
  apply mul_left_cancel₀ L_eta11_one_ne_zero
  linear_combination h + (π / 5 * (grossM11 D : ℂ) ^ 2) * hP

end Level11


end TauTrack.Linkups.GrossPeriods
