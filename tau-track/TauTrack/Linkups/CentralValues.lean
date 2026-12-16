import TauTrack.Linkups.GrossPeriods
import TauTrack.CentralValue32.TunnellConstant

/-!
# One shape for three central-value formulas: 11a1, 37b1 and 32a2

Three central-value formulas of the corpus have one shape. For a newform `f` of weight 2 on
`Γ₀(N)`, a constant `c` and an integer-valued `m`, say that `f` **has a central-value formula** if

  `√|D| · L(f ⊗ χ_D, 1) = c · m(D)²`

for every negative fundamental discriminant `D` in an admissible class (`HasCentralValueFormula`).
Then:

* `hasCentralValueFormula_eta11`: 11a1, `D` inert at 11, `c = π · Re w`, `m` Gross's
  `grossM11` (Gross 1987, with the Riemann bilinear relation of `Linkups.GrossPeriods`);
* `hasCentralValueFormula_cusp37b`: 37b1, `D` inert at 37, `c = 2π · Ω_b`, `m` Gross's `grossM`;
* `hasCentralValueFormula_eta32`: 32a2, `|D|` squarefree and `≡ 3 (mod 8)`, `c = ϖ/4` (`ϖ` the
  lemniscate constant), `m(D)` the `|D|`-th coefficient of Tunnell's theta series
  (`CentralValue32.tunnell_central_value_mod8_eq_3`, STRUCTURES 1.262).

The first two come from definite quaternion algebras ramified at `N` and `∞` through Gross's
optimal embeddings; the third from the Hurwitz-type order of level 32 through Tunnell's ternary
forms. All three are Waldspurger's theorem in the form `L(f ⊗ χ_D, 1) ∈ c|D|^{−1/2}·ℤ²`.
`centralValueFormulas_three_levels` states them together.
-/

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Real

namespace TauTrack.Linkups.CentralValues

open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.S75.TwistFricke (chiD)

/-- `f ∈ S₂(Γ₀(N))` **has a central-value formula** with constant `c`, integers `m(D)` and
admissible class `adm`: `√|D| · L(f ⊗ χ_D, 1) = c · m(D)²` for every negative fundamental `D` in
the class. -/
def HasCentralValueFormula (N : ℕ) [NeZero N] (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (c : ℂ) (m : ℤ → ℤ) (adm : ∀ D : ℤ, Int.IsFundamentalDiscr D → Prop) : Prop :=
  ∀ (D : ℤ) [NeZero D.natAbs], D < 0 → ∀ hD_fund : Int.IsFundamentalDiscr D, adm D hD_fund →
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
      c * (m D : ℂ) ^ 2

/-- **11a1**: `√|D| · L(f₁₁ ⊗ χ_D, 1) = π · Re w · m₁₁(D)²` for `D` inert at 11. -/
theorem hasCentralValueFormula_eta11 :
    HasCentralValueFormula 11 TauTrack.eta11Form (π * ((TauTrack.Manin.x 3).re : ℂ)) grossM11
      (fun D hD ↦ chiD hD (11 : ZMod D.natAbs) = -1) :=
  fun _ _ hD_neg hD_fund hχ ↦ GrossPeriods.sqrt_mul_L_twist_eta11 hD_neg hD_fund hχ

/-- **37b1**: `√|D| · L(f_b ⊗ χ_D, 1) = 2π · Ω_b · m(D)²` for `D` inert at 37. -/
theorem hasCentralValueFormula_cusp37b :
    HasCentralValueFormula 37 TauTrack.S52.cusp37b (2 * π * Gross37Twists.omegaB) grossM
      (fun D hD ↦ chiD hD (37 : ZMod D.natAbs) = -1) :=
  fun _ _ hD_neg hD_fund hχ ↦ GrossPeriods.sqrt_mul_L_twist_cusp37b hD_neg hD_fund hχ

/-- **32a2 (Tunnell)**: `√n · L(f₃₂ ⊗ χ_{−n}, 1) = (ϖ/4) · a(n)²` for squarefree `n ≡ 3 (mod 8)`,
`a(n)` the coefficients of Tunnell's theta series. -/
theorem hasCentralValueFormula_eta32 :
    HasCentralValueFormula 32 eta32FormGamma0 ((TauCeti.Real.lemniscateConstant / 4 : ℝ) : ℂ)
      (fun D ↦ (TauTrack.Siegel.Tunnell.tunnellSeries 1).coeff D.natAbs)
      (fun D _ ↦ Squarefree D.natAbs ∧ D.natAbs % 8 = 3) := by
  intro D _ hD_neg hD_fund ⟨hsq, h8⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, D = -(n : ℤ) :=
    ⟨D.natAbs, by rw [Int.natCast_natAbs, abs_of_neg hD_neg, neg_neg]⟩
  have hn : (-(n : ℤ)).natAbs = n := by simp
  rw [hn] at hsq h8
  rw [TauTrack.CentralValue32.tunnell_central_value_mod8_eq_3 hsq h8 hD_fund, hn]
  have hpos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqrt : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast
  field_simp
  simp only [hn]
  ring

/-- **The three central-value formulas together** (Gross 1987 at 11 and 37, Tunnell 1983 at 32). -/
theorem centralValueFormulas_three_levels :
    HasCentralValueFormula 11 TauTrack.eta11Form (π * ((TauTrack.Manin.x 3).re : ℂ)) grossM11
        (fun D hD ↦ chiD hD (11 : ZMod D.natAbs) = -1) ∧
      HasCentralValueFormula 37 TauTrack.S52.cusp37b (2 * π * Gross37Twists.omegaB) grossM
        (fun D hD ↦ chiD hD (37 : ZMod D.natAbs) = -1) ∧
      HasCentralValueFormula 32 eta32FormGamma0 ((TauCeti.Real.lemniscateConstant / 4 : ℝ) : ℂ)
        (fun D ↦ (TauTrack.Siegel.Tunnell.tunnellSeries 1).coeff D.natAbs)
        (fun D _ ↦ Squarefree D.natAbs ∧ D.natAbs % 8 = 3) :=
  ⟨hasCentralValueFormula_eta11, hasCentralValueFormula_cusp37b, hasCentralValueFormula_eta32⟩

end TauTrack.Linkups.CentralValues
