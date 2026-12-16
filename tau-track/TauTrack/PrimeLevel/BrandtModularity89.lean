/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.BrandtModularity
import TauTrack.TernarySplit.Q89Eigen
import TauTrack.Level89.X089
import TauTrack.Level89.Modularity89

/-!
# Stage 1 verification: `BrandtModularity` on `Q89.form89_0` and `89b1`

Demonstrates `PrimeLevelModularityInput` and `brandt_modularity_of_sturm` on the generated
quaternion Brandt eigenline `Q89.form89_0` (`TernarySplit/Q89Eigen.lean`) and the level-89
Honda parametrisation (`Level89/X089.lean`), deriving without hand-written modularity boilerplate:

* `Q89.form89_0 = Level89.cusp89`;
* `(Level89.E89Q.LFunction n : ℂ) = (qExpansion 1 Q89.form89_0).coeff n` for every `n : ℕ`;
* `Q89.brandt89 m *ᵥ Q89.phi89_0 = (Level89.E89Q.LFunction m : ℚ) • Q89.phi89_0` for every `m : ℕ`.
-/

open UpperHalfPlane hiding I
open Matrix ModularForm WeierstrassCurve PowerSeries TauCeti TauCeti.ModularForm
open TauTrack.PrimeLevel TauTrack.TernarySplit TauTrack.Level89

noncomputable section

namespace TauTrack.PrimeLevel.Examples

private theorem fact_prime_89_ex : Fact (Nat.Prime 89) := ⟨Level89.prime_89⟩
attribute [local instance] fact_prime_89_ex

/-- `PrimeLevelModularityInput 89` for `89b1` (`[1, 1, 0, 4, 5]`), built from `table89.toHeckeEigenCut`
and the Honda parametrisation `(phi89, F89, G89)` of `X089`. -/
def modularityInput89 : PrimeLevelModularityInput 89 Level89.curve89 where
  cut := toHeckeEigenCutOfTable Level89.table89
  disc_exp := 2
  disc_exp_pos := by norm_num
  disc_exp_lt := by norm_num
  Δ_natAbs := by rw [Level89.Δ_curve89]; norm_num
  φ := Level89.phi89
  F := Level89.F89
  G := Level89.G89
  lead_c := 154440
  coeff_φ_eq := Level89.coeff_phi89_eq
  coeff_F_0 := Level89.coeff_F89_zero
  coeff_F_1 := Level89.coeff_F89_one
  coeff_F_2 := Level89.coeff_F89_two
  coeff_G_0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact Level89.coeff_G89_zero
  rel := by
    have hb2 : Level89.curve89.b₂ = 5 := by norm_num [WeierstrassCurve.b₂]
    have hb4 : 2 * Level89.curve89.b₄ = 16 := by norm_num [WeierstrassCurve.b₄]
    have hb6 : Level89.curve89.b₆ = 20 := by norm_num [WeierstrassCurve.b₆]
    rw [hb2, hb4, hb6]
    exact Level89.rel89
  trace_level := Level89.frobeniusTrace_curve89_level
  coeff_level := Level89.coeff_cusp89_level
  trace_bad := fun {p} _ _ _ ↦ Level89.traces89 p

/-- **Brandt eigenline modularity for `89b1`**: links `TernarySplit.Q89.form89_0` to `E89Q.LFunction`
and `Q89.brandt89 m *ᵥ Q89.phi89_0 = E89Q.LFunction m • Q89.phi89_0` for all `m : ℕ`. -/
theorem brandt_modularity_89b1 :
    Q89.form89_0 = Level89.cusp89 ∧
      (∀ n : ℕ, (Level89.E89Q.LFunction n : ℂ) = (qExpansion 1 Q89.form89_0).coeff n) ∧
      (∀ m : ℕ, Q89.brandt89 m *ᵥ Q89.phi89_0 = (Level89.E89Q.LFunction m : ℚ) • Q89.phi89_0) := by
  have hsturm : ∀ m < 2 * (89 + 1) / 12 + 1,
      (qExpansion 1 modularityInput89.cut.f).coeff m = (Q89.thetaData89.lam Q89.psi89_0 0 m : ℂ) := by
    intro m hm
    have hm15 : m ≤ 15 := by omega
    change (qExpansion 1 Level89.cusp89).coeff m = (Q89.lam89_0 m : ℂ)
    rw [Level89.qExpansion_cusp89_coeff_eq m (by omega), Q89.lam89_0_eq m hm15]
    have htab : Level89.an89.getD m 0 = Q89.lamList89_0.getD m 0 := by
      revert m hm15; decide +kernel
    rw [htab]
    norm_cast
  have h := modularityInput89.brandt_modularity_of_sturm Q89.thetaData89 Q89.psi89_0
    Q89.sum_psi89_0 0 Q89.psi89_0_ne Q89.brandt89_mulVec_phi89_0 hsturm
  exact h

end TauTrack.PrimeLevel.Examples
