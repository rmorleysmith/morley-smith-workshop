import TauTrack.Corners.Twists.RankZero
import TauTrack.RankTwoTwist.TwistRule
import TauTrack.RankTwoTwist.PairRule
import TauTrack.Corners.Twists.Inert89
import TauTrack.Corners.Twists.Inert113
import TauTrack.Level89.Modularity89
import TauTrack.Level113.Modularity113

/-!
# The corner twists `89b1 ⊗ χ₋₃` and `113a1 ⊗ χ₋₃`: weak BSD is `rank = 0`

At levels 89 and 113 the hexagonal corner `ρ` has `ψ(c_ρ) ≠ 0`, so `L(f ⊗ χ₋₃, 1) ≠ 0`
(`Q89.central_values_ne_zero_rho_89`, `Q113.central_values_ne_zero_rho_113`), and the corpus has
modularity of the Neumann–Setzer curves `E89Q = [1, 1, 0, 4, 5]` and `E113Q = [1, −2, 0, 4, −7]`
for the same newforms (`modularity_E89Q`, `modularity_E113Q`). The twists by `t² − 4n = −3` are

* `curve801 = [1, −4, 0, 36, −135]`, `Δ = −89² · 3⁶` (conductor 801);
* `curve1017 = [1, 5, 0, 36, 189]`, `Δ = −113² · 3⁶` (conductor 1017).

`LFunction_twist` gives `aₙ = χ₋₃(n) aₙ(E₀)`, and the rank-zero rule gives
`weakBSD_E801_iff`, `weakBSD_E1017_iff`: **weak BSD for the twist is `rank = 0`**,
unconditionally. The rank itself (0, by PARI) needs a 2-descent over the cubic field of each
curve, as `Descent99` does for conductor 99.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic ModularForm UpperHalfPlane
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.BSDBridge.FormalConjectures (WeakBSD)

namespace TauTrack.Corners.Twists.TwistRho

open TauTrack.RankTwoTwist.Rule

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The identity change of variables. -/
def varId : VariableChange ℤ := ⟨1, 0, 0, 0⟩

/-! ### `89b1 ⊗ χ₋₃` -/

/-- **`89b1 ⊗ χ₋₃`**: `y² + xy = x³ − 4x² + 36x − 135`. -/
abbrev curve801 : WeierstrassCurve ℤ := ⟨1, -4, 0, 36, -135⟩

/-- `89b1 ⊗ χ₋₃` over `ℚ`. -/
noncomputable abbrev E801 : WeierstrassCurve ℚ := curve801.baseChange ℚ

theorem Δ_curve801 : curve801.Δ = -5774409 := by simp [Δ, b₂, b₄, b₆, b₈]

theorem twist_curve801 :
    varId • TauTrack.Level89.curve89.quadraticTwistOf 1 1 = curve801 := by
  ext <;> simp [varId, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

theorem frobeniusTrace_two_801 :
    (curve801.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 3 2 *
        (TauTrack.Level89.curve89.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E₈₀₁) = (n/3) aₙ(89b1)`** for every `n`. -/
theorem LFunction_curve801 (m : ℕ) :
    E801.LFunction m = TauTrack.GrossPrime.eulerChi 3 m * TauTrack.Level89.E89Q.LFunction m :=
  LFunction_twist (N := 89) (q := 3) (by norm_num) (by norm_num) (by norm_num) varId (t := 1)
    (n := 1) (by norm_num) twist_curve801
    (fun _ hp hN ↦ TauTrack.Level89.not_dvd_Δ_curve89 hp hN)
    (forall_not_dvd_of_eq_two (a := 2) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curve801]; norm_num)))
    TauTrack.Level89.Δ_curve89_dvd TauTrack.Level89.Δ_curve89_not_dvd
    (by rw [Δ_curve801]; norm_num) (by rw [Δ_curve801]; norm_num)
    (by rw [Δ_curve801]; norm_num) (by simp [c₄, b₂, b₄]) (by rw [Δ_curve801]; norm_num)
    frobeniusTrace_two_801 m

/-- **`aₙ(E₈₀₁) = χ₋₃(n) aₙ(f₈₉)`**. -/
theorem hcoeff_curve801 (n : ℕ) :
    (E801.LFunction n : ℂ) =
      chiD Corner.rho.fund n * (qExpansion 1 TauTrack.Level89.cusp89).coeff n :=
  hcoeff_of_twist (q := 3) (by norm_num) (D := Corner.rho.D) rfl Corner.rho.fund
    TauTrack.Level89.modularity_E89Q LFunction_curve801 n

/-- The rank-zero data of `89b1 ⊗ χ₋₃`. -/
noncomputable def analytic801 : AnalyticRankZeroTwist where
  N := 89
  f := TauTrack.Level89.cusp89
  D := Corner.rho.D
  neZero_D := ⟨by decide⟩
  hD := Corner.rho.fund
  hL := Q89.central_values_ne_zero_rho_89.2
  E := E801
  hcoeff := hcoeff_curve801

/-- **Weak BSD for `89b1 ⊗ χ₋₃` (conductor 801) is `rank = 0`.** -/
theorem weakBSD_E801_iff : WeakBSD E801.toAffine ↔ Module.finrank ℤ E801.toAffine.Point = 0 :=
  weakBSD_iff_finrank_eq_zero_of_twist analytic801

/-! ### `113a1 ⊗ χ₋₃` -/

/-- **`113a1 ⊗ χ₋₃`**: `y² + xy = x³ + 5x² + 36x + 189`. -/
abbrev curve1017 : WeierstrassCurve ℤ := ⟨1, 5, 0, 36, 189⟩

/-- `113a1 ⊗ χ₋₃` over `ℚ`. -/
noncomputable abbrev E1017 : WeierstrassCurve ℚ := curve1017.baseChange ℚ

theorem Δ_curve1017 : curve1017.Δ = -9308601 := by simp [Δ, b₂, b₄, b₆, b₈]

theorem twist_curve1017 :
    varId • TauTrack.Level113.curve113.quadraticTwistOf 1 1 = curve1017 := by
  ext <;> simp [varId, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

theorem frobeniusTrace_two_1017 :
    (curve1017.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 3 2 *
        (TauTrack.Level113.curve113.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E₁₀₁₇) = (n/3) aₙ(113a1)`** for every `n`. -/
theorem LFunction_curve1017 (m : ℕ) :
    E1017.LFunction m = TauTrack.GrossPrime.eulerChi 3 m * TauTrack.Level113.E113Q.LFunction m :=
  LFunction_twist (N := 113) (q := 3) (by norm_num) (by norm_num) (by norm_num) varId (t := 1)
    (n := 1) (by norm_num) twist_curve1017
    (fun _ hp hN ↦ TauTrack.Level113.not_dvd_Δ_curve113 hp hN)
    (forall_not_dvd_of_eq_two (a := 2) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curve1017]; norm_num)))
    TauTrack.Level113.Δ_curve113_dvd TauTrack.Level113.Δ_curve113_not_dvd
    (by rw [Δ_curve1017]; norm_num) (by rw [Δ_curve1017]; norm_num)
    (by rw [Δ_curve1017]; norm_num) (by simp [c₄, b₂, b₄]) (by rw [Δ_curve1017]; norm_num)
    frobeniusTrace_two_1017 m

/-- **`aₙ(E₁₀₁₇) = χ₋₃(n) aₙ(f₁₁₃)`**. -/
theorem hcoeff_curve1017 (n : ℕ) :
    (E1017.LFunction n : ℂ) =
      chiD Corner.rho.fund n * (qExpansion 1 TauTrack.Level113.cusp113).coeff n :=
  hcoeff_of_twist (q := 3) (by norm_num) (D := Corner.rho.D) rfl Corner.rho.fund
    TauTrack.Level113.modularity_E113Q LFunction_curve1017 n

/-- The rank-zero data of `113a1 ⊗ χ₋₃`. -/
noncomputable def analytic1017 : AnalyticRankZeroTwist where
  N := 113
  f := TauTrack.Level113.cusp113
  D := Corner.rho.D
  neZero_D := ⟨by decide⟩
  hD := Corner.rho.fund
  hL := Q113.central_values_ne_zero_rho_113.2
  E := E1017
  hcoeff := hcoeff_curve1017

/-- **Weak BSD for `113a1 ⊗ χ₋₃` (conductor 1017) is `rank = 0`.** -/
theorem weakBSD_E1017_iff :
    WeakBSD E1017.toAffine ↔ Module.finrank ℤ E1017.toAffine.Point = 0 :=
  weakBSD_iff_finrank_eq_zero_of_twist analytic1017

end TauTrack.Corners.Twists.TwistRho
