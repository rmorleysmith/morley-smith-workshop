/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.Rule
import TauTrack.RankThree.Neg139.Series
import TauTrack.RankThree.Neg139.Heegner
import TauTrack.Bridge37b.Bridge
import TauTrack.GrossZagier.GrossDefiniteFormula

/-!
# `37b1 ⊗ χ₋₁₃₉` as an instance of the rank-three rule

`E = 37b1 ⊗ χ₋₁₃₉ : y² + y = x³ − x² − 450823x + 112971139`, of conductor `37 · 139² = 714877`.
The fields of a `HeegnerTwistCertificate` for `E`, with `f = f_b = cusp37b` and the period bridge
`bridge37b : X₀(37) → 37b1`:

* `f_b ∣₂ W₃₇ = −f_b` (`Bridge37b.frickeEigen_cusp37b`), root number `+1`;
* `L(f_b, 1) ≠ 0` (`GrossDefiniteFormula.L_cusp37b_one_ne_zero`, Gross's formula at `−3`);
* `χ₋₁₃₉(−37) = (102/139) = −1` (`chi_m139_neg37`), so `f_b ⊗ χ₋₁₃₉` has root number `−1` and
  `L(f_b ⊗ χ₋₁₃₉, 1) = 0` (`L_F_one`), unconditionally;
* `aₙ(E) = χ₋₁₃₉(n) aₙ(f_b)` (`Neg139.Twist`, with the modularity of 37b1,
  `EichlerShimura37b.modularity_37b1`);
* the `L‴` certificate `Σ aₘ K₃(m x) > 0` (`Neg139.Series`);
* `3 ≤ rank E(ℚ)` (`Neg139.Curve`);
* the Heegner system `[37, 3, 1]`, `[185, −71, 7]`, `[185, 151, 31]` with `β = 3`
  (`Neg139.Heegner`).

The fields not proved here are exactly:

* `rank E(ℚ) ≤ 3` (`hrank`): a 2-descent over the cubic field `ℚ(θ)`, `θ³ − 4θ + 2 = 0`, of
  discriminant 148 (the 2-division field of 37b1 and of `E`), with the local conditions at 2, 37
  and 139;
* the finiteness of the order of the Heegner trace `y = Σᵢ param(τ_{Qᵢ}) ∈ 37b1(ℂ)` (`htors`).

* `heegnerCert`: the certificate, given those two fields.
* `weakBSD_EQ_of`: **weak BSD for `E`**, given `rank E(ℚ) ≤ 3`, the torsion of the Heegner trace and
  `GrossZagier bridge37b`.
* `weakBSD_EQ_of_deriv`: **weak BSD for `E`**, given `rank E(ℚ) ≤ 3` and
  `L′(f_b ⊗ χ₋₁₃₉, 1) = 0` (the analytic core, `RankThreeCertificate`).
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic ModularForm
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.S52 (cusp37b)
open TauTrack.BSDLadder.EichlerShimura37b (E37bQ modularity_37b1)
open TauTrack.Bridge37b (bridge37b frickeEigen_cusp37b)

namespace TauTrack.RankThree.Neg139

theorem fund_m139 : Int.IsFundamentalDiscr (-139) := by
  simpa using TauTrack.RankTwoTwist.Rule.isFundamentalDiscr_neg (q := 139) (by norm_num)

instance neZero_m139 : NeZero (-139 : ℤ).natAbs := ⟨by decide⟩

/-- **`χ₋₁₃₉(−37) = (102/139) = −1`.** -/
theorem chi_m139_neg37 :
    fundamentalDiscriminantChar (-139) fund_m139 (-((37 : ℕ) : ZMod (-139 : ℤ).natAbs)) = -1 := by
  rw [TauTrack.RankTwoTwist.Rule.chi_neg_natCast (q := 139) (by norm_num) (by norm_num) fund_m139
    37 102 (by norm_num)]
  decide

/-- **`L(f_b ⊗ χ₋₁₃₉, 1) = 0`**, from the sign `−1` of the functional equation. -/
theorem L_F_one : ModularForm.L two_pos (twistChiD 37 fund_m139 cusp37b) 1 = 0 :=
  L_one_eq_zero (twistChiD_fricke_neg fund_m139 cusp37b
    (fun z ↦ (frickeEigen_cusp37b z).trans (by ring)) (by decide) chi_m139_neg37)

/-- **The certificate of the rank-three rule for `37b1 ⊗ χ₋₁₃₉`**, given the two open fields:
`rank E(ℚ) ≤ 3` and the finiteness of the order of the Heegner trace. -/
noncomputable def heegnerCert (hrank : Module.finrank ℤ EQ.toAffine.Point ≤ 3)
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0) :
    HeegnerTwistCertificate where
  N := 37
  f := cusp37b
  hf z := (frickeEigen_cusp37b z).trans (by ring)
  D := -139
  hD := fund_m139
  hneg := by norm_num
  hcop := by decide
  hχ := chi_m139_neg37
  hL := TauTrack.GrossZagier.GrossDefiniteFormula.L_cusp37b_one_ne_zero
  E := EQ
  hcoeff := TauTrack.RankTwoTwist.Rule.hcoeff_of_twist (q := 139) (by norm_num) (by norm_num)
    fund_m139 modularity_37b1 LFunction_EQ
  hseries := series_pos
  hrank := le_antisymm hrank three_le_finrank_point_EQ
  W := E37bQ
  B := bridge37b
  hB := rfl
  β := 3
  hβ := by decide
  h := 3
  Q := heegnerQ
  hQ := isHeegnerSystem
  htors := htors

/-- **Weak BSD for `E = 37b1 ⊗ χ₋₁₃₉`** from the rank-three rule, given `rank E(ℚ) ≤ 3`, the
finiteness of the order of the Heegner trace on `37b1` over `ℚ(√−139)`, and the Gross–Zagier formula
for `bridge37b`: `ord_{s=1} L(E, s) = rank E(ℚ) = 3`. -/
theorem weakBSD_EQ_of (hrank : Module.finrank ℤ EQ.toAffine.Point ≤ 3)
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0)
    (hGZ : GrossZagier bridge37b) : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_of_heegnerTwistCertificate (heegnerCert hrank htors) hGZ

/-- **Weak BSD for `E = 37b1 ⊗ χ₋₁₃₉`** from the analytic core of the rank-three rule, given
`rank E(ℚ) ≤ 3` and `L′(f_b ⊗ χ₋₁₃₉, 1) = 0`. -/
theorem weakBSD_EQ_of_deriv (hrank : Module.finrank ℤ EQ.toAffine.Point ≤ 3)
    (hL' : deriv (ModularForm.L two_pos (twistChiD 37 fund_m139 cusp37b)) 1 = 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_of_rankThreeCertificate
    { N := 37
      f := cusp37b
      hf := fun z ↦ (frickeEigen_cusp37b z).trans (by ring)
      D := -139
      hD := fund_m139
      hcop := by decide
      hχ := chi_m139_neg37
      hL' := hL'
      E := EQ
      hcoeff := TauTrack.RankTwoTwist.Rule.hcoeff_of_twist (q := 139) (by norm_num) (by norm_num)
        fund_m139 modularity_37b1 LFunction_EQ
      hseries := series_pos
      hrank := le_antisymm hrank three_le_finrank_point_EQ }

end TauTrack.RankThree.Neg139
