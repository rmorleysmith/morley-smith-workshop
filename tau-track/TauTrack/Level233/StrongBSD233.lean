/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.NeumannSetzer.Family
import TauTrack.Level233.Saturation233

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `233a1` and `233a2`

Instantiates the uniform Neumann–Setzer theorem `NeumannSetzer.strongBSD_neumannSetzer_family_light`
at `k = 3` (`N = 233 = (4·(3) + 1)² + 64`) to obtain unconditional `FormalConjectures.StrongBSD`
for `233a1 = [1, 0, 1, 0, 11]` and `233a2 = [1, 0, 1, -5, 3]` with no hypotheses.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauTrack.NeumannSetzer TauTrack.HeegnerDenom TauTrack.BSDBridge
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level233

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
private theorem fact_prime_233_bsd : Fact (Nat.Prime 233) := ⟨prime_233⟩
private theorem isElliptic_nsE1_233 : (nsE1 3).IsElliptic := isElliptic_nsE1 3
private theorem isElliptic_nsE2_233 : (nsE2 3).IsElliptic := isElliptic_nsE2 3
attribute [local instance] fact_prime_233_bsd isElliptic_nsE1_233 isElliptic_nsE2_233

/-- **Unconditional Strong BSD for `nsE1 3` and `nsE2 3` (`N = 233`)**,
obtained directly from the Neumann–Setzer symbolic family theorem. -/
theorem strongBSD_ns_233_pair :
    (Module.finrank ℤ (nsE1 3).toAffine.Point = 0 ∧
      (nsE1 3).sha = ⊥ ∧
      (nsE1 3).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE1 3).toAffine) ∧
    (Module.finrank ℤ (nsE2 3).toAffine.Point = 0 ∧
      (nsE2 3).sha = ⊥ ∧
      (nsE2 3).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 3).toAffine) :=
  strongBSD_neumannSetzer_family_light (k := 3) (N := 233) (by norm_num)
    denom233 fricke233_fd fricke233_fd_T₀_ne_zero bezout233
    (fun {q} _ hq _ ↦ heckeT_cusp233_prime hq)
    (fun {q} _ _ ↦ traces233 q)
    L233_re_pos L233_re_lt_three_halves
    finrank_Kneg2 heckeBaseOne233
    (fun {p} hp hp2 ↦ yK233_not_mem_nsmul hp hp2)

/-- LMFDB/Cremona minimal model `233a1 = [1, 0, 1, 0, 11]`. -/
abbrev curve233a1 : WeierstrassCurve ℤ := ⟨1, 0, 1, 0, 11⟩
abbrev E233a1Q : WeierstrassCurve ℚ := curve233a1.baseChange ℚ

/-- LMFDB/Cremona minimal model `233a2 = [1, 0, 1, -5, 3]`. -/
abbrev curve233a2 : WeierstrassCurve ℤ := ⟨1, 0, 1, -5, 3⟩
abbrev E233a2Q : WeierstrassCurve ℚ := curve233a2.baseChange ℚ

private theorem vc_233a1 : (⟨1, -1, 0, 1⟩ : VariableChange ℚ) • nsE1 3 = E233a1Q := by
  ext <;> simp [nsE1, nsCurve1, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

private theorem vc_233a2 : (⟨1, -1, 0, 1⟩ : VariableChange ℚ) • nsE2 3 = E233a2Q := by
  ext <;> simp [nsE2, nsCurve2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

instance isElliptic_E233a1Q : E233a1Q.IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact IsUnit.mk0 _ (by norm_num)

instance isElliptic_E233a2Q : E233a2Q.IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact IsUnit.mk0 _ (by norm_num)

theorem strongBSD_curve233a1_full :
    Module.finrank ℤ E233a1Q.toAffine.Point = 0 ∧
      E233a1Q.sha = ⊥ ∧
      E233a1Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E233a1Q.toAffine :=
  @strongBSD_of_variableChange (nsE1 3) E233a1Q
    (isElliptic_nsE1 3) isElliptic_E233a1Q
    ⟨1, -1, 0, 1⟩ vc_233a1
    strongBSD_ns_233_pair.1.1 strongBSD_ns_233_pair.1.2.1 strongBSD_ns_233_pair.1.2.2.1
    denom233.base.exists_isContinuationOn_univ

theorem strongBSD_curve233a2_full :
    Module.finrank ℤ E233a2Q.toAffine.Point = 0 ∧
      E233a2Q.sha = ⊥ ∧
      E233a2Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E233a2Q.toAffine :=
  @strongBSD_of_variableChange (nsE2 3) E233a2Q
    (isElliptic_nsE2 3) isElliptic_E233a2Q
    ⟨1, -1, 0, 1⟩ vc_233a2
    strongBSD_ns_233_pair.2.1 strongBSD_ns_233_pair.2.2.1 strongBSD_ns_233_pair.2.2.2.1
    ((TauTrack.IsogenyBSD.exists_isContinuationOn_univ_iff_of_isogeny
      (isogeny_ns 3 (N := 233) (by norm_num))).mp denom233.base.exists_isContinuationOn_univ)

/-- **Unconditional `FormalConjectures.StrongBSD` for `233a1 = [1, 0, 1, 0, 11]`**. -/
theorem strongBSD_curve233a1 : FormalConjectures.StrongBSD E233a1Q.toAffine :=
  strongBSD_curve233a1_full.2.2.2

/-- **Unconditional `FormalConjectures.StrongBSD` for `233a2 = [1, 0, 1, -5, 3]`**. -/
theorem strongBSD_curve233a2 : FormalConjectures.StrongBSD E233a2Q.toAffine :=
  strongBSD_curve233a2_full.2.2.2

end TauTrack.Level233
