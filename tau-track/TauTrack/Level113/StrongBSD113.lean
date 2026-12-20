/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.NeumannSetzer.Family
public import TauTrack.Level113.Saturation113
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all TauTrack.NeumannSetzer.Descent
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `113a1` and `113a2`

Instantiates the uniform Neumann–Setzer theorem `NeumannSetzer.strongBSD_neumannSetzer_family_light`
at `k = -2` (`N = 113 = (4·(-2) + 1)² + 64`) to obtain unconditional `FormalConjectures.StrongBSD`
for `113a1 = [1, 1, 1, 3, -4]` and `113a2 = [1, 1, 1, -2, -2]` with no hypotheses.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauTrack.NeumannSetzer TauTrack.HeegnerDenom TauTrack.BSDBridge
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level113

attribute [local instance] TauTrack.Index11.fact_neg7 TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7
theorem fact_prime_113_bsd : Fact (Nat.Prime 113) := ⟨prime_113⟩
theorem isElliptic_nsE1_113 : (nsE1 (-2)).IsElliptic := isElliptic_nsE1 (-2)
theorem isElliptic_nsE2_113 : (nsE2 (-2)).IsElliptic := isElliptic_nsE2 (-2)
attribute [local instance] fact_prime_113_bsd isElliptic_nsE1_113 isElliptic_nsE2_113

/-- **Unconditional Strong BSD for `nsE1 (-2)` and `nsE2 (-2)` (`N = 113`)**,
obtained directly from the Neumann–Setzer symbolic family theorem. -/
theorem strongBSD_ns_113_pair :
    (Module.finrank ℤ (nsE1 (-2)).toAffine.Point = 0 ∧
      (nsE1 (-2)).sha = ⊥ ∧
      (nsE1 (-2)).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE1 (-2)).toAffine) ∧
    (Module.finrank ℤ (nsE2 (-2)).toAffine.Point = 0 ∧
      (nsE2 (-2)).sha = ⊥ ∧
      (nsE2 (-2)).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 (-2)).toAffine) :=
  strongBSD_neumannSetzer_family_light (k := (-2)) (N := 113) (by norm_num)
    denom113 fricke113_fd fricke113_fd_T₀_ne_zero bezout113
    (fun {q} _ hq _ ↦ heckeT_cusp113_prime hq)
    (fun {q} _ _ ↦ traces113 q)
    L113_re_pos L113_re_lt_three_halves
    finrank_Kneg7 heckeBaseOne113
    (fun {p} hp hp2 ↦ yK113_not_mem_nsmul hp hp2)

/-- LMFDB/Cremona minimal model `113a1 = [1, 1, 1, 3, -4]`. -/
abbrev curve113a1 : WeierstrassCurve ℤ := ⟨1, 1, 1, 3, -4⟩
abbrev E113a1Q : WeierstrassCurve ℚ := curve113a1.baseChange ℚ

/-- LMFDB/Cremona minimal model `113a2 = [1, 1, 1, -2, -2]`. -/
abbrev curve113a2 : WeierstrassCurve ℤ := ⟨1, 1, 1, -2, -2⟩
abbrev E113a2Q : WeierstrassCurve ℚ := curve113a2.baseChange ℚ

private theorem vc_113a1 : (⟨1, 1, 0, 0⟩ : VariableChange ℚ) • nsE1 (-2) = E113a1Q := by
  ext <;> simp [nsE1, nsCurve1, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

private theorem vc_113a2 : (⟨1, 1, 0, 0⟩ : VariableChange ℚ) • nsE2 (-2) = E113a2Q := by
  ext <;> simp [nsE2, nsCurve2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

instance isElliptic_E113a1Q : E113a1Q.IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact IsUnit.mk0 _ (by norm_num)

instance isElliptic_E113a2Q : E113a2Q.IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact IsUnit.mk0 _ (by norm_num)

theorem strongBSD_curve113a1_full :
    Module.finrank ℤ E113a1Q.toAffine.Point = 0 ∧
      E113a1Q.sha = ⊥ ∧
      E113a1Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E113a1Q.toAffine :=
  @strongBSD_of_variableChange (nsE1 (-2)) E113a1Q
    (isElliptic_nsE1 (-2)) isElliptic_E113a1Q
    ⟨1, 1, 0, 0⟩ vc_113a1
    strongBSD_ns_113_pair.1.1 strongBSD_ns_113_pair.1.2.1 strongBSD_ns_113_pair.1.2.2.1
    denom113.base.exists_isContinuationOn_univ

theorem strongBSD_curve113a2_full :
    Module.finrank ℤ E113a2Q.toAffine.Point = 0 ∧
      E113a2Q.sha = ⊥ ∧
      E113a2Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E113a2Q.toAffine :=
  @strongBSD_of_variableChange (nsE2 (-2)) E113a2Q
    (isElliptic_nsE2 (-2)) isElliptic_E113a2Q
    ⟨1, 1, 0, 0⟩ vc_113a2
    strongBSD_ns_113_pair.2.1 strongBSD_ns_113_pair.2.2.1 strongBSD_ns_113_pair.2.2.2.1
    ((TauTrack.IsogenyBSD.exists_isContinuationOn_univ_iff_of_isogeny
      (isogeny_ns (-2) (N := 113) (by norm_num))).mp denom113.base.exists_isContinuationOn_univ)

/-- **Unconditional `FormalConjectures.StrongBSD` for `113a1 = [1, 1, 1, 3, -4]`**. -/
theorem strongBSD_curve113a1 : FormalConjectures.StrongBSD E113a1Q.toAffine :=
  strongBSD_curve113a1_full.2.2.2

/-- **Unconditional `FormalConjectures.StrongBSD` for `113a2 = [1, 1, 1, -2, -2]`**. -/
theorem strongBSD_curve113a2 : FormalConjectures.StrongBSD E113a2Q.toAffine :=
  strongBSD_curve113a2_full.2.2.2

end TauTrack.Level113
