/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.NeumannSetzer.Family
public import TauTrack.Level89.Saturation89
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all TauTrack.NeumannSetzer.Descent
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `89b1` and `89b2`

Instantiates the uniform Neumann–Setzer theorem `NeumannSetzer.strongBSD_neumannSetzer_family_light`
at `k = 1` (`N = 89 = (4·(1) + 1)² + 64`) to obtain unconditional `FormalConjectures.StrongBSD`
for `89b1 = [1, 1, 0, 4, 5]` and `89b2 = [1, 1, 0, -1, 0]` with no hypotheses.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauTrack.NeumannSetzer TauTrack.HeegnerDenom TauTrack.BSDBridge
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level89

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
theorem fact_prime_89_bsd : Fact (Nat.Prime 89) := ⟨prime_89⟩
theorem isElliptic_nsE1_89 : (nsE1 1).IsElliptic := isElliptic_nsE1 1
theorem isElliptic_nsE2_89 : (nsE2 1).IsElliptic := isElliptic_nsE2 1
attribute [local instance] fact_prime_89_bsd isElliptic_nsE1_89 isElliptic_nsE2_89

/-- **Unconditional Strong BSD for `nsE1 1` and `nsE2 1` (`N = 89`)**,
obtained directly from the Neumann–Setzer symbolic family theorem. -/
theorem strongBSD_ns_89_pair :
    (Module.finrank ℤ (nsE1 1).toAffine.Point = 0 ∧
      (nsE1 1).sha = ⊥ ∧
      (nsE1 1).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE1 1).toAffine) ∧
    (Module.finrank ℤ (nsE2 1).toAffine.Point = 0 ∧
      (nsE2 1).sha = ⊥ ∧
      (nsE2 1).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 1).toAffine) :=
  strongBSD_neumannSetzer_family_light (k := 1) (N := 89) (by norm_num)
    denom89 fricke89_fd fricke89_fd_T₀_ne_zero bezout89
    (fun {q} _ hq _ ↦ heckeT_cusp89_prime hq)
    (fun {q} _ _ ↦ traces89 q)
    L89_re_pos L89_re_lt_three_halves
    finrank_Kneg2 heckeBaseOne89
    (fun {p} hp hp2 ↦ yK89_not_mem_nsmul hp hp2)

abbrev curve89b1 : WeierstrassCurve ℤ := ⟨1, 1, 0, 4, 5⟩
abbrev E89b1Q : WeierstrassCurve ℚ := curve89b1.baseChange ℚ
abbrev curve89b2 : WeierstrassCurve ℤ := ⟨1, 1, 0, -1, 0⟩
abbrev E89b2Q : WeierstrassCurve ℚ := curve89b2.baseChange ℚ

instance isElliptic_E89b1Q : E89b1Q.IsElliptic := isElliptic_nsE1 1
instance isElliptic_E89b2Q : E89b2Q.IsElliptic := isElliptic_nsE2 1

theorem strongBSD_curve89b1_full :
    Module.finrank ℤ E89b1Q.toAffine.Point = 0 ∧
      E89b1Q.sha = ⊥ ∧
      E89b1Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E89b1Q.toAffine :=
  strongBSD_ns_89_pair.1

theorem strongBSD_curve89b2_full :
    Module.finrank ℤ E89b2Q.toAffine.Point = 0 ∧
      E89b2Q.sha = ⊥ ∧
      E89b2Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E89b2Q.toAffine :=
  strongBSD_ns_89_pair.2

/-- **Unconditional `FormalConjectures.StrongBSD` for `89b1 = [1, 1, 0, 4, 5]`**. -/
theorem strongBSD_curve89b1 : FormalConjectures.StrongBSD E89b1Q.toAffine :=
  strongBSD_curve89b1_full.2.2.2

/-- **Unconditional `FormalConjectures.StrongBSD` for `89b2 = [1, 1, 0, -1, 0]`**. -/
theorem strongBSD_curve89b2 : FormalConjectures.StrongBSD E89b2Q.toAffine :=
  strongBSD_curve89b2_full.2.2.2

end TauTrack.Level89
