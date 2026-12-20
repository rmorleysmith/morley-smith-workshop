/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FrickeTrace
public import TauTrack.Corners.InertTwists.FrickeTwo
public import TauTrack.GenusOneBSD.PrimeLevelInvariants

/-!
# Retain the exact order of each Fricke translation

The shift on the regular chart at level 17 has order four. The three
two-chart parametrizations retain the order-two shifts of their bridges.
-/

@[expose] public section

open WeierstrassCurve TauTrack.HeegnerBridge.Instances
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
open scoped Classical

namespace TauTrack.Corners.InertTwists

theorem cusp17 : ∃ T : E17Q.toAffine.Point, model17.B.atCusp T ∧ addOrderOf T = 4 :=
  ⟨fricke17.T₀, fricke17.pointC_fricke, TauTrack.GenusOneBSD.addOrderOf_T17⟩

local instance : Fact (Nat.Prime 73) := ⟨TauTrack.Level73.prime_73⟩

theorem cusp73 : ∃ T : E73Q.toAffine.Point, model73.B.atCusp T ∧ addOrderOf T = 2 :=
  ⟨fricke73.T₀, fricke73.param_fricke, addOrderOf_T₀73⟩

private theorem order_two_of_shift {G : Type} [AddCommGroup G] {x : G}
    (h2 : (2 : ℤ) • x = 0) (hx : x ≠ 0) : addOrderOf x = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact addOrderOf_eq_prime (by rwa [two_nsmul, ← two_zsmul]) hx

theorem cusp89 : ∃ T : E89Q.toAffine.Point, model89.B.atCusp T ∧ addOrderOf T = 2 :=
  ⟨fricke89_fd.T₀, fricke89_fd.param_fricke, order_two_of_shift frickeTwo89 fricke89_fd_T₀_ne_zero⟩

theorem cusp113 : ∃ T : E113Q.toAffine.Point, model113.B.atCusp T ∧ addOrderOf T = 2 :=
  ⟨fricke113_fd.T₀, fricke113_fd.param_fricke, order_two_of_shift frickeTwo113 fricke113_fd_T₀_ne_zero⟩

end TauTrack.Corners.InertTwists
