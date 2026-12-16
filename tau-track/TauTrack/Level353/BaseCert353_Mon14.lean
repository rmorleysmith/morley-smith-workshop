/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon14_Raw
import TauTrack.PrimeLevel.GeneralWeightChart

open UpperHalfPlane hiding I
open ModularForm PowerSeries TauCeti TauCeti.ModularForm
open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge
open TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraBridge
open scoped MatrixGroups ModularForm

namespace TauTrack.Level353

noncomputable section

private theorem fact_prime_cmMon_353_14 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_14

def cmMonZ353_490 : ℤ⟦X⟧ := thetaZ g353_26
def cmMonMF353_490 : ModularForm (Γ 353) 2 := g353_26.thetaForm
theorem map_cmMonZ353_490 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_490 = qExpansion 1 cmMonMF353_490 := by
  simp only [cmMonZ353_490, cmMonMF353_490, map_thetaZ]
theorem tcert_cmMon353_490 : TCert 414 cmMonZ353_490 cmMon353_490 :=
  (tcert_mono tcert_th353_26 (by omega))

def cmMonZ353_491 : ℤ⟦X⟧ := thetaZ g353_27
def cmMonMF353_491 : ModularForm (Γ 353) 2 := g353_27.thetaForm
theorem map_cmMonZ353_491 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_491 = qExpansion 1 cmMonMF353_491 := by
  simp only [cmMonZ353_491, cmMonMF353_491, map_thetaZ]
theorem tcert_cmMon353_491 : TCert 414 cmMonZ353_491 cmMon353_491 :=
  (tcert_mono tcert_th353_27 (by omega))

def cmMonZ353_492 : ℤ⟦X⟧ := thetaZ g353_28
def cmMonMF353_492 : ModularForm (Γ 353) 2 := g353_28.thetaForm
theorem map_cmMonZ353_492 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_492 = qExpansion 1 cmMonMF353_492 := by
  simp only [cmMonZ353_492, cmMonMF353_492, map_thetaZ]
theorem tcert_cmMon353_492 : TCert 414 cmMonZ353_492 cmMon353_492 :=
  (tcert_mono tcert_th353_28 (by omega))

def cmMonZ353_493 : ℤ⟦X⟧ := thetaZ g353_29
def cmMonMF353_493 : ModularForm (Γ 353) 2 := g353_29.thetaForm
theorem map_cmMonZ353_493 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_493 = qExpansion 1 cmMonMF353_493 := by
  simp only [cmMonZ353_493, cmMonMF353_493, map_thetaZ]
theorem tcert_cmMon353_493 : TCert 414 cmMonZ353_493 cmMon353_493 :=
  (tcert_mono tcert_th353_29 (by omega))

end

end TauTrack.Level353
