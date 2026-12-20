/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceDefect
public import TauTrack.Corners.InertTwists.TraceCusp
public import TauTrack.Corners.InertTwists.FrobFour
public import TauTrack.Corners.InertTwists.FrobEight

/-!
# A single test on the cusp order for all four families

The finite-field group has the same 2-part as the order of the Fricke
translation. Halving the point count therefore leaves a nonzero shift
even after multiplication by an odd class number.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
local instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic]

structure CuspTest (M : PrimeModel N V) (q : ℕ) [Fact q.Prime] : Prop where
  two : TwoFixed (V⁄ℚ)
  chart : M.B.twoChart
  shift : ∃ (T : (V⁄ℚ).toAffine.Point) (k : ℤ), M.B.atCusp T ∧ IsOfFinAddOrder T ∧
    (V.map (Int.castRingHom (ZMod q))).frobeniusTrace = 2*k ∧
    ∀ h : ℕ, Odd h → ¬ (addOrderOf T : ℤ) ∣ (((q : ℤ)+1)/2-k) * h

theorem CuspTest.fricke {M : PrimeModel N V} (h : CuspTest M q) : M.B.frickeNeg := by
  obtain ⟨T,_,hc,ht,-⟩ := h.shift
  exact ⟨T,ht,hc⟩

theorem cuspTest_of_two {M : PrimeModel N V} (h4 : q % 4 = 3) (hT : TwoFixed (V⁄ℚ))
    (hC : M.B.twoChart) (hs : ∃ T, M.B.atCusp T ∧ addOrderOf T = 2)
    (ha : (V.map (Int.castRingHom (ZMod q))).frobeniusTrace % 4 = 2) : CuspTest M q := by
  obtain ⟨T,hc,ht⟩ := hs
  let a := (V.map (Int.castRingHom (ZMod q))).frobeniusTrace
  change a % 4 = 2 at ha
  refine ⟨hT,hC,T,a/2,hc,?_,by omega,?_⟩
  · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨addOrderOf T, by omega, addOrderOf_nsmul_eq_zero T⟩
  intro h ho
  rw [ht]
  have he : Odd (((q : ℤ)+1)/2-a/2) := by rw [Int.odd_iff]; omega
  have he' := he.mul (show Odd (h : ℤ) by exact_mod_cast ho)
  rw [Int.odd_iff] at he'
  omega

theorem cuspTest17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q)) :
    CuspTest model17 q := by
  obtain ⟨T,hc,ht⟩ := cusp17
  let a := (curve17a1.map (Int.castRingHom (ZMod q))).frobeniusTrace
  have ha : ((q : ℤ)+1-a) % 8 = 4 := frob_eight17 h4 hi
  refine ⟨twoFixed17,twoChart17,T,a/2,hc,?_,show a = 2*(a/2) by omega,?_⟩
  · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨addOrderOf T, by omega, addOrderOf_nsmul_eq_zero T⟩
  intro h ho
  rw [ht]
  let b := (((q : ℤ)+1)/2-a/2)/2
  have hb : ((q : ℤ)+1)/2-a/2 = 2*b := by unfold b; omega
  have he : Odd b := by rw [Int.odd_iff]; unfold b; omega
  have he' := he.mul (show Odd (h : ℤ) by exact_mod_cast ho)
  rw [Int.odd_iff] at he'
  rw [hb, mul_assoc]
  omega

theorem cuspTest73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q)) :
    CuspTest model73 q :=
  cuspTest_of_two h4 twoFixed73 twoChart73 cusp73 (frobeniusTrace_mod_four73 h4 hi)

theorem cuspTest89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q)) :
    CuspTest model89 q :=
  cuspTest_of_two h4 twoFixed89 twoChart89 cusp89 (frobeniusTrace_mod_four89 h4 hi)

theorem cuspTest113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q)) :
    CuspTest model113 q :=
  cuspTest_of_two h4 twoFixed113 twoChart113 cusp113 (frobeniusTrace_mod_four113 h4 hi)

end TauTrack.Corners.InertTwists
