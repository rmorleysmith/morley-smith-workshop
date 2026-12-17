/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.PencilSpectrum

/-!
# Exactly when the original entries lose the twist sign

One adjacent pair already recovers the Frobenius trace. At a good unramified
prime a negative twist sign is invisible in the full matrix exactly at trace zero.
-/

open WeierstrassCurve TauTrack.Hub TauTrack.Siegel TauTrack.S75 TauTrack.Corners.ShaAmplitude

namespace TauTrack.Corners.InertTwists

variable (V U : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime]

theorem countToeplitz_adjacent (p : ℕ) [Fact p.Prime] :
    countToeplitz V p 0 1 = modelTrace V p := by
  obtain ⟨α,β,hs,hm⟩ := exists_add_mul_eq_of_complex (modelTrace V p) (modelDet V p)
  unfold countToeplitz
  rw [show Nat.dist 0 1 = 1 by decide, Nat.zero_min, pow_zero, one_mul,
    ite_eq_right one_ne_zero, ← ghost_ofSeries_modelPoly V p one_ne_zero,
    ghost_modelPoly_eq_pow_add_pow V p hs hm one_ne_zero, pow_one, pow_one, hs]

theorem countToeplitz_eq_iff (hm : modelDet U p = modelDet V p) :
    countToeplitz U p = countToeplitz V p ↔ modelTrace U p = modelTrace V p := by
  constructor
  · intro he
    have h : (modelTrace U p : ℂ) = modelTrace V p := by
      rw [← countToeplitz_adjacent U p, ← countToeplitz_adjacent V p, he]
    exact_mod_cast h
  intro ht
  obtain ⟨α,β,hs,hb⟩ := exists_add_mul_eq_of_complex (modelTrace V p) (modelDet V p)
  have hs' : α + β = modelTrace U p := by rw [ht, hs]
  have hb' : α * β = modelDet U p := by rw [hm, hb]
  funext i j
  unfold countToeplitz
  by_cases hz : Nat.dist i j = 0
  · simp only [hz, ↓reduceIte]
  rw [ite_eq_right hz, ite_eq_right hz, ← ghost_ofSeries_modelPoly U p hz,
    ← ghost_ofSeries_modelPoly V p hz, ghost_modelPoly_eq_pow_add_pow U p hs' hb' hz,
    ghost_modelPoly_eq_pow_add_pow V p hs hb hz]

theorem countToeplitz_twist_eq_iff {D t n : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h : t^2 - 4*n = D) (ho : D % 4 = 1) (hd : ¬ (p : ℤ) ∣ D) (hg : ¬ (p : ℤ) ∣ V.Δ) :
    countToeplitz (V.quadraticTwistOf t n) p = countToeplitz V p ↔
      chiZ hD p = 1 ∨ modelTrace V p = 0 := by
  have hg' : ¬ (p : ℤ) ∣ (V.quadraticTwistOf t n).Δ := by
    rw [Δ_quadraticTwistOf, h]
    have pp := Nat.prime_iff_prime_int.mp hp.out
    exact pp.not_dvd_mul (fun h6 ↦ hd (pp.dvd_of_dvd_pow h6)) hg
  rw [countToeplitz_eq_iff V _ (by simp only [modelDet, ite_eq_right hg, ite_eq_right hg']), modelTrace_eq, modelTrace_eq,
    frobeniusTrace_twist V hD h ho p, ← sub_eq_zero, ← sub_one_mul, mul_eq_zero, sub_eq_zero]

end TauTrack.Corners.InertTwists
