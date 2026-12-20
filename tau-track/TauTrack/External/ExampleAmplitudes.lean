/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Package1719
public import TauTrack.Corners.ShaAmplitude.Package73
public import TauTrack.Corners.ShaAmplitude.Package89
public import TauTrack.Corners.ShaAmplitude.Package113
public import TauTrack.GrossPrime.Q17GrossPrimeD
public import TauTrack.GrossPrime.Q89GrossPrimeD
public import TauTrack.GrossPrime.Q113GrossPrimeD
public import TauTrack.RankLadder.Rung4.Slices

/-!
# Ten twists, eight new amplitude evaluations

The evaluations at −139 and −227 are already available in the inert twist files.
Three more embedding vectors are in the Gross tables. For the other five we use
the same cofactor boxes as the tables. Completing the square in the first
coordinate reduces each check to at most 165 lines through the box.
-/

@[expose] public section

open TauTrack.Siegel.LatticeCholesky TauTrack.RankLadder.Rung4.Slices
open TauTrack.RankLadder.Geometric (boxCheck)

namespace TauTrack.External

private theorem count {S : Matrix (Fin 3) (Fin 3) ℤ} {n : ℤ} {k : ℕ} (x y z : ℕ)
    (hb : boxCheck S n x y z = true) (ha : 0 < S 0 0)
    (hc : ternCountSlices S x y z n = k) : (ternSet S n).ncard = k :=
  (ncard_ternSet_eq_of_sliceCheck x y z hb ha).trans hc

open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.GrossPrime.Q17 in
theorem amplitude17_7 : amp17 (-7) = -2 := by
  rw [amp17, emb17_m7]
  decide +kernel

open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.GrossPrime.Q17 in
theorem amplitude17_431 : amp17 (-431) = -2 := by
  have h : emb17 (-431) = ![30, 32] := by
    funext i
    simp only [emb17, neg_neg]
    fin_cases i
    · exact count 12 5 5 (by decide) (by decide) (by decide +kernel)
    · exact count 8 7 5 (by decide) (by decide) (by decide +kernel)
  rw [amp17, h]
  decide +kernel

open TauTrack.Corners.ShaAmplitude.Level73 TauTrack.GrossPrime.Q73 in
theorem amplitude73_431 : amp73 (-431) = -6 := by
  have h : emb73 (-431) = ![6, 8, 8, 8, 6, 6] := by
    funext i
    simp only [emb73, neg_neg]
    fin_cases i
    · exact count 8 3 2 (by decide) (by decide) (by decide +kernel)
    · exact count 6 4 2 (by decide) (by decide) (by decide +kernel)
    · exact count 4 4 3 (by decide) (by decide) (by decide +kernel)
    · exact count 4 4 3 (by decide) (by decide) (by decide +kernel)
    · exact count 5 3 3 (by decide) (by decide) (by decide +kernel)
    · exact count 5 3 3 (by decide) (by decide) (by decide +kernel)
  rw [amp73, h]
  decide +kernel

open TauTrack.Corners.ShaAmplitude.Level89 TauTrack.GrossPrime.Q89 in
theorem amplitude89_431 : amp89 (-431) = 2 := by
  have h : emb89 (-431) = ![12, 8, 6, 6, 4, 2, 4, 8] := by
    funext i
    simp only [emb89, neg_neg]
    fin_cases i
    · exact count 12 2 2 (by decide) (by decide) (by decide +kernel)
    · exact count 6 3 2 (by decide) (by decide) (by decide +kernel)
    · exact count 4 3 3 (by decide) (by decide) (by decide +kernel)
    · exact count 4 3 3 (by decide) (by decide) (by decide +kernel)
    · exact count 5 4 2 (by decide) (by decide) (by decide +kernel)
    · exact count 5 4 2 (by decide) (by decide) (by decide +kernel)
    · exact count 5 4 2 (by decide) (by decide) (by decide +kernel)
    · exact count 7 3 2 (by decide) (by decide) (by decide +kernel)
  rw [amp89, h]
  decide +kernel

open TauTrack.Corners.ShaAmplitude.Level113 TauTrack.GrossPrime.Q113 in
theorem amplitude113_431 : amp113 (-431) = 6 := by
  have h : emb113 (-431) = ![6, 4, 4, 4, 4, 6, 6, 4, 4, 4] := by
    funext i
    simp only [emb113, neg_neg]
    fin_cases i
    · exact count 12 1 1 (by decide) (by decide) (by decide +kernel)
    · exact count 6 3 1 (by decide) (by decide) (by decide +kernel)
    · exact count 3 3 3 (by decide) (by decide) (by decide +kernel)
    · exact count 3 3 3 (by decide) (by decide) (by decide +kernel)
    · exact count 4 4 1 (by decide) (by decide) (by decide +kernel)
    · exact count 4 3 2 (by decide) (by decide) (by decide +kernel)
    · exact count 4 3 2 (by decide) (by decide) (by decide +kernel)
    · exact count 4 4 1 (by decide) (by decide) (by decide +kernel)
    · exact count 4 3 2 (by decide) (by decide) (by decide +kernel)
    · exact count 4 3 2 (by decide) (by decide) (by decide +kernel)
  rw [amp113, h]
  decide +kernel

open TauTrack.Corners.ShaAmplitude.Level73 TauTrack.GrossPrime.Q73 in
theorem amplitude73_631 : amp73 (-631) = 10 := by
  have h : emb73 (-631) = ![6, 4, 2, 2, 6, 6] := by
    funext i
    simp only [emb73, neg_neg]
    fin_cases i
    · exact count 9 4 2 (by decide) (by decide) (by decide +kernel)
    · exact count 7 5 2 (by decide) (by decide) (by decide +kernel)
    · exact count 5 5 4 (by decide) (by decide) (by decide +kernel)
    · exact count 5 5 4 (by decide) (by decide) (by decide +kernel)
    · exact count 6 4 4 (by decide) (by decide) (by decide +kernel)
    · exact count 6 4 4 (by decide) (by decide) (by decide +kernel)
  rw [amp73, h]
  decide +kernel

open TauTrack.Corners.ShaAmplitude.Level89 TauTrack.GrossPrime.Q89 in
theorem amplitude89_23 : amp89 (-23) = -6 := by
  rw [amp89, emb89_m23]
  decide +kernel

open TauTrack.Corners.ShaAmplitude.Level113 TauTrack.GrossPrime.Q113 in
theorem amplitude113_59 : amp113 (-59) = -6 := by
  rw [amp113, emb113_m59]
  decide +kernel

end TauTrack.External
