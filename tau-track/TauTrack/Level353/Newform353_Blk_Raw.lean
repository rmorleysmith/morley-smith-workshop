/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.PrimeLevel.PolyTruncExtraPure
import TauTrack.Level353.Blocks353_0
import TauTrack.Level353.Blocks353_1
import TauTrack.Level353.Blocks353_2
import TauTrack.Level353.Blocks353_3
import TauTrack.Level353.Blocks353_4
import TauTrack.Level353.Blocks353_5
import TauTrack.Level353.Blocks353_6
import TauTrack.Level353.Blocks353_7
import TauTrack.Level353.Blocks353_8
import TauTrack.Level353.Blocks353_9
import TauTrack.Level353.Blocks353_10
import TauTrack.Level353.Blocks353_11
import TauTrack.Level353.Blocks353_12
import TauTrack.Level353.Blocks353_13

/-!
# Lightweight Brandt block/eigenvalue certificates for `353a1`
-/

open TauTrack.BSDLadder.Newform389 TauTrack.PrimeLevel.PolyTruncExtraPure

namespace TauTrack.Level353

/-- Left eigenvector `v` for `353a1` on the 19 genus lattices (`d = 3`). -/
def vList353 : List ℤ := [1, -1, -2, 2, 2, -2, -2, 2, 2, 2, -3, 2, -1, -2, 1, -3, -1, 2, 1]

def vFn353 (k : Fin 19) : ℤ := vList353.getD k.val 0

def vNat353 (j : ℕ) : ℤ := if j < 19 then vList353.getD j 0 else 0

theorem sum_v_353 : ∑ k : Fin 19, vFn353 k = 0 := by decide

def lam353 : ℕ → ℤ
  | 2 => -1
  | 3 => 2
  | 5 => 2
  | 7 => -2
  | 11 => 4
  | 13 => 2
  | 17 => 2
  | 19 => 0
  | 23 => 4
  | 29 => 2
  | 31 => 2
  | 37 => 2
  | 41 => -2
  | 43 => 8
  | 47 => -4
  | 53 => -6
  | 59 => -2
  | _ => 0

def blk353 : ℕ → ℕ → List ℤ × List ℤ × List ℕ
  | 2 => blkFn353_2
  | 3 => blkFn353_3
  | 5 => blkFn353_5
  | 7 => blkFn353_7
  | 11 => blkFn353_11
  | 13 => blkFn353_13
  | 17 => blkFn353_17
  | 19 => blkFn353_19
  | 23 => blkFn353_23
  | 29 => blkFn353_29
  | 31 => blkFn353_31
  | 37 => blkFn353_37
  | 41 => blkFn353_41
  | 43 => blkFn353_43
  | 47 => blkFn353_47
  | 53 => blkFn353_53
  | 59 => blkFn353_59
  | _ => fun _ ↦ ([], [], [])

theorem prime_lt_S_353 {p : ℕ} (hp : p.Prime) (hS : p < 60) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59} : Finset ℕ) := by
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

set_option maxRecDepth 100000 in
theorem comb353_2 : checkCombFastP 19 vList353 (-1) (fun i ↦ (blkFn353_2 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_3 : checkCombFastP 19 vList353 2 (fun i ↦ (blkFn353_3 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_5 : checkCombFastP 19 vList353 2 (fun i ↦ (blkFn353_5 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_7 : checkCombFastP 19 vList353 (-2) (fun i ↦ (blkFn353_7 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_11 : checkCombFastP 19 vList353 4 (fun i ↦ (blkFn353_11 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_13 : checkCombFastP 19 vList353 2 (fun i ↦ (blkFn353_13 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_17 : checkCombFastP 19 vList353 2 (fun i ↦ (blkFn353_17 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_19 : checkCombFastP 19 vList353 0 (fun i ↦ (blkFn353_19 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_23 : checkCombFastP 19 vList353 4 (fun i ↦ (blkFn353_23 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_29 : checkCombFastP 19 vList353 2 (fun i ↦ (blkFn353_29 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_31 : checkCombFastP 19 vList353 2 (fun i ↦ (blkFn353_31 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_37 : checkCombFastP 19 vList353 2 (fun i ↦ (blkFn353_37 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_41 : checkCombFastP 19 vList353 (-2) (fun i ↦ (blkFn353_41 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_43 : checkCombFastP 19 vList353 8 (fun i ↦ (blkFn353_43 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_47 : checkCombFastP 19 vList353 (-4) (fun i ↦ (blkFn353_47 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_53 : checkCombFastP 19 vList353 (-6) (fun i ↦ (blkFn353_53 i).2.2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem comb353_59 : checkCombFastP 19 vList353 (-2) (fun i ↦ (blkFn353_59 i).2.2) = true := by
  decide +kernel

private theorem hblk_353_2 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 2 (blkFn353_2 i).1 (blkFn353_2 i).2.1 (blkFn353_2 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_2
  · exact blk353_1_2
  · exact blk353_2_2
  · exact blk353_3_2
  · exact blk353_4_2
  · exact blk353_5_2
  · exact blk353_6_2
  · exact blk353_7_2
  · exact blk353_8_2
  · exact blk353_9_2
  · exact blk353_10_2
  · exact blk353_11_2
  · exact blk353_12_2
  · exact blk353_13_2
  · exact blk353_14_2
  · exact blk353_15_2
  · exact blk353_16_2
  · exact blk353_17_2
  · exact blk353_18_2

private theorem hblk_353_3 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 3 (blkFn353_3 i).1 (blkFn353_3 i).2.1 (blkFn353_3 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_3
  · exact blk353_1_3
  · exact blk353_2_3
  · exact blk353_3_3
  · exact blk353_4_3
  · exact blk353_5_3
  · exact blk353_6_3
  · exact blk353_7_3
  · exact blk353_8_3
  · exact blk353_9_3
  · exact blk353_10_3
  · exact blk353_11_3
  · exact blk353_12_3
  · exact blk353_13_3
  · exact blk353_14_3
  · exact blk353_15_3
  · exact blk353_16_3
  · exact blk353_17_3
  · exact blk353_18_3

private theorem hblk_353_5 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 5 (blkFn353_5 i).1 (blkFn353_5 i).2.1 (blkFn353_5 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_5
  · exact blk353_1_5
  · exact blk353_2_5
  · exact blk353_3_5
  · exact blk353_4_5
  · exact blk353_5_5
  · exact blk353_6_5
  · exact blk353_7_5
  · exact blk353_8_5
  · exact blk353_9_5
  · exact blk353_10_5
  · exact blk353_11_5
  · exact blk353_12_5
  · exact blk353_13_5
  · exact blk353_14_5
  · exact blk353_15_5
  · exact blk353_16_5
  · exact blk353_17_5
  · exact blk353_18_5

private theorem hblk_353_7 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 7 (blkFn353_7 i).1 (blkFn353_7 i).2.1 (blkFn353_7 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_7
  · exact blk353_1_7
  · exact blk353_2_7
  · exact blk353_3_7
  · exact blk353_4_7
  · exact blk353_5_7
  · exact blk353_6_7
  · exact blk353_7_7
  · exact blk353_8_7
  · exact blk353_9_7
  · exact blk353_10_7
  · exact blk353_11_7
  · exact blk353_12_7
  · exact blk353_13_7
  · exact blk353_14_7
  · exact blk353_15_7
  · exact blk353_16_7
  · exact blk353_17_7
  · exact blk353_18_7

private theorem hblk_353_11 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 11 (blkFn353_11 i).1 (blkFn353_11 i).2.1 (blkFn353_11 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_11
  · exact blk353_1_11
  · exact blk353_2_11
  · exact blk353_3_11
  · exact blk353_4_11
  · exact blk353_5_11
  · exact blk353_6_11
  · exact blk353_7_11
  · exact blk353_8_11
  · exact blk353_9_11
  · exact blk353_10_11
  · exact blk353_11_11
  · exact blk353_12_11
  · exact blk353_13_11
  · exact blk353_14_11
  · exact blk353_15_11
  · exact blk353_16_11
  · exact blk353_17_11
  · exact blk353_18_11

private theorem hblk_353_13 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 13 (blkFn353_13 i).1 (blkFn353_13 i).2.1 (blkFn353_13 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_13
  · exact blk353_1_13
  · exact blk353_2_13
  · exact blk353_3_13
  · exact blk353_4_13
  · exact blk353_5_13
  · exact blk353_6_13
  · exact blk353_7_13
  · exact blk353_8_13
  · exact blk353_9_13
  · exact blk353_10_13
  · exact blk353_11_13
  · exact blk353_12_13
  · exact blk353_13_13
  · exact blk353_14_13
  · exact blk353_15_13
  · exact blk353_16_13
  · exact blk353_17_13
  · exact blk353_18_13

private theorem hblk_353_17 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 17 (blkFn353_17 i).1 (blkFn353_17 i).2.1 (blkFn353_17 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_17
  · exact blk353_1_17
  · exact blk353_2_17
  · exact blk353_3_17
  · exact blk353_4_17
  · exact blk353_5_17
  · exact blk353_6_17
  · exact blk353_7_17
  · exact blk353_8_17
  · exact blk353_9_17
  · exact blk353_10_17
  · exact blk353_11_17
  · exact blk353_12_17
  · exact blk353_13_17
  · exact blk353_14_17
  · exact blk353_15_17
  · exact blk353_16_17
  · exact blk353_17_17
  · exact blk353_18_17

private theorem hblk_353_19 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 19 (blkFn353_19 i).1 (blkFn353_19 i).2.1 (blkFn353_19 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_19
  · exact blk353_1_19
  · exact blk353_2_19
  · exact blk353_3_19
  · exact blk353_4_19
  · exact blk353_5_19
  · exact blk353_6_19
  · exact blk353_7_19
  · exact blk353_8_19
  · exact blk353_9_19
  · exact blk353_10_19
  · exact blk353_11_19
  · exact blk353_12_19
  · exact blk353_13_19
  · exact blk353_14_19
  · exact blk353_15_19
  · exact blk353_16_19
  · exact blk353_17_19
  · exact blk353_18_19

private theorem hblk_353_23 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 23 (blkFn353_23 i).1 (blkFn353_23 i).2.1 (blkFn353_23 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_23
  · exact blk353_1_23
  · exact blk353_2_23
  · exact blk353_3_23
  · exact blk353_4_23
  · exact blk353_5_23
  · exact blk353_6_23
  · exact blk353_7_23
  · exact blk353_8_23
  · exact blk353_9_23
  · exact blk353_10_23
  · exact blk353_11_23
  · exact blk353_12_23
  · exact blk353_13_23
  · exact blk353_14_23
  · exact blk353_15_23
  · exact blk353_16_23
  · exact blk353_17_23
  · exact blk353_18_23

private theorem hblk_353_29 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 29 (blkFn353_29 i).1 (blkFn353_29 i).2.1 (blkFn353_29 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_29
  · exact blk353_1_29
  · exact blk353_2_29
  · exact blk353_3_29
  · exact blk353_4_29
  · exact blk353_5_29
  · exact blk353_6_29
  · exact blk353_7_29
  · exact blk353_8_29
  · exact blk353_9_29
  · exact blk353_10_29
  · exact blk353_11_29
  · exact blk353_12_29
  · exact blk353_13_29
  · exact blk353_14_29
  · exact blk353_15_29
  · exact blk353_16_29
  · exact blk353_17_29
  · exact blk353_18_29

private theorem hblk_353_31 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 31 (blkFn353_31 i).1 (blkFn353_31 i).2.1 (blkFn353_31 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_31
  · exact blk353_1_31
  · exact blk353_2_31
  · exact blk353_3_31
  · exact blk353_4_31
  · exact blk353_5_31
  · exact blk353_6_31
  · exact blk353_7_31
  · exact blk353_8_31
  · exact blk353_9_31
  · exact blk353_10_31
  · exact blk353_11_31
  · exact blk353_12_31
  · exact blk353_13_31
  · exact blk353_14_31
  · exact blk353_15_31
  · exact blk353_16_31
  · exact blk353_17_31
  · exact blk353_18_31

private theorem hblk_353_37 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 37 (blkFn353_37 i).1 (blkFn353_37 i).2.1 (blkFn353_37 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_37
  · exact blk353_1_37
  · exact blk353_2_37
  · exact blk353_3_37
  · exact blk353_4_37
  · exact blk353_5_37
  · exact blk353_6_37
  · exact blk353_7_37
  · exact blk353_8_37
  · exact blk353_9_37
  · exact blk353_10_37
  · exact blk353_11_37
  · exact blk353_12_37
  · exact blk353_13_37
  · exact blk353_14_37
  · exact blk353_15_37
  · exact blk353_16_37
  · exact blk353_17_37
  · exact blk353_18_37

private theorem hblk_353_41 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 41 (blkFn353_41 i).1 (blkFn353_41 i).2.1 (blkFn353_41 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_41
  · exact blk353_1_41
  · exact blk353_2_41
  · exact blk353_3_41
  · exact blk353_4_41
  · exact blk353_5_41
  · exact blk353_6_41
  · exact blk353_7_41
  · exact blk353_8_41
  · exact blk353_9_41
  · exact blk353_10_41
  · exact blk353_11_41
  · exact blk353_12_41
  · exact blk353_13_41
  · exact blk353_14_41
  · exact blk353_15_41
  · exact blk353_16_41
  · exact blk353_17_41
  · exact blk353_18_41

private theorem hblk_353_43 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 43 (blkFn353_43 i).1 (blkFn353_43 i).2.1 (blkFn353_43 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_43
  · exact blk353_1_43
  · exact blk353_2_43
  · exact blk353_3_43
  · exact blk353_4_43
  · exact blk353_5_43
  · exact blk353_6_43
  · exact blk353_7_43
  · exact blk353_8_43
  · exact blk353_9_43
  · exact blk353_10_43
  · exact blk353_11_43
  · exact blk353_12_43
  · exact blk353_13_43
  · exact blk353_14_43
  · exact blk353_15_43
  · exact blk353_16_43
  · exact blk353_17_43
  · exact blk353_18_43

private theorem hblk_353_47 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 47 (blkFn353_47 i).1 (blkFn353_47 i).2.1 (blkFn353_47 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_47
  · exact blk353_1_47
  · exact blk353_2_47
  · exact blk353_3_47
  · exact blk353_4_47
  · exact blk353_5_47
  · exact blk353_6_47
  · exact blk353_7_47
  · exact blk353_8_47
  · exact blk353_9_47
  · exact blk353_10_47
  · exact blk353_11_47
  · exact blk353_12_47
  · exact blk353_13_47
  · exact blk353_14_47
  · exact blk353_15_47
  · exact blk353_16_47
  · exact blk353_17_47
  · exact blk353_18_47

private theorem hblk_353_53 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 53 (blkFn353_53 i).1 (blkFn353_53 i).2.1 (blkFn353_53 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_53
  · exact blk353_1_53
  · exact blk353_2_53
  · exact blk353_3_53
  · exact blk353_4_53
  · exact blk353_5_53
  · exact blk353_6_53
  · exact blk353_7_53
  · exact blk353_8_53
  · exact blk353_9_53
  · exact blk353_10_53
  · exact blk353_11_53
  · exact blk353_12_53
  · exact blk353_13_53
  · exact blk353_14_53
  · exact blk353_15_53
  · exact blk353_16_53
  · exact blk353_17_53
  · exact blk353_18_53

private theorem hblk_353_59 (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 59 (blkFn353_59 i).1 (blkFn353_59 i).2.1 (blkFn353_59 i).2.2 = true := by
  interval_cases i
  · exact blk353_0_59
  · exact blk353_1_59
  · exact blk353_2_59
  · exact blk353_3_59
  · exact blk353_4_59
  · exact blk353_5_59
  · exact blk353_6_59
  · exact blk353_7_59
  · exact blk353_8_59
  · exact blk353_9_59
  · exact blk353_10_59
  · exact blk353_11_59
  · exact blk353_12_59
  · exact blk353_13_59
  · exact blk353_14_59
  · exact blk353_15_59
  · exact blk353_16_59
  · exact blk353_17_59
  · exact blk353_18_59

theorem hblk_raw_353 (p : ℕ) (hp : p.Prime) (hS : p < 60) (i : ℕ) (hi : i < 19) (hvi : vFn353 ⟨i, hi⟩ ≠ 0) :
    checkBlock (Gs353 i) Gs353 p (blk353 p i).1 (blk353 p i).2.1 (blk353 p i).2.2 = true := by
  have hmem := prime_lt_S_353 hp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hblk_353_2 i hi hvi
  · exact hblk_353_3 i hi hvi
  · exact hblk_353_5 i hi hvi
  · exact hblk_353_7 i hi hvi
  · exact hblk_353_11 i hi hvi
  · exact hblk_353_13 i hi hvi
  · exact hblk_353_17 i hi hvi
  · exact hblk_353_19 i hi hvi
  · exact hblk_353_23 i hi hvi
  · exact hblk_353_29 i hi hvi
  · exact hblk_353_31 i hi hvi
  · exact hblk_353_37 i hi hvi
  · exact hblk_353_41 i hi hvi
  · exact hblk_353_43 i hi hvi
  · exact hblk_353_47 i hi hvi
  · exact hblk_353_53 i hi hvi
  · exact hblk_353_59 i hi hvi

theorem hcomb_raw_353 (p : ℕ) (hp : p.Prime) (hS : p < 60) :
    checkCombFastP 19 vList353 (lam353 p) (fun i ↦ (blk353 p i).2.2) = true := by
  have hmem := prime_lt_S_353 hp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact comb353_2
  · exact comb353_3
  · exact comb353_5
  · exact comb353_7
  · exact comb353_11
  · exact comb353_13
  · exact comb353_17
  · exact comb353_19
  · exact comb353_23
  · exact comb353_29
  · exact comb353_31
  · exact comb353_37
  · exact comb353_41
  · exact comb353_43
  · exact comb353_47
  · exact comb353_53
  · exact comb353_59

end TauTrack.Level353
