/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_Facts_Raw

/-!
# Zero-import weight-12 Kronecker certificate for `X₀(179) → 179a1` (Sturm 180)
-/

namespace TauTrack.Level179

open TauTrack.HeegnerDenom.BoxSlicePure

def BBx0_179 : Int := 2 ^ 128
def MMx0_179 : Int := BBx0_179 ^ 181

def shX0_179 (k : Nat) : List Nat := (sh179 k).take 181

set_option maxRecDepth 100000 in
theorem length_shX0_179 : ∀ k < 19, (shX0_179 k).length = 181 := by decide +kernel

def Ex0_179 (k : Nat) : Int := packIP BBx0_179 (shX0_179 k)
def Mx0_179 (k : Nat) : Int := packIP 1 (shX0_179 k)
def DEx0_179 (k : Nat) : Int := packDP BBx0_179 0 (shX0_179 k)
def DMx0_179 (k : Nat) : Int := packDP 1 0 (shX0_179 k)

def eB_179_0 : Int := Ex0_179 0
def mB_179_0 : Int := Mx0_179 0
def deB_179_0 : Int := DEx0_179 0
def dmB_179_0 : Int := DMx0_179 0
def eB_179_1 : Int := Ex0_179 1
def mB_179_1 : Int := Mx0_179 1
def deB_179_1 : Int := DEx0_179 1
def dmB_179_1 : Int := DMx0_179 1
def eB_179_2 : Int := Ex0_179 2
def mB_179_2 : Int := Mx0_179 2
def deB_179_2 : Int := DEx0_179 2
def dmB_179_2 : Int := DMx0_179 2
def eB_179_3 : Int := Ex0_179 3
def mB_179_3 : Int := Mx0_179 3
def deB_179_3 : Int := DEx0_179 3
def dmB_179_3 : Int := DMx0_179 3
def eB_179_4 : Int := Ex0_179 4
def mB_179_4 : Int := Mx0_179 4
def deB_179_4 : Int := DEx0_179 4
def dmB_179_4 : Int := DMx0_179 4
def eB_179_5 : Int := Ex0_179 5
def mB_179_5 : Int := Mx0_179 5
def deB_179_5 : Int := DEx0_179 5
def dmB_179_5 : Int := DMx0_179 5
def eB_179_6 : Int := Ex0_179 6
def mB_179_6 : Int := Mx0_179 6
def deB_179_6 : Int := DEx0_179 6
def dmB_179_6 : Int := DMx0_179 6
def eB_179_7 : Int := Ex0_179 7
def mB_179_7 : Int := Mx0_179 7
def deB_179_7 : Int := DEx0_179 7
def dmB_179_7 : Int := DMx0_179 7
def eB_179_8 : Int := Ex0_179 8
def mB_179_8 : Int := Mx0_179 8
def deB_179_8 : Int := DEx0_179 8
def dmB_179_8 : Int := DMx0_179 8
def eB_179_9 : Int := Ex0_179 9
def mB_179_9 : Int := Mx0_179 9
def deB_179_9 : Int := DEx0_179 9
def dmB_179_9 : Int := DMx0_179 9
def eB_179_10 : Int := Ex0_179 10
def mB_179_10 : Int := Mx0_179 10
def deB_179_10 : Int := DEx0_179 10
def dmB_179_10 : Int := DMx0_179 10
def eB_179_11 : Int := Ex0_179 11
def mB_179_11 : Int := Mx0_179 11
def deB_179_11 : Int := DEx0_179 11
def dmB_179_11 : Int := DMx0_179 11
def eB_179_12 : Int := Ex0_179 12
def mB_179_12 : Int := Mx0_179 12
def deB_179_12 : Int := DEx0_179 12
def dmB_179_12 : Int := DMx0_179 12

def eF_179 : Int := ((((((((((((2 * eB_179_0) + 2 * eB_179_1) + 2 * eB_179_2) + 14 * eB_179_3) + 2 * eB_179_4) + (-14) * eB_179_6) + (-1) * eB_179_7) + 6 * eB_179_8) + (-16) * eB_179_9) + 1 * eB_179_10) + 1 * eB_179_11) + 1 * eB_179_12) % MMx0_179
def eG_179 : Int := ((((((((((((-4) * eB_179_0) + (-14) * eB_179_1) + 4 * eB_179_3) + 6 * eB_179_5) + 8 * eB_179_6) + 7 * eB_179_7) + (-3) * eB_179_8) + 9 * eB_179_9) + (-3) * eB_179_10) + (-1) * eB_179_11) + (-5) * eB_179_12) % MMx0_179
def deF_179 : Int := ((((((((((((2 * deB_179_0) + 2 * deB_179_1) + 2 * deB_179_2) + 14 * deB_179_3) + 2 * deB_179_4) + (-14) * deB_179_6) + (-1) * deB_179_7) + 6 * deB_179_8) + (-16) * deB_179_9) + 1 * deB_179_10) + 1 * deB_179_11) + 1 * deB_179_12) % MMx0_179
def deG_179 : Int := ((((((((((((-4) * deB_179_0) + (-14) * deB_179_1) + 4 * deB_179_3) + 6 * deB_179_5) + 8 * deB_179_6) + 7 * deB_179_7) + (-3) * deB_179_8) + 9 * deB_179_9) + (-3) * deB_179_10) + (-1) * deB_179_11) + (-5) * deB_179_12) % MMx0_179
def eH_179 : Int := (mulModP MMx0_179 eF_179 deG_179 - mulModP MMx0_179 eG_179 deF_179) % MMx0_179
def ePhi_179 : Int := (((((((1 * Ex0_179 0) + 1 * Ex0_179 1) + (-2) * Ex0_179 2) + (-1) * Ex0_179 3) + (-1) * Ex0_179 4) + 1 * Ex0_179 5) + 1 * Ex0_179 6) % MMx0_179
def eG2_179 : Int := mulModP MMx0_179 eG_179 eG_179
def eF2_179 : Int := mulModP MMx0_179 eF_179 eF_179
def eI_179 : Int := (4 * mulModP MMx0_179 eG2_179 eG_179 + 0 * mulModP MMx0_179 eG2_179 eF_179 + (-4) * mulModP MMx0_179 eG_179 eF2_179 + (-3) * mulModP MMx0_179 eF2_179 eF_179) % MMx0_179
def eS_179 : Int := 4 * mulModP MMx0_179 eH_179 eH_179 - mulModP MMx0_179 (mulModP MMx0_179 ePhi_179 ePhi_179) (mulModP MMx0_179 eF_179 eI_179)

def mF_179 : Int := (((((((((((2 * mB_179_0) + 2 * mB_179_1) + 2 * mB_179_2) + 14 * mB_179_3) + 2 * mB_179_4) + 14 * mB_179_6) + 1 * mB_179_7) + 6 * mB_179_8) + 16 * mB_179_9) + 1 * mB_179_10) + 1 * mB_179_11) + 1 * mB_179_12
def mG_179 : Int := ((((((((((4 * mB_179_0) + 14 * mB_179_1) + 4 * mB_179_3) + 6 * mB_179_5) + 8 * mB_179_6) + 7 * mB_179_7) + 3 * mB_179_8) + 9 * mB_179_9) + 3 * mB_179_10) + 1 * mB_179_11) + 5 * mB_179_12
def dmF_179 : Int := (((((((((((2 * dmB_179_0) + 2 * dmB_179_1) + 2 * dmB_179_2) + 14 * dmB_179_3) + 2 * dmB_179_4) + 14 * dmB_179_6) + 1 * dmB_179_7) + 6 * dmB_179_8) + 16 * dmB_179_9) + 1 * dmB_179_10) + 1 * dmB_179_11) + 1 * dmB_179_12
def dmG_179 : Int := ((((((((((4 * dmB_179_0) + 14 * dmB_179_1) + 4 * dmB_179_3) + 6 * dmB_179_5) + 8 * dmB_179_6) + 7 * dmB_179_7) + 3 * dmB_179_8) + 9 * dmB_179_9) + 3 * dmB_179_10) + 1 * dmB_179_11) + 5 * dmB_179_12
def mH_179 : Int := mF_179 * dmG_179 + mG_179 * dmF_179
def mPhi_179 : Int := ((((((1 * Mx0_179 0) + 1 * Mx0_179 1) + 2 * Mx0_179 2) + 1 * Mx0_179 3) + 1 * Mx0_179 4) + 1 * Mx0_179 5) + 1 * Mx0_179 6
def mG2_179 : Int := mG_179 * mG_179
def mF2_179 : Int := mF_179 * mF_179
def mI_179 : Int := 4 * (mG2_179 * mG_179) + 0 * (mG2_179 * mF_179) + 4 * (mG_179 * mF2_179) + 3 * (mF2_179 * mF_179)
def mS_179 : Int := 4 * (mH_179 * mH_179) + (mPhi_179 * mPhi_179) * (mF_179 * mI_179)

set_option maxRecDepth 200000 in
theorem eS_179_mod : eS_179 % MMx0_179 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mS_179_lt : mS_179 < BBx0_179 := by decide +kernel

end TauTrack.Level179
