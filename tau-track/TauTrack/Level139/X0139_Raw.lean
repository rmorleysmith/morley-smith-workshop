/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Theta139_Facts_Raw

/-!
# Zero-import weight-12 Kronecker certificate for `X₀(139) → 139a1` (Sturm 140)
-/

namespace TauTrack.Level139

open TauTrack.HeegnerDenom.BoxSlicePure

def BBx0_139 : Int := 2 ^ 128
def MMx0_139 : Int := BBx0_139 ^ 141

def shX0_139 (k : Nat) : List Nat := (sh139 k).take 141

set_option maxRecDepth 100000 in
theorem length_shX0_139 : ∀ k < 14, (shX0_139 k).length = 141 := by decide +kernel

def Ex0_139 (k : Nat) : Int := packIP BBx0_139 (shX0_139 k)
def Mx0_139 (k : Nat) : Int := packIP 1 (shX0_139 k)
def DEx0_139 (k : Nat) : Int := packDP BBx0_139 0 (shX0_139 k)
def DMx0_139 (k : Nat) : Int := packDP 1 0 (shX0_139 k)

def eB_139_0 : Int := Ex0_139 0
def mB_139_0 : Int := Mx0_139 0
def deB_139_0 : Int := DEx0_139 0
def dmB_139_0 : Int := DMx0_139 0
def eB_139_2 : Int := Ex0_139 2
def mB_139_2 : Int := Mx0_139 2
def deB_139_2 : Int := DEx0_139 2
def dmB_139_2 : Int := DMx0_139 2
def eB_139_3 : Int := Ex0_139 3
def mB_139_3 : Int := Mx0_139 3
def deB_139_3 : Int := DEx0_139 3
def dmB_139_3 : Int := DMx0_139 3
def eB_139_4 : Int := Ex0_139 4
def mB_139_4 : Int := Mx0_139 4
def deB_139_4 : Int := DEx0_139 4
def dmB_139_4 : Int := DMx0_139 4
def eB_139_5 : Int := Ex0_139 5
def mB_139_5 : Int := Mx0_139 5
def deB_139_5 : Int := DEx0_139 5
def dmB_139_5 : Int := DMx0_139 5
def eB_139_6 : Int := Ex0_139 6
def mB_139_6 : Int := Mx0_139 6
def deB_139_6 : Int := DEx0_139 6
def dmB_139_6 : Int := DMx0_139 6
def eB_139_7 : Int := Ex0_139 7
def mB_139_7 : Int := Mx0_139 7
def deB_139_7 : Int := DEx0_139 7
def dmB_139_7 : Int := DMx0_139 7
def eB_139_8 : Int := Ex0_139 8
def mB_139_8 : Int := Mx0_139 8
def deB_139_8 : Int := DEx0_139 8
def dmB_139_8 : Int := DMx0_139 8
def eB_139_9 : Int := Ex0_139 9
def mB_139_9 : Int := Mx0_139 9
def deB_139_9 : Int := DEx0_139 9
def dmB_139_9 : Int := DMx0_139 9

def eF_139 : Int := (((((((((4 * eB_139_0) + 4 * eB_139_2) + 2 * eB_139_3) + (-2) * eB_139_4) + (-8) * eB_139_5) + (-2) * eB_139_6) + 1 * eB_139_7) + (-1) * eB_139_8) + 2 * eB_139_9) % MMx0_139
def eG_139 : Int := ((((((((((-4) * eB_139_0) + (-4) * eB_139_2) + (-6) * eB_139_3) + 10 * eB_139_4) + 12 * eB_139_5) + 1 * eB_139_6) + (-1) * eB_139_7) + (-3) * eB_139_8) + (-1) * eB_139_9) % MMx0_139
def deF_139 : Int := (((((((((4 * deB_139_0) + 4 * deB_139_2) + 2 * deB_139_3) + (-2) * deB_139_4) + (-8) * deB_139_5) + (-2) * deB_139_6) + 1 * deB_139_7) + (-1) * deB_139_8) + 2 * deB_139_9) % MMx0_139
def deG_139 : Int := ((((((((((-4) * deB_139_0) + (-4) * deB_139_2) + (-6) * deB_139_3) + 10 * deB_139_4) + 12 * deB_139_5) + 1 * deB_139_6) + (-1) * deB_139_7) + (-3) * deB_139_8) + (-1) * deB_139_9) % MMx0_139
def eH_139 : Int := (mulModP MMx0_139 eF_139 deG_139 - mulModP MMx0_139 eG_139 deF_139) % MMx0_139
def ePhi_139 : Int := ((((((1 * Ex0_139 0) + (-1) * Ex0_139 1) + 1 * Ex0_139 2) + (-1) * Ex0_139 3) + (-1) * Ex0_139 4) + 1 * Ex0_139 5) % MMx0_139
def eG2_139 : Int := mulModP MMx0_139 eG_139 eG_139
def eF2_139 : Int := mulModP MMx0_139 eF_139 eF_139
def eI_139 : Int := (4 * mulModP MMx0_139 eG2_139 eG_139 + 5 * mulModP MMx0_139 eG2_139 eF_139 + (-12) * mulModP MMx0_139 eG_139 eF2_139 + (-16) * mulModP MMx0_139 eF2_139 eF_139) % MMx0_139
def eS_139 : Int := 4 * mulModP MMx0_139 eH_139 eH_139 - mulModP MMx0_139 (mulModP MMx0_139 ePhi_139 ePhi_139) (mulModP MMx0_139 eF_139 eI_139)

def mF_139 : Int := ((((((((4 * mB_139_0) + 4 * mB_139_2) + 2 * mB_139_3) + 2 * mB_139_4) + 8 * mB_139_5) + 2 * mB_139_6) + 1 * mB_139_7) + 1 * mB_139_8) + 2 * mB_139_9
def mG_139 : Int := ((((((((4 * mB_139_0) + 4 * mB_139_2) + 6 * mB_139_3) + 10 * mB_139_4) + 12 * mB_139_5) + 1 * mB_139_6) + 1 * mB_139_7) + 3 * mB_139_8) + 1 * mB_139_9
def dmF_139 : Int := ((((((((4 * dmB_139_0) + 4 * dmB_139_2) + 2 * dmB_139_3) + 2 * dmB_139_4) + 8 * dmB_139_5) + 2 * dmB_139_6) + 1 * dmB_139_7) + 1 * dmB_139_8) + 2 * dmB_139_9
def dmG_139 : Int := ((((((((4 * dmB_139_0) + 4 * dmB_139_2) + 6 * dmB_139_3) + 10 * dmB_139_4) + 12 * dmB_139_5) + 1 * dmB_139_6) + 1 * dmB_139_7) + 3 * dmB_139_8) + 1 * dmB_139_9
def mH_139 : Int := mF_139 * dmG_139 + mG_139 * dmF_139
def mPhi_139 : Int := (((((1 * Mx0_139 0) + 1 * Mx0_139 1) + 1 * Mx0_139 2) + 1 * Mx0_139 3) + 1 * Mx0_139 4) + 1 * Mx0_139 5
def mG2_139 : Int := mG_139 * mG_139
def mF2_139 : Int := mF_139 * mF_139
def mI_139 : Int := 4 * (mG2_139 * mG_139) + 5 * (mG2_139 * mF_139) + 12 * (mG_139 * mF2_139) + 16 * (mF2_139 * mF_139)
def mS_139 : Int := 4 * (mH_139 * mH_139) + (mPhi_139 * mPhi_139) * (mF_139 * mI_139)

set_option maxRecDepth 200000 in
theorem eS_139_mod : eS_139 % MMx0_139 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mS_139_lt : mS_139 < BBx0_139 := by decide +kernel

end TauTrack.Level139
