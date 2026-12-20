/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Theta89_Facts_Raw
public import TauTrack.Level89.EtaCert89_Raw

/-!
# Zero-import weight-20 Kronecker certificate for `X₀(89) → 89b1` (Sturm 150)
-/

@[expose] public section

namespace TauTrack.Level89

open TauTrack.HeegnerDenom.BoxSlicePure

def BBx0_89 : Int := 2 ^ 256
def MMx0_89 : Int := BBx0_89 ^ 151

def shX0_89 (k : Nat) : List Nat := (sh89 k).take 151

set_option maxRecDepth 100000 in
theorem length_shX0_89 : ∀ k < 10, (shX0_89 k).length = 151 := by decide +kernel

def Ex0_89 (k : Nat) : Int := packIP BBx0_89 (shX0_89 k)
def Mx0_89 (k : Nat) : Int := packIP 1 (shX0_89 k)
def DEx0_89 (k : Nat) : Int := packDP BBx0_89 0 (shX0_89 k)
def DMx0_89 (k : Nat) : Int := packDP 1 0 (shX0_89 k)

def e4X0_89 : List Int := e4Tab89.take 151
theorem length_e4X0_89 : e4X0_89.length = 151 := by decide +kernel
def Ee4_89 : Int := packZP BBx0_89 e4X0_89
def Me4_89 : Int := packZAbsP e4X0_89
def DEe4_89 : Int := packZP BBx0_89 de4Tab89
def DMe4_89 : Int := packZAbsP de4Tab89

def e4NX0_89 : List Int := e4NTab89.take 151
theorem length_e4NX0_89 : e4NX0_89.length = 151 := by decide +kernel
def Ee4N_89 : Int := packZP BBx0_89 e4NX0_89
def Me4N_89 : Int := packZAbsP e4NX0_89
def DEe4N_89 : Int := packZP BBx0_89 de4NTab89
def DMe4N_89 : Int := packZAbsP de4NTab89

def eB_89_0 : Int := Ee4_89
def mB_89_0 : Int := Me4_89
def deB_89_0 : Int := DEe4_89
def dmB_89_0 : Int := DMe4_89
def eB_89_1 : Int := Ee4N_89
def mB_89_1 : Int := Me4N_89
def deB_89_1 : Int := DEe4N_89
def dmB_89_1 : Int := DMe4N_89
def eB_89_2 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 0)
def mB_89_2 : Int := Mx0_89 0 * Mx0_89 0
def deB_89_2 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 0) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 0)
def dmB_89_2 : Int := DMx0_89 0 * Mx0_89 0 + Mx0_89 0 * DMx0_89 0
def eB_89_3 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 1)
def mB_89_3 : Int := Mx0_89 0 * Mx0_89 1
def deB_89_3 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 1) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 1)
def dmB_89_3 : Int := DMx0_89 0 * Mx0_89 1 + Mx0_89 0 * DMx0_89 1
def eB_89_4 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 2)
def mB_89_4 : Int := Mx0_89 0 * Mx0_89 2
def deB_89_4 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 2) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 2)
def dmB_89_4 : Int := DMx0_89 0 * Mx0_89 2 + Mx0_89 0 * DMx0_89 2
def eB_89_5 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 4)
def mB_89_5 : Int := Mx0_89 0 * Mx0_89 4
def deB_89_5 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 4) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 4)
def dmB_89_5 : Int := DMx0_89 0 * Mx0_89 4 + Mx0_89 0 * DMx0_89 4
def eB_89_6 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 5)
def mB_89_6 : Int := Mx0_89 0 * Mx0_89 5
def deB_89_6 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 5) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 5)
def dmB_89_6 : Int := DMx0_89 0 * Mx0_89 5 + Mx0_89 0 * DMx0_89 5
def eB_89_7 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 6)
def mB_89_7 : Int := Mx0_89 0 * Mx0_89 6
def deB_89_7 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 6) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 6)
def dmB_89_7 : Int := DMx0_89 0 * Mx0_89 6 + Mx0_89 0 * DMx0_89 6
def eB_89_8 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 7)
def mB_89_8 : Int := Mx0_89 0 * Mx0_89 7
def deB_89_8 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 7) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 7)
def dmB_89_8 : Int := DMx0_89 0 * Mx0_89 7 + Mx0_89 0 * DMx0_89 7
def eB_89_9 : Int := mulModP MMx0_89 (Ex0_89 0) (Ex0_89 8)
def mB_89_9 : Int := Mx0_89 0 * Mx0_89 8
def deB_89_9 : Int := mulModP MMx0_89 (DEx0_89 0) (Ex0_89 8) + mulModP MMx0_89 (Ex0_89 0) (DEx0_89 8)
def dmB_89_9 : Int := DMx0_89 0 * Mx0_89 8 + Mx0_89 0 * DMx0_89 8
def eB_89_10 : Int := mulModP MMx0_89 (Ex0_89 1) (Ex0_89 1)
def mB_89_10 : Int := Mx0_89 1 * Mx0_89 1
def deB_89_10 : Int := mulModP MMx0_89 (DEx0_89 1) (Ex0_89 1) + mulModP MMx0_89 (Ex0_89 1) (DEx0_89 1)
def dmB_89_10 : Int := DMx0_89 1 * Mx0_89 1 + Mx0_89 1 * DMx0_89 1
def eB_89_11 : Int := mulModP MMx0_89 (Ex0_89 1) (Ex0_89 2)
def mB_89_11 : Int := Mx0_89 1 * Mx0_89 2
def deB_89_11 : Int := mulModP MMx0_89 (DEx0_89 1) (Ex0_89 2) + mulModP MMx0_89 (Ex0_89 1) (DEx0_89 2)
def dmB_89_11 : Int := DMx0_89 1 * Mx0_89 2 + Mx0_89 1 * DMx0_89 2
def eB_89_12 : Int := mulModP MMx0_89 (Ex0_89 1) (Ex0_89 4)
def mB_89_12 : Int := Mx0_89 1 * Mx0_89 4
def deB_89_12 : Int := mulModP MMx0_89 (DEx0_89 1) (Ex0_89 4) + mulModP MMx0_89 (Ex0_89 1) (DEx0_89 4)
def dmB_89_12 : Int := DMx0_89 1 * Mx0_89 4 + Mx0_89 1 * DMx0_89 4
def eB_89_13 : Int := mulModP MMx0_89 (Ex0_89 1) (Ex0_89 5)
def mB_89_13 : Int := Mx0_89 1 * Mx0_89 5
def deB_89_13 : Int := mulModP MMx0_89 (DEx0_89 1) (Ex0_89 5) + mulModP MMx0_89 (Ex0_89 1) (DEx0_89 5)
def dmB_89_13 : Int := DMx0_89 1 * Mx0_89 5 + Mx0_89 1 * DMx0_89 5
def eB_89_14 : Int := mulModP MMx0_89 (Ex0_89 1) (Ex0_89 6)
def mB_89_14 : Int := Mx0_89 1 * Mx0_89 6
def deB_89_14 : Int := mulModP MMx0_89 (DEx0_89 1) (Ex0_89 6) + mulModP MMx0_89 (Ex0_89 1) (DEx0_89 6)
def dmB_89_14 : Int := DMx0_89 1 * Mx0_89 6 + Mx0_89 1 * DMx0_89 6
def eB_89_15 : Int := mulModP MMx0_89 (Ex0_89 1) (Ex0_89 7)
def mB_89_15 : Int := Mx0_89 1 * Mx0_89 7
def deB_89_15 : Int := mulModP MMx0_89 (DEx0_89 1) (Ex0_89 7) + mulModP MMx0_89 (Ex0_89 1) (DEx0_89 7)
def dmB_89_15 : Int := DMx0_89 1 * Mx0_89 7 + Mx0_89 1 * DMx0_89 7
def eB_89_16 : Int := mulModP MMx0_89 (Ex0_89 1) (Ex0_89 8)
def mB_89_16 : Int := Mx0_89 1 * Mx0_89 8
def deB_89_16 : Int := mulModP MMx0_89 (DEx0_89 1) (Ex0_89 8) + mulModP MMx0_89 (Ex0_89 1) (DEx0_89 8)
def dmB_89_16 : Int := DMx0_89 1 * Mx0_89 8 + Mx0_89 1 * DMx0_89 8
def eB_89_17 : Int := mulModP MMx0_89 (Ex0_89 2) (Ex0_89 2)
def mB_89_17 : Int := Mx0_89 2 * Mx0_89 2
def deB_89_17 : Int := mulModP MMx0_89 (DEx0_89 2) (Ex0_89 2) + mulModP MMx0_89 (Ex0_89 2) (DEx0_89 2)
def dmB_89_17 : Int := DMx0_89 2 * Mx0_89 2 + Mx0_89 2 * DMx0_89 2
def eB_89_18 : Int := mulModP MMx0_89 (Ex0_89 2) (Ex0_89 8)
def mB_89_18 : Int := Mx0_89 2 * Mx0_89 8
def deB_89_18 : Int := mulModP MMx0_89 (DEx0_89 2) (Ex0_89 8) + mulModP MMx0_89 (Ex0_89 2) (DEx0_89 8)
def dmB_89_18 : Int := DMx0_89 2 * Mx0_89 8 + Mx0_89 2 * DMx0_89 8
def eB_89_19 : Int := mulModP MMx0_89 (Ex0_89 4) (Ex0_89 8)
def mB_89_19 : Int := Mx0_89 4 * Mx0_89 8
def deB_89_19 : Int := mulModP MMx0_89 (DEx0_89 4) (Ex0_89 8) + mulModP MMx0_89 (Ex0_89 4) (DEx0_89 8)
def dmB_89_19 : Int := DMx0_89 4 * Mx0_89 8 + Mx0_89 4 * DMx0_89 8
def eB_89_20 : Int := mulModP MMx0_89 (Ex0_89 5) (Ex0_89 8)
def mB_89_20 : Int := Mx0_89 5 * Mx0_89 8
def deB_89_20 : Int := mulModP MMx0_89 (DEx0_89 5) (Ex0_89 8) + mulModP MMx0_89 (Ex0_89 5) (DEx0_89 8)
def dmB_89_20 : Int := DMx0_89 5 * Mx0_89 8 + Mx0_89 5 * DMx0_89 8
def eB_89_21 : Int := mulModP MMx0_89 (Ex0_89 6) (Ex0_89 8)
def mB_89_21 : Int := Mx0_89 6 * Mx0_89 8
def deB_89_21 : Int := mulModP MMx0_89 (DEx0_89 6) (Ex0_89 8) + mulModP MMx0_89 (Ex0_89 6) (DEx0_89 8)
def dmB_89_21 : Int := DMx0_89 6 * Mx0_89 8 + Mx0_89 6 * DMx0_89 8
def eB_89_22 : Int := mulModP MMx0_89 (Ex0_89 7) (Ex0_89 8)
def mB_89_22 : Int := Mx0_89 7 * Mx0_89 8
def deB_89_22 : Int := mulModP MMx0_89 (DEx0_89 7) (Ex0_89 8) + mulModP MMx0_89 (Ex0_89 7) (DEx0_89 8)
def dmB_89_22 : Int := DMx0_89 7 * Mx0_89 8 + Mx0_89 7 * DMx0_89 8

def eF_89 : Int := (((((((((((((((((((((((21 * eB_89_0) + 784179 * eB_89_1) + (-43788) * eB_89_2) + (-4950) * eB_89_3) + 77904 * eB_89_4) + (-124296) * eB_89_5) + (-212779) * eB_89_6) + 41842 * eB_89_7) + (-36425) * eB_89_8) + 90054 * eB_89_9) + 254126 * eB_89_10) + 33492 * eB_89_11) + (-475910) * eB_89_12) + (-162919) * eB_89_13) + 164012 * eB_89_14) + (-35933) * eB_89_15) + 189708 * eB_89_16) + (-40304) * eB_89_17) + (-95238) * eB_89_18) + (-289954) * eB_89_19) + (-135144) * eB_89_20) + (-62624) * eB_89_21) + 84926 * eB_89_22) % MMx0_89
def eG_89 : Int := (((((((((((((((((((((((199 * eB_89_0) + 958441 * eB_89_1) + (-53825) * eB_89_2) + 96300 * eB_89_3) + 1822 * eB_89_4) + (-168839) * eB_89_5) + (-130337) * eB_89_6) + 75552 * eB_89_7) + (-160372) * eB_89_8) + 7094 * eB_89_9) + 26703 * eB_89_10) + (-98832) * eB_89_11) + (-64569) * eB_89_12) + (-63033) * eB_89_13) + (-97168) * eB_89_14) + (-64074) * eB_89_15) + (-61090) * eB_89_16) + 34184 * eB_89_17) + (-31302) * eB_89_18) + (-160916) * eB_89_19) + 64582 * eB_89_20) + (-86286) * eB_89_21) + 130206 * eB_89_22) % MMx0_89
def deF_89 : Int := (((((((((((((((((((((((21 * deB_89_0) + 784179 * deB_89_1) + (-43788) * deB_89_2) + (-4950) * deB_89_3) + 77904 * deB_89_4) + (-124296) * deB_89_5) + (-212779) * deB_89_6) + 41842 * deB_89_7) + (-36425) * deB_89_8) + 90054 * deB_89_9) + 254126 * deB_89_10) + 33492 * deB_89_11) + (-475910) * deB_89_12) + (-162919) * deB_89_13) + 164012 * deB_89_14) + (-35933) * deB_89_15) + 189708 * deB_89_16) + (-40304) * deB_89_17) + (-95238) * deB_89_18) + (-289954) * deB_89_19) + (-135144) * deB_89_20) + (-62624) * deB_89_21) + 84926 * deB_89_22) % MMx0_89
def deG_89 : Int := (((((((((((((((((((((((199 * deB_89_0) + 958441 * deB_89_1) + (-53825) * deB_89_2) + 96300 * deB_89_3) + 1822 * deB_89_4) + (-168839) * deB_89_5) + (-130337) * deB_89_6) + 75552 * deB_89_7) + (-160372) * deB_89_8) + 7094 * deB_89_9) + 26703 * deB_89_10) + (-98832) * deB_89_11) + (-64569) * deB_89_12) + (-63033) * deB_89_13) + (-97168) * deB_89_14) + (-64074) * deB_89_15) + (-61090) * deB_89_16) + 34184 * deB_89_17) + (-31302) * deB_89_18) + (-160916) * deB_89_19) + 64582 * deB_89_20) + (-86286) * deB_89_21) + 130206 * deB_89_22) % MMx0_89
def eH_89 : Int := (mulModP MMx0_89 eF_89 deG_89 - mulModP MMx0_89 eG_89 deF_89) % MMx0_89
def ePhi_89 : Int := ((((((((1 * Ex0_89 0) + 1 * Ex0_89 1) + (-1) * Ex0_89 2) + (-1) * Ex0_89 3) + (-1) * Ex0_89 4) + 1 * Ex0_89 5) + 1 * Ex0_89 6) + (-1) * Ex0_89 7) % MMx0_89
def eG2_89 : Int := mulModP MMx0_89 eG_89 eG_89
def eF2_89 : Int := mulModP MMx0_89 eF_89 eF_89
def eI_89 : Int := (4 * mulModP MMx0_89 eG2_89 eG_89 + 5 * mulModP MMx0_89 eG2_89 eF_89 + 16 * mulModP MMx0_89 eG_89 eF2_89 + 20 * mulModP MMx0_89 eF2_89 eF_89) % MMx0_89
def eS_89 : Int := 4 * mulModP MMx0_89 eH_89 eH_89 - mulModP MMx0_89 (mulModP MMx0_89 ePhi_89 ePhi_89) (mulModP MMx0_89 eF_89 eI_89)

def mF_89 : Int := ((((((((((((((((((((((21 * mB_89_0) + 784179 * mB_89_1) + 43788 * mB_89_2) + 4950 * mB_89_3) + 77904 * mB_89_4) + 124296 * mB_89_5) + 212779 * mB_89_6) + 41842 * mB_89_7) + 36425 * mB_89_8) + 90054 * mB_89_9) + 254126 * mB_89_10) + 33492 * mB_89_11) + 475910 * mB_89_12) + 162919 * mB_89_13) + 164012 * mB_89_14) + 35933 * mB_89_15) + 189708 * mB_89_16) + 40304 * mB_89_17) + 95238 * mB_89_18) + 289954 * mB_89_19) + 135144 * mB_89_20) + 62624 * mB_89_21) + 84926 * mB_89_22
def mG_89 : Int := ((((((((((((((((((((((199 * mB_89_0) + 958441 * mB_89_1) + 53825 * mB_89_2) + 96300 * mB_89_3) + 1822 * mB_89_4) + 168839 * mB_89_5) + 130337 * mB_89_6) + 75552 * mB_89_7) + 160372 * mB_89_8) + 7094 * mB_89_9) + 26703 * mB_89_10) + 98832 * mB_89_11) + 64569 * mB_89_12) + 63033 * mB_89_13) + 97168 * mB_89_14) + 64074 * mB_89_15) + 61090 * mB_89_16) + 34184 * mB_89_17) + 31302 * mB_89_18) + 160916 * mB_89_19) + 64582 * mB_89_20) + 86286 * mB_89_21) + 130206 * mB_89_22
def dmF_89 : Int := ((((((((((((((((((((((21 * dmB_89_0) + 784179 * dmB_89_1) + 43788 * dmB_89_2) + 4950 * dmB_89_3) + 77904 * dmB_89_4) + 124296 * dmB_89_5) + 212779 * dmB_89_6) + 41842 * dmB_89_7) + 36425 * dmB_89_8) + 90054 * dmB_89_9) + 254126 * dmB_89_10) + 33492 * dmB_89_11) + 475910 * dmB_89_12) + 162919 * dmB_89_13) + 164012 * dmB_89_14) + 35933 * dmB_89_15) + 189708 * dmB_89_16) + 40304 * dmB_89_17) + 95238 * dmB_89_18) + 289954 * dmB_89_19) + 135144 * dmB_89_20) + 62624 * dmB_89_21) + 84926 * dmB_89_22
def dmG_89 : Int := ((((((((((((((((((((((199 * dmB_89_0) + 958441 * dmB_89_1) + 53825 * dmB_89_2) + 96300 * dmB_89_3) + 1822 * dmB_89_4) + 168839 * dmB_89_5) + 130337 * dmB_89_6) + 75552 * dmB_89_7) + 160372 * dmB_89_8) + 7094 * dmB_89_9) + 26703 * dmB_89_10) + 98832 * dmB_89_11) + 64569 * dmB_89_12) + 63033 * dmB_89_13) + 97168 * dmB_89_14) + 64074 * dmB_89_15) + 61090 * dmB_89_16) + 34184 * dmB_89_17) + 31302 * dmB_89_18) + 160916 * dmB_89_19) + 64582 * dmB_89_20) + 86286 * dmB_89_21) + 130206 * dmB_89_22
def mH_89 : Int := mF_89 * dmG_89 + mG_89 * dmF_89
def mPhi_89 : Int := (((((((1 * Mx0_89 0) + 1 * Mx0_89 1) + 1 * Mx0_89 2) + 1 * Mx0_89 3) + 1 * Mx0_89 4) + 1 * Mx0_89 5) + 1 * Mx0_89 6) + 1 * Mx0_89 7
def mG2_89 : Int := mG_89 * mG_89
def mF2_89 : Int := mF_89 * mF_89
def mI_89 : Int := 4 * (mG2_89 * mG_89) + 5 * (mG2_89 * mF_89) + 16 * (mG_89 * mF2_89) + 20 * (mF2_89 * mF_89)
def mS_89 : Int := 4 * (mH_89 * mH_89) + (mPhi_89 * mPhi_89) * (mF_89 * mI_89)

set_option maxRecDepth 200000 in
theorem eS_89_mod : eS_89 % MMx0_89 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mS_89_lt : mS_89 < BBx0_89 := by decide +kernel

end TauTrack.Level89
