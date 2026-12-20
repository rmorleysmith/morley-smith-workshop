/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Theta113_Facts_Raw
public import TauTrack.Level113.EtaCert113_Raw

/-!
# Zero-import weight-20 Kronecker certificate for `X₀(113) → 113a1` (Sturm 190)
-/

@[expose] public section

namespace TauTrack.Level113

open TauTrack.HeegnerDenom.BoxSlicePure

def BBx0_113 : Int := 2 ^ 256
def MMx0_113 : Int := BBx0_113 ^ 191

def shX0_113 (k : Nat) : List Nat := (sh113 k).take 191

set_option maxRecDepth 100000 in
theorem length_shX0_113 : ∀ k < 16, (shX0_113 k).length = 191 := by decide +kernel

def Ex0_113 (k : Nat) : Int := packIP BBx0_113 (shX0_113 k)
def Mx0_113 (k : Nat) : Int := packIP 1 (shX0_113 k)
def DEx0_113 (k : Nat) : Int := packDP BBx0_113 0 (shX0_113 k)
def DMx0_113 (k : Nat) : Int := packDP 1 0 (shX0_113 k)

def e4X0_113 : List Int := e4Tab113.take 191
theorem length_e4X0_113 : e4X0_113.length = 191 := by decide +kernel
def Ee4_113 : Int := packZP BBx0_113 e4X0_113
def Me4_113 : Int := packZAbsP e4X0_113
def DEe4_113 : Int := packZP BBx0_113 de4Tab113
def DMe4_113 : Int := packZAbsP de4Tab113

def e4NX0_113 : List Int := e4NTab113.take 191
theorem length_e4NX0_113 : e4NX0_113.length = 191 := by decide +kernel
def Ee4N_113 : Int := packZP BBx0_113 e4NX0_113
def Me4N_113 : Int := packZAbsP e4NX0_113
def DEe4N_113 : Int := packZP BBx0_113 de4NTab113
def DMe4N_113 : Int := packZAbsP de4NTab113

def eB_113_0 : Int := Ee4_113
def mB_113_0 : Int := Me4_113
def deB_113_0 : Int := DEe4_113
def dmB_113_0 : Int := DMe4_113
def eB_113_1 : Int := Ee4N_113
def mB_113_1 : Int := Me4N_113
def deB_113_1 : Int := DEe4N_113
def dmB_113_1 : Int := DMe4N_113
def eB_113_2 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 0)
def mB_113_2 : Int := Mx0_113 0 * Mx0_113 0
def deB_113_2 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 0) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 0)
def dmB_113_2 : Int := DMx0_113 0 * Mx0_113 0 + Mx0_113 0 * DMx0_113 0
def eB_113_3 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 1)
def mB_113_3 : Int := Mx0_113 0 * Mx0_113 1
def deB_113_3 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 1) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 1)
def dmB_113_3 : Int := DMx0_113 0 * Mx0_113 1 + Mx0_113 0 * DMx0_113 1
def eB_113_4 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 2)
def mB_113_4 : Int := Mx0_113 0 * Mx0_113 2
def deB_113_4 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 2) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 2)
def dmB_113_4 : Int := DMx0_113 0 * Mx0_113 2 + Mx0_113 0 * DMx0_113 2
def eB_113_5 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 4)
def mB_113_5 : Int := Mx0_113 0 * Mx0_113 4
def deB_113_5 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 4) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 4)
def dmB_113_5 : Int := DMx0_113 0 * Mx0_113 4 + Mx0_113 0 * DMx0_113 4
def eB_113_6 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 5)
def mB_113_6 : Int := Mx0_113 0 * Mx0_113 5
def deB_113_6 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 5) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 5)
def dmB_113_6 : Int := DMx0_113 0 * Mx0_113 5 + Mx0_113 0 * DMx0_113 5
def eB_113_7 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 7)
def mB_113_7 : Int := Mx0_113 0 * Mx0_113 7
def deB_113_7 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 7) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 7)
def dmB_113_7 : Int := DMx0_113 0 * Mx0_113 7 + Mx0_113 0 * DMx0_113 7
def eB_113_8 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 8)
def mB_113_8 : Int := Mx0_113 0 * Mx0_113 8
def deB_113_8 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 8) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 8)
def dmB_113_8 : Int := DMx0_113 0 * Mx0_113 8 + Mx0_113 0 * DMx0_113 8
def eB_113_9 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 10)
def mB_113_9 : Int := Mx0_113 0 * Mx0_113 10
def deB_113_9 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 10) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 10)
def dmB_113_9 : Int := DMx0_113 0 * Mx0_113 10 + Mx0_113 0 * DMx0_113 10
def eB_113_10 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 11)
def mB_113_10 : Int := Mx0_113 0 * Mx0_113 11
def deB_113_10 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 11) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 11)
def dmB_113_10 : Int := DMx0_113 0 * Mx0_113 11 + Mx0_113 0 * DMx0_113 11
def eB_113_11 : Int := mulModP MMx0_113 (Ex0_113 0) (Ex0_113 12)
def mB_113_11 : Int := Mx0_113 0 * Mx0_113 12
def deB_113_11 : Int := mulModP MMx0_113 (DEx0_113 0) (Ex0_113 12) + mulModP MMx0_113 (Ex0_113 0) (DEx0_113 12)
def dmB_113_11 : Int := DMx0_113 0 * Mx0_113 12 + Mx0_113 0 * DMx0_113 12
def eB_113_12 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 1)
def mB_113_12 : Int := Mx0_113 1 * Mx0_113 1
def deB_113_12 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 1) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 1)
def dmB_113_12 : Int := DMx0_113 1 * Mx0_113 1 + Mx0_113 1 * DMx0_113 1
def eB_113_13 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 2)
def mB_113_13 : Int := Mx0_113 1 * Mx0_113 2
def deB_113_13 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 2) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 2)
def dmB_113_13 : Int := DMx0_113 1 * Mx0_113 2 + Mx0_113 1 * DMx0_113 2
def eB_113_14 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 4)
def mB_113_14 : Int := Mx0_113 1 * Mx0_113 4
def deB_113_14 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 4) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 4)
def dmB_113_14 : Int := DMx0_113 1 * Mx0_113 4 + Mx0_113 1 * DMx0_113 4
def eB_113_15 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 5)
def mB_113_15 : Int := Mx0_113 1 * Mx0_113 5
def deB_113_15 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 5) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 5)
def dmB_113_15 : Int := DMx0_113 1 * Mx0_113 5 + Mx0_113 1 * DMx0_113 5
def eB_113_16 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 7)
def mB_113_16 : Int := Mx0_113 1 * Mx0_113 7
def deB_113_16 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 7) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 7)
def dmB_113_16 : Int := DMx0_113 1 * Mx0_113 7 + Mx0_113 1 * DMx0_113 7
def eB_113_17 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 8)
def mB_113_17 : Int := Mx0_113 1 * Mx0_113 8
def deB_113_17 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 8) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 8)
def dmB_113_17 : Int := DMx0_113 1 * Mx0_113 8 + Mx0_113 1 * DMx0_113 8
def eB_113_18 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 10)
def mB_113_18 : Int := Mx0_113 1 * Mx0_113 10
def deB_113_18 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 10) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 10)
def dmB_113_18 : Int := DMx0_113 1 * Mx0_113 10 + Mx0_113 1 * DMx0_113 10
def eB_113_19 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 11)
def mB_113_19 : Int := Mx0_113 1 * Mx0_113 11
def deB_113_19 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 11) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 11)
def dmB_113_19 : Int := DMx0_113 1 * Mx0_113 11 + Mx0_113 1 * DMx0_113 11
def eB_113_20 : Int := mulModP MMx0_113 (Ex0_113 1) (Ex0_113 12)
def mB_113_20 : Int := Mx0_113 1 * Mx0_113 12
def deB_113_20 : Int := mulModP MMx0_113 (DEx0_113 1) (Ex0_113 12) + mulModP MMx0_113 (Ex0_113 1) (DEx0_113 12)
def dmB_113_20 : Int := DMx0_113 1 * Mx0_113 12 + Mx0_113 1 * DMx0_113 12
def eB_113_21 : Int := mulModP MMx0_113 (Ex0_113 2) (Ex0_113 2)
def mB_113_21 : Int := Mx0_113 2 * Mx0_113 2
def deB_113_21 : Int := mulModP MMx0_113 (DEx0_113 2) (Ex0_113 2) + mulModP MMx0_113 (Ex0_113 2) (DEx0_113 2)
def dmB_113_21 : Int := DMx0_113 2 * Mx0_113 2 + Mx0_113 2 * DMx0_113 2
def eB_113_22 : Int := mulModP MMx0_113 (Ex0_113 2) (Ex0_113 4)
def mB_113_22 : Int := Mx0_113 2 * Mx0_113 4
def deB_113_22 : Int := mulModP MMx0_113 (DEx0_113 2) (Ex0_113 4) + mulModP MMx0_113 (Ex0_113 2) (DEx0_113 4)
def dmB_113_22 : Int := DMx0_113 2 * Mx0_113 4 + Mx0_113 2 * DMx0_113 4
def eB_113_23 : Int := mulModP MMx0_113 (Ex0_113 2) (Ex0_113 5)
def mB_113_23 : Int := Mx0_113 2 * Mx0_113 5
def deB_113_23 : Int := mulModP MMx0_113 (DEx0_113 2) (Ex0_113 5) + mulModP MMx0_113 (Ex0_113 2) (DEx0_113 5)
def dmB_113_23 : Int := DMx0_113 2 * Mx0_113 5 + Mx0_113 2 * DMx0_113 5
def eB_113_24 : Int := mulModP MMx0_113 (Ex0_113 2) (Ex0_113 10)
def mB_113_24 : Int := Mx0_113 2 * Mx0_113 10
def deB_113_24 : Int := mulModP MMx0_113 (DEx0_113 2) (Ex0_113 10) + mulModP MMx0_113 (Ex0_113 2) (DEx0_113 10)
def dmB_113_24 : Int := DMx0_113 2 * Mx0_113 10 + Mx0_113 2 * DMx0_113 10
def eB_113_25 : Int := mulModP MMx0_113 (Ex0_113 2) (Ex0_113 11)
def mB_113_25 : Int := Mx0_113 2 * Mx0_113 11
def deB_113_25 : Int := mulModP MMx0_113 (DEx0_113 2) (Ex0_113 11) + mulModP MMx0_113 (Ex0_113 2) (DEx0_113 11)
def dmB_113_25 : Int := DMx0_113 2 * Mx0_113 11 + Mx0_113 2 * DMx0_113 11
def eB_113_26 : Int := mulModP MMx0_113 (Ex0_113 2) (Ex0_113 12)
def mB_113_26 : Int := Mx0_113 2 * Mx0_113 12
def deB_113_26 : Int := mulModP MMx0_113 (DEx0_113 2) (Ex0_113 12) + mulModP MMx0_113 (Ex0_113 2) (DEx0_113 12)
def dmB_113_26 : Int := DMx0_113 2 * Mx0_113 12 + Mx0_113 2 * DMx0_113 12
def eB_113_27 : Int := mulModP MMx0_113 (Ex0_113 4) (Ex0_113 10)
def mB_113_27 : Int := Mx0_113 4 * Mx0_113 10
def deB_113_27 : Int := mulModP MMx0_113 (DEx0_113 4) (Ex0_113 10) + mulModP MMx0_113 (Ex0_113 4) (DEx0_113 10)
def dmB_113_27 : Int := DMx0_113 4 * Mx0_113 10 + Mx0_113 4 * DMx0_113 10
def eB_113_28 : Int := mulModP MMx0_113 (Ex0_113 4) (Ex0_113 11)
def mB_113_28 : Int := Mx0_113 4 * Mx0_113 11
def deB_113_28 : Int := mulModP MMx0_113 (DEx0_113 4) (Ex0_113 11) + mulModP MMx0_113 (Ex0_113 4) (DEx0_113 11)
def dmB_113_28 : Int := DMx0_113 4 * Mx0_113 11 + Mx0_113 4 * DMx0_113 11

def eF_113 : Int := (((((((((((((((((((((((((((((69 * eB_113_0) + 1264131 * eB_113_1) + 69055 * eB_113_2) + 116250 * eB_113_3) + 211254 * eB_113_4) + 134397 * eB_113_5) + 194899 * eB_113_6) + (-109563) * eB_113_7) + (-76357) * eB_113_8) + 103967 * eB_113_9) + (-42278) * eB_113_10) + (-67797) * eB_113_11) + 214980 * eB_113_12) + 74325 * eB_113_13) + (-203459) * eB_113_14) + (-243331) * eB_113_15) + 11923 * eB_113_16) + (-263641) * eB_113_17) + (-172747) * eB_113_18) + (-79028) * eB_113_19) + 193380 * eB_113_20) + (-456874) * eB_113_21) + (-591844) * eB_113_22) + (-519732) * eB_113_23) + (-16485) * eB_113_24) + (-83369) * eB_113_25) + 228121 * eB_113_26) + 213353 * eB_113_27) + (-103599) * eB_113_28) % MMx0_113
def eG_113 : Int := ((((((((((((((((((((((((((((((-254) * eB_113_0) + (-2477186) * eB_113_1) + (-91545) * eB_113_2) + (-231129) * eB_113_3) + (-36576) * eB_113_4) + 21754 * eB_113_5) + (-6631) * eB_113_6) + 89712 * eB_113_7) + 112594 * eB_113_8) + 193317 * eB_113_9) + (-244633) * eB_113_10) + 16082 * eB_113_11) + (-414130) * eB_113_12) + (-209537) * eB_113_13) + 285228 * eB_113_14) + 462896 * eB_113_15) + (-192382) * eB_113_16) + 264360 * eB_113_17) + 176338 * eB_113_18) + 39168 * eB_113_19) + 38744 * eB_113_20) + 293110 * eB_113_21) + 375173 * eB_113_22) + 318395 * eB_113_23) + 70764 * eB_113_24) + 403565 * eB_113_25) + 267550 * eB_113_26) + 315763 * eB_113_27) + 255250 * eB_113_28) % MMx0_113
def deF_113 : Int := (((((((((((((((((((((((((((((69 * deB_113_0) + 1264131 * deB_113_1) + 69055 * deB_113_2) + 116250 * deB_113_3) + 211254 * deB_113_4) + 134397 * deB_113_5) + 194899 * deB_113_6) + (-109563) * deB_113_7) + (-76357) * deB_113_8) + 103967 * deB_113_9) + (-42278) * deB_113_10) + (-67797) * deB_113_11) + 214980 * deB_113_12) + 74325 * deB_113_13) + (-203459) * deB_113_14) + (-243331) * deB_113_15) + 11923 * deB_113_16) + (-263641) * deB_113_17) + (-172747) * deB_113_18) + (-79028) * deB_113_19) + 193380 * deB_113_20) + (-456874) * deB_113_21) + (-591844) * deB_113_22) + (-519732) * deB_113_23) + (-16485) * deB_113_24) + (-83369) * deB_113_25) + 228121 * deB_113_26) + 213353 * deB_113_27) + (-103599) * deB_113_28) % MMx0_113
def deG_113 : Int := ((((((((((((((((((((((((((((((-254) * deB_113_0) + (-2477186) * deB_113_1) + (-91545) * deB_113_2) + (-231129) * deB_113_3) + (-36576) * deB_113_4) + 21754 * deB_113_5) + (-6631) * deB_113_6) + 89712 * deB_113_7) + 112594 * deB_113_8) + 193317 * deB_113_9) + (-244633) * deB_113_10) + 16082 * deB_113_11) + (-414130) * deB_113_12) + (-209537) * deB_113_13) + 285228 * deB_113_14) + 462896 * deB_113_15) + (-192382) * deB_113_16) + 264360 * deB_113_17) + 176338 * deB_113_18) + 39168 * deB_113_19) + 38744 * deB_113_20) + 293110 * deB_113_21) + 375173 * deB_113_22) + 318395 * deB_113_23) + 70764 * deB_113_24) + 403565 * deB_113_25) + 267550 * deB_113_26) + 315763 * deB_113_27) + 255250 * deB_113_28) % MMx0_113
def eH_113 : Int := (mulModP MMx0_113 eF_113 deG_113 - mulModP MMx0_113 eG_113 deF_113) % MMx0_113
def ePhi_113 : Int := (((((((((((-1) * Ex0_113 0) + 1 * Ex0_113 1) + 1 * Ex0_113 2) + 1 * Ex0_113 3) + (-1) * Ex0_113 4) + (-1) * Ex0_113 5) + (-1) * Ex0_113 6) + (-1) * Ex0_113 7) + 1 * Ex0_113 8) + 1 * Ex0_113 9) % MMx0_113
def eG2_113 : Int := mulModP MMx0_113 eG_113 eG_113
def eF2_113 : Int := mulModP MMx0_113 eF_113 eF_113
def eI_113 : Int := (4 * mulModP MMx0_113 eG2_113 eG_113 + (-7) * mulModP MMx0_113 eG2_113 eF_113 + 16 * mulModP MMx0_113 eG_113 eF2_113 + (-28) * mulModP MMx0_113 eF2_113 eF_113) % MMx0_113
def eS_113 : Int := 4 * mulModP MMx0_113 eH_113 eH_113 - mulModP MMx0_113 (mulModP MMx0_113 ePhi_113 ePhi_113) (mulModP MMx0_113 eF_113 eI_113)

def mF_113 : Int := ((((((((((((((((((((((((((((69 * mB_113_0) + 1264131 * mB_113_1) + 69055 * mB_113_2) + 116250 * mB_113_3) + 211254 * mB_113_4) + 134397 * mB_113_5) + 194899 * mB_113_6) + 109563 * mB_113_7) + 76357 * mB_113_8) + 103967 * mB_113_9) + 42278 * mB_113_10) + 67797 * mB_113_11) + 214980 * mB_113_12) + 74325 * mB_113_13) + 203459 * mB_113_14) + 243331 * mB_113_15) + 11923 * mB_113_16) + 263641 * mB_113_17) + 172747 * mB_113_18) + 79028 * mB_113_19) + 193380 * mB_113_20) + 456874 * mB_113_21) + 591844 * mB_113_22) + 519732 * mB_113_23) + 16485 * mB_113_24) + 83369 * mB_113_25) + 228121 * mB_113_26) + 213353 * mB_113_27) + 103599 * mB_113_28
def mG_113 : Int := ((((((((((((((((((((((((((((254 * mB_113_0) + 2477186 * mB_113_1) + 91545 * mB_113_2) + 231129 * mB_113_3) + 36576 * mB_113_4) + 21754 * mB_113_5) + 6631 * mB_113_6) + 89712 * mB_113_7) + 112594 * mB_113_8) + 193317 * mB_113_9) + 244633 * mB_113_10) + 16082 * mB_113_11) + 414130 * mB_113_12) + 209537 * mB_113_13) + 285228 * mB_113_14) + 462896 * mB_113_15) + 192382 * mB_113_16) + 264360 * mB_113_17) + 176338 * mB_113_18) + 39168 * mB_113_19) + 38744 * mB_113_20) + 293110 * mB_113_21) + 375173 * mB_113_22) + 318395 * mB_113_23) + 70764 * mB_113_24) + 403565 * mB_113_25) + 267550 * mB_113_26) + 315763 * mB_113_27) + 255250 * mB_113_28
def dmF_113 : Int := ((((((((((((((((((((((((((((69 * dmB_113_0) + 1264131 * dmB_113_1) + 69055 * dmB_113_2) + 116250 * dmB_113_3) + 211254 * dmB_113_4) + 134397 * dmB_113_5) + 194899 * dmB_113_6) + 109563 * dmB_113_7) + 76357 * dmB_113_8) + 103967 * dmB_113_9) + 42278 * dmB_113_10) + 67797 * dmB_113_11) + 214980 * dmB_113_12) + 74325 * dmB_113_13) + 203459 * dmB_113_14) + 243331 * dmB_113_15) + 11923 * dmB_113_16) + 263641 * dmB_113_17) + 172747 * dmB_113_18) + 79028 * dmB_113_19) + 193380 * dmB_113_20) + 456874 * dmB_113_21) + 591844 * dmB_113_22) + 519732 * dmB_113_23) + 16485 * dmB_113_24) + 83369 * dmB_113_25) + 228121 * dmB_113_26) + 213353 * dmB_113_27) + 103599 * dmB_113_28
def dmG_113 : Int := ((((((((((((((((((((((((((((254 * dmB_113_0) + 2477186 * dmB_113_1) + 91545 * dmB_113_2) + 231129 * dmB_113_3) + 36576 * dmB_113_4) + 21754 * dmB_113_5) + 6631 * dmB_113_6) + 89712 * dmB_113_7) + 112594 * dmB_113_8) + 193317 * dmB_113_9) + 244633 * dmB_113_10) + 16082 * dmB_113_11) + 414130 * dmB_113_12) + 209537 * dmB_113_13) + 285228 * dmB_113_14) + 462896 * dmB_113_15) + 192382 * dmB_113_16) + 264360 * dmB_113_17) + 176338 * dmB_113_18) + 39168 * dmB_113_19) + 38744 * dmB_113_20) + 293110 * dmB_113_21) + 375173 * dmB_113_22) + 318395 * dmB_113_23) + 70764 * dmB_113_24) + 403565 * dmB_113_25) + 267550 * dmB_113_26) + 315763 * dmB_113_27) + 255250 * dmB_113_28
def mH_113 : Int := mF_113 * dmG_113 + mG_113 * dmF_113
def mPhi_113 : Int := (((((((((1 * Mx0_113 0) + 1 * Mx0_113 1) + 1 * Mx0_113 2) + 1 * Mx0_113 3) + 1 * Mx0_113 4) + 1 * Mx0_113 5) + 1 * Mx0_113 6) + 1 * Mx0_113 7) + 1 * Mx0_113 8) + 1 * Mx0_113 9
def mG2_113 : Int := mG_113 * mG_113
def mF2_113 : Int := mF_113 * mF_113
def mI_113 : Int := 4 * (mG2_113 * mG_113) + 7 * (mG2_113 * mF_113) + 16 * (mG_113 * mF2_113) + 28 * (mF2_113 * mF_113)
def mS_113 : Int := 4 * (mH_113 * mH_113) + (mPhi_113 * mPhi_113) * (mF_113 * mI_113)

set_option maxRecDepth 200000 in
theorem eS_113_mod : eS_113 % MMx0_113 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mS_113_lt : mS_113 < BBx0_113 := by decide +kernel

end TauTrack.Level113
