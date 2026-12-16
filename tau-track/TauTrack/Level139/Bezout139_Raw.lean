/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Theta139_Facts_Raw
import TauTrack.Level139.EtaCert139_Raw

/-!
# Zero-import weight-12 Bézout Kronecker certificate for `139a1` (Sturm 140)
-/

namespace TauTrack.Level139

open TauTrack.HeegnerDenom.BoxSlicePure

def BBb_139 : Int := 2 ^ 576
def MMb_139 : Int := BBb_139 ^ 141

def shB_139 (k : Nat) : List Nat := (sh139 k).take 141
def e4B_139 : List Int := e4Tab139.take 141
def e4NB_139 : List Int := e4NTab139.take 141
def e6B_139 : List Int := e6Tab139.take 141
def e6NB_139 : List Int := e6NTab139.take 141
def pentB_139 : List Int := pentTab139.take 141
def pentNB_139 : List Int := pentNTab139.take 141

set_option maxRecDepth 100000 in
theorem length_shB_139 : ∀ k < 14, (shB_139 k).length = 141 := by decide +kernel
theorem length_e4B_139 : e4B_139.length = 141 := by decide +kernel
theorem length_e4NB_139 : e4NB_139.length = 141 := by decide +kernel
theorem length_e6B_139 : e6B_139.length = 141 := by decide +kernel
theorem length_e6NB_139 : e6NB_139.length = 141 := by decide +kernel
theorem length_pentB_139 : pentB_139.length = 141 := by decide +kernel
theorem length_pentNB_139 : pentNB_139.length = 141 := by decide +kernel

def Eb_139 (k : Nat) : Int := packIP BBb_139 (shB_139 k)
def Mb_139 (k : Nat) : Int := packIP 1 (shB_139 k)
def Ee4b_139 : Int := packZP BBb_139 e4B_139
def Me4b_139 : Int := packZAbsP e4B_139
def Ee4Nb_139 : Int := packZP BBb_139 e4NB_139
def Me4Nb_139 : Int := packZAbsP e4NB_139
def Ee6b_139 : Int := packZP BBb_139 e6B_139
def Me6b_139 : Int := packZAbsP e6B_139
def Ee6Nb_139 : Int := packZP BBb_139 e6NB_139
def Me6Nb_139 : Int := packZAbsP e6NB_139
def Epentb_139 : Int := packZP BBb_139 pentB_139
def Mpentb_139 : Int := packZAbsP pentB_139
def EpentNb_139 : Int := packZP BBb_139 pentNB_139
def MpentNb_139 : Int := packZAbsP pentNB_139

def eE0b_139 : Int := mulModP MMb_139 (powModP MMb_139 BBb_139 70) (mulModP MMb_139 (powModP MMb_139 Epentb_139 12) (powModP MMb_139 EpentNb_139 12))
def mE0b_139 : Int := 1 * (Mpentb_139 ^ 12 * MpentNb_139 ^ 12)

def eUmon_139_0 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Ee6b_139)
def mUmon_139_0 : Int := ((Mb_139 0) * (Mb_139 0)) * (Me6b_139)
def eUmon_139_1 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Ee6Nb_139)
def mUmon_139_1 : Int := ((Mb_139 0) * (Mb_139 0)) * (Me6Nb_139)
def eUmon_139_2 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Ee4b_139)
def mUmon_139_2 : Int := (((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Me4b_139)
def eUmon_139_3 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Ee4Nb_139)
def mUmon_139_3 : Int := (((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Me4Nb_139)
def eUmon_139_4 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)
def mUmon_139_4 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)
def eUmon_139_5 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)
def mUmon_139_5 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)
def eUmon_139_6 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)
def mUmon_139_6 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)
def eUmon_139_7 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 3)
def mUmon_139_7 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 3)
def eUmon_139_8 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 4)
def mUmon_139_8 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 4)
def eUmon_139_9 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 5)
def mUmon_139_9 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 5)
def eUmon_139_10 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 6)
def mUmon_139_10 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 6)
def eUmon_139_11 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 7)
def mUmon_139_11 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 7)
def eUmon_139_12 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 8)
def mUmon_139_12 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 8)
def eUmon_139_13 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 9)
def mUmon_139_13 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 9)
def eUmon_139_14 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 10)
def mUmon_139_14 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 10)
def eUmon_139_15 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 0)) (Eb_139 11)
def mUmon_139_15 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 11)
def eUmon_139_16 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)
def mUmon_139_16 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)
def eUmon_139_17 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)
def mUmon_139_17 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)
def eUmon_139_18 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 3)
def mUmon_139_18 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 3)
def eUmon_139_19 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 4)
def mUmon_139_19 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 4)
def eUmon_139_20 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 5)
def mUmon_139_20 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 5)
def eUmon_139_21 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 6)
def mUmon_139_21 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 6)
def eUmon_139_22 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 7)
def mUmon_139_22 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 7)
def eUmon_139_23 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 8)
def mUmon_139_23 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 8)
def eUmon_139_24 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 9)
def mUmon_139_24 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 9)
def eUmon_139_25 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 10)
def mUmon_139_25 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 10)
def eUmon_139_26 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 1)) (Eb_139 11)
def mUmon_139_26 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 11)
def eUmon_139_27 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 2)
def mUmon_139_27 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 2)
def eUmon_139_28 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 3)
def mUmon_139_28 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 3)
def eUmon_139_29 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 4)
def mUmon_139_29 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 4)
def eUmon_139_30 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 5)
def mUmon_139_30 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 5)
def eUmon_139_31 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 6)
def mUmon_139_31 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 6)
def eUmon_139_32 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 7)
def mUmon_139_32 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 7)
def eUmon_139_33 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 8)
def mUmon_139_33 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 8)
def eUmon_139_34 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 9)
def mUmon_139_34 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 9)
def eUmon_139_35 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 10)
def mUmon_139_35 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 10)
def eUmon_139_36 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)) (Eb_139 2)) (Eb_139 11)
def mUmon_139_36 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)) * (Mb_139 2)) * (Mb_139 11)
def eUmon_139_37 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Ee4b_139)
def mUmon_139_37 : Int := (((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Me4b_139)
def eUmon_139_38 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Ee4Nb_139)
def mUmon_139_38 : Int := (((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Me4Nb_139)
def eUmon_139_39 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)
def mUmon_139_39 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)
def eUmon_139_40 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)
def mUmon_139_40 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)
def eUmon_139_41 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 3)
def mUmon_139_41 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 3)
def eUmon_139_42 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 4)
def mUmon_139_42 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 4)
def eUmon_139_43 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 5)
def mUmon_139_43 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 5)
def eUmon_139_44 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 6)
def mUmon_139_44 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 6)
def eUmon_139_45 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 7)
def mUmon_139_45 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 7)
def eUmon_139_46 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 8)
def mUmon_139_46 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 8)
def eUmon_139_47 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 9)
def mUmon_139_47 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 9)
def eUmon_139_48 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 10)
def mUmon_139_48 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 10)
def eUmon_139_49 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 1)) (Eb_139 11)
def mUmon_139_49 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 11)
def eUmon_139_50 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 2)
def mUmon_139_50 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 2)
def eUmon_139_51 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 3)
def mUmon_139_51 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 3)
def eUmon_139_52 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 4)
def mUmon_139_52 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 4)
def eUmon_139_53 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 5)
def mUmon_139_53 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 5)
def eUmon_139_54 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 6)
def mUmon_139_54 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 6)
def eUmon_139_55 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 7)
def mUmon_139_55 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 7)
def eUmon_139_56 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 8)
def mUmon_139_56 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 8)
def eUmon_139_57 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 9)
def mUmon_139_57 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 9)
def eUmon_139_58 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 10)
def mUmon_139_58 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 10)
def eUmon_139_59 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)) (Eb_139 2)) (Eb_139 11)
def mUmon_139_59 : Int := ((((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 11)
def eUmon_139_60 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Ee6b_139)
def mUmon_139_60 : Int := ((Mb_139 0) * (Mb_139 1)) * (Me6b_139)
def eUmon_139_61 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Ee6Nb_139)
def mUmon_139_61 : Int := ((Mb_139 0) * (Mb_139 1)) * (Me6Nb_139)
def eUmon_139_62 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Ee4b_139)
def mUmon_139_62 : Int := (((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Me4b_139)
def eUmon_139_63 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Ee4Nb_139)
def mUmon_139_63 : Int := (((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Me4Nb_139)
def eUmon_139_64 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)
def mUmon_139_64 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)
def eUmon_139_65 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)
def mUmon_139_65 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)
def eUmon_139_66 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 3)
def mUmon_139_66 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 3)
def eUmon_139_67 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 4)
def mUmon_139_67 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 4)
def eUmon_139_68 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 5)
def mUmon_139_68 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 5)
def eUmon_139_69 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 6)
def mUmon_139_69 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 6)
def eUmon_139_70 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 7)
def mUmon_139_70 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 7)
def eUmon_139_71 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 8)
def mUmon_139_71 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 8)
def eUmon_139_72 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 9)
def mUmon_139_72 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 9)
def eUmon_139_73 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 10)
def mUmon_139_73 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 10)
def eUmon_139_74 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 11)
def mUmon_139_74 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 11)
def eUmon_139_75 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 2)
def mUmon_139_75 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 2)
def eUmon_139_76 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 3)
def mUmon_139_76 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 3)
def eUmon_139_77 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 4)
def mUmon_139_77 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 4)
def eUmon_139_78 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 5)
def mUmon_139_78 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 5)
def eUmon_139_79 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 6)
def mUmon_139_79 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 6)
def eUmon_139_80 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 7)
def mUmon_139_80 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 7)
def eUmon_139_81 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 8)
def mUmon_139_81 : Int := ((((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 8)
def eUmon_139_82 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Ee6b_139)
def mUmon_139_82 : Int := ((Mb_139 1) * (Mb_139 1)) * (Me6b_139)
def eUmon_139_83 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Ee6Nb_139)
def mUmon_139_83 : Int := ((Mb_139 1) * (Mb_139 1)) * (Me6Nb_139)
def eUmon_139_84 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Ee4b_139)
def mUmon_139_84 : Int := (((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Me4b_139)
def eUmon_139_85 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Ee4Nb_139)
def mUmon_139_85 : Int := (((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Me4Nb_139)
def eUmon_139_86 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)
def mUmon_139_86 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)
def eUmon_139_87 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)
def mUmon_139_87 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)
def eUmon_139_88 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 3)
def mUmon_139_88 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 3)
def eUmon_139_89 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 4)
def mUmon_139_89 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 4)
def eUmon_139_90 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 5)
def mUmon_139_90 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 5)
def eUmon_139_91 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 6)
def mUmon_139_91 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 6)
def eUmon_139_92 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 7)
def mUmon_139_92 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 7)
def eUmon_139_93 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 8)
def mUmon_139_93 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 8)
def eUmon_139_94 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 9)
def mUmon_139_94 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 9)
def eUmon_139_95 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 10)
def mUmon_139_95 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 10)
def eUmon_139_96 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 1)) (Eb_139 11)
def mUmon_139_96 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 11)
def eUmon_139_97 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 2)
def mUmon_139_97 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 2)
def eUmon_139_98 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 3)
def mUmon_139_98 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 3)
def eUmon_139_99 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 4)
def mUmon_139_99 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 4)
def eUmon_139_100 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 5)
def mUmon_139_100 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 5)
def eUmon_139_101 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 6)
def mUmon_139_101 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 6)
def eUmon_139_102 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 7)
def mUmon_139_102 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 7)
def eUmon_139_103 : Int := mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (mulModP MMb_139 (Eb_139 1) (Eb_139 1)) (Eb_139 1)) (Eb_139 2)) (Eb_139 8)
def mUmon_139_103 : Int := ((((Mb_139 1) * (Mb_139 1)) * (Mb_139 1)) * (Mb_139 2)) * (Mb_139 8)
def eUmon_139_104 : Int := mulModP MMb_139 (Ee4b_139) (Ee6b_139)
def mUmon_139_104 : Int := (Me4b_139) * (Me6b_139)
def eUmon_139_105 : Int := mulModP MMb_139 (Ee4b_139) (Ee6Nb_139)
def mUmon_139_105 : Int := (Me4b_139) * (Me6Nb_139)

def eVmon_139_0 : Int := Ee6b_139
def mVmon_139_0 : Int := Me6b_139
def eVmon_139_1 : Int := Ee6Nb_139
def mVmon_139_1 : Int := Me6Nb_139
def eVmon_139_2 : Int := mulModP MMb_139 (Eb_139 0) (Ee4b_139)
def mVmon_139_2 : Int := (Mb_139 0) * (Me4b_139)
def eVmon_139_3 : Int := mulModP MMb_139 (Eb_139 0) (Ee4Nb_139)
def mVmon_139_3 : Int := (Mb_139 0) * (Me4Nb_139)
def eVmon_139_4 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 0)
def mVmon_139_4 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 0)
def eVmon_139_5 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 1)
def mVmon_139_5 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 1)
def eVmon_139_6 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 2)
def mVmon_139_6 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 2)
def eVmon_139_7 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 3)
def mVmon_139_7 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 3)
def eVmon_139_8 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 4)
def mVmon_139_8 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 4)
def eVmon_139_9 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 5)
def mVmon_139_9 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 5)
def eVmon_139_10 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 6)
def mVmon_139_10 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 6)
def eVmon_139_11 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 7)
def mVmon_139_11 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 7)
def eVmon_139_12 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 8)
def mVmon_139_12 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 8)
def eVmon_139_14 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 10)
def mVmon_139_14 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 10)
def eVmon_139_15 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 0)) (Eb_139 11)
def mVmon_139_15 : Int := ((Mb_139 0) * (Mb_139 0)) * (Mb_139 11)
def eVmon_139_16 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 1)
def mVmon_139_16 : Int := ((Mb_139 0) * (Mb_139 1)) * (Mb_139 1)
def eVmon_139_17 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 2)
def mVmon_139_17 : Int := ((Mb_139 0) * (Mb_139 1)) * (Mb_139 2)
def eVmon_139_18 : Int := mulModP MMb_139 (mulModP MMb_139 (Eb_139 0) (Eb_139 1)) (Eb_139 3)
def mVmon_139_18 : Int := ((Mb_139 0) * (Mb_139 1)) * (Mb_139 3)
def eVmon_139_37 : Int := mulModP MMb_139 (Eb_139 1) (Ee4b_139)
def mVmon_139_37 : Int := (Mb_139 1) * (Me4b_139)
def eVmon_139_38 : Int := mulModP MMb_139 (Eb_139 1) (Ee4Nb_139)
def mVmon_139_38 : Int := (Mb_139 1) * (Me4Nb_139)

def eUb_139 : Int := ((((((((-464940219298695475465966456343611905349137150921778863975863393932904936473815129235940710015455426951720495036807232800) * eUmon_139_0 + (1802723301845136524959477995249007589442369433457129529813247624206835476492278977131779457809511951218096763656595500245399200 * eUmon_139_1 + (-13412631988642439641374577044366697173506385286624990414725430477008981967913699818584641096770895230124560024763716620792) * eUmon_139_2)) + (53020538444890073467181699819898087535814817956567357764275164275300494039799601399855240348115228879827347031321506128608392 * eUmon_139_3 + ((-94808297504852595267835348923265375478452977093877148057084069366074563848276255172292292344746056222995017442156772332408080) * eUmon_139_4 + (-599046705365638610388241036438337956390283253202925624628519322462831424168206942719214248469329416722186597449528926660661200) * eUmon_139_5))) + (((-560328654349766294508330770885808874798646711765591833706746865277412278463930371983614152033430825550181038254869666708145360) * eUmon_139_6 + ((-294818288555659879657555022296756270561071310859186650612495587400216564518561523145163286276358344573406269065551686425289300) * eUmon_139_7 + 551857533205081469004176847909468195575421133260175614134520807952414401567782811426834408338495346227122385417232288262199340 * eUmon_139_8)) + ((178423264983948345177200056593004738030102031868188740399120214723620022550841257722479457777476551468014614478654616528781020 * eUmon_139_9 + (-296248606186050075824875851768527920256987889853121108868323745991376261491941656350597030139640783792123507503175395802353170) * eUmon_139_10) + ((-22200981745572831585695539975959825470997456250034556755572178148434058949966010789742092750195414663731751813880538887776070) * eUmon_139_11 + (-506151086915025491800881836777635512521664687357149195431154461207502241512208525357791211119017322158468870385319414103532790) * eUmon_139_12)))) + ((((-463170702508898554736108206093249922845123390029627279548517915824278945698121447090676627064870160821056254664520302098019630) * eUmon_139_13 + (363712492642329989471800431693392531635512802832811196972093932839400956867129018731165452314422801647226998575334726839219960 * eUmon_139_14 + 234062079307322915593187634842351608997032439736800715507936048448261407519592537050936621375455257219555280337380065626830560 * eUmon_139_15)) + ((-1261965163713009187862292354935982189106463742967344106849376111103481641856907608568120988985666312959500769411736257786360700) * eUmon_139_16 + ((-4496371056849133750607180500302276424483907533881915163599058642096785977224077462081627294794017922107107812967956262013290880) * eUmon_139_17 + 4026330430667052509601223786379723028571418854597411185527214216105139655829922001453773720604105145578996174317098447135102170 * eUmon_139_18))) + (((-727993799742676129151580076610272522400076773212162640822144603753520125334849581298144023304026041295518930300433357488022830) * eUmon_139_19 + (4104702308534703711816627594149218811958698965765392568861771608911385915394678897249236113775518696041834790911381491589857410 * eUmon_139_20 + 92952227854268543412847228535655724806083368116396916684537131987309490872191519616070268283213094994641909498718414933681665 * eUmon_139_21)) + ((778293769051501402361503613191007991982832383207769073416900448218394231952118745354049934317111348973289201481989503846900695 * eUmon_139_22 + (-263286197350064672368701956624211866261567464818519303712896955505879308466216363844617658109700768922075270597071504986117465) * eUmon_139_23) + ((-1936112555665968683861016469516184072195144255216781017830550385605610985615965044729958240401353927428158213522857508223178225) * eUmon_139_24 + (-557982674474809478426177907736359954191098868210217132758055126178546159252781230692673660190193034719645700502046005068293980) * eUmon_139_25))))) + (((((-456857574642228176229522962198471153977083304910194454841097497693280116017517348457401341958608463421448402775380368619049040) * eUmon_139_26 + ((-462294057538612851376741494073444356286550599189587102244387626402802760994310116194289289056642705822724721946826429071371480) * eUmon_139_27 + 811890590519518803204676987172259217493613504499543781406372166496679812226348860289611142760212830028944179812364459732987260 * eUmon_139_28)) + ((-1304955585973050779646027691164499668095126388744097747315352107879649425421113171680877769685166204218849642904489208476580540) * eUmon_139_29 + (17133560871569454004656125159026344404841939680947871817794611511582691458307528968765081469063823116522990714425229475913700 * eUmon_139_30 + 282220378904510113390554297365706418235410376500821915664552406787671308725667800954501292607681935194103904602014944587403230 * eUmon_139_31))) + ((495648148860953723696296560042106637959559330917524808006910425882421985008324687648050411639895202662026592012385472397195710 * eUmon_139_32 + (852374623460980366514649266457747658333436850469432243831960517594584359900509377364482751160331431637427653336578290235724330 * eUmon_139_33 + 541176977365197529683703572836982610348915168090425339494844730699005662328837177298201196855618124326494807746793253266050590 * eUmon_139_34)) + ((367980721369825761859533080543741135817269483505127681218319491300062539123728718011159389705723790157217592363707802164457160 * eUmon_139_35 + 183125825879501803007777342984595323993943759366565246618038814590642904791008748905028711693318157650510207963393515871587360 * eUmon_139_36) + ((-896346781546858056001804928959693784984908017978961279299305610635869422827971220259855328175482165660297282762159801668628) * eUmon_139_37 + (-18302694141929587713622364740261192753767817396045027672317656667252230742479419429681094812057671397774325923707286088718470612) * eUmon_139_38)))) + ((((-2987460489613841179318016822289769016612916739720471131277104688005392541154370483800388220695534083674700861920040223422410600) * eUmon_139_39 + ((-3168319251219643863156758298857458091111658785102146365664145764083163037710897398697973670655944064902892795291547116620805300) * eUmon_139_40 + 212989891448082513980814615038315192960886292054440946991837242001788093381332063533424722831033259010968654767205453586442120 * eUmon_139_41)) + ((6541714437386815605342903665089668691198323330049238651240729502605757777163158689569003601086551313164510868647906025566533500 * eUmon_139_42 + 7991428406097696374575544050339941584730849157630094724025501907658329186608972762993675023361717779436767270369457133511572000 * eUmon_139_43) + (253070475218003881038896914282735078624907029107356086899890338953322860160119593356674899229659625868054852238206510941437180 * eUmon_139_44 + 449220809026427560139176241068555012495498024437450266159423707956703024244098895001826185640416733591310686649031587470444470 * eUmon_139_45))) + (((-362533059631036896133147686676054853341378008725767638160737302036087913478990896213175059845992092800631739449420293052558010) * eUmon_139_46 + ((-1000694924530708916085259374538886330260480031043877903112998236705843327905141646459621733362160433309429618724065233880593240) * eUmon_139_47 + 635788957601487731528944035492527832514381938213911111966317224175425347094630209984518012173018982427605034083501243414484480 * eUmon_139_48)) + (((-586288883059456430629677046077201754970557582565519195278346736293520330597094079518682908277758405808785230679150356861876480) * eUmon_139_49 + (-2583708930817768336840528846648064013723170302457342130717947025172872384563383770000248744109926688941049809640079272866924660) * eUmon_139_50) + (6072724773556146343655791075101281345082838898948882673641348568200967785492824016551877114548846723682699458446220080109392450 * eUmon_139_51 + (-1153110179474650896969222064204228499496831009690379096475348724840933886756381390702008977742836465162599881445925451916043650) * eUmon_139_52)))))) + (((((7114359655028133536572814547342054726709440561346670470210020382948722306140452163730676684095170558466373270418661422041833790 * eUmon_139_53 + (244911761203052309957170568222168604977743775225874138710553714558484471502839659363095929829191186295199563358860977860727825 * eUmon_139_54 + 1015628788430480303622140526478265420504039499040823095559313484129677750704069921252879052477396103631783511447805182939022825 * eUmon_139_55)) + (285244107214501387733133059789461024415726759397410260343510376019825714710137747423828120272139906330697146053518824306375395 * eUmon_139_56 + ((-3549109299831684180784191943550829234367627687038043382371757250772631005992005847731600282646244872354236149701010980107231535) * eUmon_139_57 + 130559699118005519794755801227449922679373301536829636714565642141356746261726025897004194584176556531766911453725269339449500 * eUmon_139_58))) + (((-694127128046914576723517079380557451460239798731351928548693400811746112085920019610359198951158230359270300288139730198216240) * eUmon_139_59 + (224005697875734232773868978175571021200379402828330639955552386689652324523263694017731745516970218426205394333143152000 * eUmon_139_60 + 744662598182213287053904633692418630615440880231872323360619750334224249869248182235203092009581286714089596105081771171216000 * eUmon_139_61)) + ((23372365994323414080396965356082896516773434139124842223415710031782910607785681995956626892379317180657356854241370388800 * eUmon_139_62 + (-1651175481907601993292932075089491798078586496607446384335486495960023272031266119400880265740150277657366859172095597440564800) * eUmon_139_63) + ((-1103009912559216341735167686497775269946661003804193396594903372714713305944852107900219252338276647560997735938495104706224000) * eUmon_139_64 + (-2280895526030361785434783125944360036648788303604688587656018631159393222299484319364089168623479240172252650065066961338048000) * eUmon_139_65)))) + (((1665439485559252782979856240773382198228219713391926017257471751421240497088050918553394584658602227373021236050412029203680000 * eUmon_139_66 + ((-1112658244671177904537025077962852410959207646515703097856169904002658238269533942894647264190213205513222281583216553649088000) * eUmon_139_67 + 1220111584749808184743507568572696341485877363352344936755567285800289161746674675762649461319169383572092312826104501652352000 * eUmon_139_68)) + (398696192751591837397500232730016943812468798888731654116833358440295235543528419162311030554832436366084942386528847058448000 * eUmon_139_69 + ((-32348534306023571794361932694849462407543347317702537164628315242372999535195136605407950793986835258049361776237326906632000) * eUmon_139_70 + 950282453529581039428017727338925924093024734250689680013993990836562652004845925359873814336015041476742638699900671058144000 * eUmon_139_71))) + ((7751368519872599109123085243935930624349317494229305907348698876123074004083153375763497198995709017603208050286813310088000 * eUmon_139_72 + (98130303441886226136652895731151916359225948050543718173329548759380596847728266548446657176013270949673848547361145684224000 * eUmon_139_73 + (-191991995959750266731164791820643108197010866435216215491738996474532285088152238754151107375882446827528968157469079580288000) * eUmon_139_74)) + (((-1195316809792499630818885679242931876685849262894410620249159605598726006676940283180270135918385169255340478128128508193312000) * eUmon_139_75 + 1721453294300937795624964645238942968406308988108799858999278164038209195321244042259766786540666566136303033827415617136928000 * eUmon_139_76) + ((-1541067569266995681070272481986424141441889535153669511999228782533089240719156922570531837278682483785781114597430214724512000) * eUmon_139_77 + 1428392280117158560239302351675303090608425544748918257438776175215822177743809523097915128100566722606208968389230582023536000 * eUmon_139_78))))) + ((((596245481201320644444998631891508609120041032568486819001808655925840251954306372021701674899457784781138832867941471093168000 * eUmon_139_79 + (76803035875500107866636230523030792479528242836997280539696817979168627284906984822037181193362778521525661709826076760152000 * eUmon_139_80 + 1482282738275925265459595683637159767709806647444649158767051302006007725912237191246367088307064117755716579204744876562072000 * eUmon_139_81)) + ((-138592668072457179494633866676603526808091155695015286782312520402961046666507001490917127403873759369320177488929600000) * eUmon_139_82 + (281040647871406211734497967157443071363085513653019014702771161492504550482383052754210606503684134245435415401717819443520000 * eUmon_139_83 + (-15711138620146367404488945897929637355035371092840473298113644908567521204216265496688800787649181603160105082230465888000) * eUmon_139_84))) + (((-334287640835067349348366511759991330472300949735430821182670635840384246180701886592639366648449151802680812412278778156832000) * eUmon_139_85 + ((-149433156404152434300490094838509874947733615226364596803386747355922102780830675828581380576142608903414784817922684938432000) * eUmon_139_86 + (-619875757851928674062413439998264054560250488158483294228426700363307832048393254966539304248050557687121025813892894581504000) * eUmon_139_87)) + ((454863945268255238637639618418474218274449551928111851516604242636484264358827123742014819450356624822503776828421228844928000 * eUmon_139_88 + (-360048011674376630948315880059169913850854671664646658328608155495389733184938780460934687756602954768305607235030381489920000) * eUmon_139_89) + (270365742758827295416906465033135140558960898821205553868910181244464787628775733248455652626173278607768803428409582909184000 * eUmon_139_90 + 104025010623790814952167989728026466801268736307792311234551578437833066437122903331459090454107148930325363208005874818880000 * eUmon_139_91)))) + ((((-21728935329740091317161246706384194211465967928055644402954506039274008687559523990943278968794181430683135044819946863264000) * eUmon_139_92 + (220358547901993636751976133137264695992678995801700724336941724119054308312751122735730507781981827125825049193520572543232000 * eUmon_139_93 + (-49769125034909132240178600627152463359818917941888764884382680936750479430000807277866660683180446496593967331433137944544000) * eUmon_139_94)) + ((1298775004253146858204132290502453408102588263505000606101138840420150727569360111912613695288627451599292591558727232000000 * eUmon_139_95 + 1833562942006614999947171320296194910982012922894121197250759803011115161867927637372508238884518447454307260898038710784000 * eUmon_139_96) + ((-455791195452424324723002247262956428221129186466451073292886759977678938407490029761479748947481639647396629033961548142976000) * eUmon_139_97 + 616510539391752232052599487323702527517575429743142610133702481362841997699537156070786870807183301333582738913904707992192000 * eUmon_139_98))) + (((-516845127804309782876189569489298762505844339488740120813707829239974845173370484641961658827698028935716776340434590014080000) * eUmon_139_99 + (555375201140711468270265267365813244330670756903303345379860312804317327030323182319154018472548712228267344022900843528896000 * eUmon_139_100 + 216155533071957938823662848679674095584063754811143914135835936873530479325472552154325280244055119588021318203111485555520000 * eUmon_139_101)) + (((-36519597211575748419464272150897373904953257548257259564430300803791914789200715407439753933570037776377123151188516257184000) * eUmon_139_102 + 549016329987733373897011300144041750922986153766860928375272923605028600977891187875743770797245180636814394152027057428960000 * eUmon_139_103) + (19203605843154383779542233456960430491090939232779584088384201598592548476188646727446996827146253156223133576192000 * eUmon_139_104 + (-61810542292820812238810668378181980567807237242987936623029612508573140533735404695055911396461724324324837143432723456000) * eUmon_139_105)))))))) % MMb_139
def mUb_139 : Int := ((((((464940219298695475465966456343611905349137150921778863975863393932904936473815129235940710015455426951720495036807232800 * mUmon_139_0 + (1802723301845136524959477995249007589442369433457129529813247624206835476492278977131779457809511951218096763656595500245399200 * mUmon_139_1 + 13412631988642439641374577044366697173506385286624990414725430477008981967913699818584641096770895230124560024763716620792 * mUmon_139_2)) + (53020538444890073467181699819898087535814817956567357764275164275300494039799601399855240348115228879827347031321506128608392 * mUmon_139_3 + (94808297504852595267835348923265375478452977093877148057084069366074563848276255172292292344746056222995017442156772332408080 * mUmon_139_4 + 599046705365638610388241036438337956390283253202925624628519322462831424168206942719214248469329416722186597449528926660661200 * mUmon_139_5))) + ((560328654349766294508330770885808874798646711765591833706746865277412278463930371983614152033430825550181038254869666708145360 * mUmon_139_6 + (294818288555659879657555022296756270561071310859186650612495587400216564518561523145163286276358344573406269065551686425289300 * mUmon_139_7 + 551857533205081469004176847909468195575421133260175614134520807952414401567782811426834408338495346227122385417232288262199340 * mUmon_139_8)) + ((178423264983948345177200056593004738030102031868188740399120214723620022550841257722479457777476551468014614478654616528781020 * mUmon_139_9 + 296248606186050075824875851768527920256987889853121108868323745991376261491941656350597030139640783792123507503175395802353170 * mUmon_139_10) + (22200981745572831585695539975959825470997456250034556755572178148434058949966010789742092750195414663731751813880538887776070 * mUmon_139_11 + 506151086915025491800881836777635512521664687357149195431154461207502241512208525357791211119017322158468870385319414103532790 * mUmon_139_12)))) + (((463170702508898554736108206093249922845123390029627279548517915824278945698121447090676627064870160821056254664520302098019630 * mUmon_139_13 + (363712492642329989471800431693392531635512802832811196972093932839400956867129018731165452314422801647226998575334726839219960 * mUmon_139_14 + 234062079307322915593187634842351608997032439736800715507936048448261407519592537050936621375455257219555280337380065626830560 * mUmon_139_15)) + (1261965163713009187862292354935982189106463742967344106849376111103481641856907608568120988985666312959500769411736257786360700 * mUmon_139_16 + (4496371056849133750607180500302276424483907533881915163599058642096785977224077462081627294794017922107107812967956262013290880 * mUmon_139_17 + 4026330430667052509601223786379723028571418854597411185527214216105139655829922001453773720604105145578996174317098447135102170 * mUmon_139_18))) + ((727993799742676129151580076610272522400076773212162640822144603753520125334849581298144023304026041295518930300433357488022830 * mUmon_139_19 + (4104702308534703711816627594149218811958698965765392568861771608911385915394678897249236113775518696041834790911381491589857410 * mUmon_139_20 + 92952227854268543412847228535655724806083368116396916684537131987309490872191519616070268283213094994641909498718414933681665 * mUmon_139_21)) + ((778293769051501402361503613191007991982832383207769073416900448218394231952118745354049934317111348973289201481989503846900695 * mUmon_139_22 + 263286197350064672368701956624211866261567464818519303712896955505879308466216363844617658109700768922075270597071504986117465 * mUmon_139_23) + (1936112555665968683861016469516184072195144255216781017830550385605610985615965044729958240401353927428158213522857508223178225 * mUmon_139_24 + 557982674474809478426177907736359954191098868210217132758055126178546159252781230692673660190193034719645700502046005068293980 * mUmon_139_25))))) + ((((456857574642228176229522962198471153977083304910194454841097497693280116017517348457401341958608463421448402775380368619049040 * mUmon_139_26 + (462294057538612851376741494073444356286550599189587102244387626402802760994310116194289289056642705822724721946826429071371480 * mUmon_139_27 + 811890590519518803204676987172259217493613504499543781406372166496679812226348860289611142760212830028944179812364459732987260 * mUmon_139_28)) + (1304955585973050779646027691164499668095126388744097747315352107879649425421113171680877769685166204218849642904489208476580540 * mUmon_139_29 + (17133560871569454004656125159026344404841939680947871817794611511582691458307528968765081469063823116522990714425229475913700 * mUmon_139_30 + 282220378904510113390554297365706418235410376500821915664552406787671308725667800954501292607681935194103904602014944587403230 * mUmon_139_31))) + ((495648148860953723696296560042106637959559330917524808006910425882421985008324687648050411639895202662026592012385472397195710 * mUmon_139_32 + (852374623460980366514649266457747658333436850469432243831960517594584359900509377364482751160331431637427653336578290235724330 * mUmon_139_33 + 541176977365197529683703572836982610348915168090425339494844730699005662328837177298201196855618124326494807746793253266050590 * mUmon_139_34)) + ((367980721369825761859533080543741135817269483505127681218319491300062539123728718011159389705723790157217592363707802164457160 * mUmon_139_35 + 183125825879501803007777342984595323993943759366565246618038814590642904791008748905028711693318157650510207963393515871587360 * mUmon_139_36) + (896346781546858056001804928959693784984908017978961279299305610635869422827971220259855328175482165660297282762159801668628 * mUmon_139_37 + 18302694141929587713622364740261192753767817396045027672317656667252230742479419429681094812057671397774325923707286088718470612 * mUmon_139_38)))) + (((2987460489613841179318016822289769016612916739720471131277104688005392541154370483800388220695534083674700861920040223422410600 * mUmon_139_39 + (3168319251219643863156758298857458091111658785102146365664145764083163037710897398697973670655944064902892795291547116620805300 * mUmon_139_40 + 212989891448082513980814615038315192960886292054440946991837242001788093381332063533424722831033259010968654767205453586442120 * mUmon_139_41)) + ((6541714437386815605342903665089668691198323330049238651240729502605757777163158689569003601086551313164510868647906025566533500 * mUmon_139_42 + 7991428406097696374575544050339941584730849157630094724025501907658329186608972762993675023361717779436767270369457133511572000 * mUmon_139_43) + (253070475218003881038896914282735078624907029107356086899890338953322860160119593356674899229659625868054852238206510941437180 * mUmon_139_44 + 449220809026427560139176241068555012495498024437450266159423707956703024244098895001826185640416733591310686649031587470444470 * mUmon_139_45))) + ((362533059631036896133147686676054853341378008725767638160737302036087913478990896213175059845992092800631739449420293052558010 * mUmon_139_46 + (1000694924530708916085259374538886330260480031043877903112998236705843327905141646459621733362160433309429618724065233880593240 * mUmon_139_47 + 635788957601487731528944035492527832514381938213911111966317224175425347094630209984518012173018982427605034083501243414484480 * mUmon_139_48)) + ((586288883059456430629677046077201754970557582565519195278346736293520330597094079518682908277758405808785230679150356861876480 * mUmon_139_49 + 2583708930817768336840528846648064013723170302457342130717947025172872384563383770000248744109926688941049809640079272866924660 * mUmon_139_50) + (6072724773556146343655791075101281345082838898948882673641348568200967785492824016551877114548846723682699458446220080109392450 * mUmon_139_51 + 1153110179474650896969222064204228499496831009690379096475348724840933886756381390702008977742836465162599881445925451916043650 * mUmon_139_52)))))) + (((((7114359655028133536572814547342054726709440561346670470210020382948722306140452163730676684095170558466373270418661422041833790 * mUmon_139_53 + (244911761203052309957170568222168604977743775225874138710553714558484471502839659363095929829191186295199563358860977860727825 * mUmon_139_54 + 1015628788430480303622140526478265420504039499040823095559313484129677750704069921252879052477396103631783511447805182939022825 * mUmon_139_55)) + (285244107214501387733133059789461024415726759397410260343510376019825714710137747423828120272139906330697146053518824306375395 * mUmon_139_56 + (3549109299831684180784191943550829234367627687038043382371757250772631005992005847731600282646244872354236149701010980107231535 * mUmon_139_57 + 130559699118005519794755801227449922679373301536829636714565642141356746261726025897004194584176556531766911453725269339449500 * mUmon_139_58))) + ((694127128046914576723517079380557451460239798731351928548693400811746112085920019610359198951158230359270300288139730198216240 * mUmon_139_59 + (224005697875734232773868978175571021200379402828330639955552386689652324523263694017731745516970218426205394333143152000 * mUmon_139_60 + 744662598182213287053904633692418630615440880231872323360619750334224249869248182235203092009581286714089596105081771171216000 * mUmon_139_61)) + ((23372365994323414080396965356082896516773434139124842223415710031782910607785681995956626892379317180657356854241370388800 * mUmon_139_62 + 1651175481907601993292932075089491798078586496607446384335486495960023272031266119400880265740150277657366859172095597440564800 * mUmon_139_63) + (1103009912559216341735167686497775269946661003804193396594903372714713305944852107900219252338276647560997735938495104706224000 * mUmon_139_64 + 2280895526030361785434783125944360036648788303604688587656018631159393222299484319364089168623479240172252650065066961338048000 * mUmon_139_65)))) + (((1665439485559252782979856240773382198228219713391926017257471751421240497088050918553394584658602227373021236050412029203680000 * mUmon_139_66 + (1112658244671177904537025077962852410959207646515703097856169904002658238269533942894647264190213205513222281583216553649088000 * mUmon_139_67 + 1220111584749808184743507568572696341485877363352344936755567285800289161746674675762649461319169383572092312826104501652352000 * mUmon_139_68)) + (398696192751591837397500232730016943812468798888731654116833358440295235543528419162311030554832436366084942386528847058448000 * mUmon_139_69 + (32348534306023571794361932694849462407543347317702537164628315242372999535195136605407950793986835258049361776237326906632000 * mUmon_139_70 + 950282453529581039428017727338925924093024734250689680013993990836562652004845925359873814336015041476742638699900671058144000 * mUmon_139_71))) + ((7751368519872599109123085243935930624349317494229305907348698876123074004083153375763497198995709017603208050286813310088000 * mUmon_139_72 + (98130303441886226136652895731151916359225948050543718173329548759380596847728266548446657176013270949673848547361145684224000 * mUmon_139_73 + 191991995959750266731164791820643108197010866435216215491738996474532285088152238754151107375882446827528968157469079580288000 * mUmon_139_74)) + ((1195316809792499630818885679242931876685849262894410620249159605598726006676940283180270135918385169255340478128128508193312000 * mUmon_139_75 + 1721453294300937795624964645238942968406308988108799858999278164038209195321244042259766786540666566136303033827415617136928000 * mUmon_139_76) + (1541067569266995681070272481986424141441889535153669511999228782533089240719156922570531837278682483785781114597430214724512000 * mUmon_139_77 + 1428392280117158560239302351675303090608425544748918257438776175215822177743809523097915128100566722606208968389230582023536000 * mUmon_139_78))))) + ((((596245481201320644444998631891508609120041032568486819001808655925840251954306372021701674899457784781138832867941471093168000 * mUmon_139_79 + (76803035875500107866636230523030792479528242836997280539696817979168627284906984822037181193362778521525661709826076760152000 * mUmon_139_80 + 1482282738275925265459595683637159767709806647444649158767051302006007725912237191246367088307064117755716579204744876562072000 * mUmon_139_81)) + (138592668072457179494633866676603526808091155695015286782312520402961046666507001490917127403873759369320177488929600000 * mUmon_139_82 + (281040647871406211734497967157443071363085513653019014702771161492504550482383052754210606503684134245435415401717819443520000 * mUmon_139_83 + 15711138620146367404488945897929637355035371092840473298113644908567521204216265496688800787649181603160105082230465888000 * mUmon_139_84))) + ((334287640835067349348366511759991330472300949735430821182670635840384246180701886592639366648449151802680812412278778156832000 * mUmon_139_85 + (149433156404152434300490094838509874947733615226364596803386747355922102780830675828581380576142608903414784817922684938432000 * mUmon_139_86 + 619875757851928674062413439998264054560250488158483294228426700363307832048393254966539304248050557687121025813892894581504000 * mUmon_139_87)) + ((454863945268255238637639618418474218274449551928111851516604242636484264358827123742014819450356624822503776828421228844928000 * mUmon_139_88 + 360048011674376630948315880059169913850854671664646658328608155495389733184938780460934687756602954768305607235030381489920000 * mUmon_139_89) + (270365742758827295416906465033135140558960898821205553868910181244464787628775733248455652626173278607768803428409582909184000 * mUmon_139_90 + 104025010623790814952167989728026466801268736307792311234551578437833066437122903331459090454107148930325363208005874818880000 * mUmon_139_91)))) + (((21728935329740091317161246706384194211465967928055644402954506039274008687559523990943278968794181430683135044819946863264000 * mUmon_139_92 + (220358547901993636751976133137264695992678995801700724336941724119054308312751122735730507781981827125825049193520572543232000 * mUmon_139_93 + 49769125034909132240178600627152463359818917941888764884382680936750479430000807277866660683180446496593967331433137944544000 * mUmon_139_94)) + ((1298775004253146858204132290502453408102588263505000606101138840420150727569360111912613695288627451599292591558727232000000 * mUmon_139_95 + 1833562942006614999947171320296194910982012922894121197250759803011115161867927637372508238884518447454307260898038710784000 * mUmon_139_96) + (455791195452424324723002247262956428221129186466451073292886759977678938407490029761479748947481639647396629033961548142976000 * mUmon_139_97 + 616510539391752232052599487323702527517575429743142610133702481362841997699537156070786870807183301333582738913904707992192000 * mUmon_139_98))) + ((516845127804309782876189569489298762505844339488740120813707829239974845173370484641961658827698028935716776340434590014080000 * mUmon_139_99 + (555375201140711468270265267365813244330670756903303345379860312804317327030323182319154018472548712228267344022900843528896000 * mUmon_139_100 + 216155533071957938823662848679674095584063754811143914135835936873530479325472552154325280244055119588021318203111485555520000 * mUmon_139_101)) + ((36519597211575748419464272150897373904953257548257259564430300803791914789200715407439753933570037776377123151188516257184000 * mUmon_139_102 + 549016329987733373897011300144041750922986153766860928375272923605028600977891187875743770797245180636814394152027057428960000 * mUmon_139_103) + (19203605843154383779542233456960430491090939232779584088384201598592548476188646727446996827146253156223133576192000 * mUmon_139_104 + 61810542292820812238810668378181980567807237242987936623029612508573140533735404695055911396461724324324837143432723456000 * mUmon_139_105)))))))
def eVb_139 : Int := (((((46369719479572708960098008659076876069341090390374733733261864568062602914953889344460987014888465959988325580800000 * eVmon_139_0 + (-124531399659010579064709453916981380832467749833107802033988995459415719577855549347381971485937747062997886957982515200000) * eVmon_139_1) + ((-6444725890966046662033338092635369948205679309194031296452442284695000319785644584720838556090366392035583355875942400) * eVmon_139_2 + (138125012104371392633518328100259979822486887297140598232022620541588205463307842402703821850786502315190731451358696038400 * eVmon_139_3 + 86055158939355618414800260534995501573705187254372230007568151602692787342077332567679920976701697395519911800318971904000 * eVmon_139_4))) + (((-9185277145765692828980730813815979219182923339825542779085162854560025631926775256491168931058346280717030092073488384000) * eVmon_139_5 + 99059697933844732224732481152774176246584210020450201260246542653019525539438905688118973669212138797938424293354299392000 * eVmon_139_6) + (215939211785127831256611752411889968496820152395443362978497163942129888178014588848528645125987113545390111097773322240000 * eVmon_139_7 + ((-107335710675119630370819509400773307838515327300816995240874898494187455440543584431101694776251384949481709075879784448000) * eVmon_139_8 + (-171098966323220265505983157304984186814924443724420492223108113457282462664552082625454468430736730064150762523982217216000) * eVmon_139_9)))) + ((((-44110912388510134337855075840896125064479208988281313647280374205198740598502716821807783964170377066159802346063284224000) * eVmon_139_10 + 51158828951789033131107785450751716742318722370432349085012855631749705191795455148421796089271406037943075006382546944000 * eVmon_139_11) + (4115604572691199046312021435332774054104958712263590039535895365885186865512116008140977166270287964857242916696619008000 * eVmon_139_12 + ((-17451128405309072377492325903278059570615027693028461893264617253066721849177059019080901188560166193980752615646429184000) * eVmon_139_14 + (-5086830414497246855075709436344012743193842236065896287305669801518787959715735359528484096319505977692510721670676480000) * eVmon_139_15))) + (((-26282027249849630845612431851588668040982454413057180972113513823460005461769828263962391933027064501089291621195120640000) * eVmon_139_16 + 50791683012522070145592494906614634349984247440810373802770164985863563373419122622925931258526679977707174914371518464000 * eVmon_139_17) + (5847497614971065917261675960176667168766240708325277644279424044645484756377033013088656671802842766799466821239934976000 * eVmon_139_18 + (1367770017107893385220777819082577736920895583221676647908266384121271621345095648497794729965540353529574364151808000 * eVmon_139_37 + 26426684500541608095850648242494484455048623563426014514235614807607088996008593024625891977664205170544906289777082368000 * eVmon_139_38)))))) % MMb_139
def mVb_139 : Int := ((((46369719479572708960098008659076876069341090390374733733261864568062602914953889344460987014888465959988325580800000 * mVmon_139_0 + 124531399659010579064709453916981380832467749833107802033988995459415719577855549347381971485937747062997886957982515200000 * mVmon_139_1) + (6444725890966046662033338092635369948205679309194031296452442284695000319785644584720838556090366392035583355875942400 * mVmon_139_2 + (138125012104371392633518328100259979822486887297140598232022620541588205463307842402703821850786502315190731451358696038400 * mVmon_139_3 + 86055158939355618414800260534995501573705187254372230007568151602692787342077332567679920976701697395519911800318971904000 * mVmon_139_4))) + ((9185277145765692828980730813815979219182923339825542779085162854560025631926775256491168931058346280717030092073488384000 * mVmon_139_5 + 99059697933844732224732481152774176246584210020450201260246542653019525539438905688118973669212138797938424293354299392000 * mVmon_139_6) + (215939211785127831256611752411889968496820152395443362978497163942129888178014588848528645125987113545390111097773322240000 * mVmon_139_7 + (107335710675119630370819509400773307838515327300816995240874898494187455440543584431101694776251384949481709075879784448000 * mVmon_139_8 + 171098966323220265505983157304984186814924443724420492223108113457282462664552082625454468430736730064150762523982217216000 * mVmon_139_9)))) + (((44110912388510134337855075840896125064479208988281313647280374205198740598502716821807783964170377066159802346063284224000 * mVmon_139_10 + 51158828951789033131107785450751716742318722370432349085012855631749705191795455148421796089271406037943075006382546944000 * mVmon_139_11) + (4115604572691199046312021435332774054104958712263590039535895365885186865512116008140977166270287964857242916696619008000 * mVmon_139_12 + (17451128405309072377492325903278059570615027693028461893264617253066721849177059019080901188560166193980752615646429184000 * mVmon_139_14 + 5086830414497246855075709436344012743193842236065896287305669801518787959715735359528484096319505977692510721670676480000 * mVmon_139_15))) + ((26282027249849630845612431851588668040982454413057180972113513823460005461769828263962391933027064501089291621195120640000 * mVmon_139_16 + 50791683012522070145592494906614634349984247440810373802770164985863563373419122622925931258526679977707174914371518464000 * mVmon_139_17) + (5847497614971065917261675960176667168766240708325277644279424044645484756377033013088656671802842766799466821239934976000 * mVmon_139_18 + (1367770017107893385220777819082577736920895583221676647908266384121271621345095648497794729965540353529574364151808000 * mVmon_139_37 + 26426684500541608095850648242494484455048623563426014514235614807607088996008593024625891977664205170544906289777082368000 * mVmon_139_38)))))

def eFb_139 : Int := (((((((((4 * Eb_139 0) + 4 * Eb_139 2) + 2 * Eb_139 3) + (-2) * Eb_139 4) + (-8) * Eb_139 5) + (-2) * Eb_139 6) + 1 * Eb_139 7) + (-1) * Eb_139 8) + 2 * Eb_139 9) % MMb_139
def mFb_139 : Int := ((((((((4 * Mb_139 0) + 4 * Mb_139 2) + 2 * Mb_139 3) + 2 * Mb_139 4) + 8 * Mb_139 5) + 2 * Mb_139 6) + 1 * Mb_139 7) + 1 * Mb_139 8) + 2 * Mb_139 9

def fExpTab_139 : List Int := [
    0, 0, 0, 0, 4, 0, 0, 0, -4, 0, 0, 0, -4, 0, 12, 0,
    8, 0, -8, 0, 0, 0, -4, 0, 0, 0, 4, 0, -12, 0, -12, 0,
    12, 0, -4, 0, 8, 0, -16, 0, -24, 0, -12, 0, 16, 0, 4, 0,
    12, 0, 4, 0, 0, 0, 28, 0, 0, 0, 0, 0, 12, 0, -4, 0,
    -8, 0, 0, 0, 4, 0, 28, 0, -8, 0, -28, 0, 0, 0, -12, 0,
    16, 0, 16, 0, 8, 0, 0, 0, -20, 0, 8, 0, 8, 0, -24, 0,
    -28, 0, 8, 0, 8, 0, 12, 0, -16, 0, 8, 0, -28, 0, -4, 0,
    -4, 0, 28, 0, 44, 0, 16, 0, -8, 0, 0, 0, -20, 0, 8, 0,
    -16, 0, 8, 0, 0, 0, -24, 0, -4, 0, 4, 0, -24]
def fEvTab_139 : List Int := [
    0, 4, -4, -4, 8, 0, 0, -12, 12, 8, -24, 16, 12, 0, 0, 12,
    -8, 4, -8, 0, 16, 8, -20, 8, -28, 8, -16, -28, -4, 44, -8, -20,
    -16, 0, -4, -24, -28, 4, 20, 8, -4, 0, 28, 12, 12, 8, 36, -8,
    20, -4, -28, -24, 20, 20, 8, 28, 16, -32, -24, -48, 16, 24, -16, -24,
    0, 0, -4, 28, 0, 4, 8, 4, 20, -44, 16, 52, -40, -52, 8, 56,
    -12, 24, 16, -40, -52, -20, 68, -20, 8, 16, 36, -16, 12, 36, 4, -4,
    32, -12, -64, 32, 52, 20, 16, -8, 20, -32, -12, -16, 16, -20, -72, -88,
    -16, 32, -4, -24, 40, -4, 12, -12, -28, 12, 44, -64, -16, 64, 20, -12,
    -4, -20, -60, -4, 40, 20, 4, -40, 40, -36, -20, 4, -36]
def fOdTab_139 : List Int := [
    0, 0, 0, 12, -8, -4, 4, -12, -4, -16, -12, 4, 4, 28, 0, -4,
    0, 28, -28, -12, 16, 0, 8, -24, 8, 12, 8, -4, 28, 16, 0, 8,
    8, -24, 4, -28, 4, -36, 32, -20, -8, 20, 0, 12, 16, 32, -20, -20,
    -4, -32, -24, -8, -4, 20, 36, 56, -44, -20, -4, 20, -20, 0, -12, 8,
    20, 12, -40, 36, -20, 0, 60, 8, -4, -32, 12, -20, -28, 0, 12, -12,
    -40, 0, -36, -44, 20, -12, -40, 28, -44, 4, -12, 60, -16, -8, -12, 20,
    28, -32, -24, -12, 72, 64, 52, 8, -20, 28, 60, -32, -16, -44, 4, -20,
    32, 60, 44, -24, 28, 0, 12, 0, -12, -20, 36, -44, -12, -20, 0, -8,
    0, -20, -76, 0, -8, -24, 8, 48, -24, -4, -12, 48, 32]

set_option maxRecDepth 100000 in
theorem length_fExpTab_139 : fExpTab_139.length = 141 := by decide +kernel
set_option maxRecDepth 100000 in
theorem length_fEvTab_139 : fEvTab_139.length = 141 := by decide +kernel
set_option maxRecDepth 100000 in
theorem length_fOdTab_139 : fOdTab_139.length = 141 := by decide +kernel

def eFExpb_139 : Int := packZP BBb_139 fExpTab_139
def mFExpb_139 : Int := packZAbsP fExpTab_139
def eFEvb_139 : Int := packZP BBb_139 fEvTab_139
def mFEvb_139 : Int := packZAbsP fEvTab_139
def eFOdb_139 : Int := packZP BBb_139 fOdTab_139
def mFOdb_139 : Int := packZAbsP fOdTab_139
def ePartb_139 : Int := mulModP MMb_139 eFExpb_139 ((mulModP MMb_139 eFEvb_139 eFEvb_139 - mulModP MMb_139 BBb_139 (mulModP MMb_139 eFOdb_139 eFOdb_139)) % MMb_139)
def mPartb_139 : Int := mFExpb_139 * (mFEvb_139 * mFEvb_139 + 1 * (mFOdb_139 * mFOdb_139))

-- Linear-time O(M_bez) kernel verification of fExpTab, fEvTab, fOdTab (zero Mathlib imports!)
private def scaleListB (c : Int) : List Nat → List Int
  | [] => []
  | x :: xs => (c * (x : Int)) :: scaleListB c xs

private theorem scaleListB_length (c : Int) : ∀ xs : List Nat, (scaleListB c xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (scaleListB_length c xs)

private theorem scaleListB_getD (c : Int) : ∀ (xs : List Nat) (m : Nat),
    m < xs.length → (scaleListB c xs).getD m 0 = c * (xs.getD m 0 : Int)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, m + 1, h => scaleListB_getD c xs m (Nat.lt_of_succ_lt_succ h)

private def addScaledB (c : Int) : List Nat → List Int → List Int
  | x :: xs, a :: acc => (a + c * (x : Int)) :: addScaledB c xs acc
  | _, _ => []

private theorem addScaledB_length (c : Int) : ∀ (xs : List Nat) (acc : List Int),
    xs.length = acc.length → (addScaledB c xs acc).length = acc.length
  | [], [], _ => rfl
  | _ :: xs, _ :: acc, h => congrArg Nat.succ (addScaledB_length c xs acc (Nat.succ.inj h))
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h

private theorem addScaledB_getD (c : Int) : ∀ (xs : List Nat) (acc : List Int) (m : Nat),
    m < xs.length → m < acc.length →
    (addScaledB c xs acc).getD m 0 = acc.getD m 0 + c * (xs.getD m 0 : Int)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: acc, m + 1, hx, ha =>
      addScaledB_getD c xs acc m (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ ha)

private def expand2B : List Int → List Int
  | [] => []
  | x :: xs => x :: 0 :: expand2B xs

private theorem expand2B_getD : ∀ (xs : List Int) (n : Nat),
    (expand2B xs).getD n 0 = if 2 ∣ n then xs.getD (n / 2) 0 else 0
  | [], _ => by change (0 : Int) = if 2 ∣ _ then 0 else 0; split <;> rfl
  | _ :: _, 0 => by simp [expand2B]
  | _ :: _, 1 => by simp [expand2B]
  | _ :: xs, k + 2 => by
      change (expand2B xs).getD k 0 = if 2 ∣ (k + 2) then (_ :: xs).getD ((k + 2) / 2) 0 else 0
      rw [expand2B_getD xs k]
      have hdvd : (2 ∣ k + 2) ↔ (2 ∣ k) := by omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hdiv]
      change (if 2 ∣ k then xs.getD (k / 2) 0 else 0) = if 2 ∣ (k + 2) then xs.getD (k / 2) 0 else 0
      simp only [hdvd]

private def ev2B : List Int → List Int
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: ev2B xs

private theorem ev2B_getD : ∀ (xs : List Int) (n : Nat), (ev2B xs).getD n 0 = xs.getD (2 * n) 0
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], k + 1 => by rw [show 2 * (k + 1) = 2 * k + 2 by omega]; rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: xs, k + 1 => by rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact ev2B_getD xs k

private def od2B : List Int → List Int
  | _ :: y :: xs => y :: od2B xs
  | _ => []

private theorem od2B_getD : ∀ (xs : List Int) (n : Nat), (od2B xs).getD n 0 = xs.getD (2 * n + 1) 0
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: xs, k + 1 => by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]; exact od2B_getD xs k

private def shF_139_0 : List Nat := sh139_0.take 282
private theorem shF_139_0_len : shF_139_0.length = 282 := by decide +kernel
private def fAcc_139_0 : List Int := scaleListB (4) shF_139_0
private theorem fAcc_139_0_len : fAcc_139_0.length = 282 := by rw [fAcc_139_0, scaleListB_length, shF_139_0_len]
private def shF_139_2 : List Nat := sh139_2.take 282
private theorem shF_139_2_len : shF_139_2.length = 282 := by decide +kernel
private def fAcc_139_1 : List Int := addScaledB (4) shF_139_2 fAcc_139_0
private theorem fAcc_139_1_len : fAcc_139_1.length = 282 := by rw [fAcc_139_1, addScaledB_length _ _ _ (by rw [shF_139_2_len, fAcc_139_0_len]), fAcc_139_0_len]
private def shF_139_3 : List Nat := sh139_3.take 282
private theorem shF_139_3_len : shF_139_3.length = 282 := by decide +kernel
private def fAcc_139_2 : List Int := addScaledB (2) shF_139_3 fAcc_139_1
private theorem fAcc_139_2_len : fAcc_139_2.length = 282 := by rw [fAcc_139_2, addScaledB_length _ _ _ (by rw [shF_139_3_len, fAcc_139_1_len]), fAcc_139_1_len]
private def shF_139_4 : List Nat := sh139_4.take 282
private theorem shF_139_4_len : shF_139_4.length = 282 := by decide +kernel
private def fAcc_139_3 : List Int := addScaledB (-2) shF_139_4 fAcc_139_2
private theorem fAcc_139_3_len : fAcc_139_3.length = 282 := by rw [fAcc_139_3, addScaledB_length _ _ _ (by rw [shF_139_4_len, fAcc_139_2_len]), fAcc_139_2_len]
private def shF_139_5 : List Nat := sh139_5.take 282
private theorem shF_139_5_len : shF_139_5.length = 282 := by decide +kernel
private def fAcc_139_4 : List Int := addScaledB (-8) shF_139_5 fAcc_139_3
private theorem fAcc_139_4_len : fAcc_139_4.length = 282 := by rw [fAcc_139_4, addScaledB_length _ _ _ (by rw [shF_139_5_len, fAcc_139_3_len]), fAcc_139_3_len]
private def shF_139_6 : List Nat := sh139_6.take 282
private theorem shF_139_6_len : shF_139_6.length = 282 := by decide +kernel
private def fAcc_139_5 : List Int := addScaledB (-2) shF_139_6 fAcc_139_4
private theorem fAcc_139_5_len : fAcc_139_5.length = 282 := by rw [fAcc_139_5, addScaledB_length _ _ _ (by rw [shF_139_6_len, fAcc_139_4_len]), fAcc_139_4_len]
private def shF_139_7 : List Nat := sh139_7.take 282
private theorem shF_139_7_len : shF_139_7.length = 282 := by decide +kernel
private def fAcc_139_6 : List Int := addScaledB (1) shF_139_7 fAcc_139_5
private theorem fAcc_139_6_len : fAcc_139_6.length = 282 := by rw [fAcc_139_6, addScaledB_length _ _ _ (by rw [shF_139_7_len, fAcc_139_5_len]), fAcc_139_5_len]
private def shF_139_8 : List Nat := sh139_8.take 282
private theorem shF_139_8_len : shF_139_8.length = 282 := by decide +kernel
private def fAcc_139_7 : List Int := addScaledB (-1) shF_139_8 fAcc_139_6
private theorem fAcc_139_7_len : fAcc_139_7.length = 282 := by rw [fAcc_139_7, addScaledB_length _ _ _ (by rw [shF_139_8_len, fAcc_139_6_len]), fAcc_139_6_len]
private def shF_139_9 : List Nat := sh139_9.take 282
private theorem shF_139_9_len : shF_139_9.length = 282 := by decide +kernel
private def fAcc_139_8 : List Int := addScaledB (2) shF_139_9 fAcc_139_7
private theorem fAcc_139_8_len : fAcc_139_8.length = 282 := by rw [fAcc_139_8, addScaledB_length _ _ _ (by rw [shF_139_9_len, fAcc_139_7_len]), fAcc_139_7_len]
private theorem fTab_139_getD (m : Nat) (hm : m ≤ 281) :
    fAcc_139_8.getD m 0 = ((((((((4 * (sh139_0.getD m 0 : Int)) + 4 * (sh139_2.getD m 0 : Int)) + 2 * (sh139_3.getD m 0 : Int)) + (-2) * (sh139_4.getD m 0 : Int)) + (-8) * (sh139_5.getD m 0 : Int)) + (-2) * (sh139_6.getD m 0 : Int)) + 1 * (sh139_7.getD m 0 : Int)) + (-1) * (sh139_8.getD m 0 : Int)) + 2 * (sh139_9.getD m 0 : Int) := by
  have htake (l : List Nat) (h : m < 282) : (l.take 282).getD m 0 = l.getD m 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
  rw [fAcc_139_8, addScaledB_getD _ _ _ m (by rw [shF_139_9_len]; omega) (by rw [fAcc_139_7_len]; omega), shF_139_9, htake _ (by omega)]
  rw [fAcc_139_7, addScaledB_getD _ _ _ m (by rw [shF_139_8_len]; omega) (by rw [fAcc_139_6_len]; omega), shF_139_8, htake _ (by omega)]
  rw [fAcc_139_6, addScaledB_getD _ _ _ m (by rw [shF_139_7_len]; omega) (by rw [fAcc_139_5_len]; omega), shF_139_7, htake _ (by omega)]
  rw [fAcc_139_5, addScaledB_getD _ _ _ m (by rw [shF_139_6_len]; omega) (by rw [fAcc_139_4_len]; omega), shF_139_6, htake _ (by omega)]
  rw [fAcc_139_4, addScaledB_getD _ _ _ m (by rw [shF_139_5_len]; omega) (by rw [fAcc_139_3_len]; omega), shF_139_5, htake _ (by omega)]
  rw [fAcc_139_3, addScaledB_getD _ _ _ m (by rw [shF_139_4_len]; omega) (by rw [fAcc_139_2_len]; omega), shF_139_4, htake _ (by omega)]
  rw [fAcc_139_2, addScaledB_getD _ _ _ m (by rw [shF_139_3_len]; omega) (by rw [fAcc_139_1_len]; omega), shF_139_3, htake _ (by omega)]
  rw [fAcc_139_1, addScaledB_getD _ _ _ m (by rw [shF_139_2_len]; omega) (by rw [fAcc_139_0_len]; omega), shF_139_2, htake _ (by omega)]
  rw [fAcc_139_0, scaleListB_getD _ _ m (by rw [shF_139_0_len]; omega), shF_139_0, htake _ (by omega)]

set_option maxRecDepth 200000 in
private theorem fExpTab_139_eq : (expand2B (fAcc_139_8.take 71)).take 141 = fExpTab_139 := by decide +kernel
set_option maxRecDepth 200000 in
private theorem fEvTab_139_eq : ev2B fAcc_139_8 = fEvTab_139 := by decide +kernel
set_option maxRecDepth 200000 in
private theorem fOdTab_139_eq : od2B fAcc_139_8 = fOdTab_139 := by decide +kernel

theorem fExpTab_139_ok : ∀ n ≤ 140, fExpTab_139.getD n 0 =
    if 2 ∣ n then let m := n / 2; ((((((((4 * (sh139_0.getD m 0 : Int)) + 4 * (sh139_2.getD m 0 : Int)) + 2 * (sh139_3.getD m 0 : Int)) + (-2) * (sh139_4.getD m 0 : Int)) + (-8) * (sh139_5.getD m 0 : Int)) + (-2) * (sh139_6.getD m 0 : Int)) + 1 * (sh139_7.getD m 0 : Int)) + (-1) * (sh139_8.getD m 0 : Int)) + 2 * (sh139_9.getD m 0 : Int) else 0 := by
  intro n hn
  rw [← fExpTab_139_eq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 141),
    ← List.getD_eq_getElem?_getD, expand2B_getD]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n / 2 < 71),
      ← List.getD_eq_getElem?_getD, fTab_139_getD (n / 2) (by omega)]
  · rfl

theorem fEvTab_139_ok : ∀ n ≤ 140, fEvTab_139.getD n 0 =
    let m := 2 * n; ((((((((4 * (sh139_0.getD m 0 : Int)) + 4 * (sh139_2.getD m 0 : Int)) + 2 * (sh139_3.getD m 0 : Int)) + (-2) * (sh139_4.getD m 0 : Int)) + (-8) * (sh139_5.getD m 0 : Int)) + (-2) * (sh139_6.getD m 0 : Int)) + 1 * (sh139_7.getD m 0 : Int)) + (-1) * (sh139_8.getD m 0 : Int)) + 2 * (sh139_9.getD m 0 : Int) := by
  intro n hn
  rw [← fEvTab_139_eq, ev2B_getD, fTab_139_getD (2 * n) (by omega)]

theorem fOdTab_139_ok : ∀ n ≤ 140, fOdTab_139.getD n 0 =
    let m := 2 * n + 1; ((((((((4 * (sh139_0.getD m 0 : Int)) + 4 * (sh139_2.getD m 0 : Int)) + 2 * (sh139_3.getD m 0 : Int)) + (-2) * (sh139_4.getD m 0 : Int)) + (-8) * (sh139_5.getD m 0 : Int)) + (-2) * (sh139_6.getD m 0 : Int)) + 1 * (sh139_7.getD m 0 : Int)) + (-1) * (sh139_8.getD m 0 : Int)) + 2 * (sh139_9.getD m 0 : Int) := by
  intro n hn
  rw [← fOdTab_139_eq, od2B_getD, fTab_139_getD (2 * n + 1) (by omega)]

def eBez_139 : Int := (mulModP MMb_139 eUb_139 eFb_139 + mulModP MMb_139 eVb_139 ePartb_139) - 999983403253556480716455999856802826260811124348202897840634744630679979406263203424612747810356319352170636013207552000000 * eE0b_139
def mBez_139 : Int := (mUb_139 * mFb_139 + mVb_139 * mPartb_139) + 999983403253556480716455999856802826260811124348202897840634744630679979406263203424612747810356319352170636013207552000000 * mE0b_139

set_option maxRecDepth 200000 in
theorem eBez_139_mod : eBez_139 % MMb_139 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mBez_139_lt : mBez_139 < BBb_139 := by decide +kernel

end TauTrack.Level139
