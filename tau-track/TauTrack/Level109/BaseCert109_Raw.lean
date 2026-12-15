/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.BoxSlicePure
import TauTrack.Level109.Theta109_Facts_Raw
import TauTrack.Level109.Cert109_Eta_Raw

/-!
# Zero-import Kronecker certificates for `BaseCert109` (`Y`-relation wt 24, `E₄`-relation wt 32)

Pure `Init`-only verification of:
1. 24-term weight-24 `Y`-relation (Sturm bound 220, base `2^256`)
2. 146-term weight-32 `E₄`-relation (Sturm bound 293, base `2^320`)
-/

namespace TauTrack.Level109

open TauTrack.HeegnerDenom.BoxSlicePure

def cY109 : List (Bool × Nat × Nat × Int) := [
  (true, 0, 3, -4),
  (true, 0, 2, -8),
  (true, 0, 1, -436),
  (true, 1, 3, 3),
  (true, 1, 2, 150),
  (true, 1, 1, 327),
  (true, 2, 3, -3),
  (true, 2, 2, -100),
  (true, 2, 1, -327),
  (true, 3, 3, 1),
  (true, 3, 2, 20),
  (true, 3, 1, 109),
  (false, 0, 4, 2),
  (false, 0, 3, 4),
  (false, 0, 1, -436),
  (false, 0, 0, -23762),
  (false, 1, 3, -56),
  (false, 1, 1, 6104),
  (false, 2, 3, -9),
  (false, 2, 1, 981),
  (false, 3, 3, 25),
  (false, 3, 1, -2725),
  (false, 4, 3, -5),
  (false, 4, 1, 545)
]

def cE109 : List (Bool × Nat × Nat × Int) := [
  (true, 0, 8, -53673),
  (true, 0, 7, -211248),
  (true, 0, 6, -6138732),
  (true, 0, 5, -502224),
  (true, 0, 4, -12274446),
  (true, 0, 3, -89894256),
  (true, 0, 2, -73804869372),
  (true, 0, 1, -272759076432),
  (true, 0, 0, -7465556482593),
  (true, 1, 8, -20880),
  (true, 1, 7, 2933168),
  (true, 1, 6, 6342526),
  (true, 1, 5, 112561320),
  (true, 1, 4, 26432804),
  (true, 1, 3, 12293489160),
  (true, 1, 2, 67556122606),
  (true, 1, 1, 3790674972272),
  (true, 1, 0, -2101656703440),
  (true, 2, 8, -13098),
  (true, 2, 7, 1517300),
  (true, 2, 6, -41511021),
  (true, 2, 5, -147037400),
  (true, 2, 4, 363164550),
  (true, 2, 3, -13994958680),
  (true, 2, 2, -509266571901),
  (true, 2, 1, 1794066640820),
  (true, 2, 0, -365085759978),
  (true, 3, 8, -5982),
  (true, 3, 7, -656652),
  (true, 3, 6, -32323068),
  (true, 3, 5, 11416912),
  (true, 3, 4, 4263175660),
  (true, 3, 3, 6894311968),
  (true, 3, 2, -392236620828),
  (true, 3, 1, -1211046175548),
  (true, 3, 0, -17798474622),
  (true, 4, 8, -441),
  (true, 4, 7, 98430),
  (true, 4, 6, 28565217),
  (true, 4, 5, 159371770),
  (true, 4, 4, -144599088),
  (true, 4, 3, 21555062050),
  (true, 4, 2, 346428360177),
  (true, 4, 1, -48025283370),
  (true, 4, 0, -5239521),
  (true, 5, 7, -54184),
  (true, 5, 6, 6113239),
  (true, 5, 5, -96204441),
  (true, 5, 4, -2878418338),
  (true, 5, 3, -11156543229),
  (true, 5, 2, 78157852279),
  (true, 5, 1, -744193576),
  (true, 6, 7, -25330),
  (true, 6, 6, -6971220),
  (true, 6, 5, -32185713),
  (true, 6, 4, 516544934),
  (true, 6, 3, -4739846277),
  (true, 6, 2, -85661580900),
  (true, 6, 1, 703663670),
  (true, 7, 7, 8488),
  (true, 7, 6, 1752805),
  (true, 7, 5, 37489229),
  (true, 7, 4, 417154630),
  (true, 7, 3, 4122622001),
  (true, 7, 2, 19295239045),
  (true, 7, 1, -485336888),
  (true, 8, 7, -1366),
  (true, 8, 6, -222564),
  (true, 8, 5, -7553745),
  (true, 8, 4, -109568342),
  (true, 8, 3, -747350565),
  (true, 8, 2, -1994841924),
  (true, 8, 1, -11685454),
  (false, 0, 8, 628360953),
  (false, 0, 7, 2502376848),
  (false, 0, 6, 73804869372),
  (false, 0, 5, 9798473904),
  (false, 0, 4, 145832692926),
  (false, 0, 3, 650394644496),
  (false, 0, 2, 866532119991852),
  (false, 0, 1, 3250312332247152),
  (false, 0, 0, 90014994249168993),
  (false, 1, 8, 176892240),
  (false, 1, 7, -34776834608),
  (false, 1, 6, -67556122606),
  (false, 1, 5, -1339990318440),
  (false, 1, 4, -314048144324),
  (false, 1, 3, -145770173678280),
  (false, 1, 2, -895299306254686),
  (false, 1, 1, -45130425485461232),
  (false, 1, 0, 35017850314360080),
  (false, 2, 8, 30728538),
  (false, 2, 7, -16459326980),
  (false, 2, 6, 509266571901),
  (false, 2, 5, 1525450496120),
  (false, 2, 4, -4314758018550),
  (false, 2, 3, 190417697084600),
  (false, 2, 2, 5859619385592381),
  (false, 2, 1, -23345541267697700),
  (false, 2, 0, 21966657251795418),
  (false, 3, 8, 1498062),
  (false, 3, 7, 11110515372),
  (false, 3, 6, 392236620828),
  (false, 3, 5, -751480004512),
  (false, 3, 4, -50650790016460),
  (false, 3, 3, -14785232130448),
  (false, 3, 2, 4562664836757948),
  (false, 3, 1, 10103404972329948),
  (false, 3, 0, 10032412863050862),
  (false, 4, 8, 441),
  (false, 4, 7, 440598930),
  (false, 4, 6, -346428360177),
  (false, 4, 5, -2349501763450),
  (false, 4, 4, 1717981764528),
  (false, 4, 3, -206391063931330),
  (false, 4, 2, -4032213500285937),
  (false, 4, 1, -1514467558808070),
  (false, 4, 0, 739601148880881),
  (false, 5, 7, 6827464),
  (false, 5, 6, -78157852279),
  (false, 5, 5, 1216063211961),
  (false, 5, 4, 34198488273778),
  (false, 5, 3, 124587541023789),
  (false, 5, 2, -862933574993479),
  (false, 5, 1, 833688003723016),
  (false, 6, 7, -6455630),
  (false, 6, 6, 85661580900),
  (false, 6, 5, 516643244193),
  (false, 6, 4, -6137070360854),
  (false, 6, 3, 41681431720677),
  (false, 6, 2, 984044595126420),
  (false, 6, 1, 389733447776170),
  (false, 7, 7, 4452632),
  (false, 7, 6, -19295239045),
  (false, 7, 5, -449365798109),
  (false, 7, 4, -4956214159030),
  (false, 7, 3, -48549638742641),
  (false, 7, 2, -247422730391605),
  (false, 7, 1, -130598401291912),
  (false, 8, 7, 107206),
  (false, 8, 6, 1994841924),
  (false, 8, 5, 81461211585),
  (false, 8, 4, 1301781471302),
  (false, 8, 3, 9782318833605),
  (false, 8, 2, 31416724944804),
  (false, 8, 1, 21017603223934)
]

def B_Y109 : Int := 2 ^ 256
def M_Y109 : Int := B_Y109 ^ 221

def B_E109 : Int := 2 ^ 320
def M_E109 : Int := B_E109 ^ 294

def evalEta109_K (B M eP ePN : Int) (r : Nat) : Int :=
  mulModP M (powModP M B (1 + 9 * r))
    (mulModP M (powModP M eP (24 - 2 * r)) (powModP M ePN (2 * r)))

def nuEta109_K (mP mPN : Int) (r : Nat) : Int :=
  1 * (mP ^ (24 - 2 * r) * mPN ^ (2 * r))

def evalY109Pipeline (B M : Int) : Int :=
  let eTh : List Int := (List.range 9).map fun i ↦ packIP B ((sh109 i).take 221)
  let deTh : List Int := (List.range 9).map fun i ↦ packDP B 0 ((sh109 i).take 221)
  let eP : Int := packZP B (pentTab348.take 221)
  let ePN : Int := packZP B (pent109Tab348.take 221)
  let eEta : List Int := (List.range 6).map (evalEta109_K B M eP ePN)
  let eF : Int := 2 * (eTh.getD 7 0 - eTh.getD 2 0)
  let eG : Int := 2 * (((-2) * eTh.getD 0 0 + 2 * eTh.getD 2 0) + 2 * eTh.getD 3 0 +
    (eTh.getD 7 0 - eTh.getD 8 0))
  let deF : Int := 2 * (deTh.getD 7 0 - deTh.getD 2 0)
  let deG : Int := 2 * (((-2) * deTh.getD 0 0 + 2 * deTh.getD 2 0) + 2 * deTh.getD 3 0 +
    (deTh.getD 7 0 - deTh.getD 8 0))
  let eH : Int := (mulModP M eF deG - mulModP M eG deF) % M
  let ePhi : Int := (eTh.getD 2 0 + eTh.getD 8 0) + 2 * eTh.getD 3 0 - 4 * eTh.getD 5 0
  let eFp : List Int := (List.range 6).map (powModP M eF)
  let eGp : List Int := (List.range 6).map (powModP M eG)
  cY109.foldl (fun acc t ↦
    let term := match t.1 with
      | true => (2 * t.2.2.2) * mulModP M
          (mulModP M eH (mulModP M (eGp.getD t.2.1 0) (eFp.getD (3 - t.2.1) 0)))
          (eEta.getD (5 - t.2.2.1) 0)
      | false => t.2.2.2 * mulModP M
          (mulModP M ePhi (mulModP M (eGp.getD t.2.1 0) (eFp.getD (5 - t.2.1) 0)))
          (eEta.getD (5 - t.2.2.1) 0)
    (acc + term) % M) 0

def nuY109Pipeline : Int :=
  let mTh : List Int := (List.range 9).map fun i ↦ packIP 1 ((sh109 i).take 221)
  let dmTh : List Int := (List.range 9).map fun i ↦ packDP 1 0 ((sh109 i).take 221)
  let mP : Int := packZAbsP (pentTab348.take 221)
  let mPN : Int := packZAbsP (pent109Tab348.take 221)
  let mEta : List Int := (List.range 6).map (nuEta109_K mP mPN)
  let mF : Int := 2 * (mTh.getD 7 0 + mTh.getD 2 0)
  let mG : Int := 2 * (((2 * mTh.getD 0 0 + 2 * mTh.getD 2 0) + 2 * mTh.getD 3 0) +
    (mTh.getD 7 0 + mTh.getD 8 0))
  let dmF : Int := 2 * (dmTh.getD 7 0 + dmTh.getD 2 0)
  let dmG : Int := 2 * (((2 * dmTh.getD 0 0 + 2 * dmTh.getD 2 0) + 2 * dmTh.getD 3 0) +
    (dmTh.getD 7 0 + dmTh.getD 8 0))
  let mH : Int := mF * dmG + mG * dmF
  let mPhi : Int := ((mTh.getD 2 0 + mTh.getD 8 0) + 2 * mTh.getD 3 0) + 4 * mTh.getD 5 0
  let mFp : List Int := (List.range 6).map (fun k ↦ mF ^ k)
  let mGp : List Int := (List.range 6).map (fun k ↦ mG ^ k)
  cY109.foldl (fun acc t ↦
    let term := match t.1 with
      | true => ((2 * t.2.2.2).natAbs : Int) *
          ((mH * (mGp.getD t.2.1 0 * mFp.getD (3 - t.2.1) 0)) * mEta.getD (5 - t.2.2.1) 0)
      | false => (t.2.2.2.natAbs : Int) *
          ((mPhi * (mGp.getD t.2.1 0 * mFp.getD (5 - t.2.1) 0)) * mEta.getD (5 - t.2.2.1) 0)
    acc + term) 0

def evalE4_109Pipeline (B M : Int) : Int :=
  let eTh : List Int := (List.range 9).map fun i ↦ packIP B ((sh109 i).take 294)
  let eP : Int := packZP B (pentTab348.take 294)
  let ePN : Int := packZP B (pent109Tab348.take 294)
  let eE4 : Int := packZP B (e4Tab348.take 294)
  let eE4N : Int := packZP B (e4N109Tab348.take 294)
  let eEta : List Int := (List.range 10).map (evalEta109_K B M eP ePN)
  let eF : Int := 2 * (eTh.getD 7 0 - eTh.getD 2 0)
  let eG : Int := 2 * (((-2) * eTh.getD 0 0 + 2 * eTh.getD 2 0) + 2 * eTh.getD 3 0 +
    (eTh.getD 7 0 - eTh.getD 8 0))
  let eFp : List Int := (List.range 9).map (powModP M eF)
  let eGp : List Int := (List.range 9).map (powModP M eG)
  cE109.foldl (fun acc t ↦
    let eEf := if t.1 then eE4 else eE4N
    let term := t.2.2.2 * mulModP M
      (mulModP M eEf (mulModP M (eGp.getD t.2.1 0) (eFp.getD (8 - t.2.1) 0)))
      (eEta.getD (9 - t.2.2.1) 0)
    (acc + term) % M) 0

def nuE4_109Pipeline : Int :=
  let mTh : List Int := (List.range 9).map fun i ↦ packIP 1 ((sh109 i).take 294)
  let mP : Int := packZAbsP (pentTab348.take 294)
  let mPN : Int := packZAbsP (pent109Tab348.take 294)
  let mE4 : Int := packZAbsP (e4Tab348.take 294)
  let mE4N : Int := packZAbsP (e4N109Tab348.take 294)
  let mEta : List Int := (List.range 10).map (nuEta109_K mP mPN)
  let mF : Int := 2 * (mTh.getD 7 0 + mTh.getD 2 0)
  let mG : Int := 2 * (((2 * mTh.getD 0 0 + 2 * mTh.getD 2 0) + 2 * mTh.getD 3 0) +
    (mTh.getD 7 0 + mTh.getD 8 0))
  let mFp : List Int := (List.range 9).map (fun k ↦ mF ^ k)
  let mGp : List Int := (List.range 9).map (fun k ↦ mG ^ k)
  cE109.foldl (fun acc t ↦
    let mEf := if t.1 then mE4 else mE4N
    let term := (t.2.2.2.natAbs : Int) *
      ((mEf * (mGp.getD t.2.1 0 * mFp.getD (8 - t.2.1) 0)) * mEta.getD (9 - t.2.2.1) 0)
    acc + term) 0

set_option maxRecDepth 200000 in
theorem eY109_raw_mod : evalY109Pipeline B_Y109 M_Y109 % M_Y109 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mY109_raw_lt : nuY109Pipeline < B_Y109 := by decide +kernel

set_option maxRecDepth 200000 in
theorem eE4_109_raw_mod : evalE4_109Pipeline B_E109 M_E109 % M_E109 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mE4_109_raw_lt : nuE4_109Pipeline < B_E109 := by decide +kernel

end TauTrack.Level109
