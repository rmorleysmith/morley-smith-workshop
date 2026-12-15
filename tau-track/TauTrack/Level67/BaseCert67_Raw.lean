/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.BoxSlicePure
import TauTrack.Level67.Theta67_Facts_Raw
import TauTrack.Level67.Cert67_Eta_Raw
import TauTrack.Level67.Cert67_MA_Raw

/-!
# Zero-import Kronecker certificates for Level 67 CM base-point pinning (both weight 44, Sturm 249)

1. `cY67` (44 terms): weight-44 `Y`-relation `Y · P₁(x, t) + 4 P₂(x, t) = 0`.
2. `cE67` (136 terms): LLL-reduced weight-44 `(E₄, Y)`-relation `Y · P₁e(x, t) + 4 P₂e(x, t) = 0`.
-/

namespace TauTrack.Level67

open TauTrack.HeegnerDenom.BoxSlicePure

def cY67 : List (Bool × Nat × Nat × Int) := [
  (true, 0, 1, 196097476),
  (true, 0, 2, 22779464),
  (true, 0, 3, 339992),
  (true, 0, 4, 652),
  (true, 1, 1, 234595140),
  (true, 1, 2, -3230204),
  (true, 1, 3, -48212),
  (true, 1, 4, 780),
  (true, 2, 1, -36091560),
  (true, 2, 2, -7974876),
  (true, 2, 3, -119028),
  (true, 2, 4, -120),
  (true, 3, 2, -389940),
  (true, 3, 3, -5820),
  (true, 4, 1, -1203052),
  (true, 4, 2, 13668),
  (true, 4, 3, 204),
  (true, 4, 4, -4),
  (false, 0, 0, 2700250214),
  (false, 0, 1, 909808075),
  (false, 0, 2, 6845524),
  (false, 0, 3, -102172),
  (false, 0, 4, -3025),
  (false, 0, 5, -2),
  (false, 1, 1, -40001479),
  (false, 1, 2, -38353547),
  (false, 1, 3, 572441),
  (false, 1, 4, 133),
  (false, 2, 1, -362720178),
  (false, 2, 2, -27353755),
  (false, 2, 3, 408265),
  (false, 2, 4, 1206),
  (false, 3, 1, 13233572),
  (false, 3, 2, 287899),
  (false, 3, 3, -4297),
  (false, 3, 4, -44),
  (false, 4, 1, 26767907),
  (false, 4, 2, 2656349),
  (false, 4, 3, -39647),
  (false, 4, 4, -89),
  (false, 5, 1, -4210682),
  (false, 5, 2, 303778),
  (false, 5, 3, -4534),
  (false, 5, 4, 14)
]

def cE67 : List (Bool × Bool × Nat × Nat × Int) := [
  (true, true, 0, 0, -740930473068581276992502518408197136),
  (true, true, 0, 1, -123346599260713111523633946559024776),
  (true, true, 0, 2, 13266253305088644535618354206039484),
  (true, true, 0, 3, 655300117617951945612724881424128),
  (true, true, 0, 4, 6612476515990935439554132777476),
  (true, true, 0, 5, -53083446118053702714232981176),
  (true, true, 0, 6, -44275781298744722498384144),
  (true, true, 1, 0, -276891487701945422672569552771097880),
  (true, true, 1, 1, 78133880377956786557874170913302348),
  (true, true, 1, 2, 12648359275195836309729461992293136),
  (true, true, 1, 3, 314192272405889247250360538632704),
  (true, true, 1, 4, 4420445011310459810874601932944),
  (true, true, 1, 5, -17981160528420576850717093772),
  (true, true, 1, 6, -2642711775339318580078440),
  (true, true, 2, 0, 6764052391848097777072504408333744),
  (true, true, 2, 1, 9807402708065276075792272543320376),
  (true, true, 2, 2, 1417792659381113813910174398320836),
  (true, true, 2, 3, -20967067035915712790743977724512),
  (true, true, 2, 4, 335322199084028761728702652764),
  (true, true, 2, 5, -2984641061096558176711837144),
  (true, true, 2, 6, 10152969443197585767576176),
  (true, true, 3, 0, 341453481142014576400913284816460),
  (true, true, 3, 1, -1088764981549006177600949706771776),
  (true, true, 3, 2, 166216436246128546495521046773788),
  (true, true, 3, 3, -3521708631860060242605779592672),
  (true, true, 3, 4, 29365586946336376533518485732),
  (true, true, 3, 5, -181712459657289304776720256),
  (true, true, 3, 6, 484203874884751671429460),
  (true, false, 0, 0, 1858134358703382846809556114287579496),
  (true, false, 0, 1, 928053182538328181497840036675040006),
  (true, false, 0, 2, 43916065496055096273014307570622785),
  (true, false, 0, 3, 662731281589768463528830570180400),
  (true, false, 0, 4, -34963602772392360791314801261215),
  (true, false, 0, 5, -95671705196776836481143792106),
  (true, false, 0, 6, -14642748752295924932180544),
  (true, false, 1, 0, -240432919761058467097202271826137832),
  (true, false, 1, 1, 543817279892858491995746441058405639),
  (true, false, 1, 2, 15388977864387703959016865534423746),
  (true, false, 1, 3, 535990055722543908653671484899230),
  (true, false, 1, 4, -28738716468332047825522663211174),
  (true, false, 1, 5, -48331555708951945325588844009),
  (true, false, 1, 6, 55729355531158043760658328),
  (true, false, 2, 0, -322043277293955501572275786956792984),
  (true, false, 2, 1, -16079136635728754337688034789560798),
  (true, false, 2, 2, -12173976092778763673030116299800637),
  (true, false, 2, 3, 105309634829544289288080284571980),
  (true, false, 2, 4, -5596041822017494559872176894597),
  (true, false, 2, 5, 14872457106001249003037100218),
  (true, false, 2, 6, 22428965812014284613951936),
  (true, false, 3, 0, -26082449489267995805451382622977529),
  (true, false, 3, 1, -21540690536037386454025914574961912),
  (true, false, 3, 2, -4997737342295424282844336319491609),
  (true, false, 3, 3, -7159284409367199266344545254060),
  (true, false, 3, 4, 246335562461858042718603590951),
  (true, false, 3, 5, 7436218185741000533741713432),
  (true, false, 3, 6, -4456243398603194265583649),
  (true, false, 4, 0, 1923360004590971886625334540480832),
  (true, false, 4, 1, 4951324828598573420627516574577990),
  (true, false, 4, 2, -160759662071620055334210133099650),
  (true, false, 4, 3, -2475905156864501778048149312360),
  (true, false, 4, 4, 45146206027290531804818229630),
  (true, false, 4, 5, -79568675856059266216514570),
  (true, false, 4, 6, -2054352673929608735678448),
  (true, false, 5, 0, 701100239905055969794056454560),
  (true, false, 5, 1, -306023142271077963283310586295680),
  (true, false, 5, 2, 8699528876616462020441510032320),
  (true, false, 5, 3, -111058741300873552433781215040),
  (true, false, 5, 4, 831121382282050112037100800),
  (true, false, 5, 5, -5935026092475158707875360),
  (false, true, 0, 0, -7268468756627369292952534969055646166064),
  (false, true, 0, 1, -2070429352355437373981548773937560373944),
  (false, true, 0, 2, -51360510004752204983937893540275804924),
  (false, true, 0, 3, 1151697969464227795614094694631278592),
  (false, true, 0, 4, 61322964766195209854332700976925564),
  (false, true, 0, 5, -36050454599328798206529991902984),
  (false, true, 0, 6, -90195768835388309508205232176),
  (false, true, 1, 0, -313560256370730456814109748957020134440),
  (false, true, 1, 1, -655788514742384074313844335281533653708),
  (false, true, 1, 2, 13257710058982513524059411716682950064),
  (false, true, 1, 3, -58108254870341074253962025371796544),
  (false, true, 1, 4, 37889683526164451186856202805110576),
  (false, true, 1, 5, 52853198954665526115810444800972),
  (false, true, 1, 6, -37472334936373848759590120280),
  (false, true, 2, 0, 2190989235992532465947322275267674112336),
  (false, true, 2, 1, 40642225550922945959518069630028251784),
  (false, true, 2, 2, 12388721174252950443645095710871735484),
  (false, true, 2, 3, -437534975184704505017079424108347168),
  (false, true, 2, 4, 4215728066123757080982128513144676),
  (false, true, 2, 5, 2289634129192671978276771139864),
  (false, true, 2, 6, -1925913692708132988037794416),
  (false, true, 3, 0, -99251645985164460454207298442558606860),
  (false, true, 3, 1, -31942568997248227059690168230817679744),
  (false, true, 3, 2, 1987474271497173442256334262038631012),
  (false, true, 3, 3, -42097610108305180742998686429679008),
  (false, true, 3, 4, 310986736304719724871137997736028),
  (false, true, 3, 5, -193923304976100841464372931904),
  (false, true, 3, 6, -484203874884751671429460),
  (false, false, 0, 0, -875129010728863355577171916192510387416),
  (false, false, 0, 1, 2149509640054739751393793545692790566314),
  (false, false, 0, 2, 294664002425364231200376178596352366095),
  (false, false, 0, 3, 9759038139663542953343940447396581200),
  (false, false, 0, 4, -49148237884048146296588771854648065),
  (false, false, 0, 5, -532284329498698692180744359452454),
  (false, false, 0, 6, -255360556019720399104494818256),
  (false, false, 1, 0, -6724052189390845543076514922884412528808),
  (false, false, 1, 1, 784614039242562743372180613317350539801),
  (false, false, 1, 2, 211746682077997037488463808014977218254),
  (false, false, 1, 3, 5989199301422668933468563595502909490),
  (false, false, 1, 4, -2132507737153057474691333264756746),
  (false, false, 1, 5, -352488722714225578104469947124071),
  (false, false, 1, 6, 12216976974465536599692610552),
  (false, false, 2, 0, -2802054449463395035666343544306098039016),
  (false, false, 2, 1, -384824789097479386726566559114009634642),
  (false, false, 2, 2, 19766000289131207083842964515274651677),
  (false, false, 2, 3, -390862913268179432849892581635139180),
  (false, false, 2, 4, 27117141197630408197108545219180597),
  (false, false, 2, 5, -2322689448885030330461034095018),
  (false, false, 2, 6, 38857135748516326982815287744),
  (false, false, 3, 0, 700096496521272915777988832032699476329),
  (false, false, 3, 1, -159647860828601045814345509937483052408),
  (false, false, 3, 2, -3856311487112307376709462917287669671),
  (false, false, 3, 3, -660599665176573644773591438830599860),
  (false, false, 3, 4, 10323198426097926322072615528664809),
  (false, false, 3, 5, 14635006774902382286051815582808),
  (false, false, 3, 6, 5922527755347374866307302529),
  (false, false, 4, 0, 278012412661663068976841080003947589728),
  (false, false, 4, 1, -1667397646226015799190986815563258150),
  (false, false, 4, 2, 1305054223042720289538370858697280450),
  (false, false, 4, 3, -64169738904555619263918101564579800),
  (false, false, 4, 4, 850528012847448682919343794572770),
  (false, false, 4, 5, -2414019525411551589161980351990),
  (false, false, 4, 6, 60158817660099809307213648),
  (false, false, 5, 0, -14127955767455811359092376696669561760),
  (false, false, 5, 3, 493127526746409678411458091762240),
  (false, false, 5, 4, -12108571913368749927291460125120),
  (false, false, 5, 5, 90362476965438432293219851680)
]

def B_Y67 : Int := 2 ^ 384
def M_Y67 : Int := B_Y67 ^ 250

def B_E67 : Int := 2 ^ 512
def M_E67 : Int := B_E67 ^ 250

def evalEtaT67_K (B M eP ePN : Int) (j : Nat) : Int :=
  mulModP M (powModP M B (84 - 11 * j))
    (mulModP M (powModP M eP (6 + 4 * j)) (powModP M ePN (30 - 4 * j)))

def nuEtaT67_K (mP mPN : Int) (j : Nat) : Int :=
  1 * (mP ^ (6 + 4 * j) * mPN ^ (30 - 4 * j))

def evalDP67 (M : Int) (eTh deTh : List Int) (i j : Nat) : Int :=
  (mulModP M (deTh.getD i 0) (eTh.getD j 0) + mulModP M (eTh.getD i 0) (deTh.getD j 0)) % M

def nuDP67 (mTh dmTh : List Int) (i j : Nat) : Int :=
  dmTh.getD i 0 * mTh.getD j 0 + mTh.getD i 0 * dmTh.getD j 0

def evalDF67Mod (M : Int) (eTh deTh : List Int) : Int :=
  (6 * evalDP67 M eTh deTh 0 0 + (-12) * evalDP67 M eTh deTh 0 1 +
    (-2) * evalDP67 M eTh deTh 0 3 + (-6) * evalDP67 M eTh deTh 0 5 +
    6 * evalDP67 M eTh deTh 1 1 + 2 * evalDP67 M eTh deTh 1 3 +
    6 * evalDP67 M eTh deTh 1 5) % M

def nuDF67Mod (mTh dmTh : List Int) : Int :=
  6 * nuDP67 mTh dmTh 0 0 + 12 * nuDP67 mTh dmTh 0 1 +
    2 * nuDP67 mTh dmTh 0 3 + 6 * nuDP67 mTh dmTh 0 5 +
    6 * nuDP67 mTh dmTh 1 1 + 2 * nuDP67 mTh dmTh 1 3 +
    6 * nuDP67 mTh dmTh 1 5

def evalDG67Mod (M : Int) (eTh deTh : List Int) : Int :=
  ((-20) * evalDP67 M eTh deTh 0 0 + 27 * evalDP67 M eTh deTh 0 1 +
    (-4) * evalDP67 M eTh deTh 0 2 + (-2) * evalDP67 M eTh deTh 0 3 +
    4 * evalDP67 M eTh deTh 0 4 + 15 * evalDP67 M eTh deTh 0 5 +
    (-7) * evalDP67 M eTh deTh 1 1 + (-4) * evalDP67 M eTh deTh 1 3 +
    (-9) * evalDP67 M eTh deTh 1 5 + 4 * evalDP67 M eTh deTh 2 2 +
    (-2) * evalDP67 M eTh deTh 2 3 + (-4) * evalDP67 M eTh deTh 2 4 +
    2 * evalDP67 M eTh deTh 2 5) % M

def nuDG67Mod (mTh dmTh : List Int) : Int :=
  20 * nuDP67 mTh dmTh 0 0 + 27 * nuDP67 mTh dmTh 0 1 +
    4 * nuDP67 mTh dmTh 0 2 + 2 * nuDP67 mTh dmTh 0 3 +
    4 * nuDP67 mTh dmTh 0 4 + 15 * nuDP67 mTh dmTh 0 5 +
    7 * nuDP67 mTh dmTh 1 1 + 4 * nuDP67 mTh dmTh 1 3 +
    9 * nuDP67 mTh dmTh 1 5 + 4 * nuDP67 mTh dmTh 2 2 +
    2 * nuDP67 mTh dmTh 2 3 + 4 * nuDP67 mTh dmTh 2 4 +
    2 * nuDP67 mTh dmTh 2 5

def evalY67Pipeline (B M : Int) : Int :=
  let eTh : List Int := (List.range 6).map fun i ↦ packIP B ((sh67 i).take 250)
  let deTh : List Int := (List.range 6).map fun i ↦ packDP B 0 ((sh67 i).take 250)
  let eP : Int := packZP B (pentTab328.take 250)
  let ePN : Int := packZP B (pent67Tab328.take 250)
  let eEtaT : List Int := (List.range 7).map (evalEtaT67_K B M eP ePN)
  let eF : Int := evalF67Mod M eTh
  let eG : Int := evalG67Mod M eTh
  let deF : Int := evalDF67Mod M eTh deTh
  let deG : Int := evalDG67Mod M eTh deTh
  let eH : Int := (mulModP M eF deG - mulModP M eG deF) % M
  let ePhi : Int := (-2) * eTh.getD 1 0 + eTh.getD 3 0 + eTh.getD 5 0
  let eFp : List Int := (List.range 7).map (powModP M eF)
  let eGp : List Int := (List.range 7).map (powModP M eG)
  cY67.foldl (fun acc t ↦
    let term := match t.1 with
      | true => t.2.2.2 * mulModP M
          (mulModP M eH (mulModP M (eGp.getD t.2.1 0) (eFp.getD (4 - t.2.1) 0)))
          (eEtaT.getD t.2.2.1 0)
      | false => t.2.2.2 * mulModP M
          (mulModP M ePhi (mulModP M (eGp.getD t.2.1 0) (eFp.getD (6 - t.2.1) 0)))
          (eEtaT.getD t.2.2.1 0)
    (acc + term) % M) 0

def nuY67Pipeline : Int :=
  let mTh : List Int := (List.range 6).map fun i ↦ packIP 1 ((sh67 i).take 250)
  let dmTh : List Int := (List.range 6).map fun i ↦ packDP 1 0 ((sh67 i).take 250)
  let mP : Int := packZAbsP (pentTab328.take 250)
  let mPN : Int := packZAbsP (pent67Tab328.take 250)
  let mEtaT : List Int := (List.range 7).map (nuEtaT67_K mP mPN)
  let mF : Int := nuF67Mod mTh
  let mG : Int := nuG67Mod mTh
  let dmF : Int := nuDF67Mod mTh dmTh
  let dmG : Int := nuDG67Mod mTh dmTh
  let mH : Int := mF * dmG + mG * dmF
  let mPhi : Int := 2 * mTh.getD 1 0 + mTh.getD 3 0 + mTh.getD 5 0
  let mFp : List Int := (List.range 7).map fun k ↦ mF ^ k
  let mGp : List Int := (List.range 7).map fun k ↦ mG ^ k
  cY67.foldl (fun acc t ↦
    let term := match t.1 with
      | true => (t.2.2.2.natAbs : Int) *
          ((mH * (mGp.getD t.2.1 0 * mFp.getD (4 - t.2.1) 0)) * mEtaT.getD t.2.2.1 0)
      | false => (t.2.2.2.natAbs : Int) *
          ((mPhi * (mGp.getD t.2.1 0 * mFp.getD (6 - t.2.1) 0)) * mEtaT.getD t.2.2.1 0)
    acc + term) 0

def evalE67Pipeline (B M : Int) : Int :=
  let eTh : List Int := (List.range 6).map fun i ↦ packIP B ((sh67 i).take 250)
  let deTh : List Int := (List.range 6).map fun i ↦ packDP B 0 ((sh67 i).take 250)
  let eP : Int := packZP B (pentTab328.take 250)
  let ePN : Int := packZP B (pent67Tab328.take 250)
  let eE4 : Int := packZP B (e4Tab328.take 250)
  let eE4N : Int := packZP B (e4N67Tab328.take 250)
  let eEtaT : List Int := (List.range 7).map (evalEtaT67_K B M eP ePN)
  let eF : Int := evalF67Mod M eTh
  let eG : Int := evalG67Mod M eTh
  let deF : Int := evalDF67Mod M eTh deTh
  let deG : Int := evalDG67Mod M eTh deTh
  let eH : Int := (mulModP M eF deG - mulModP M eG deF) % M
  let ePhi : Int := (-2) * eTh.getD 1 0 + eTh.getD 3 0 + eTh.getD 5 0
  let eE4H : Int := mulModP M eE4 eH
  let eE4NH : Int := mulModP M eE4N eH
  let eE4Phi : Int := mulModP M eE4 ePhi
  let eE4NPhi : Int := mulModP M eE4N ePhi
  let eFp : List Int := (List.range 6).map (powModP M eF)
  let eGp : List Int := (List.range 6).map (powModP M eG)
  cE67.foldl (fun acc t ↦
    let term := match t.1, t.2.1 with
      | true, true => t.2.2.2.2 * mulModP M
          (mulModP M eE4H (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (3 - t.2.2.1) 0)))
          (eEtaT.getD t.2.2.2.1 0)
      | false, true => t.2.2.2.2 * mulModP M
          (mulModP M eE4NH (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (3 - t.2.2.1) 0)))
          (eEtaT.getD t.2.2.2.1 0)
      | true, false => t.2.2.2.2 * mulModP M
          (mulModP M eE4Phi (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (5 - t.2.2.1) 0)))
          (eEtaT.getD t.2.2.2.1 0)
      | false, false => t.2.2.2.2 * mulModP M
          (mulModP M eE4NPhi (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (5 - t.2.2.1) 0)))
          (eEtaT.getD t.2.2.2.1 0)
    (acc + term) % M) 0

def nuE67Pipeline : Int :=
  let mTh : List Int := (List.range 6).map fun i ↦ packIP 1 ((sh67 i).take 250)
  let dmTh : List Int := (List.range 6).map fun i ↦ packDP 1 0 ((sh67 i).take 250)
  let mP : Int := packZAbsP (pentTab328.take 250)
  let mPN : Int := packZAbsP (pent67Tab328.take 250)
  let mE4 : Int := packZAbsP (e4Tab328.take 250)
  let mE4N : Int := packZAbsP (e4N67Tab328.take 250)
  let mEtaT : List Int := (List.range 7).map (nuEtaT67_K mP mPN)
  let mF : Int := nuF67Mod mTh
  let mG : Int := nuG67Mod mTh
  let dmF : Int := nuDF67Mod mTh dmTh
  let dmG : Int := nuDG67Mod mTh dmTh
  let mH : Int := mF * dmG + mG * dmF
  let mPhi : Int := 2 * mTh.getD 1 0 + mTh.getD 3 0 + mTh.getD 5 0
  let mE4H : Int := mE4 * mH
  let mE4NH : Int := mE4N * mH
  let mE4Phi : Int := mE4 * mPhi
  let mE4NPhi : Int := mE4N * mPhi
  let mFp : List Int := (List.range 6).map fun k ↦ mF ^ k
  let mGp : List Int := (List.range 6).map fun k ↦ mG ^ k
  cE67.foldl (fun acc t ↦
    let term := match t.1, t.2.1 with
      | true, true => (t.2.2.2.2.natAbs : Int) *
          ((mE4H * (mGp.getD t.2.2.1 0 * mFp.getD (3 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
      | false, true => (t.2.2.2.2.natAbs : Int) *
          ((mE4NH * (mGp.getD t.2.2.1 0 * mFp.getD (3 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
      | true, false => (t.2.2.2.2.natAbs : Int) *
          ((mE4Phi * (mGp.getD t.2.2.1 0 * mFp.getD (5 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
      | false, false => (t.2.2.2.2.natAbs : Int) *
          ((mE4NPhi * (mGp.getD t.2.2.1 0 * mFp.getD (5 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
    acc + term) 0

set_option maxRecDepth 200000 in
theorem eY67_raw_mod : evalY67Pipeline B_Y67 M_Y67 % M_Y67 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mY67_raw_lt : nuY67Pipeline < B_Y67 := by decide +kernel

set_option maxRecDepth 200000 in
theorem eE67_raw_mod : evalE67Pipeline B_E67 M_E67 % M_E67 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem mE67_raw_lt : nuE67Pipeline < B_E67 := by decide +kernel

end TauTrack.Level67
