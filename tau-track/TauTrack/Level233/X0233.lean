/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Newform233
import TauTrack.Level233.X0233_Raw
import TauTrack.BSDLadder.ThetaParam
import TauTrack.Level233.EtaCert233

/-!
# `X₀(233)` covers `233a1`: weight-4 parametrization and weight-20 Weierstrass identity
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level233

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN

theorem agreeX0_233 : ∀ k < 27, AgreeTo 390 (thetaZ (lat233 k)) (zN (shX0_233 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 391) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 391)]
  simpa [shX0_233, htake] using agree233_sturm k hk n (by omega)

/-! ## Basis elements and integral series -/

noncomputable def bZ_233_0 : ℤ⟦X⟧ := e4Z
noncomputable def bZ_233_1 : ℤ⟦X⟧ := e4NZ 233
noncomputable def bZ_233_2 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_0
noncomputable def bZ_233_3 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_1
noncomputable def bZ_233_4 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_2
noncomputable def bZ_233_5 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_3
noncomputable def bZ_233_6 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_4
noncomputable def bZ_233_7 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_5
noncomputable def bZ_233_8 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_6
noncomputable def bZ_233_9 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_7
noncomputable def bZ_233_10 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_8
noncomputable def bZ_233_11 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_9
noncomputable def bZ_233_12 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_10
noncomputable def bZ_233_13 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_11
noncomputable def bZ_233_14 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_12
noncomputable def bZ_233_15 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_13
noncomputable def bZ_233_16 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_14
noncomputable def bZ_233_17 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_15
noncomputable def bZ_233_18 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_16
noncomputable def bZ_233_19 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_17
noncomputable def bZ_233_20 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_18
noncomputable def bZ_233_21 : ℤ⟦X⟧ := thetaZ g233_0 * thetaZ g233_19
noncomputable def bZ_233_22 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_1
noncomputable def bZ_233_23 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_2
noncomputable def bZ_233_24 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_3
noncomputable def bZ_233_25 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_4
noncomputable def bZ_233_26 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_5
noncomputable def bZ_233_27 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_6
noncomputable def bZ_233_28 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_7
noncomputable def bZ_233_29 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_8
noncomputable def bZ_233_30 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_9
noncomputable def bZ_233_31 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_10
noncomputable def bZ_233_32 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_11
noncomputable def bZ_233_33 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_12
noncomputable def bZ_233_34 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_13
noncomputable def bZ_233_35 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_14
noncomputable def bZ_233_36 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_15
noncomputable def bZ_233_37 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_16
noncomputable def bZ_233_38 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_17
noncomputable def bZ_233_39 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_18
noncomputable def bZ_233_40 : ℤ⟦X⟧ := thetaZ g233_1 * thetaZ g233_19
noncomputable def bZ_233_41 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_2
noncomputable def bZ_233_42 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_3
noncomputable def bZ_233_43 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_4
noncomputable def bZ_233_44 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_5
noncomputable def bZ_233_45 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_6
noncomputable def bZ_233_46 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_7
noncomputable def bZ_233_47 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_8
noncomputable def bZ_233_48 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_13
noncomputable def bZ_233_49 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_14
noncomputable def bZ_233_50 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_15
noncomputable def bZ_233_51 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_16
noncomputable def bZ_233_52 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_17
noncomputable def bZ_233_53 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_18
noncomputable def bZ_233_54 : ℤ⟦X⟧ := thetaZ g233_2 * thetaZ g233_19
noncomputable def bZ_233_55 : ℤ⟦X⟧ := thetaZ g233_3 * thetaZ g233_13
noncomputable def bZ_233_56 : ℤ⟦X⟧ := thetaZ g233_3 * thetaZ g233_14
noncomputable def bZ_233_57 : ℤ⟦X⟧ := thetaZ g233_3 * thetaZ g233_15
noncomputable def bZ_233_58 : ℤ⟦X⟧ := thetaZ g233_3 * thetaZ g233_16

noncomputable def phi233 : ℤ⟦X⟧ := ((((((((((((C 1 * thetaZ g233_0) + C 1 * thetaZ g233_1) + C (-2) * thetaZ g233_2) + C 2 * thetaZ g233_3) + C (-6) * thetaZ g233_4) + C 2 * thetaZ g233_5) + C 2 * thetaZ g233_6) + C 2 * thetaZ g233_7) + C (-1) * thetaZ g233_8) + C (-2) * thetaZ g233_9) + C 3 * thetaZ g233_10) + C (-3) * thetaZ g233_11) + C 1 * thetaZ g233_12
noncomputable def F233 : ℤ⟦X⟧ := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((C 86304725571531 * bZ_233_0) + C 6641809533417380349 * bZ_233_1) + C 10167350247738245520 * bZ_233_2) + C 14560821035861453630 * bZ_233_3) + C (-36331942060429053370) * bZ_233_4) + C (-26935925818019601302) * bZ_233_5) + C 3169559405261372632 * bZ_233_6) + C (-7384545411436143178) * bZ_233_7) + C 14325939268575417990 * bZ_233_8) + C 24449835834904359286 * bZ_233_9) + C 13576893769933768334 * bZ_233_10) + C (-3183050342035875608) * bZ_233_11) + C (-5102828260449473080) * bZ_233_12) + C 18919259993042377092 * bZ_233_13) + C (-22754316517387634606) * bZ_233_14) + C (-6136104237283427400) * bZ_233_15) + C 3355703152912277160 * bZ_233_16) + C 7854435567901183464 * bZ_233_17) + C (-3483128439365841588) * bZ_233_18) + C 9300258235438047024 * bZ_233_19) + C 8381737873391787744 * bZ_233_20) + C (-7628657406873243468) * bZ_233_21) + C (-1540134841873291100) * bZ_233_22) + C (-54059059964706405598) * bZ_233_23) + C (-29768889032200038544) * bZ_233_24) + C 7314678537887878836 * bZ_233_25) + C (-8253170334164820778) * bZ_233_26) + C 47224446072697463840 * bZ_233_27) + C 20342412915770745770 * bZ_233_28) + C 21029002467966183798 * bZ_233_29) + C (-7806709913312047648) * bZ_233_30) + C 7639555899969950204 * bZ_233_31) + C 17552200993966935480 * bZ_233_32) + C (-35162521147960100310) * bZ_233_33) + C 924285760799499840 * bZ_233_34) + C 2019311282657063304 * bZ_233_35) + C (-2591180263216672344) * bZ_233_36) + C 3024093332552271840 * bZ_233_37) + C 54133662188956560 * bZ_233_38) + C (-5057573043785486028) * bZ_233_39) + C 3912306191304748356 * bZ_233_40) + C 12469848815514803202 * bZ_233_41) + C 16615813260411639738 * bZ_233_42) + C 21647960443123556508 * bZ_233_43) + C 8013707211569453232 * bZ_233_44) + C (-7321006670854966266) * bZ_233_45) + C (-27203076069781761132) * bZ_233_46) + C 2036275994448530316 * bZ_233_47) + C 15374793164962563108 * bZ_233_48) + C (-4717015228292431344) * bZ_233_49) + C (-4047672661621395156) * bZ_233_50) + C (-11987059920969302148) * bZ_233_51) + C 6105756256404134568 * bZ_233_52) + C (-33743194080035187300) * bZ_233_53) + C 26879441736154211064 * bZ_233_54) + C (-9991206026078217276) * bZ_233_55) + C (-10690891989105101592) * bZ_233_56) + C 9886441737708715956 * bZ_233_57) + C (-11889296279925029112) * bZ_233_58
noncomputable def G233 : ℤ⟦X⟧ := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((C 140273063968455 * bZ_233_0) + C 1256944437636178185 * bZ_233_1) + C (-9111562196011022610) * bZ_233_2) + C 5382038690322238226 * bZ_233_3) + C 29841564233512175225 * bZ_233_4) + C (-21325479495012762587) * bZ_233_5) + C (-21346845508994727713) * bZ_233_6) + C (-27596755357798910074) * bZ_233_7) + C (-4009145259262263741) * bZ_233_8) + C (-726679524638117834) * bZ_233_9) + C 20962314228555766856 * bZ_233_10) + C (-7115085172002684641) * bZ_233_11) + C 24515741701972847666 * bZ_233_12) + C 15833014305593050662 * bZ_233_13) + C (-624414606661736393) * bZ_233_14) + C 5173908711435455904 * bZ_233_15) + C (-2432071291198578408) * bZ_233_16) + C 1056250229238270000 * bZ_233_17) + C 2833313523803739432 * bZ_233_18) + C (-3958329736040368464) * bZ_233_19) + C 1859959976221446336 * bZ_233_20) + C 2518228320213990096 * bZ_233_21) + C (-12932456202659052308) * bZ_233_22) + C 8528641588469660483 * bZ_233_23) + C 78511649936976403607 * bZ_233_24) + C (-16343901905925444078) * bZ_233_25) + C 10537967985434139476 * bZ_233_26) + C (-60511358612494645789) * bZ_233_27) + C (-2120060254552608250) * bZ_233_28) + C (-28660920785747871735) * bZ_233_29) + C 6614298997337819033 * bZ_233_30) + C 3513521353435595942 * bZ_233_31) + C 20062884455992916610 * bZ_233_32) + C 4036130551721162895 * bZ_233_33) + C 36134073457980984 * bZ_233_34) + C 3847013934629753016 * bZ_233_35) + C (-5499918803899246320) * bZ_233_36) + C (-1002159989124278688) * bZ_233_37) + C 427188292795486800 * bZ_233_38) + C (-6323336263515145608) * bZ_233_39) + C 5370514545128973696 * bZ_233_40) + C 3580383172853842968 * bZ_233_41) + C 82144404537157022298 * bZ_233_42) + C (-15844955465629842105) * bZ_233_43) + C 23918286600002179974 * bZ_233_44) + C (-42807100403468590110) * bZ_233_45) + C (-5351281456031686194) * bZ_233_46) + C (-49955609232713142279) * bZ_233_47) + C (-9465005170781405568) * bZ_233_48) + C 8958555435181734936 * bZ_233_49) + C (-10244702725462292976) * bZ_233_50) + C 4358553554203734672 * bZ_233_51) + C 421795680407351424 * bZ_233_52) + C (-9477417347941556520) * bZ_233_53) + C (-9090618835975467408) * bZ_233_54) + C 1493014089318895656 * bZ_233_55) + C 2864150394615096264 * bZ_233_56) + C 614301992802104832 * bZ_233_57) + C 2804361800214922632 * bZ_233_58
noncomputable def h233 : ℤ⟦X⟧ := F233 * Szpiro.Cartier.theta G233 - G233 * Szpiro.Cartier.theta F233
noncomputable def inner233 : ℤ⟦X⟧ :=
  4 * G233 ^ 3 + C 13 * G233 ^ 2 * F233 + C 16 * G233 * F233 ^ 2 + C 52 * F233 ^ 3

private theorem cert_thX0_233 {k : ℕ} (hk : k < 27) :
    Cert BBx0_233 390 (thetaZ (lat233 k)) (Ex0_233 k) (Mx0_233 k) :=
  cert_of_agree_pure BBx0_233 (agreeX0_233 k hk) (length_shX0_233 k hk)

private theorem cert_dthX0_233 {k : ℕ} (hk : k < 27) :
    Cert BBx0_233 390 (Szpiro.Cartier.theta (thetaZ (lat233 k))) (DEx0_233 k) (DMx0_233 k) :=
  cert_theta_of_agree_pure BBx0_233 (agreeX0_233 k hk) (length_shX0_233 k hk)

private theorem agree_e4X0_233 : AgreeTo 390 e4Z (zT e4X0_233) := fun n hn ↦ by
  have htake : zT (e4Tab233.take 391) n = zT e4Tab233 n := by
    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 391)]
  simpa [e4X0_233, htake] using agreeZ_e4_233 n (by omega)

private theorem cert_e4X0_233 : Cert BBx0_233 390 e4Z Ee4_233 Me4_233 :=
  cert_of_agree_zT_pure BBx0_233 agree_e4X0_233 length_e4X0_233

private theorem cert_de4X0_233 : Cert BBx0_233 390 (Szpiro.Cartier.theta e4Z) DEe4_233 DMe4_233 :=
  cert_of_agree_zT_pure BBx0_233 agreeZ_de4_233 de4Tab233_len

private theorem agree_e4NX0_233 : AgreeTo 390 (e4NZ 233) (zT e4NX0_233) := fun n hn ↦ by
  have htake : zT (e4NTab233.take 391) n = zT e4NTab233 n := by
    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 391)]
  simpa [e4NX0_233, htake] using agreeZ_e4N_233 n (by omega)

private theorem cert_e4NX0_233 : Cert BBx0_233 390 (e4NZ 233) Ee4N_233 Me4N_233 :=
  cert_of_agree_zT_pure BBx0_233 agree_e4NX0_233 length_e4NX0_233

private theorem cert_de4NX0_233 : Cert BBx0_233 390 (Szpiro.Cartier.theta (e4NZ 233)) DEe4N_233 DMe4N_233 :=
  cert_of_agree_zT_pure BBx0_233 agreeZ_de4N_233 de4NTab233_len

private theorem cert_b_233_0 : Cert BBx0_233 390 bZ_233_0 eB_233_0 mB_233_0 := cert_e4X0_233
private theorem cert_db_233_0 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_0) deB_233_0 dmB_233_0 := cert_de4X0_233
private theorem cert_b_233_1 : Cert BBx0_233 390 bZ_233_1 eB_233_1 mB_233_1 := cert_e4NX0_233
private theorem cert_db_233_1 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_1) deB_233_1 dmB_233_1 := cert_de4NX0_233
private theorem cert_b_233_2 : Cert BBx0_233 390 bZ_233_2 eB_233_2 mB_233_2 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 0) (by decide))
private theorem cert_db_233_2 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_2) deB_233_2 dmB_233_2 := by
  rw [bZ_233_2, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 0) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 0) (by decide)))
private theorem cert_b_233_3 : Cert BBx0_233 390 bZ_233_3 eB_233_3 mB_233_3 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 1) (by decide))
private theorem cert_db_233_3 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_3) deB_233_3 dmB_233_3 := by
  rw [bZ_233_3, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 1) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 1) (by decide)))
private theorem cert_b_233_4 : Cert BBx0_233 390 bZ_233_4 eB_233_4 mB_233_4 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 2) (by decide))
private theorem cert_db_233_4 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_4) deB_233_4 dmB_233_4 := by
  rw [bZ_233_4, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 2) (by decide)))
private theorem cert_b_233_5 : Cert BBx0_233 390 bZ_233_5 eB_233_5 mB_233_5 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 3) (by decide))
private theorem cert_db_233_5 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_5) deB_233_5 dmB_233_5 := by
  rw [bZ_233_5, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 3) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 3) (by decide)))
private theorem cert_b_233_6 : Cert BBx0_233 390 bZ_233_6 eB_233_6 mB_233_6 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 4) (by decide))
private theorem cert_db_233_6 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_6) deB_233_6 dmB_233_6 := by
  rw [bZ_233_6, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 4) (by decide)))
private theorem cert_b_233_7 : Cert BBx0_233 390 bZ_233_7 eB_233_7 mB_233_7 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 5) (by decide))
private theorem cert_db_233_7 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_7) deB_233_7 dmB_233_7 := by
  rw [bZ_233_7, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 5) (by decide)))
private theorem cert_b_233_8 : Cert BBx0_233 390 bZ_233_8 eB_233_8 mB_233_8 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 6) (by decide))
private theorem cert_db_233_8 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_8) deB_233_8 dmB_233_8 := by
  rw [bZ_233_8, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 6) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 6) (by decide)))
private theorem cert_b_233_9 : Cert BBx0_233 390 bZ_233_9 eB_233_9 mB_233_9 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 7) (by decide))
private theorem cert_db_233_9 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_9) deB_233_9 dmB_233_9 := by
  rw [bZ_233_9, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 7) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 7) (by decide)))
private theorem cert_b_233_10 : Cert BBx0_233 390 bZ_233_10 eB_233_10 mB_233_10 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 8) (by decide))
private theorem cert_db_233_10 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_10) deB_233_10 dmB_233_10 := by
  rw [bZ_233_10, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 8) (by decide)))
private theorem cert_b_233_11 : Cert BBx0_233 390 bZ_233_11 eB_233_11 mB_233_11 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 9) (by decide))
private theorem cert_db_233_11 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_11) deB_233_11 dmB_233_11 := by
  rw [bZ_233_11, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 9) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 9) (by decide)))
private theorem cert_b_233_12 : Cert BBx0_233 390 bZ_233_12 eB_233_12 mB_233_12 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 10) (by decide))
private theorem cert_db_233_12 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_12) deB_233_12 dmB_233_12 := by
  rw [bZ_233_12, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 10) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 10) (by decide)))
private theorem cert_b_233_13 : Cert BBx0_233 390 bZ_233_13 eB_233_13 mB_233_13 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 11) (by decide))
private theorem cert_db_233_13 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_13) deB_233_13 dmB_233_13 := by
  rw [bZ_233_13, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 11) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 11) (by decide)))
private theorem cert_b_233_14 : Cert BBx0_233 390 bZ_233_14 eB_233_14 mB_233_14 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 12) (by decide))
private theorem cert_db_233_14 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_14) deB_233_14 dmB_233_14 := by
  rw [bZ_233_14, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 12) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 12) (by decide)))
private theorem cert_b_233_15 : Cert BBx0_233 390 bZ_233_15 eB_233_15 mB_233_15 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 13) (by decide))
private theorem cert_db_233_15 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_15) deB_233_15 dmB_233_15 := by
  rw [bZ_233_15, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 13) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 13) (by decide)))
private theorem cert_b_233_16 : Cert BBx0_233 390 bZ_233_16 eB_233_16 mB_233_16 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 14) (by decide))
private theorem cert_db_233_16 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_16) deB_233_16 dmB_233_16 := by
  rw [bZ_233_16, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 14) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 14) (by decide)))
private theorem cert_b_233_17 : Cert BBx0_233 390 bZ_233_17 eB_233_17 mB_233_17 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 15) (by decide))
private theorem cert_db_233_17 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_17) deB_233_17 dmB_233_17 := by
  rw [bZ_233_17, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 15) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 15) (by decide)))
private theorem cert_b_233_18 : Cert BBx0_233 390 bZ_233_18 eB_233_18 mB_233_18 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 16) (by decide))
private theorem cert_db_233_18 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_18) deB_233_18 dmB_233_18 := by
  rw [bZ_233_18, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 16) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 16) (by decide)))
private theorem cert_b_233_19 : Cert BBx0_233 390 bZ_233_19 eB_233_19 mB_233_19 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 17) (by decide))
private theorem cert_db_233_19 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_19) deB_233_19 dmB_233_19 := by
  rw [bZ_233_19, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 17) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 17) (by decide)))
private theorem cert_b_233_20 : Cert BBx0_233 390 bZ_233_20 eB_233_20 mB_233_20 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 18) (by decide))
private theorem cert_db_233_20 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_20) deB_233_20 dmB_233_20 := by
  rw [bZ_233_20, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 18) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 18) (by decide)))
private theorem cert_b_233_21 : Cert BBx0_233 390 bZ_233_21 eB_233_21 mB_233_21 :=
  cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 19) (by decide))
private theorem cert_db_233_21 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_21) deB_233_21 dmB_233_21 := by
  rw [bZ_233_21, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 0) (by decide)) (cert_thX0_233 (k := 19) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 0) (by decide)) (cert_dthX0_233 (k := 19) (by decide)))
private theorem cert_b_233_22 : Cert BBx0_233 390 bZ_233_22 eB_233_22 mB_233_22 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 1) (by decide))
private theorem cert_db_233_22 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_22) deB_233_22 dmB_233_22 := by
  rw [bZ_233_22, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 1) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 1) (by decide)))
private theorem cert_b_233_23 : Cert BBx0_233 390 bZ_233_23 eB_233_23 mB_233_23 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 2) (by decide))
private theorem cert_db_233_23 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_23) deB_233_23 dmB_233_23 := by
  rw [bZ_233_23, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 2) (by decide)))
private theorem cert_b_233_24 : Cert BBx0_233 390 bZ_233_24 eB_233_24 mB_233_24 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 3) (by decide))
private theorem cert_db_233_24 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_24) deB_233_24 dmB_233_24 := by
  rw [bZ_233_24, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 3) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 3) (by decide)))
private theorem cert_b_233_25 : Cert BBx0_233 390 bZ_233_25 eB_233_25 mB_233_25 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 4) (by decide))
private theorem cert_db_233_25 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_25) deB_233_25 dmB_233_25 := by
  rw [bZ_233_25, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 4) (by decide)))
private theorem cert_b_233_26 : Cert BBx0_233 390 bZ_233_26 eB_233_26 mB_233_26 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 5) (by decide))
private theorem cert_db_233_26 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_26) deB_233_26 dmB_233_26 := by
  rw [bZ_233_26, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 5) (by decide)))
private theorem cert_b_233_27 : Cert BBx0_233 390 bZ_233_27 eB_233_27 mB_233_27 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 6) (by decide))
private theorem cert_db_233_27 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_27) deB_233_27 dmB_233_27 := by
  rw [bZ_233_27, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 6) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 6) (by decide)))
private theorem cert_b_233_28 : Cert BBx0_233 390 bZ_233_28 eB_233_28 mB_233_28 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 7) (by decide))
private theorem cert_db_233_28 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_28) deB_233_28 dmB_233_28 := by
  rw [bZ_233_28, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 7) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 7) (by decide)))
private theorem cert_b_233_29 : Cert BBx0_233 390 bZ_233_29 eB_233_29 mB_233_29 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 8) (by decide))
private theorem cert_db_233_29 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_29) deB_233_29 dmB_233_29 := by
  rw [bZ_233_29, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 8) (by decide)))
private theorem cert_b_233_30 : Cert BBx0_233 390 bZ_233_30 eB_233_30 mB_233_30 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 9) (by decide))
private theorem cert_db_233_30 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_30) deB_233_30 dmB_233_30 := by
  rw [bZ_233_30, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 9) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 9) (by decide)))
private theorem cert_b_233_31 : Cert BBx0_233 390 bZ_233_31 eB_233_31 mB_233_31 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 10) (by decide))
private theorem cert_db_233_31 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_31) deB_233_31 dmB_233_31 := by
  rw [bZ_233_31, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 10) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 10) (by decide)))
private theorem cert_b_233_32 : Cert BBx0_233 390 bZ_233_32 eB_233_32 mB_233_32 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 11) (by decide))
private theorem cert_db_233_32 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_32) deB_233_32 dmB_233_32 := by
  rw [bZ_233_32, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 11) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 11) (by decide)))
private theorem cert_b_233_33 : Cert BBx0_233 390 bZ_233_33 eB_233_33 mB_233_33 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 12) (by decide))
private theorem cert_db_233_33 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_33) deB_233_33 dmB_233_33 := by
  rw [bZ_233_33, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 12) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 12) (by decide)))
private theorem cert_b_233_34 : Cert BBx0_233 390 bZ_233_34 eB_233_34 mB_233_34 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 13) (by decide))
private theorem cert_db_233_34 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_34) deB_233_34 dmB_233_34 := by
  rw [bZ_233_34, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 13) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 13) (by decide)))
private theorem cert_b_233_35 : Cert BBx0_233 390 bZ_233_35 eB_233_35 mB_233_35 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 14) (by decide))
private theorem cert_db_233_35 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_35) deB_233_35 dmB_233_35 := by
  rw [bZ_233_35, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 14) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 14) (by decide)))
private theorem cert_b_233_36 : Cert BBx0_233 390 bZ_233_36 eB_233_36 mB_233_36 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 15) (by decide))
private theorem cert_db_233_36 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_36) deB_233_36 dmB_233_36 := by
  rw [bZ_233_36, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 15) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 15) (by decide)))
private theorem cert_b_233_37 : Cert BBx0_233 390 bZ_233_37 eB_233_37 mB_233_37 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 16) (by decide))
private theorem cert_db_233_37 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_37) deB_233_37 dmB_233_37 := by
  rw [bZ_233_37, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 16) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 16) (by decide)))
private theorem cert_b_233_38 : Cert BBx0_233 390 bZ_233_38 eB_233_38 mB_233_38 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 17) (by decide))
private theorem cert_db_233_38 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_38) deB_233_38 dmB_233_38 := by
  rw [bZ_233_38, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 17) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 17) (by decide)))
private theorem cert_b_233_39 : Cert BBx0_233 390 bZ_233_39 eB_233_39 mB_233_39 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 18) (by decide))
private theorem cert_db_233_39 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_39) deB_233_39 dmB_233_39 := by
  rw [bZ_233_39, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 18) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 18) (by decide)))
private theorem cert_b_233_40 : Cert BBx0_233 390 bZ_233_40 eB_233_40 mB_233_40 :=
  cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 19) (by decide))
private theorem cert_db_233_40 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_40) deB_233_40 dmB_233_40 := by
  rw [bZ_233_40, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 1) (by decide)) (cert_thX0_233 (k := 19) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 1) (by decide)) (cert_dthX0_233 (k := 19) (by decide)))
private theorem cert_b_233_41 : Cert BBx0_233 390 bZ_233_41 eB_233_41 mB_233_41 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 2) (by decide))
private theorem cert_db_233_41 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_41) deB_233_41 dmB_233_41 := by
  rw [bZ_233_41, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 2) (by decide)))
private theorem cert_b_233_42 : Cert BBx0_233 390 bZ_233_42 eB_233_42 mB_233_42 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 3) (by decide))
private theorem cert_db_233_42 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_42) deB_233_42 dmB_233_42 := by
  rw [bZ_233_42, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 3) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 3) (by decide)))
private theorem cert_b_233_43 : Cert BBx0_233 390 bZ_233_43 eB_233_43 mB_233_43 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 4) (by decide))
private theorem cert_db_233_43 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_43) deB_233_43 dmB_233_43 := by
  rw [bZ_233_43, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 4) (by decide)))
private theorem cert_b_233_44 : Cert BBx0_233 390 bZ_233_44 eB_233_44 mB_233_44 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 5) (by decide))
private theorem cert_db_233_44 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_44) deB_233_44 dmB_233_44 := by
  rw [bZ_233_44, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 5) (by decide)))
private theorem cert_b_233_45 : Cert BBx0_233 390 bZ_233_45 eB_233_45 mB_233_45 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 6) (by decide))
private theorem cert_db_233_45 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_45) deB_233_45 dmB_233_45 := by
  rw [bZ_233_45, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 6) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 6) (by decide)))
private theorem cert_b_233_46 : Cert BBx0_233 390 bZ_233_46 eB_233_46 mB_233_46 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 7) (by decide))
private theorem cert_db_233_46 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_46) deB_233_46 dmB_233_46 := by
  rw [bZ_233_46, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 7) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 7) (by decide)))
private theorem cert_b_233_47 : Cert BBx0_233 390 bZ_233_47 eB_233_47 mB_233_47 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 8) (by decide))
private theorem cert_db_233_47 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_47) deB_233_47 dmB_233_47 := by
  rw [bZ_233_47, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 8) (by decide)))
private theorem cert_b_233_48 : Cert BBx0_233 390 bZ_233_48 eB_233_48 mB_233_48 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 13) (by decide))
private theorem cert_db_233_48 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_48) deB_233_48 dmB_233_48 := by
  rw [bZ_233_48, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 13) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 13) (by decide)))
private theorem cert_b_233_49 : Cert BBx0_233 390 bZ_233_49 eB_233_49 mB_233_49 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 14) (by decide))
private theorem cert_db_233_49 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_49) deB_233_49 dmB_233_49 := by
  rw [bZ_233_49, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 14) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 14) (by decide)))
private theorem cert_b_233_50 : Cert BBx0_233 390 bZ_233_50 eB_233_50 mB_233_50 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 15) (by decide))
private theorem cert_db_233_50 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_50) deB_233_50 dmB_233_50 := by
  rw [bZ_233_50, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 15) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 15) (by decide)))
private theorem cert_b_233_51 : Cert BBx0_233 390 bZ_233_51 eB_233_51 mB_233_51 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 16) (by decide))
private theorem cert_db_233_51 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_51) deB_233_51 dmB_233_51 := by
  rw [bZ_233_51, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 16) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 16) (by decide)))
private theorem cert_b_233_52 : Cert BBx0_233 390 bZ_233_52 eB_233_52 mB_233_52 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 17) (by decide))
private theorem cert_db_233_52 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_52) deB_233_52 dmB_233_52 := by
  rw [bZ_233_52, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 17) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 17) (by decide)))
private theorem cert_b_233_53 : Cert BBx0_233 390 bZ_233_53 eB_233_53 mB_233_53 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 18) (by decide))
private theorem cert_db_233_53 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_53) deB_233_53 dmB_233_53 := by
  rw [bZ_233_53, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 18) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 18) (by decide)))
private theorem cert_b_233_54 : Cert BBx0_233 390 bZ_233_54 eB_233_54 mB_233_54 :=
  cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 19) (by decide))
private theorem cert_db_233_54 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_54) deB_233_54 dmB_233_54 := by
  rw [bZ_233_54, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 2) (by decide)) (cert_thX0_233 (k := 19) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 2) (by decide)) (cert_dthX0_233 (k := 19) (by decide)))
private theorem cert_b_233_55 : Cert BBx0_233 390 bZ_233_55 eB_233_55 mB_233_55 :=
  cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 13) (by decide))
private theorem cert_db_233_55 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_55) deB_233_55 dmB_233_55 := by
  rw [bZ_233_55, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 13) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_dthX0_233 (k := 13) (by decide)))
private theorem cert_b_233_56 : Cert BBx0_233 390 bZ_233_56 eB_233_56 mB_233_56 :=
  cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 14) (by decide))
private theorem cert_db_233_56 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_56) deB_233_56 dmB_233_56 := by
  rw [bZ_233_56, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 14) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_dthX0_233 (k := 14) (by decide)))
private theorem cert_b_233_57 : Cert BBx0_233 390 bZ_233_57 eB_233_57 mB_233_57 :=
  cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 15) (by decide))
private theorem cert_db_233_57 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_57) deB_233_57 dmB_233_57 := by
  rw [bZ_233_57, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 15) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_dthX0_233 (k := 15) (by decide)))
private theorem cert_b_233_58 : Cert BBx0_233 390 bZ_233_58 eB_233_58 mB_233_58 :=
  cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 16) (by decide))
private theorem cert_db_233_58 : Cert BBx0_233 390 (Szpiro.Cartier.theta bZ_233_58) deB_233_58 dmB_233_58 := by
  rw [bZ_233_58, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_233 (k := 3) (by decide)) (cert_thX0_233 (k := 16) (by decide))).add
    (cert_mul_modP (cert_thX0_233 (k := 3) (by decide)) (cert_dthX0_233 (k := 16) (by decide)))

private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C c * f) (c * e) (c * m) := by
  simpa only [abs_of_nonneg hc] using h.C_mul c

private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by
  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)

private theorem cert_S233 :
    Cert BBx0_233 390 (4 * h233 ^ 2 - phi233 ^ 2 * (F233 * inner233)) eS_233 mS_233 := by
  have hF : Cert BBx0_233 390 F233 eF_233 mF_233 :=
    cert_mod_eq ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((cert_cmul_pos (cert_b_233_0) 86304725571531 (Int.natCast_nonneg 86304725571531))).add (cert_cmul_pos (cert_b_233_1) 6641809533417380349 (Int.natCast_nonneg 6641809533417380349))).add (cert_cmul_pos (cert_b_233_2) 10167350247738245520 (Int.natCast_nonneg 10167350247738245520))).add (cert_cmul_pos (cert_b_233_3) 14560821035861453630 (Int.natCast_nonneg 14560821035861453630))).add (cert_cmul_neg (cert_b_233_4) 36331942060429053370 (Int.natCast_nonneg 36331942060429053370))).add (cert_cmul_neg (cert_b_233_5) 26935925818019601302 (Int.natCast_nonneg 26935925818019601302))).add (cert_cmul_pos (cert_b_233_6) 3169559405261372632 (Int.natCast_nonneg 3169559405261372632))).add (cert_cmul_neg (cert_b_233_7) 7384545411436143178 (Int.natCast_nonneg 7384545411436143178))).add (cert_cmul_pos (cert_b_233_8) 14325939268575417990 (Int.natCast_nonneg 14325939268575417990))).add (cert_cmul_pos (cert_b_233_9) 24449835834904359286 (Int.natCast_nonneg 24449835834904359286))).add (cert_cmul_pos (cert_b_233_10) 13576893769933768334 (Int.natCast_nonneg 13576893769933768334))).add (cert_cmul_neg (cert_b_233_11) 3183050342035875608 (Int.natCast_nonneg 3183050342035875608))).add (cert_cmul_neg (cert_b_233_12) 5102828260449473080 (Int.natCast_nonneg 5102828260449473080))).add (cert_cmul_pos (cert_b_233_13) 18919259993042377092 (Int.natCast_nonneg 18919259993042377092))).add (cert_cmul_neg (cert_b_233_14) 22754316517387634606 (Int.natCast_nonneg 22754316517387634606))).add (cert_cmul_neg (cert_b_233_15) 6136104237283427400 (Int.natCast_nonneg 6136104237283427400))).add (cert_cmul_pos (cert_b_233_16) 3355703152912277160 (Int.natCast_nonneg 3355703152912277160))).add (cert_cmul_pos (cert_b_233_17) 7854435567901183464 (Int.natCast_nonneg 7854435567901183464))).add (cert_cmul_neg (cert_b_233_18) 3483128439365841588 (Int.natCast_nonneg 3483128439365841588))).add (cert_cmul_pos (cert_b_233_19) 9300258235438047024 (Int.natCast_nonneg 9300258235438047024))).add (cert_cmul_pos (cert_b_233_20) 8381737873391787744 (Int.natCast_nonneg 8381737873391787744))).add (cert_cmul_neg (cert_b_233_21) 7628657406873243468 (Int.natCast_nonneg 7628657406873243468))).add (cert_cmul_neg (cert_b_233_22) 1540134841873291100 (Int.natCast_nonneg 1540134841873291100))).add (cert_cmul_neg (cert_b_233_23) 54059059964706405598 (Int.natCast_nonneg 54059059964706405598))).add (cert_cmul_neg (cert_b_233_24) 29768889032200038544 (Int.natCast_nonneg 29768889032200038544))).add (cert_cmul_pos (cert_b_233_25) 7314678537887878836 (Int.natCast_nonneg 7314678537887878836))).add (cert_cmul_neg (cert_b_233_26) 8253170334164820778 (Int.natCast_nonneg 8253170334164820778))).add (cert_cmul_pos (cert_b_233_27) 47224446072697463840 (Int.natCast_nonneg 47224446072697463840))).add (cert_cmul_pos (cert_b_233_28) 20342412915770745770 (Int.natCast_nonneg 20342412915770745770))).add (cert_cmul_pos (cert_b_233_29) 21029002467966183798 (Int.natCast_nonneg 21029002467966183798))).add (cert_cmul_neg (cert_b_233_30) 7806709913312047648 (Int.natCast_nonneg 7806709913312047648))).add (cert_cmul_pos (cert_b_233_31) 7639555899969950204 (Int.natCast_nonneg 7639555899969950204))).add (cert_cmul_pos (cert_b_233_32) 17552200993966935480 (Int.natCast_nonneg 17552200993966935480))).add (cert_cmul_neg (cert_b_233_33) 35162521147960100310 (Int.natCast_nonneg 35162521147960100310))).add (cert_cmul_pos (cert_b_233_34) 924285760799499840 (Int.natCast_nonneg 924285760799499840))).add (cert_cmul_pos (cert_b_233_35) 2019311282657063304 (Int.natCast_nonneg 2019311282657063304))).add (cert_cmul_neg (cert_b_233_36) 2591180263216672344 (Int.natCast_nonneg 2591180263216672344))).add (cert_cmul_pos (cert_b_233_37) 3024093332552271840 (Int.natCast_nonneg 3024093332552271840))).add (cert_cmul_pos (cert_b_233_38) 54133662188956560 (Int.natCast_nonneg 54133662188956560))).add (cert_cmul_neg (cert_b_233_39) 5057573043785486028 (Int.natCast_nonneg 5057573043785486028))).add (cert_cmul_pos (cert_b_233_40) 3912306191304748356 (Int.natCast_nonneg 3912306191304748356))).add (cert_cmul_pos (cert_b_233_41) 12469848815514803202 (Int.natCast_nonneg 12469848815514803202))).add (cert_cmul_pos (cert_b_233_42) 16615813260411639738 (Int.natCast_nonneg 16615813260411639738))).add (cert_cmul_pos (cert_b_233_43) 21647960443123556508 (Int.natCast_nonneg 21647960443123556508))).add (cert_cmul_pos (cert_b_233_44) 8013707211569453232 (Int.natCast_nonneg 8013707211569453232))).add (cert_cmul_neg (cert_b_233_45) 7321006670854966266 (Int.natCast_nonneg 7321006670854966266))).add (cert_cmul_neg (cert_b_233_46) 27203076069781761132 (Int.natCast_nonneg 27203076069781761132))).add (cert_cmul_pos (cert_b_233_47) 2036275994448530316 (Int.natCast_nonneg 2036275994448530316))).add (cert_cmul_pos (cert_b_233_48) 15374793164962563108 (Int.natCast_nonneg 15374793164962563108))).add (cert_cmul_neg (cert_b_233_49) 4717015228292431344 (Int.natCast_nonneg 4717015228292431344))).add (cert_cmul_neg (cert_b_233_50) 4047672661621395156 (Int.natCast_nonneg 4047672661621395156))).add (cert_cmul_neg (cert_b_233_51) 11987059920969302148 (Int.natCast_nonneg 11987059920969302148))).add (cert_cmul_pos (cert_b_233_52) 6105756256404134568 (Int.natCast_nonneg 6105756256404134568))).add (cert_cmul_neg (cert_b_233_53) 33743194080035187300 (Int.natCast_nonneg 33743194080035187300))).add (cert_cmul_pos (cert_b_233_54) 26879441736154211064 (Int.natCast_nonneg 26879441736154211064))).add (cert_cmul_neg (cert_b_233_55) 9991206026078217276 (Int.natCast_nonneg 9991206026078217276))).add (cert_cmul_neg (cert_b_233_56) 10690891989105101592 (Int.natCast_nonneg 10690891989105101592))).add (cert_cmul_pos (cert_b_233_57) 9886441737708715956 (Int.natCast_nonneg 9886441737708715956))).add (cert_cmul_neg (cert_b_233_58) 11889296279925029112 (Int.natCast_nonneg 11889296279925029112)))
  have hG : Cert BBx0_233 390 G233 eG_233 mG_233 :=
    cert_mod_eq ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((cert_cmul_pos (cert_b_233_0) 140273063968455 (Int.natCast_nonneg 140273063968455))).add (cert_cmul_pos (cert_b_233_1) 1256944437636178185 (Int.natCast_nonneg 1256944437636178185))).add (cert_cmul_neg (cert_b_233_2) 9111562196011022610 (Int.natCast_nonneg 9111562196011022610))).add (cert_cmul_pos (cert_b_233_3) 5382038690322238226 (Int.natCast_nonneg 5382038690322238226))).add (cert_cmul_pos (cert_b_233_4) 29841564233512175225 (Int.natCast_nonneg 29841564233512175225))).add (cert_cmul_neg (cert_b_233_5) 21325479495012762587 (Int.natCast_nonneg 21325479495012762587))).add (cert_cmul_neg (cert_b_233_6) 21346845508994727713 (Int.natCast_nonneg 21346845508994727713))).add (cert_cmul_neg (cert_b_233_7) 27596755357798910074 (Int.natCast_nonneg 27596755357798910074))).add (cert_cmul_neg (cert_b_233_8) 4009145259262263741 (Int.natCast_nonneg 4009145259262263741))).add (cert_cmul_neg (cert_b_233_9) 726679524638117834 (Int.natCast_nonneg 726679524638117834))).add (cert_cmul_pos (cert_b_233_10) 20962314228555766856 (Int.natCast_nonneg 20962314228555766856))).add (cert_cmul_neg (cert_b_233_11) 7115085172002684641 (Int.natCast_nonneg 7115085172002684641))).add (cert_cmul_pos (cert_b_233_12) 24515741701972847666 (Int.natCast_nonneg 24515741701972847666))).add (cert_cmul_pos (cert_b_233_13) 15833014305593050662 (Int.natCast_nonneg 15833014305593050662))).add (cert_cmul_neg (cert_b_233_14) 624414606661736393 (Int.natCast_nonneg 624414606661736393))).add (cert_cmul_pos (cert_b_233_15) 5173908711435455904 (Int.natCast_nonneg 5173908711435455904))).add (cert_cmul_neg (cert_b_233_16) 2432071291198578408 (Int.natCast_nonneg 2432071291198578408))).add (cert_cmul_pos (cert_b_233_17) 1056250229238270000 (Int.natCast_nonneg 1056250229238270000))).add (cert_cmul_pos (cert_b_233_18) 2833313523803739432 (Int.natCast_nonneg 2833313523803739432))).add (cert_cmul_neg (cert_b_233_19) 3958329736040368464 (Int.natCast_nonneg 3958329736040368464))).add (cert_cmul_pos (cert_b_233_20) 1859959976221446336 (Int.natCast_nonneg 1859959976221446336))).add (cert_cmul_pos (cert_b_233_21) 2518228320213990096 (Int.natCast_nonneg 2518228320213990096))).add (cert_cmul_neg (cert_b_233_22) 12932456202659052308 (Int.natCast_nonneg 12932456202659052308))).add (cert_cmul_pos (cert_b_233_23) 8528641588469660483 (Int.natCast_nonneg 8528641588469660483))).add (cert_cmul_pos (cert_b_233_24) 78511649936976403607 (Int.natCast_nonneg 78511649936976403607))).add (cert_cmul_neg (cert_b_233_25) 16343901905925444078 (Int.natCast_nonneg 16343901905925444078))).add (cert_cmul_pos (cert_b_233_26) 10537967985434139476 (Int.natCast_nonneg 10537967985434139476))).add (cert_cmul_neg (cert_b_233_27) 60511358612494645789 (Int.natCast_nonneg 60511358612494645789))).add (cert_cmul_neg (cert_b_233_28) 2120060254552608250 (Int.natCast_nonneg 2120060254552608250))).add (cert_cmul_neg (cert_b_233_29) 28660920785747871735 (Int.natCast_nonneg 28660920785747871735))).add (cert_cmul_pos (cert_b_233_30) 6614298997337819033 (Int.natCast_nonneg 6614298997337819033))).add (cert_cmul_pos (cert_b_233_31) 3513521353435595942 (Int.natCast_nonneg 3513521353435595942))).add (cert_cmul_pos (cert_b_233_32) 20062884455992916610 (Int.natCast_nonneg 20062884455992916610))).add (cert_cmul_pos (cert_b_233_33) 4036130551721162895 (Int.natCast_nonneg 4036130551721162895))).add (cert_cmul_pos (cert_b_233_34) 36134073457980984 (Int.natCast_nonneg 36134073457980984))).add (cert_cmul_pos (cert_b_233_35) 3847013934629753016 (Int.natCast_nonneg 3847013934629753016))).add (cert_cmul_neg (cert_b_233_36) 5499918803899246320 (Int.natCast_nonneg 5499918803899246320))).add (cert_cmul_neg (cert_b_233_37) 1002159989124278688 (Int.natCast_nonneg 1002159989124278688))).add (cert_cmul_pos (cert_b_233_38) 427188292795486800 (Int.natCast_nonneg 427188292795486800))).add (cert_cmul_neg (cert_b_233_39) 6323336263515145608 (Int.natCast_nonneg 6323336263515145608))).add (cert_cmul_pos (cert_b_233_40) 5370514545128973696 (Int.natCast_nonneg 5370514545128973696))).add (cert_cmul_pos (cert_b_233_41) 3580383172853842968 (Int.natCast_nonneg 3580383172853842968))).add (cert_cmul_pos (cert_b_233_42) 82144404537157022298 (Int.natCast_nonneg 82144404537157022298))).add (cert_cmul_neg (cert_b_233_43) 15844955465629842105 (Int.natCast_nonneg 15844955465629842105))).add (cert_cmul_pos (cert_b_233_44) 23918286600002179974 (Int.natCast_nonneg 23918286600002179974))).add (cert_cmul_neg (cert_b_233_45) 42807100403468590110 (Int.natCast_nonneg 42807100403468590110))).add (cert_cmul_neg (cert_b_233_46) 5351281456031686194 (Int.natCast_nonneg 5351281456031686194))).add (cert_cmul_neg (cert_b_233_47) 49955609232713142279 (Int.natCast_nonneg 49955609232713142279))).add (cert_cmul_neg (cert_b_233_48) 9465005170781405568 (Int.natCast_nonneg 9465005170781405568))).add (cert_cmul_pos (cert_b_233_49) 8958555435181734936 (Int.natCast_nonneg 8958555435181734936))).add (cert_cmul_neg (cert_b_233_50) 10244702725462292976 (Int.natCast_nonneg 10244702725462292976))).add (cert_cmul_pos (cert_b_233_51) 4358553554203734672 (Int.natCast_nonneg 4358553554203734672))).add (cert_cmul_pos (cert_b_233_52) 421795680407351424 (Int.natCast_nonneg 421795680407351424))).add (cert_cmul_neg (cert_b_233_53) 9477417347941556520 (Int.natCast_nonneg 9477417347941556520))).add (cert_cmul_neg (cert_b_233_54) 9090618835975467408 (Int.natCast_nonneg 9090618835975467408))).add (cert_cmul_pos (cert_b_233_55) 1493014089318895656 (Int.natCast_nonneg 1493014089318895656))).add (cert_cmul_pos (cert_b_233_56) 2864150394615096264 (Int.natCast_nonneg 2864150394615096264))).add (cert_cmul_pos (cert_b_233_57) 614301992802104832 (Int.natCast_nonneg 614301992802104832))).add (cert_cmul_pos (cert_b_233_58) 2804361800214922632 (Int.natCast_nonneg 2804361800214922632)))
  have hDF : Cert BBx0_233 390 (Szpiro.Cartier.theta F233) deF_233 dmF_233 := by
    rw [F233]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((cert_cmul_pos (cert_db_233_0) 86304725571531 (Int.natCast_nonneg 86304725571531))).add (cert_cmul_pos (cert_db_233_1) 6641809533417380349 (Int.natCast_nonneg 6641809533417380349))).add (cert_cmul_pos (cert_db_233_2) 10167350247738245520 (Int.natCast_nonneg 10167350247738245520))).add (cert_cmul_pos (cert_db_233_3) 14560821035861453630 (Int.natCast_nonneg 14560821035861453630))).add (cert_cmul_neg (cert_db_233_4) 36331942060429053370 (Int.natCast_nonneg 36331942060429053370))).add (cert_cmul_neg (cert_db_233_5) 26935925818019601302 (Int.natCast_nonneg 26935925818019601302))).add (cert_cmul_pos (cert_db_233_6) 3169559405261372632 (Int.natCast_nonneg 3169559405261372632))).add (cert_cmul_neg (cert_db_233_7) 7384545411436143178 (Int.natCast_nonneg 7384545411436143178))).add (cert_cmul_pos (cert_db_233_8) 14325939268575417990 (Int.natCast_nonneg 14325939268575417990))).add (cert_cmul_pos (cert_db_233_9) 24449835834904359286 (Int.natCast_nonneg 24449835834904359286))).add (cert_cmul_pos (cert_db_233_10) 13576893769933768334 (Int.natCast_nonneg 13576893769933768334))).add (cert_cmul_neg (cert_db_233_11) 3183050342035875608 (Int.natCast_nonneg 3183050342035875608))).add (cert_cmul_neg (cert_db_233_12) 5102828260449473080 (Int.natCast_nonneg 5102828260449473080))).add (cert_cmul_pos (cert_db_233_13) 18919259993042377092 (Int.natCast_nonneg 18919259993042377092))).add (cert_cmul_neg (cert_db_233_14) 22754316517387634606 (Int.natCast_nonneg 22754316517387634606))).add (cert_cmul_neg (cert_db_233_15) 6136104237283427400 (Int.natCast_nonneg 6136104237283427400))).add (cert_cmul_pos (cert_db_233_16) 3355703152912277160 (Int.natCast_nonneg 3355703152912277160))).add (cert_cmul_pos (cert_db_233_17) 7854435567901183464 (Int.natCast_nonneg 7854435567901183464))).add (cert_cmul_neg (cert_db_233_18) 3483128439365841588 (Int.natCast_nonneg 3483128439365841588))).add (cert_cmul_pos (cert_db_233_19) 9300258235438047024 (Int.natCast_nonneg 9300258235438047024))).add (cert_cmul_pos (cert_db_233_20) 8381737873391787744 (Int.natCast_nonneg 8381737873391787744))).add (cert_cmul_neg (cert_db_233_21) 7628657406873243468 (Int.natCast_nonneg 7628657406873243468))).add (cert_cmul_neg (cert_db_233_22) 1540134841873291100 (Int.natCast_nonneg 1540134841873291100))).add (cert_cmul_neg (cert_db_233_23) 54059059964706405598 (Int.natCast_nonneg 54059059964706405598))).add (cert_cmul_neg (cert_db_233_24) 29768889032200038544 (Int.natCast_nonneg 29768889032200038544))).add (cert_cmul_pos (cert_db_233_25) 7314678537887878836 (Int.natCast_nonneg 7314678537887878836))).add (cert_cmul_neg (cert_db_233_26) 8253170334164820778 (Int.natCast_nonneg 8253170334164820778))).add (cert_cmul_pos (cert_db_233_27) 47224446072697463840 (Int.natCast_nonneg 47224446072697463840))).add (cert_cmul_pos (cert_db_233_28) 20342412915770745770 (Int.natCast_nonneg 20342412915770745770))).add (cert_cmul_pos (cert_db_233_29) 21029002467966183798 (Int.natCast_nonneg 21029002467966183798))).add (cert_cmul_neg (cert_db_233_30) 7806709913312047648 (Int.natCast_nonneg 7806709913312047648))).add (cert_cmul_pos (cert_db_233_31) 7639555899969950204 (Int.natCast_nonneg 7639555899969950204))).add (cert_cmul_pos (cert_db_233_32) 17552200993966935480 (Int.natCast_nonneg 17552200993966935480))).add (cert_cmul_neg (cert_db_233_33) 35162521147960100310 (Int.natCast_nonneg 35162521147960100310))).add (cert_cmul_pos (cert_db_233_34) 924285760799499840 (Int.natCast_nonneg 924285760799499840))).add (cert_cmul_pos (cert_db_233_35) 2019311282657063304 (Int.natCast_nonneg 2019311282657063304))).add (cert_cmul_neg (cert_db_233_36) 2591180263216672344 (Int.natCast_nonneg 2591180263216672344))).add (cert_cmul_pos (cert_db_233_37) 3024093332552271840 (Int.natCast_nonneg 3024093332552271840))).add (cert_cmul_pos (cert_db_233_38) 54133662188956560 (Int.natCast_nonneg 54133662188956560))).add (cert_cmul_neg (cert_db_233_39) 5057573043785486028 (Int.natCast_nonneg 5057573043785486028))).add (cert_cmul_pos (cert_db_233_40) 3912306191304748356 (Int.natCast_nonneg 3912306191304748356))).add (cert_cmul_pos (cert_db_233_41) 12469848815514803202 (Int.natCast_nonneg 12469848815514803202))).add (cert_cmul_pos (cert_db_233_42) 16615813260411639738 (Int.natCast_nonneg 16615813260411639738))).add (cert_cmul_pos (cert_db_233_43) 21647960443123556508 (Int.natCast_nonneg 21647960443123556508))).add (cert_cmul_pos (cert_db_233_44) 8013707211569453232 (Int.natCast_nonneg 8013707211569453232))).add (cert_cmul_neg (cert_db_233_45) 7321006670854966266 (Int.natCast_nonneg 7321006670854966266))).add (cert_cmul_neg (cert_db_233_46) 27203076069781761132 (Int.natCast_nonneg 27203076069781761132))).add (cert_cmul_pos (cert_db_233_47) 2036275994448530316 (Int.natCast_nonneg 2036275994448530316))).add (cert_cmul_pos (cert_db_233_48) 15374793164962563108 (Int.natCast_nonneg 15374793164962563108))).add (cert_cmul_neg (cert_db_233_49) 4717015228292431344 (Int.natCast_nonneg 4717015228292431344))).add (cert_cmul_neg (cert_db_233_50) 4047672661621395156 (Int.natCast_nonneg 4047672661621395156))).add (cert_cmul_neg (cert_db_233_51) 11987059920969302148 (Int.natCast_nonneg 11987059920969302148))).add (cert_cmul_pos (cert_db_233_52) 6105756256404134568 (Int.natCast_nonneg 6105756256404134568))).add (cert_cmul_neg (cert_db_233_53) 33743194080035187300 (Int.natCast_nonneg 33743194080035187300))).add (cert_cmul_pos (cert_db_233_54) 26879441736154211064 (Int.natCast_nonneg 26879441736154211064))).add (cert_cmul_neg (cert_db_233_55) 9991206026078217276 (Int.natCast_nonneg 9991206026078217276))).add (cert_cmul_neg (cert_db_233_56) 10690891989105101592 (Int.natCast_nonneg 10690891989105101592))).add (cert_cmul_pos (cert_db_233_57) 9886441737708715956 (Int.natCast_nonneg 9886441737708715956))).add (cert_cmul_neg (cert_db_233_58) 11889296279925029112 (Int.natCast_nonneg 11889296279925029112)))
  have hDG : Cert BBx0_233 390 (Szpiro.Cartier.theta G233) deG_233 dmG_233 := by
    rw [G233]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((cert_cmul_pos (cert_db_233_0) 140273063968455 (Int.natCast_nonneg 140273063968455))).add (cert_cmul_pos (cert_db_233_1) 1256944437636178185 (Int.natCast_nonneg 1256944437636178185))).add (cert_cmul_neg (cert_db_233_2) 9111562196011022610 (Int.natCast_nonneg 9111562196011022610))).add (cert_cmul_pos (cert_db_233_3) 5382038690322238226 (Int.natCast_nonneg 5382038690322238226))).add (cert_cmul_pos (cert_db_233_4) 29841564233512175225 (Int.natCast_nonneg 29841564233512175225))).add (cert_cmul_neg (cert_db_233_5) 21325479495012762587 (Int.natCast_nonneg 21325479495012762587))).add (cert_cmul_neg (cert_db_233_6) 21346845508994727713 (Int.natCast_nonneg 21346845508994727713))).add (cert_cmul_neg (cert_db_233_7) 27596755357798910074 (Int.natCast_nonneg 27596755357798910074))).add (cert_cmul_neg (cert_db_233_8) 4009145259262263741 (Int.natCast_nonneg 4009145259262263741))).add (cert_cmul_neg (cert_db_233_9) 726679524638117834 (Int.natCast_nonneg 726679524638117834))).add (cert_cmul_pos (cert_db_233_10) 20962314228555766856 (Int.natCast_nonneg 20962314228555766856))).add (cert_cmul_neg (cert_db_233_11) 7115085172002684641 (Int.natCast_nonneg 7115085172002684641))).add (cert_cmul_pos (cert_db_233_12) 24515741701972847666 (Int.natCast_nonneg 24515741701972847666))).add (cert_cmul_pos (cert_db_233_13) 15833014305593050662 (Int.natCast_nonneg 15833014305593050662))).add (cert_cmul_neg (cert_db_233_14) 624414606661736393 (Int.natCast_nonneg 624414606661736393))).add (cert_cmul_pos (cert_db_233_15) 5173908711435455904 (Int.natCast_nonneg 5173908711435455904))).add (cert_cmul_neg (cert_db_233_16) 2432071291198578408 (Int.natCast_nonneg 2432071291198578408))).add (cert_cmul_pos (cert_db_233_17) 1056250229238270000 (Int.natCast_nonneg 1056250229238270000))).add (cert_cmul_pos (cert_db_233_18) 2833313523803739432 (Int.natCast_nonneg 2833313523803739432))).add (cert_cmul_neg (cert_db_233_19) 3958329736040368464 (Int.natCast_nonneg 3958329736040368464))).add (cert_cmul_pos (cert_db_233_20) 1859959976221446336 (Int.natCast_nonneg 1859959976221446336))).add (cert_cmul_pos (cert_db_233_21) 2518228320213990096 (Int.natCast_nonneg 2518228320213990096))).add (cert_cmul_neg (cert_db_233_22) 12932456202659052308 (Int.natCast_nonneg 12932456202659052308))).add (cert_cmul_pos (cert_db_233_23) 8528641588469660483 (Int.natCast_nonneg 8528641588469660483))).add (cert_cmul_pos (cert_db_233_24) 78511649936976403607 (Int.natCast_nonneg 78511649936976403607))).add (cert_cmul_neg (cert_db_233_25) 16343901905925444078 (Int.natCast_nonneg 16343901905925444078))).add (cert_cmul_pos (cert_db_233_26) 10537967985434139476 (Int.natCast_nonneg 10537967985434139476))).add (cert_cmul_neg (cert_db_233_27) 60511358612494645789 (Int.natCast_nonneg 60511358612494645789))).add (cert_cmul_neg (cert_db_233_28) 2120060254552608250 (Int.natCast_nonneg 2120060254552608250))).add (cert_cmul_neg (cert_db_233_29) 28660920785747871735 (Int.natCast_nonneg 28660920785747871735))).add (cert_cmul_pos (cert_db_233_30) 6614298997337819033 (Int.natCast_nonneg 6614298997337819033))).add (cert_cmul_pos (cert_db_233_31) 3513521353435595942 (Int.natCast_nonneg 3513521353435595942))).add (cert_cmul_pos (cert_db_233_32) 20062884455992916610 (Int.natCast_nonneg 20062884455992916610))).add (cert_cmul_pos (cert_db_233_33) 4036130551721162895 (Int.natCast_nonneg 4036130551721162895))).add (cert_cmul_pos (cert_db_233_34) 36134073457980984 (Int.natCast_nonneg 36134073457980984))).add (cert_cmul_pos (cert_db_233_35) 3847013934629753016 (Int.natCast_nonneg 3847013934629753016))).add (cert_cmul_neg (cert_db_233_36) 5499918803899246320 (Int.natCast_nonneg 5499918803899246320))).add (cert_cmul_neg (cert_db_233_37) 1002159989124278688 (Int.natCast_nonneg 1002159989124278688))).add (cert_cmul_pos (cert_db_233_38) 427188292795486800 (Int.natCast_nonneg 427188292795486800))).add (cert_cmul_neg (cert_db_233_39) 6323336263515145608 (Int.natCast_nonneg 6323336263515145608))).add (cert_cmul_pos (cert_db_233_40) 5370514545128973696 (Int.natCast_nonneg 5370514545128973696))).add (cert_cmul_pos (cert_db_233_41) 3580383172853842968 (Int.natCast_nonneg 3580383172853842968))).add (cert_cmul_pos (cert_db_233_42) 82144404537157022298 (Int.natCast_nonneg 82144404537157022298))).add (cert_cmul_neg (cert_db_233_43) 15844955465629842105 (Int.natCast_nonneg 15844955465629842105))).add (cert_cmul_pos (cert_db_233_44) 23918286600002179974 (Int.natCast_nonneg 23918286600002179974))).add (cert_cmul_neg (cert_db_233_45) 42807100403468590110 (Int.natCast_nonneg 42807100403468590110))).add (cert_cmul_neg (cert_db_233_46) 5351281456031686194 (Int.natCast_nonneg 5351281456031686194))).add (cert_cmul_neg (cert_db_233_47) 49955609232713142279 (Int.natCast_nonneg 49955609232713142279))).add (cert_cmul_neg (cert_db_233_48) 9465005170781405568 (Int.natCast_nonneg 9465005170781405568))).add (cert_cmul_pos (cert_db_233_49) 8958555435181734936 (Int.natCast_nonneg 8958555435181734936))).add (cert_cmul_neg (cert_db_233_50) 10244702725462292976 (Int.natCast_nonneg 10244702725462292976))).add (cert_cmul_pos (cert_db_233_51) 4358553554203734672 (Int.natCast_nonneg 4358553554203734672))).add (cert_cmul_pos (cert_db_233_52) 421795680407351424 (Int.natCast_nonneg 421795680407351424))).add (cert_cmul_neg (cert_db_233_53) 9477417347941556520 (Int.natCast_nonneg 9477417347941556520))).add (cert_cmul_neg (cert_db_233_54) 9090618835975467408 (Int.natCast_nonneg 9090618835975467408))).add (cert_cmul_pos (cert_db_233_55) 1493014089318895656 (Int.natCast_nonneg 1493014089318895656))).add (cert_cmul_pos (cert_db_233_56) 2864150394615096264 (Int.natCast_nonneg 2864150394615096264))).add (cert_cmul_pos (cert_db_233_57) 614301992802104832 (Int.natCast_nonneg 614301992802104832))).add (cert_cmul_pos (cert_db_233_58) 2804361800214922632 (Int.natCast_nonneg 2804361800214922632)))
  have hH : Cert BBx0_233 390 h233 eH_233 mH_233 :=
    cert_mod_eq ((cert_mul_modP hF hDG).sub (cert_mul_modP hG hDF))
  have hP : Cert BBx0_233 390 phi233 ePhi_233 mPhi_233 :=
    cert_mod_eq ((((((((((((((cert_cmul_pos (cert_thX0_233 (k := 0) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_233 (k := 1) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_233 (k := 2) (by decide)) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_thX0_233 (k := 3) (by decide)) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_thX0_233 (k := 4) (by decide)) 6 (Int.natCast_nonneg 6))).add (cert_cmul_pos (cert_thX0_233 (k := 5) (by decide)) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_thX0_233 (k := 6) (by decide)) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_thX0_233 (k := 7) (by decide)) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_thX0_233 (k := 8) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_233 (k := 9) (by decide)) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_thX0_233 (k := 10) (by decide)) 3 (Int.natCast_nonneg 3))).add (cert_cmul_neg (cert_thX0_233 (k := 11) (by decide)) 3 (Int.natCast_nonneg 3))).add (cert_cmul_pos (cert_thX0_233 (k := 12) (by decide)) 1 (Int.natCast_nonneg 1)))
  have hG2 : Cert BBx0_233 390 (G233 * G233) eG2_233 mG2_233 := cert_mul_modP hG hG
  have hF2 : Cert BBx0_233 390 (F233 * F233) eF2_233 mF2_233 := cert_mul_modP hF hF
  have h1 := (cert_cmul_pos (cert_mul_modP hG2 hG) 4 (Int.natCast_nonneg 4))
  have h2 := (cert_cmul_pos (cert_mul_modP hG2 hF) 13 (Int.natCast_nonneg 13))
  have h3 := (cert_cmul_pos (cert_mul_modP hG hF2) 16 (Int.natCast_nonneg 16))
  have h4 := (cert_cmul_pos (cert_mul_modP hF2 hF) 52 (Int.natCast_nonneg 52))
  have hI : Cert BBx0_233 390 inner233 eI_233 mI_233 := by
    have h := cert_mod_eq (((h1.add h2).add h3).add h4)
    have heq : C 4 * (G233 * G233 * G233) + C 13 * (G233 * G233 * F233) +
        C 16 * (G233 * (F233 * F233)) + C 52 * (F233 * F233 * F233) = inner233 := by
      rw [inner233]; simp only [map_ofNat]; ring
    rwa [heq] at h
  have hS : C 4 * (h233 * h233) - (phi233 * phi233) * (F233 * inner233) =
      4 * h233 ^ 2 - phi233 ^ 2 * (F233 * inner233) := by simp only [map_ofNat]; ring
  rw [← hS]
  exact ((cert_cmul_pos (cert_mul_modP hH hH) 4 (Int.natCast_nonneg 4))).sub (cert_mul_modP (cert_mul_modP hP hP) (cert_mul_modP hF hI))

theorem coeffs233 : ∀ n ≤ 390,
    coeff n (4 * h233 ^ 2) = coeff n (phi233 ^ 2 * (F233 * inner233)) := by
  intro n hn
  have h := cert_S233.coeff_eq_zero eS_233_mod mS_233_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(233)` and Sturm's bound -/

noncomputable section Forms

def bMF_233_0 : ModularForm (Γ 233) 4 := e4Form 233
def bMF_233_1 : ModularForm (Γ 233) 4 := e4NForm 233
def bMF_233_2 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_0.thetaForm)
def bMF_233_3 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_1.thetaForm)
def bMF_233_4 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_2.thetaForm)
def bMF_233_5 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_3.thetaForm)
def bMF_233_6 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_4.thetaForm)
def bMF_233_7 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_5.thetaForm)
def bMF_233_8 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_6.thetaForm)
def bMF_233_9 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_7.thetaForm)
def bMF_233_10 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_8.thetaForm)
def bMF_233_11 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_9.thetaForm)
def bMF_233_12 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_10.thetaForm)
def bMF_233_13 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_11.thetaForm)
def bMF_233_14 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_12.thetaForm)
def bMF_233_15 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_13.thetaForm)
def bMF_233_16 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_14.thetaForm)
def bMF_233_17 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_15.thetaForm)
def bMF_233_18 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_16.thetaForm)
def bMF_233_19 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_17.thetaForm)
def bMF_233_20 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_18.thetaForm)
def bMF_233_21 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_0.thetaForm.mul g233_19.thetaForm)
def bMF_233_22 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_1.thetaForm)
def bMF_233_23 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_2.thetaForm)
def bMF_233_24 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_3.thetaForm)
def bMF_233_25 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_4.thetaForm)
def bMF_233_26 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_5.thetaForm)
def bMF_233_27 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_6.thetaForm)
def bMF_233_28 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_7.thetaForm)
def bMF_233_29 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_8.thetaForm)
def bMF_233_30 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_9.thetaForm)
def bMF_233_31 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_10.thetaForm)
def bMF_233_32 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_11.thetaForm)
def bMF_233_33 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_12.thetaForm)
def bMF_233_34 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_13.thetaForm)
def bMF_233_35 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_14.thetaForm)
def bMF_233_36 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_15.thetaForm)
def bMF_233_37 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_16.thetaForm)
def bMF_233_38 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_17.thetaForm)
def bMF_233_39 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_18.thetaForm)
def bMF_233_40 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_1.thetaForm.mul g233_19.thetaForm)
def bMF_233_41 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_2.thetaForm)
def bMF_233_42 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_3.thetaForm)
def bMF_233_43 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_4.thetaForm)
def bMF_233_44 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_5.thetaForm)
def bMF_233_45 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_6.thetaForm)
def bMF_233_46 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_7.thetaForm)
def bMF_233_47 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_8.thetaForm)
def bMF_233_48 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_13.thetaForm)
def bMF_233_49 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_14.thetaForm)
def bMF_233_50 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_15.thetaForm)
def bMF_233_51 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_16.thetaForm)
def bMF_233_52 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_17.thetaForm)
def bMF_233_53 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_18.thetaForm)
def bMF_233_54 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_2.thetaForm.mul g233_19.thetaForm)
def bMF_233_55 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_3.thetaForm.mul g233_13.thetaForm)
def bMF_233_56 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_3.thetaForm.mul g233_14.thetaForm)
def bMF_233_57 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_3.thetaForm.mul g233_15.thetaForm)
def bMF_233_58 : ModularForm (Γ 233) 4 := ModularForm.mcast (by norm_num) (g233_3.thetaForm.mul g233_16.thetaForm)

theorem map_bZ_233_0 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_0 = qExpansion 1 bMF_233_0 := map_e4Z 233
theorem map_bZ_233_1 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_1 = qExpansion 1 bMF_233_1 := map_e4NZ 233
theorem map_bZ_233_2 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_2 = qExpansion 1 bMF_233_2 := by
  simp only [bZ_233_2, map_mul, map_thetaZ, bMF_233_2, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_3 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_3 = qExpansion 1 bMF_233_3 := by
  simp only [bZ_233_3, map_mul, map_thetaZ, bMF_233_3, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_4 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_4 = qExpansion 1 bMF_233_4 := by
  simp only [bZ_233_4, map_mul, map_thetaZ, bMF_233_4, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_5 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_5 = qExpansion 1 bMF_233_5 := by
  simp only [bZ_233_5, map_mul, map_thetaZ, bMF_233_5, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_6 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_6 = qExpansion 1 bMF_233_6 := by
  simp only [bZ_233_6, map_mul, map_thetaZ, bMF_233_6, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_7 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_7 = qExpansion 1 bMF_233_7 := by
  simp only [bZ_233_7, map_mul, map_thetaZ, bMF_233_7, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_8 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_8 = qExpansion 1 bMF_233_8 := by
  simp only [bZ_233_8, map_mul, map_thetaZ, bMF_233_8, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_9 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_9 = qExpansion 1 bMF_233_9 := by
  simp only [bZ_233_9, map_mul, map_thetaZ, bMF_233_9, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_10 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_10 = qExpansion 1 bMF_233_10 := by
  simp only [bZ_233_10, map_mul, map_thetaZ, bMF_233_10, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_11 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_11 = qExpansion 1 bMF_233_11 := by
  simp only [bZ_233_11, map_mul, map_thetaZ, bMF_233_11, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_12 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_12 = qExpansion 1 bMF_233_12 := by
  simp only [bZ_233_12, map_mul, map_thetaZ, bMF_233_12, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_13 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_13 = qExpansion 1 bMF_233_13 := by
  simp only [bZ_233_13, map_mul, map_thetaZ, bMF_233_13, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_14 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_14 = qExpansion 1 bMF_233_14 := by
  simp only [bZ_233_14, map_mul, map_thetaZ, bMF_233_14, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_15 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_15 = qExpansion 1 bMF_233_15 := by
  simp only [bZ_233_15, map_mul, map_thetaZ, bMF_233_15, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_16 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_16 = qExpansion 1 bMF_233_16 := by
  simp only [bZ_233_16, map_mul, map_thetaZ, bMF_233_16, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_17 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_17 = qExpansion 1 bMF_233_17 := by
  simp only [bZ_233_17, map_mul, map_thetaZ, bMF_233_17, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_18 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_18 = qExpansion 1 bMF_233_18 := by
  simp only [bZ_233_18, map_mul, map_thetaZ, bMF_233_18, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_19 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_19 = qExpansion 1 bMF_233_19 := by
  simp only [bZ_233_19, map_mul, map_thetaZ, bMF_233_19, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_20 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_20 = qExpansion 1 bMF_233_20 := by
  simp only [bZ_233_20, map_mul, map_thetaZ, bMF_233_20, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_21 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_21 = qExpansion 1 bMF_233_21 := by
  simp only [bZ_233_21, map_mul, map_thetaZ, bMF_233_21, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_22 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_22 = qExpansion 1 bMF_233_22 := by
  simp only [bZ_233_22, map_mul, map_thetaZ, bMF_233_22, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_23 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_23 = qExpansion 1 bMF_233_23 := by
  simp only [bZ_233_23, map_mul, map_thetaZ, bMF_233_23, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_24 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_24 = qExpansion 1 bMF_233_24 := by
  simp only [bZ_233_24, map_mul, map_thetaZ, bMF_233_24, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_25 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_25 = qExpansion 1 bMF_233_25 := by
  simp only [bZ_233_25, map_mul, map_thetaZ, bMF_233_25, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_26 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_26 = qExpansion 1 bMF_233_26 := by
  simp only [bZ_233_26, map_mul, map_thetaZ, bMF_233_26, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_27 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_27 = qExpansion 1 bMF_233_27 := by
  simp only [bZ_233_27, map_mul, map_thetaZ, bMF_233_27, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_28 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_28 = qExpansion 1 bMF_233_28 := by
  simp only [bZ_233_28, map_mul, map_thetaZ, bMF_233_28, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_29 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_29 = qExpansion 1 bMF_233_29 := by
  simp only [bZ_233_29, map_mul, map_thetaZ, bMF_233_29, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_30 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_30 = qExpansion 1 bMF_233_30 := by
  simp only [bZ_233_30, map_mul, map_thetaZ, bMF_233_30, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_31 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_31 = qExpansion 1 bMF_233_31 := by
  simp only [bZ_233_31, map_mul, map_thetaZ, bMF_233_31, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_32 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_32 = qExpansion 1 bMF_233_32 := by
  simp only [bZ_233_32, map_mul, map_thetaZ, bMF_233_32, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_33 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_33 = qExpansion 1 bMF_233_33 := by
  simp only [bZ_233_33, map_mul, map_thetaZ, bMF_233_33, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_34 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_34 = qExpansion 1 bMF_233_34 := by
  simp only [bZ_233_34, map_mul, map_thetaZ, bMF_233_34, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_35 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_35 = qExpansion 1 bMF_233_35 := by
  simp only [bZ_233_35, map_mul, map_thetaZ, bMF_233_35, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_36 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_36 = qExpansion 1 bMF_233_36 := by
  simp only [bZ_233_36, map_mul, map_thetaZ, bMF_233_36, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_37 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_37 = qExpansion 1 bMF_233_37 := by
  simp only [bZ_233_37, map_mul, map_thetaZ, bMF_233_37, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_38 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_38 = qExpansion 1 bMF_233_38 := by
  simp only [bZ_233_38, map_mul, map_thetaZ, bMF_233_38, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_39 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_39 = qExpansion 1 bMF_233_39 := by
  simp only [bZ_233_39, map_mul, map_thetaZ, bMF_233_39, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_40 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_40 = qExpansion 1 bMF_233_40 := by
  simp only [bZ_233_40, map_mul, map_thetaZ, bMF_233_40, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_41 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_41 = qExpansion 1 bMF_233_41 := by
  simp only [bZ_233_41, map_mul, map_thetaZ, bMF_233_41, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_42 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_42 = qExpansion 1 bMF_233_42 := by
  simp only [bZ_233_42, map_mul, map_thetaZ, bMF_233_42, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_43 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_43 = qExpansion 1 bMF_233_43 := by
  simp only [bZ_233_43, map_mul, map_thetaZ, bMF_233_43, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_44 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_44 = qExpansion 1 bMF_233_44 := by
  simp only [bZ_233_44, map_mul, map_thetaZ, bMF_233_44, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_45 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_45 = qExpansion 1 bMF_233_45 := by
  simp only [bZ_233_45, map_mul, map_thetaZ, bMF_233_45, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_46 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_46 = qExpansion 1 bMF_233_46 := by
  simp only [bZ_233_46, map_mul, map_thetaZ, bMF_233_46, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_47 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_47 = qExpansion 1 bMF_233_47 := by
  simp only [bZ_233_47, map_mul, map_thetaZ, bMF_233_47, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_48 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_48 = qExpansion 1 bMF_233_48 := by
  simp only [bZ_233_48, map_mul, map_thetaZ, bMF_233_48, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_49 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_49 = qExpansion 1 bMF_233_49 := by
  simp only [bZ_233_49, map_mul, map_thetaZ, bMF_233_49, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_50 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_50 = qExpansion 1 bMF_233_50 := by
  simp only [bZ_233_50, map_mul, map_thetaZ, bMF_233_50, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_51 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_51 = qExpansion 1 bMF_233_51 := by
  simp only [bZ_233_51, map_mul, map_thetaZ, bMF_233_51, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_52 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_52 = qExpansion 1 bMF_233_52 := by
  simp only [bZ_233_52, map_mul, map_thetaZ, bMF_233_52, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_53 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_53 = qExpansion 1 bMF_233_53 := by
  simp only [bZ_233_53, map_mul, map_thetaZ, bMF_233_53, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_54 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_54 = qExpansion 1 bMF_233_54 := by
  simp only [bZ_233_54, map_mul, map_thetaZ, bMF_233_54, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_55 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_55 = qExpansion 1 bMF_233_55 := by
  simp only [bZ_233_55, map_mul, map_thetaZ, bMF_233_55, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_56 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_56 = qExpansion 1 bMF_233_56 := by
  simp only [bZ_233_56, map_mul, map_thetaZ, bMF_233_56, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_57 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_57 = qExpansion 1 bMF_233_57 := by
  simp only [bZ_233_57, map_mul, map_thetaZ, bMF_233_57, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_233_58 : PowerSeries.map (Int.castRingHom ℂ) bZ_233_58 = qExpansion 1 bMF_233_58 := by
  simp only [bZ_233_58, map_mul, map_thetaZ, bMF_233_58, ModularForm.qExpansion_mcast, qExpansion_mul']

def F233MF : ModularForm (Γ 233) 4 := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((86304725571531 : ℂ) • bMF_233_0) + (6641809533417380349 : ℂ) • bMF_233_1) + (10167350247738245520 : ℂ) • bMF_233_2) + (14560821035861453630 : ℂ) • bMF_233_3) + ((-36331942060429053370) : ℂ) • bMF_233_4) + ((-26935925818019601302) : ℂ) • bMF_233_5) + (3169559405261372632 : ℂ) • bMF_233_6) + ((-7384545411436143178) : ℂ) • bMF_233_7) + (14325939268575417990 : ℂ) • bMF_233_8) + (24449835834904359286 : ℂ) • bMF_233_9) + (13576893769933768334 : ℂ) • bMF_233_10) + ((-3183050342035875608) : ℂ) • bMF_233_11) + ((-5102828260449473080) : ℂ) • bMF_233_12) + (18919259993042377092 : ℂ) • bMF_233_13) + ((-22754316517387634606) : ℂ) • bMF_233_14) + ((-6136104237283427400) : ℂ) • bMF_233_15) + (3355703152912277160 : ℂ) • bMF_233_16) + (7854435567901183464 : ℂ) • bMF_233_17) + ((-3483128439365841588) : ℂ) • bMF_233_18) + (9300258235438047024 : ℂ) • bMF_233_19) + (8381737873391787744 : ℂ) • bMF_233_20) + ((-7628657406873243468) : ℂ) • bMF_233_21) + ((-1540134841873291100) : ℂ) • bMF_233_22) + ((-54059059964706405598) : ℂ) • bMF_233_23) + ((-29768889032200038544) : ℂ) • bMF_233_24) + (7314678537887878836 : ℂ) • bMF_233_25) + ((-8253170334164820778) : ℂ) • bMF_233_26) + (47224446072697463840 : ℂ) • bMF_233_27) + (20342412915770745770 : ℂ) • bMF_233_28) + (21029002467966183798 : ℂ) • bMF_233_29) + ((-7806709913312047648) : ℂ) • bMF_233_30) + (7639555899969950204 : ℂ) • bMF_233_31) + (17552200993966935480 : ℂ) • bMF_233_32) + ((-35162521147960100310) : ℂ) • bMF_233_33) + (924285760799499840 : ℂ) • bMF_233_34) + (2019311282657063304 : ℂ) • bMF_233_35) + ((-2591180263216672344) : ℂ) • bMF_233_36) + (3024093332552271840 : ℂ) • bMF_233_37) + (54133662188956560 : ℂ) • bMF_233_38) + ((-5057573043785486028) : ℂ) • bMF_233_39) + (3912306191304748356 : ℂ) • bMF_233_40) + (12469848815514803202 : ℂ) • bMF_233_41) + (16615813260411639738 : ℂ) • bMF_233_42) + (21647960443123556508 : ℂ) • bMF_233_43) + (8013707211569453232 : ℂ) • bMF_233_44) + ((-7321006670854966266) : ℂ) • bMF_233_45) + ((-27203076069781761132) : ℂ) • bMF_233_46) + (2036275994448530316 : ℂ) • bMF_233_47) + (15374793164962563108 : ℂ) • bMF_233_48) + ((-4717015228292431344) : ℂ) • bMF_233_49) + ((-4047672661621395156) : ℂ) • bMF_233_50) + ((-11987059920969302148) : ℂ) • bMF_233_51) + (6105756256404134568 : ℂ) • bMF_233_52) + ((-33743194080035187300) : ℂ) • bMF_233_53) + (26879441736154211064 : ℂ) • bMF_233_54) + ((-9991206026078217276) : ℂ) • bMF_233_55) + ((-10690891989105101592) : ℂ) • bMF_233_56) + (9886441737708715956 : ℂ) • bMF_233_57) + ((-11889296279925029112) : ℂ) • bMF_233_58
def G233MF : ModularForm (Γ 233) 4 := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((140273063968455 : ℂ) • bMF_233_0) + (1256944437636178185 : ℂ) • bMF_233_1) + ((-9111562196011022610) : ℂ) • bMF_233_2) + (5382038690322238226 : ℂ) • bMF_233_3) + (29841564233512175225 : ℂ) • bMF_233_4) + ((-21325479495012762587) : ℂ) • bMF_233_5) + ((-21346845508994727713) : ℂ) • bMF_233_6) + ((-27596755357798910074) : ℂ) • bMF_233_7) + ((-4009145259262263741) : ℂ) • bMF_233_8) + ((-726679524638117834) : ℂ) • bMF_233_9) + (20962314228555766856 : ℂ) • bMF_233_10) + ((-7115085172002684641) : ℂ) • bMF_233_11) + (24515741701972847666 : ℂ) • bMF_233_12) + (15833014305593050662 : ℂ) • bMF_233_13) + ((-624414606661736393) : ℂ) • bMF_233_14) + (5173908711435455904 : ℂ) • bMF_233_15) + ((-2432071291198578408) : ℂ) • bMF_233_16) + (1056250229238270000 : ℂ) • bMF_233_17) + (2833313523803739432 : ℂ) • bMF_233_18) + ((-3958329736040368464) : ℂ) • bMF_233_19) + (1859959976221446336 : ℂ) • bMF_233_20) + (2518228320213990096 : ℂ) • bMF_233_21) + ((-12932456202659052308) : ℂ) • bMF_233_22) + (8528641588469660483 : ℂ) • bMF_233_23) + (78511649936976403607 : ℂ) • bMF_233_24) + ((-16343901905925444078) : ℂ) • bMF_233_25) + (10537967985434139476 : ℂ) • bMF_233_26) + ((-60511358612494645789) : ℂ) • bMF_233_27) + ((-2120060254552608250) : ℂ) • bMF_233_28) + ((-28660920785747871735) : ℂ) • bMF_233_29) + (6614298997337819033 : ℂ) • bMF_233_30) + (3513521353435595942 : ℂ) • bMF_233_31) + (20062884455992916610 : ℂ) • bMF_233_32) + (4036130551721162895 : ℂ) • bMF_233_33) + (36134073457980984 : ℂ) • bMF_233_34) + (3847013934629753016 : ℂ) • bMF_233_35) + ((-5499918803899246320) : ℂ) • bMF_233_36) + ((-1002159989124278688) : ℂ) • bMF_233_37) + (427188292795486800 : ℂ) • bMF_233_38) + ((-6323336263515145608) : ℂ) • bMF_233_39) + (5370514545128973696 : ℂ) • bMF_233_40) + (3580383172853842968 : ℂ) • bMF_233_41) + (82144404537157022298 : ℂ) • bMF_233_42) + ((-15844955465629842105) : ℂ) • bMF_233_43) + (23918286600002179974 : ℂ) • bMF_233_44) + ((-42807100403468590110) : ℂ) • bMF_233_45) + ((-5351281456031686194) : ℂ) • bMF_233_46) + ((-49955609232713142279) : ℂ) • bMF_233_47) + ((-9465005170781405568) : ℂ) • bMF_233_48) + (8958555435181734936 : ℂ) • bMF_233_49) + ((-10244702725462292976) : ℂ) • bMF_233_50) + (4358553554203734672 : ℂ) • bMF_233_51) + (421795680407351424 : ℂ) • bMF_233_52) + ((-9477417347941556520) : ℂ) • bMF_233_53) + ((-9090618835975467408) : ℂ) • bMF_233_54) + (1493014089318895656 : ℂ) • bMF_233_55) + (2864150394615096264 : ℂ) • bMF_233_56) + (614301992802104832 : ℂ) • bMF_233_57) + (2804361800214922632 : ℂ) • bMF_233_58
def phi233MF : ModularForm (Γ 233) 2 := (((((((((((((1 : ℂ) • g233_0.thetaForm) + (1 : ℂ) • g233_1.thetaForm) + ((-2) : ℂ) • g233_2.thetaForm) + (2 : ℂ) • g233_3.thetaForm) + ((-6) : ℂ) • g233_4.thetaForm) + (2 : ℂ) • g233_5.thetaForm) + (2 : ℂ) • g233_6.thetaForm) + (2 : ℂ) • g233_7.thetaForm) + ((-1) : ℂ) • g233_8.thetaForm) + ((-2) : ℂ) • g233_9.thetaForm) + (3 : ℂ) • g233_10.thetaForm) + ((-3) : ℂ) • g233_11.thetaForm) + (1 : ℂ) • g233_12.thetaForm

theorem coe_phi233MF (τ : ℍ) : phi233MF τ = 2 * cusp233 τ := by
  change ((1 : ℂ) * g233_0.thetaForm τ + (1 : ℂ) * g233_1.thetaForm τ + ((-2) : ℂ) * g233_2.thetaForm τ + (2 : ℂ) * g233_3.thetaForm τ + ((-6) : ℂ) * g233_4.thetaForm τ + (2 : ℂ) * g233_5.thetaForm τ + (2 : ℂ) * g233_6.thetaForm τ + (2 : ℂ) * g233_7.thetaForm τ + ((-1) : ℂ) * g233_8.thetaForm τ + ((-2) : ℂ) * g233_9.thetaForm τ + (3 : ℂ) * g233_10.thetaForm τ + ((-3) : ℂ) * g233_11.thetaForm τ + (1 : ℂ) * g233_12.thetaForm τ) =
    2 * (((1 / 2 : ℂ) * (g233_0.thetaForm τ - g233_12.thetaForm τ)) + ((1 / 2 : ℂ) * (g233_1.thetaForm τ - g233_12.thetaForm τ)) + ((-2) : ℂ) * ((1 / 2 : ℂ) * (g233_2.thetaForm τ - g233_12.thetaForm τ)) + (2 : ℂ) * ((1 / 2 : ℂ) * (g233_3.thetaForm τ - g233_12.thetaForm τ)) + ((-6) : ℂ) * ((1 / 2 : ℂ) * (g233_4.thetaForm τ - g233_12.thetaForm τ)) + (2 : ℂ) * ((1 / 2 : ℂ) * (g233_5.thetaForm τ - g233_12.thetaForm τ)) + (2 : ℂ) * ((1 / 2 : ℂ) * (g233_6.thetaForm τ - g233_12.thetaForm τ)) + (2 : ℂ) * ((1 / 2 : ℂ) * (g233_7.thetaForm τ - g233_12.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g233_8.thetaForm τ - g233_12.thetaForm τ)) + ((-2) : ℂ) * ((1 / 2 : ℂ) * (g233_9.thetaForm τ - g233_12.thetaForm τ)) + (3 : ℂ) * ((1 / 2 : ℂ) * (g233_10.thetaForm τ - g233_12.thetaForm τ)) + ((-3) : ℂ) * ((1 / 2 : ℂ) * (g233_11.thetaForm τ - g233_12.thetaForm τ)))
  ring

theorem map_F233 : PowerSeries.map (Int.castRingHom ℂ) F233 = qExpansion 1 F233MF := by
  rw [F233, qExpansion_eq_qExpansionAt F233MF, F233MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_233_0, map_bZ_233_1, map_bZ_233_2, map_bZ_233_3, map_bZ_233_4, map_bZ_233_5, map_bZ_233_6, map_bZ_233_7, map_bZ_233_8, map_bZ_233_9, map_bZ_233_10, map_bZ_233_11, map_bZ_233_12, map_bZ_233_13, map_bZ_233_14, map_bZ_233_15, map_bZ_233_16, map_bZ_233_17, map_bZ_233_18, map_bZ_233_19, map_bZ_233_20, map_bZ_233_21, map_bZ_233_22, map_bZ_233_23, map_bZ_233_24, map_bZ_233_25, map_bZ_233_26, map_bZ_233_27, map_bZ_233_28, map_bZ_233_29, map_bZ_233_30, map_bZ_233_31, map_bZ_233_32, map_bZ_233_33, map_bZ_233_34, map_bZ_233_35, map_bZ_233_36, map_bZ_233_37, map_bZ_233_38, map_bZ_233_39, map_bZ_233_40, map_bZ_233_41, map_bZ_233_42, map_bZ_233_43, map_bZ_233_44, map_bZ_233_45, map_bZ_233_46, map_bZ_233_47, map_bZ_233_48, map_bZ_233_49, map_bZ_233_50, map_bZ_233_51, map_bZ_233_52, map_bZ_233_53, map_bZ_233_54, map_bZ_233_55, map_bZ_233_56, map_bZ_233_57, map_bZ_233_58]
  simp

theorem map_G233 : PowerSeries.map (Int.castRingHom ℂ) G233 = qExpansion 1 G233MF := by
  rw [G233, qExpansion_eq_qExpansionAt G233MF, G233MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_233_0, map_bZ_233_1, map_bZ_233_2, map_bZ_233_3, map_bZ_233_4, map_bZ_233_5, map_bZ_233_6, map_bZ_233_7, map_bZ_233_8, map_bZ_233_9, map_bZ_233_10, map_bZ_233_11, map_bZ_233_12, map_bZ_233_13, map_bZ_233_14, map_bZ_233_15, map_bZ_233_16, map_bZ_233_17, map_bZ_233_18, map_bZ_233_19, map_bZ_233_20, map_bZ_233_21, map_bZ_233_22, map_bZ_233_23, map_bZ_233_24, map_bZ_233_25, map_bZ_233_26, map_bZ_233_27, map_bZ_233_28, map_bZ_233_29, map_bZ_233_30, map_bZ_233_31, map_bZ_233_32, map_bZ_233_33, map_bZ_233_34, map_bZ_233_35, map_bZ_233_36, map_bZ_233_37, map_bZ_233_38, map_bZ_233_39, map_bZ_233_40, map_bZ_233_41, map_bZ_233_42, map_bZ_233_43, map_bZ_233_44, map_bZ_233_45, map_bZ_233_46, map_bZ_233_47, map_bZ_233_48, map_bZ_233_49, map_bZ_233_50, map_bZ_233_51, map_bZ_233_52, map_bZ_233_53, map_bZ_233_54, map_bZ_233_55, map_bZ_233_56, map_bZ_233_57, map_bZ_233_58]
  simp

theorem map_phi233 : PowerSeries.map (Int.castRingHom ℂ) phi233 = qExpansion 1 phi233MF := by
  rw [phi233, qExpansion_eq_qExpansionAt phi233MF, phi233MF]
  simp only [map_add, map_mul, map_C, map_smul, map_thetaZ, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

def h233MF : ModularForm (Γ 233) 10 :=
  ModularForm.mcast (by norm_num) (F233MF.mul (Derivative.serreDerivativeMF 4 G233MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G233MF.mul (Derivative.serreDerivativeMF 4 F233MF Γ_le))

open Derivative in
theorem coe_h233MF : ⇑h233MF = ⇑F233MF * D ⇑G233MF - ⇑G233MF * D ⇑F233MF := by
  funext τ
  simp only [h233MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F233MF τ * serreDerivative 4 G233MF τ - G233MF τ * serreDerivative 4 F233MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h233MF : qExpansion 1 h233MF =
    qExpansion 1 F233MF * TauTrack.theta (qExpansion 1 G233MF) -
      qExpansion 1 G233MF * TauTrack.theta (qExpansion 1 F233MF) := by
  have hf := isQNice F233MF
  have hg := isQNice G233MF
  rw [coe_h233MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h233 : PowerSeries.map (Int.castRingHom ℂ) h233 = qExpansion 1 h233MF := by
  rw [h233, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F233, map_G233, qExpansion_h233MF, cartier_theta_eq, cartier_theta_eq]

def i233MF : ModularForm (Γ 233) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G233MF.mul (G233MF.mul G233MF)) +
    (13 : ℂ) • ModularForm.mcast (by norm_num) ((G233MF.mul G233MF).mul F233MF) +
    (16 : ℂ) • ModularForm.mcast (by norm_num) (G233MF.mul (F233MF.mul F233MF)) +
    (52 : ℂ) • ModularForm.mcast (by norm_num) (F233MF.mul (F233MF.mul F233MF))

def lhs20_233 : ModularForm (Γ 233) 20 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (h233MF.mul h233MF)

def rhs20_233 : ModularForm (Γ 233) 20 :=
  ModularForm.mcast (by norm_num) ((phi233MF.mul phi233MF).mul (F233MF.mul i233MF))

theorem qExpansion_lhs20_233 :
    qExpansion 1 lhs20_233 = PowerSeries.map (Int.castRingHom ℂ) (4 * h233 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20_233, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h233, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i233MF :
    qExpansion 1 i233MF = PowerSeries.map (Int.castRingHom ℂ) inner233 := by
  rw [qExpansion_eq_qExpansionAt, i233MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner233, map_mul, map_add, map_pow, map_ofNat, map_F233, map_G233]
  ring

theorem qExpansion_rhs20_233 :
    qExpansion 1 rhs20_233 = PowerSeries.map (Int.castRingHom ℂ) (phi233 ^ 2 * (F233 * inner233)) := by
  rw [rhs20_233, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i233MF, map_mul, map_mul, map_pow, map_phi233, map_F233]
  ring

/-- **The weight-20 Weierstrass identity in `M_20(Γ₀(233))`** (Sturm bound 390). -/
theorem sturm20_233 : lhs20_233 = rhs20_233 := by
  have hw : (Γ 233).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 233
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_233] at hi
  have hiM : i ≤ 390 := by simpa using hi
  rw [hw, qExpansion_lhs20_233, qExpansion_rhs20_233, coeff_map, coeff_map, coeffs233 i hiM]

/-- **The weight-20 Weierstrass identity in `ℤ⟦q⟧`.** -/
theorem rel233 :
    4 * (F233 * Szpiro.Cartier.theta G233 - G233 * Szpiro.Cartier.theta F233) ^ 2 =
      phi233 ^ 2 * (F233 * (4 * G233 ^ 3 + C 13 * G233 ^ 2 * F233 +
        C 16 * G233 * F233 ^ 2 + C 52 * F233 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (4 * h233 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi233 ^ 2 * (F233 * inner233))
  rw [← qExpansion_lhs20_233, ← qExpansion_rhs20_233, sturm20_233]

end Forms

/-! ## Low coefficients -/

private theorem coeff_mul_two (A B : ℤ⟦X⟧) :
    coeff 2 (A * B) = coeff 0 A * coeff 2 B + coeff 1 A * coeff 1 B + coeff 2 A * coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j B)]
  simp [Finset.sum_range_succ]

private theorem coeff_mul_one (A B : ℤ⟦X⟧) :
    coeff 1 (A * B) = coeff 0 A * coeff 1 B + coeff 1 A * coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j B)]
  simp [Finset.sum_range_succ]

private theorem coeff_mul_zero (A B : ℤ⟦X⟧) :
    coeff 0 (A * B) = coeff 0 A * coeff 0 B := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private theorem coeff_bZ_233_0_0 : coeff 0 bZ_233_0 = 1 := by
  rw [bZ_233_0, agreeZ_e4_233 0 (by norm_num)]; decide
private theorem coeff_bZ_233_0_1 : coeff 1 bZ_233_0 = 240 := by
  rw [bZ_233_0, agreeZ_e4_233 1 (by norm_num)]; decide
private theorem coeff_bZ_233_0_2 : coeff 2 bZ_233_0 = 2160 := by
  rw [bZ_233_0, agreeZ_e4_233 2 (by norm_num)]; decide
private theorem coeff_bZ_233_1_0 : coeff 0 bZ_233_1 = 1 := by
  rw [bZ_233_1, agreeZ_e4N_233 0 (by norm_num)]; decide
private theorem coeff_bZ_233_1_1 : coeff 1 bZ_233_1 = 0 := by
  rw [bZ_233_1, agreeZ_e4N_233 1 (by norm_num)]; decide
private theorem coeff_bZ_233_1_2 : coeff 2 bZ_233_1 = 0 := by
  rw [bZ_233_1, agreeZ_e4N_233 2 (by norm_num)]; decide
private theorem coeff_bZ_233_2_0 : coeff 0 bZ_233_2 = 1 := by
  rw [bZ_233_2, coeff_mul_zero, agree233_0 0 (by norm_num)]; decide
private theorem coeff_bZ_233_2_1 : coeff 1 bZ_233_2 = 0 := by
  rw [bZ_233_2, coeff_mul_one, agree233_0 0 (by norm_num), agree233_0 1 (by norm_num)]; decide
private theorem coeff_bZ_233_2_2 : coeff 2 bZ_233_2 = 12 := by
  rw [bZ_233_2, coeff_mul_two, agree233_0 0 (by norm_num), agree233_0 1 (by norm_num), agree233_0 2 (by norm_num)]; decide
private theorem coeff_bZ_233_3_0 : coeff 0 bZ_233_3 = 1 := by
  rw [bZ_233_3, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_1 0 (by norm_num)]; decide
private theorem coeff_bZ_233_3_1 : coeff 1 bZ_233_3 = 2 := by
  rw [bZ_233_3, coeff_mul_one, agree233_0 0 (by norm_num), agree233_1 0 (by norm_num), agree233_0 1 (by norm_num), agree233_1 1 (by norm_num)]; decide
private theorem coeff_bZ_233_3_2 : coeff 2 bZ_233_3 = 6 := by
  rw [bZ_233_3, coeff_mul_two, agree233_0 0 (by norm_num), agree233_1 0 (by norm_num), agree233_0 1 (by norm_num), agree233_1 1 (by norm_num), agree233_0 2 (by norm_num), agree233_1 2 (by norm_num)]; decide
private theorem coeff_bZ_233_4_0 : coeff 0 bZ_233_4 = 1 := by
  rw [bZ_233_4, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_2 0 (by norm_num)]; decide
private theorem coeff_bZ_233_4_1 : coeff 1 bZ_233_4 = 0 := by
  rw [bZ_233_4, coeff_mul_one, agree233_0 0 (by norm_num), agree233_2 0 (by norm_num), agree233_0 1 (by norm_num), agree233_2 1 (by norm_num)]; decide
private theorem coeff_bZ_233_4_2 : coeff 2 bZ_233_4 = 8 := by
  rw [bZ_233_4, coeff_mul_two, agree233_0 0 (by norm_num), agree233_2 0 (by norm_num), agree233_0 1 (by norm_num), agree233_2 1 (by norm_num), agree233_0 2 (by norm_num), agree233_2 2 (by norm_num)]; decide
private theorem coeff_bZ_233_5_0 : coeff 0 bZ_233_5 = 1 := by
  rw [bZ_233_5, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_3 0 (by norm_num)]; decide
private theorem coeff_bZ_233_5_1 : coeff 1 bZ_233_5 = 0 := by
  rw [bZ_233_5, coeff_mul_one, agree233_0 0 (by norm_num), agree233_3 0 (by norm_num), agree233_0 1 (by norm_num), agree233_3 1 (by norm_num)]; decide
private theorem coeff_bZ_233_5_2 : coeff 2 bZ_233_5 = 6 := by
  rw [bZ_233_5, coeff_mul_two, agree233_0 0 (by norm_num), agree233_3 0 (by norm_num), agree233_0 1 (by norm_num), agree233_3 1 (by norm_num), agree233_0 2 (by norm_num), agree233_3 2 (by norm_num)]; decide
private theorem coeff_bZ_233_6_0 : coeff 0 bZ_233_6 = 1 := by
  rw [bZ_233_6, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_4 0 (by norm_num)]; decide
private theorem coeff_bZ_233_6_1 : coeff 1 bZ_233_6 = 0 := by
  rw [bZ_233_6, coeff_mul_one, agree233_0 0 (by norm_num), agree233_4 0 (by norm_num), agree233_0 1 (by norm_num), agree233_4 1 (by norm_num)]; decide
private theorem coeff_bZ_233_6_2 : coeff 2 bZ_233_6 = 6 := by
  rw [bZ_233_6, coeff_mul_two, agree233_0 0 (by norm_num), agree233_4 0 (by norm_num), agree233_0 1 (by norm_num), agree233_4 1 (by norm_num), agree233_0 2 (by norm_num), agree233_4 2 (by norm_num)]; decide
private theorem coeff_bZ_233_7_0 : coeff 0 bZ_233_7 = 1 := by
  rw [bZ_233_7, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_5 0 (by norm_num)]; decide
private theorem coeff_bZ_233_7_1 : coeff 1 bZ_233_7 = 0 := by
  rw [bZ_233_7, coeff_mul_one, agree233_0 0 (by norm_num), agree233_5 0 (by norm_num), agree233_0 1 (by norm_num), agree233_5 1 (by norm_num)]; decide
private theorem coeff_bZ_233_7_2 : coeff 2 bZ_233_7 = 6 := by
  rw [bZ_233_7, coeff_mul_two, agree233_0 0 (by norm_num), agree233_5 0 (by norm_num), agree233_0 1 (by norm_num), agree233_5 1 (by norm_num), agree233_0 2 (by norm_num), agree233_5 2 (by norm_num)]; decide
private theorem coeff_bZ_233_8_0 : coeff 0 bZ_233_8 = 1 := by
  rw [bZ_233_8, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_6 0 (by norm_num)]; decide
private theorem coeff_bZ_233_8_1 : coeff 1 bZ_233_8 = 0 := by
  rw [bZ_233_8, coeff_mul_one, agree233_0 0 (by norm_num), agree233_6 0 (by norm_num), agree233_0 1 (by norm_num), agree233_6 1 (by norm_num)]; decide
private theorem coeff_bZ_233_8_2 : coeff 2 bZ_233_8 = 6 := by
  rw [bZ_233_8, coeff_mul_two, agree233_0 0 (by norm_num), agree233_6 0 (by norm_num), agree233_0 1 (by norm_num), agree233_6 1 (by norm_num), agree233_0 2 (by norm_num), agree233_6 2 (by norm_num)]; decide
private theorem coeff_bZ_233_9_0 : coeff 0 bZ_233_9 = 1 := by
  rw [bZ_233_9, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_7 0 (by norm_num)]; decide
private theorem coeff_bZ_233_9_1 : coeff 1 bZ_233_9 = 0 := by
  rw [bZ_233_9, coeff_mul_one, agree233_0 0 (by norm_num), agree233_7 0 (by norm_num), agree233_0 1 (by norm_num), agree233_7 1 (by norm_num)]; decide
private theorem coeff_bZ_233_9_2 : coeff 2 bZ_233_9 = 6 := by
  rw [bZ_233_9, coeff_mul_two, agree233_0 0 (by norm_num), agree233_7 0 (by norm_num), agree233_0 1 (by norm_num), agree233_7 1 (by norm_num), agree233_0 2 (by norm_num), agree233_7 2 (by norm_num)]; decide
private theorem coeff_bZ_233_10_0 : coeff 0 bZ_233_10 = 1 := by
  rw [bZ_233_10, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_8 0 (by norm_num)]; decide
private theorem coeff_bZ_233_10_1 : coeff 1 bZ_233_10 = 0 := by
  rw [bZ_233_10, coeff_mul_one, agree233_0 0 (by norm_num), agree233_8 0 (by norm_num), agree233_0 1 (by norm_num), agree233_8 1 (by norm_num)]; decide
private theorem coeff_bZ_233_10_2 : coeff 2 bZ_233_10 = 6 := by
  rw [bZ_233_10, coeff_mul_two, agree233_0 0 (by norm_num), agree233_8 0 (by norm_num), agree233_0 1 (by norm_num), agree233_8 1 (by norm_num), agree233_0 2 (by norm_num), agree233_8 2 (by norm_num)]; decide
private theorem coeff_bZ_233_11_0 : coeff 0 bZ_233_11 = 1 := by
  rw [bZ_233_11, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_9 0 (by norm_num)]; decide
private theorem coeff_bZ_233_11_1 : coeff 1 bZ_233_11 = 0 := by
  rw [bZ_233_11, coeff_mul_one, agree233_0 0 (by norm_num), agree233_9 0 (by norm_num), agree233_0 1 (by norm_num), agree233_9 1 (by norm_num)]; decide
private theorem coeff_bZ_233_11_2 : coeff 2 bZ_233_11 = 6 := by
  rw [bZ_233_11, coeff_mul_two, agree233_0 0 (by norm_num), agree233_9 0 (by norm_num), agree233_0 1 (by norm_num), agree233_9 1 (by norm_num), agree233_0 2 (by norm_num), agree233_9 2 (by norm_num)]; decide
private theorem coeff_bZ_233_12_0 : coeff 0 bZ_233_12 = 1 := by
  rw [bZ_233_12, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_10 0 (by norm_num)]; decide
private theorem coeff_bZ_233_12_1 : coeff 1 bZ_233_12 = 0 := by
  rw [bZ_233_12, coeff_mul_one, agree233_0 0 (by norm_num), agree233_10 0 (by norm_num), agree233_0 1 (by norm_num), agree233_10 1 (by norm_num)]; decide
private theorem coeff_bZ_233_12_2 : coeff 2 bZ_233_12 = 6 := by
  rw [bZ_233_12, coeff_mul_two, agree233_0 0 (by norm_num), agree233_10 0 (by norm_num), agree233_0 1 (by norm_num), agree233_10 1 (by norm_num), agree233_0 2 (by norm_num), agree233_10 2 (by norm_num)]; decide
private theorem coeff_bZ_233_13_0 : coeff 0 bZ_233_13 = 1 := by
  rw [bZ_233_13, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_11 0 (by norm_num)]; decide
private theorem coeff_bZ_233_13_1 : coeff 1 bZ_233_13 = 0 := by
  rw [bZ_233_13, coeff_mul_one, agree233_0 0 (by norm_num), agree233_11 0 (by norm_num), agree233_0 1 (by norm_num), agree233_11 1 (by norm_num)]; decide
private theorem coeff_bZ_233_13_2 : coeff 2 bZ_233_13 = 6 := by
  rw [bZ_233_13, coeff_mul_two, agree233_0 0 (by norm_num), agree233_11 0 (by norm_num), agree233_0 1 (by norm_num), agree233_11 1 (by norm_num), agree233_0 2 (by norm_num), agree233_11 2 (by norm_num)]; decide
private theorem coeff_bZ_233_14_0 : coeff 0 bZ_233_14 = 1 := by
  rw [bZ_233_14, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_12 0 (by norm_num)]; decide
private theorem coeff_bZ_233_14_1 : coeff 1 bZ_233_14 = 0 := by
  rw [bZ_233_14, coeff_mul_one, agree233_0 0 (by norm_num), agree233_12 0 (by norm_num), agree233_0 1 (by norm_num), agree233_12 1 (by norm_num)]; decide
private theorem coeff_bZ_233_14_2 : coeff 2 bZ_233_14 = 6 := by
  rw [bZ_233_14, coeff_mul_two, agree233_0 0 (by norm_num), agree233_12 0 (by norm_num), agree233_0 1 (by norm_num), agree233_12 1 (by norm_num), agree233_0 2 (by norm_num), agree233_12 2 (by norm_num)]; decide
private theorem coeff_bZ_233_15_0 : coeff 0 bZ_233_15 = 1 := by
  rw [bZ_233_15, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_13 0 (by norm_num)]; decide
private theorem coeff_bZ_233_15_1 : coeff 1 bZ_233_15 = 2 := by
  rw [bZ_233_15, coeff_mul_one, agree233_0 0 (by norm_num), agree233_13 0 (by norm_num), agree233_0 1 (by norm_num), agree233_13 1 (by norm_num)]; decide
private theorem coeff_bZ_233_15_2 : coeff 2 bZ_233_15 = 6 := by
  rw [bZ_233_15, coeff_mul_two, agree233_0 0 (by norm_num), agree233_13 0 (by norm_num), agree233_0 1 (by norm_num), agree233_13 1 (by norm_num), agree233_0 2 (by norm_num), agree233_13 2 (by norm_num)]; decide
private theorem coeff_bZ_233_16_0 : coeff 0 bZ_233_16 = 1 := by
  rw [bZ_233_16, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_14 0 (by norm_num)]; decide
private theorem coeff_bZ_233_16_1 : coeff 1 bZ_233_16 = 0 := by
  rw [bZ_233_16, coeff_mul_one, agree233_0 0 (by norm_num), agree233_14 0 (by norm_num), agree233_0 1 (by norm_num), agree233_14 1 (by norm_num)]; decide
private theorem coeff_bZ_233_16_2 : coeff 2 bZ_233_16 = 8 := by
  rw [bZ_233_16, coeff_mul_two, agree233_0 0 (by norm_num), agree233_14 0 (by norm_num), agree233_0 1 (by norm_num), agree233_14 1 (by norm_num), agree233_0 2 (by norm_num), agree233_14 2 (by norm_num)]; decide
private theorem coeff_bZ_233_17_0 : coeff 0 bZ_233_17 = 1 := by
  rw [bZ_233_17, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_15 0 (by norm_num)]; decide
private theorem coeff_bZ_233_17_1 : coeff 1 bZ_233_17 = 0 := by
  rw [bZ_233_17, coeff_mul_one, agree233_0 0 (by norm_num), agree233_15 0 (by norm_num), agree233_0 1 (by norm_num), agree233_15 1 (by norm_num)]; decide
private theorem coeff_bZ_233_17_2 : coeff 2 bZ_233_17 = 8 := by
  rw [bZ_233_17, coeff_mul_two, agree233_0 0 (by norm_num), agree233_15 0 (by norm_num), agree233_0 1 (by norm_num), agree233_15 1 (by norm_num), agree233_0 2 (by norm_num), agree233_15 2 (by norm_num)]; decide
private theorem coeff_bZ_233_18_0 : coeff 0 bZ_233_18 = 1 := by
  rw [bZ_233_18, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_16 0 (by norm_num)]; decide
private theorem coeff_bZ_233_18_1 : coeff 1 bZ_233_18 = 0 := by
  rw [bZ_233_18, coeff_mul_one, agree233_0 0 (by norm_num), agree233_16 0 (by norm_num), agree233_0 1 (by norm_num), agree233_16 1 (by norm_num)]; decide
private theorem coeff_bZ_233_18_2 : coeff 2 bZ_233_18 = 6 := by
  rw [bZ_233_18, coeff_mul_two, agree233_0 0 (by norm_num), agree233_16 0 (by norm_num), agree233_0 1 (by norm_num), agree233_16 1 (by norm_num), agree233_0 2 (by norm_num), agree233_16 2 (by norm_num)]; decide
private theorem coeff_bZ_233_19_0 : coeff 0 bZ_233_19 = 1 := by
  rw [bZ_233_19, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_17 0 (by norm_num)]; decide
private theorem coeff_bZ_233_19_1 : coeff 1 bZ_233_19 = 0 := by
  rw [bZ_233_19, coeff_mul_one, agree233_0 0 (by norm_num), agree233_17 0 (by norm_num), agree233_0 1 (by norm_num), agree233_17 1 (by norm_num)]; decide
private theorem coeff_bZ_233_19_2 : coeff 2 bZ_233_19 = 6 := by
  rw [bZ_233_19, coeff_mul_two, agree233_0 0 (by norm_num), agree233_17 0 (by norm_num), agree233_0 1 (by norm_num), agree233_17 1 (by norm_num), agree233_0 2 (by norm_num), agree233_17 2 (by norm_num)]; decide
private theorem coeff_bZ_233_20_0 : coeff 0 bZ_233_20 = 1 := by
  rw [bZ_233_20, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_18 0 (by norm_num)]; decide
private theorem coeff_bZ_233_20_1 : coeff 1 bZ_233_20 = 0 := by
  rw [bZ_233_20, coeff_mul_one, agree233_0 0 (by norm_num), agree233_18 0 (by norm_num), agree233_0 1 (by norm_num), agree233_18 1 (by norm_num)]; decide
private theorem coeff_bZ_233_20_2 : coeff 2 bZ_233_20 = 6 := by
  rw [bZ_233_20, coeff_mul_two, agree233_0 0 (by norm_num), agree233_18 0 (by norm_num), agree233_0 1 (by norm_num), agree233_18 1 (by norm_num), agree233_0 2 (by norm_num), agree233_18 2 (by norm_num)]; decide
private theorem coeff_bZ_233_21_0 : coeff 0 bZ_233_21 = 1 := by
  rw [bZ_233_21, coeff_mul_zero, agree233_0 0 (by norm_num), agree233_19 0 (by norm_num)]; decide
private theorem coeff_bZ_233_21_1 : coeff 1 bZ_233_21 = 0 := by
  rw [bZ_233_21, coeff_mul_one, agree233_0 0 (by norm_num), agree233_19 0 (by norm_num), agree233_0 1 (by norm_num), agree233_19 1 (by norm_num)]; decide
private theorem coeff_bZ_233_21_2 : coeff 2 bZ_233_21 = 6 := by
  rw [bZ_233_21, coeff_mul_two, agree233_0 0 (by norm_num), agree233_19 0 (by norm_num), agree233_0 1 (by norm_num), agree233_19 1 (by norm_num), agree233_0 2 (by norm_num), agree233_19 2 (by norm_num)]; decide
private theorem coeff_bZ_233_22_0 : coeff 0 bZ_233_22 = 1 := by
  rw [bZ_233_22, coeff_mul_zero, agree233_1 0 (by norm_num)]; decide
private theorem coeff_bZ_233_22_1 : coeff 1 bZ_233_22 = 4 := by
  rw [bZ_233_22, coeff_mul_one, agree233_1 0 (by norm_num), agree233_1 1 (by norm_num)]; decide
private theorem coeff_bZ_233_22_2 : coeff 2 bZ_233_22 = 4 := by
  rw [bZ_233_22, coeff_mul_two, agree233_1 0 (by norm_num), agree233_1 1 (by norm_num), agree233_1 2 (by norm_num)]; decide
private theorem coeff_bZ_233_23_0 : coeff 0 bZ_233_23 = 1 := by
  rw [bZ_233_23, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_2 0 (by norm_num)]; decide
private theorem coeff_bZ_233_23_1 : coeff 1 bZ_233_23 = 2 := by
  rw [bZ_233_23, coeff_mul_one, agree233_1 0 (by norm_num), agree233_2 0 (by norm_num), agree233_1 1 (by norm_num), agree233_2 1 (by norm_num)]; decide
private theorem coeff_bZ_233_23_2 : coeff 2 bZ_233_23 = 2 := by
  rw [bZ_233_23, coeff_mul_two, agree233_1 0 (by norm_num), agree233_2 0 (by norm_num), agree233_1 1 (by norm_num), agree233_2 1 (by norm_num), agree233_1 2 (by norm_num), agree233_2 2 (by norm_num)]; decide
private theorem coeff_bZ_233_24_0 : coeff 0 bZ_233_24 = 1 := by
  rw [bZ_233_24, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_3 0 (by norm_num)]; decide
private theorem coeff_bZ_233_24_1 : coeff 1 bZ_233_24 = 2 := by
  rw [bZ_233_24, coeff_mul_one, agree233_1 0 (by norm_num), agree233_3 0 (by norm_num), agree233_1 1 (by norm_num), agree233_3 1 (by norm_num)]; decide
private theorem coeff_bZ_233_24_2 : coeff 2 bZ_233_24 = 0 := by
  rw [bZ_233_24, coeff_mul_two, agree233_1 0 (by norm_num), agree233_3 0 (by norm_num), agree233_1 1 (by norm_num), agree233_3 1 (by norm_num), agree233_1 2 (by norm_num), agree233_3 2 (by norm_num)]; decide
private theorem coeff_bZ_233_25_0 : coeff 0 bZ_233_25 = 1 := by
  rw [bZ_233_25, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_4 0 (by norm_num)]; decide
private theorem coeff_bZ_233_25_1 : coeff 1 bZ_233_25 = 2 := by
  rw [bZ_233_25, coeff_mul_one, agree233_1 0 (by norm_num), agree233_4 0 (by norm_num), agree233_1 1 (by norm_num), agree233_4 1 (by norm_num)]; decide
private theorem coeff_bZ_233_25_2 : coeff 2 bZ_233_25 = 0 := by
  rw [bZ_233_25, coeff_mul_two, agree233_1 0 (by norm_num), agree233_4 0 (by norm_num), agree233_1 1 (by norm_num), agree233_4 1 (by norm_num), agree233_1 2 (by norm_num), agree233_4 2 (by norm_num)]; decide
private theorem coeff_bZ_233_26_0 : coeff 0 bZ_233_26 = 1 := by
  rw [bZ_233_26, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_5 0 (by norm_num)]; decide
private theorem coeff_bZ_233_26_1 : coeff 1 bZ_233_26 = 2 := by
  rw [bZ_233_26, coeff_mul_one, agree233_1 0 (by norm_num), agree233_5 0 (by norm_num), agree233_1 1 (by norm_num), agree233_5 1 (by norm_num)]; decide
private theorem coeff_bZ_233_26_2 : coeff 2 bZ_233_26 = 0 := by
  rw [bZ_233_26, coeff_mul_two, agree233_1 0 (by norm_num), agree233_5 0 (by norm_num), agree233_1 1 (by norm_num), agree233_5 1 (by norm_num), agree233_1 2 (by norm_num), agree233_5 2 (by norm_num)]; decide
private theorem coeff_bZ_233_27_0 : coeff 0 bZ_233_27 = 1 := by
  rw [bZ_233_27, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_6 0 (by norm_num)]; decide
private theorem coeff_bZ_233_27_1 : coeff 1 bZ_233_27 = 2 := by
  rw [bZ_233_27, coeff_mul_one, agree233_1 0 (by norm_num), agree233_6 0 (by norm_num), agree233_1 1 (by norm_num), agree233_6 1 (by norm_num)]; decide
private theorem coeff_bZ_233_27_2 : coeff 2 bZ_233_27 = 0 := by
  rw [bZ_233_27, coeff_mul_two, agree233_1 0 (by norm_num), agree233_6 0 (by norm_num), agree233_1 1 (by norm_num), agree233_6 1 (by norm_num), agree233_1 2 (by norm_num), agree233_6 2 (by norm_num)]; decide
private theorem coeff_bZ_233_28_0 : coeff 0 bZ_233_28 = 1 := by
  rw [bZ_233_28, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_7 0 (by norm_num)]; decide
private theorem coeff_bZ_233_28_1 : coeff 1 bZ_233_28 = 2 := by
  rw [bZ_233_28, coeff_mul_one, agree233_1 0 (by norm_num), agree233_7 0 (by norm_num), agree233_1 1 (by norm_num), agree233_7 1 (by norm_num)]; decide
private theorem coeff_bZ_233_28_2 : coeff 2 bZ_233_28 = 0 := by
  rw [bZ_233_28, coeff_mul_two, agree233_1 0 (by norm_num), agree233_7 0 (by norm_num), agree233_1 1 (by norm_num), agree233_7 1 (by norm_num), agree233_1 2 (by norm_num), agree233_7 2 (by norm_num)]; decide
private theorem coeff_bZ_233_29_0 : coeff 0 bZ_233_29 = 1 := by
  rw [bZ_233_29, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_8 0 (by norm_num)]; decide
private theorem coeff_bZ_233_29_1 : coeff 1 bZ_233_29 = 2 := by
  rw [bZ_233_29, coeff_mul_one, agree233_1 0 (by norm_num), agree233_8 0 (by norm_num), agree233_1 1 (by norm_num), agree233_8 1 (by norm_num)]; decide
private theorem coeff_bZ_233_29_2 : coeff 2 bZ_233_29 = 0 := by
  rw [bZ_233_29, coeff_mul_two, agree233_1 0 (by norm_num), agree233_8 0 (by norm_num), agree233_1 1 (by norm_num), agree233_8 1 (by norm_num), agree233_1 2 (by norm_num), agree233_8 2 (by norm_num)]; decide
private theorem coeff_bZ_233_30_0 : coeff 0 bZ_233_30 = 1 := by
  rw [bZ_233_30, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_9 0 (by norm_num)]; decide
private theorem coeff_bZ_233_30_1 : coeff 1 bZ_233_30 = 2 := by
  rw [bZ_233_30, coeff_mul_one, agree233_1 0 (by norm_num), agree233_9 0 (by norm_num), agree233_1 1 (by norm_num), agree233_9 1 (by norm_num)]; decide
private theorem coeff_bZ_233_30_2 : coeff 2 bZ_233_30 = 0 := by
  rw [bZ_233_30, coeff_mul_two, agree233_1 0 (by norm_num), agree233_9 0 (by norm_num), agree233_1 1 (by norm_num), agree233_9 1 (by norm_num), agree233_1 2 (by norm_num), agree233_9 2 (by norm_num)]; decide
private theorem coeff_bZ_233_31_0 : coeff 0 bZ_233_31 = 1 := by
  rw [bZ_233_31, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_10 0 (by norm_num)]; decide
private theorem coeff_bZ_233_31_1 : coeff 1 bZ_233_31 = 2 := by
  rw [bZ_233_31, coeff_mul_one, agree233_1 0 (by norm_num), agree233_10 0 (by norm_num), agree233_1 1 (by norm_num), agree233_10 1 (by norm_num)]; decide
private theorem coeff_bZ_233_31_2 : coeff 2 bZ_233_31 = 0 := by
  rw [bZ_233_31, coeff_mul_two, agree233_1 0 (by norm_num), agree233_10 0 (by norm_num), agree233_1 1 (by norm_num), agree233_10 1 (by norm_num), agree233_1 2 (by norm_num), agree233_10 2 (by norm_num)]; decide
private theorem coeff_bZ_233_32_0 : coeff 0 bZ_233_32 = 1 := by
  rw [bZ_233_32, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_11 0 (by norm_num)]; decide
private theorem coeff_bZ_233_32_1 : coeff 1 bZ_233_32 = 2 := by
  rw [bZ_233_32, coeff_mul_one, agree233_1 0 (by norm_num), agree233_11 0 (by norm_num), agree233_1 1 (by norm_num), agree233_11 1 (by norm_num)]; decide
private theorem coeff_bZ_233_32_2 : coeff 2 bZ_233_32 = 0 := by
  rw [bZ_233_32, coeff_mul_two, agree233_1 0 (by norm_num), agree233_11 0 (by norm_num), agree233_1 1 (by norm_num), agree233_11 1 (by norm_num), agree233_1 2 (by norm_num), agree233_11 2 (by norm_num)]; decide
private theorem coeff_bZ_233_33_0 : coeff 0 bZ_233_33 = 1 := by
  rw [bZ_233_33, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_12 0 (by norm_num)]; decide
private theorem coeff_bZ_233_33_1 : coeff 1 bZ_233_33 = 2 := by
  rw [bZ_233_33, coeff_mul_one, agree233_1 0 (by norm_num), agree233_12 0 (by norm_num), agree233_1 1 (by norm_num), agree233_12 1 (by norm_num)]; decide
private theorem coeff_bZ_233_33_2 : coeff 2 bZ_233_33 = 0 := by
  rw [bZ_233_33, coeff_mul_two, agree233_1 0 (by norm_num), agree233_12 0 (by norm_num), agree233_1 1 (by norm_num), agree233_12 1 (by norm_num), agree233_1 2 (by norm_num), agree233_12 2 (by norm_num)]; decide
private theorem coeff_bZ_233_34_0 : coeff 0 bZ_233_34 = 1 := by
  rw [bZ_233_34, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_13 0 (by norm_num)]; decide
private theorem coeff_bZ_233_34_1 : coeff 1 bZ_233_34 = 4 := by
  rw [bZ_233_34, coeff_mul_one, agree233_1 0 (by norm_num), agree233_13 0 (by norm_num), agree233_1 1 (by norm_num), agree233_13 1 (by norm_num)]; decide
private theorem coeff_bZ_233_34_2 : coeff 2 bZ_233_34 = 4 := by
  rw [bZ_233_34, coeff_mul_two, agree233_1 0 (by norm_num), agree233_13 0 (by norm_num), agree233_1 1 (by norm_num), agree233_13 1 (by norm_num), agree233_1 2 (by norm_num), agree233_13 2 (by norm_num)]; decide
private theorem coeff_bZ_233_35_0 : coeff 0 bZ_233_35 = 1 := by
  rw [bZ_233_35, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_14 0 (by norm_num)]; decide
private theorem coeff_bZ_233_35_1 : coeff 1 bZ_233_35 = 2 := by
  rw [bZ_233_35, coeff_mul_one, agree233_1 0 (by norm_num), agree233_14 0 (by norm_num), agree233_1 1 (by norm_num), agree233_14 1 (by norm_num)]; decide
private theorem coeff_bZ_233_35_2 : coeff 2 bZ_233_35 = 2 := by
  rw [bZ_233_35, coeff_mul_two, agree233_1 0 (by norm_num), agree233_14 0 (by norm_num), agree233_1 1 (by norm_num), agree233_14 1 (by norm_num), agree233_1 2 (by norm_num), agree233_14 2 (by norm_num)]; decide
private theorem coeff_bZ_233_36_0 : coeff 0 bZ_233_36 = 1 := by
  rw [bZ_233_36, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_15 0 (by norm_num)]; decide
private theorem coeff_bZ_233_36_1 : coeff 1 bZ_233_36 = 2 := by
  rw [bZ_233_36, coeff_mul_one, agree233_1 0 (by norm_num), agree233_15 0 (by norm_num), agree233_1 1 (by norm_num), agree233_15 1 (by norm_num)]; decide
private theorem coeff_bZ_233_36_2 : coeff 2 bZ_233_36 = 2 := by
  rw [bZ_233_36, coeff_mul_two, agree233_1 0 (by norm_num), agree233_15 0 (by norm_num), agree233_1 1 (by norm_num), agree233_15 1 (by norm_num), agree233_1 2 (by norm_num), agree233_15 2 (by norm_num)]; decide
private theorem coeff_bZ_233_37_0 : coeff 0 bZ_233_37 = 1 := by
  rw [bZ_233_37, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_16 0 (by norm_num)]; decide
private theorem coeff_bZ_233_37_1 : coeff 1 bZ_233_37 = 2 := by
  rw [bZ_233_37, coeff_mul_one, agree233_1 0 (by norm_num), agree233_16 0 (by norm_num), agree233_1 1 (by norm_num), agree233_16 1 (by norm_num)]; decide
private theorem coeff_bZ_233_37_2 : coeff 2 bZ_233_37 = 0 := by
  rw [bZ_233_37, coeff_mul_two, agree233_1 0 (by norm_num), agree233_16 0 (by norm_num), agree233_1 1 (by norm_num), agree233_16 1 (by norm_num), agree233_1 2 (by norm_num), agree233_16 2 (by norm_num)]; decide
private theorem coeff_bZ_233_38_0 : coeff 0 bZ_233_38 = 1 := by
  rw [bZ_233_38, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_17 0 (by norm_num)]; decide
private theorem coeff_bZ_233_38_1 : coeff 1 bZ_233_38 = 2 := by
  rw [bZ_233_38, coeff_mul_one, agree233_1 0 (by norm_num), agree233_17 0 (by norm_num), agree233_1 1 (by norm_num), agree233_17 1 (by norm_num)]; decide
private theorem coeff_bZ_233_38_2 : coeff 2 bZ_233_38 = 0 := by
  rw [bZ_233_38, coeff_mul_two, agree233_1 0 (by norm_num), agree233_17 0 (by norm_num), agree233_1 1 (by norm_num), agree233_17 1 (by norm_num), agree233_1 2 (by norm_num), agree233_17 2 (by norm_num)]; decide
private theorem coeff_bZ_233_39_0 : coeff 0 bZ_233_39 = 1 := by
  rw [bZ_233_39, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_18 0 (by norm_num)]; decide
private theorem coeff_bZ_233_39_1 : coeff 1 bZ_233_39 = 2 := by
  rw [bZ_233_39, coeff_mul_one, agree233_1 0 (by norm_num), agree233_18 0 (by norm_num), agree233_1 1 (by norm_num), agree233_18 1 (by norm_num)]; decide
private theorem coeff_bZ_233_39_2 : coeff 2 bZ_233_39 = 0 := by
  rw [bZ_233_39, coeff_mul_two, agree233_1 0 (by norm_num), agree233_18 0 (by norm_num), agree233_1 1 (by norm_num), agree233_18 1 (by norm_num), agree233_1 2 (by norm_num), agree233_18 2 (by norm_num)]; decide
private theorem coeff_bZ_233_40_0 : coeff 0 bZ_233_40 = 1 := by
  rw [bZ_233_40, coeff_mul_zero, agree233_1 0 (by norm_num), agree233_19 0 (by norm_num)]; decide
private theorem coeff_bZ_233_40_1 : coeff 1 bZ_233_40 = 2 := by
  rw [bZ_233_40, coeff_mul_one, agree233_1 0 (by norm_num), agree233_19 0 (by norm_num), agree233_1 1 (by norm_num), agree233_19 1 (by norm_num)]; decide
private theorem coeff_bZ_233_40_2 : coeff 2 bZ_233_40 = 0 := by
  rw [bZ_233_40, coeff_mul_two, agree233_1 0 (by norm_num), agree233_19 0 (by norm_num), agree233_1 1 (by norm_num), agree233_19 1 (by norm_num), agree233_1 2 (by norm_num), agree233_19 2 (by norm_num)]; decide
private theorem coeff_bZ_233_41_0 : coeff 0 bZ_233_41 = 1 := by
  rw [bZ_233_41, coeff_mul_zero, agree233_2 0 (by norm_num)]; decide
private theorem coeff_bZ_233_41_1 : coeff 1 bZ_233_41 = 0 := by
  rw [bZ_233_41, coeff_mul_one, agree233_2 0 (by norm_num), agree233_2 1 (by norm_num)]; decide
private theorem coeff_bZ_233_41_2 : coeff 2 bZ_233_41 = 4 := by
  rw [bZ_233_41, coeff_mul_two, agree233_2 0 (by norm_num), agree233_2 1 (by norm_num), agree233_2 2 (by norm_num)]; decide
private theorem coeff_bZ_233_42_0 : coeff 0 bZ_233_42 = 1 := by
  rw [bZ_233_42, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_3 0 (by norm_num)]; decide
private theorem coeff_bZ_233_42_1 : coeff 1 bZ_233_42 = 0 := by
  rw [bZ_233_42, coeff_mul_one, agree233_2 0 (by norm_num), agree233_3 0 (by norm_num), agree233_2 1 (by norm_num), agree233_3 1 (by norm_num)]; decide
private theorem coeff_bZ_233_42_2 : coeff 2 bZ_233_42 = 2 := by
  rw [bZ_233_42, coeff_mul_two, agree233_2 0 (by norm_num), agree233_3 0 (by norm_num), agree233_2 1 (by norm_num), agree233_3 1 (by norm_num), agree233_2 2 (by norm_num), agree233_3 2 (by norm_num)]; decide
private theorem coeff_bZ_233_43_0 : coeff 0 bZ_233_43 = 1 := by
  rw [bZ_233_43, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_4 0 (by norm_num)]; decide
private theorem coeff_bZ_233_43_1 : coeff 1 bZ_233_43 = 0 := by
  rw [bZ_233_43, coeff_mul_one, agree233_2 0 (by norm_num), agree233_4 0 (by norm_num), agree233_2 1 (by norm_num), agree233_4 1 (by norm_num)]; decide
private theorem coeff_bZ_233_43_2 : coeff 2 bZ_233_43 = 2 := by
  rw [bZ_233_43, coeff_mul_two, agree233_2 0 (by norm_num), agree233_4 0 (by norm_num), agree233_2 1 (by norm_num), agree233_4 1 (by norm_num), agree233_2 2 (by norm_num), agree233_4 2 (by norm_num)]; decide
private theorem coeff_bZ_233_44_0 : coeff 0 bZ_233_44 = 1 := by
  rw [bZ_233_44, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_5 0 (by norm_num)]; decide
private theorem coeff_bZ_233_44_1 : coeff 1 bZ_233_44 = 0 := by
  rw [bZ_233_44, coeff_mul_one, agree233_2 0 (by norm_num), agree233_5 0 (by norm_num), agree233_2 1 (by norm_num), agree233_5 1 (by norm_num)]; decide
private theorem coeff_bZ_233_44_2 : coeff 2 bZ_233_44 = 2 := by
  rw [bZ_233_44, coeff_mul_two, agree233_2 0 (by norm_num), agree233_5 0 (by norm_num), agree233_2 1 (by norm_num), agree233_5 1 (by norm_num), agree233_2 2 (by norm_num), agree233_5 2 (by norm_num)]; decide
private theorem coeff_bZ_233_45_0 : coeff 0 bZ_233_45 = 1 := by
  rw [bZ_233_45, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_6 0 (by norm_num)]; decide
private theorem coeff_bZ_233_45_1 : coeff 1 bZ_233_45 = 0 := by
  rw [bZ_233_45, coeff_mul_one, agree233_2 0 (by norm_num), agree233_6 0 (by norm_num), agree233_2 1 (by norm_num), agree233_6 1 (by norm_num)]; decide
private theorem coeff_bZ_233_45_2 : coeff 2 bZ_233_45 = 2 := by
  rw [bZ_233_45, coeff_mul_two, agree233_2 0 (by norm_num), agree233_6 0 (by norm_num), agree233_2 1 (by norm_num), agree233_6 1 (by norm_num), agree233_2 2 (by norm_num), agree233_6 2 (by norm_num)]; decide
private theorem coeff_bZ_233_46_0 : coeff 0 bZ_233_46 = 1 := by
  rw [bZ_233_46, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_7 0 (by norm_num)]; decide
private theorem coeff_bZ_233_46_1 : coeff 1 bZ_233_46 = 0 := by
  rw [bZ_233_46, coeff_mul_one, agree233_2 0 (by norm_num), agree233_7 0 (by norm_num), agree233_2 1 (by norm_num), agree233_7 1 (by norm_num)]; decide
private theorem coeff_bZ_233_46_2 : coeff 2 bZ_233_46 = 2 := by
  rw [bZ_233_46, coeff_mul_two, agree233_2 0 (by norm_num), agree233_7 0 (by norm_num), agree233_2 1 (by norm_num), agree233_7 1 (by norm_num), agree233_2 2 (by norm_num), agree233_7 2 (by norm_num)]; decide
private theorem coeff_bZ_233_47_0 : coeff 0 bZ_233_47 = 1 := by
  rw [bZ_233_47, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_8 0 (by norm_num)]; decide
private theorem coeff_bZ_233_47_1 : coeff 1 bZ_233_47 = 0 := by
  rw [bZ_233_47, coeff_mul_one, agree233_2 0 (by norm_num), agree233_8 0 (by norm_num), agree233_2 1 (by norm_num), agree233_8 1 (by norm_num)]; decide
private theorem coeff_bZ_233_47_2 : coeff 2 bZ_233_47 = 2 := by
  rw [bZ_233_47, coeff_mul_two, agree233_2 0 (by norm_num), agree233_8 0 (by norm_num), agree233_2 1 (by norm_num), agree233_8 1 (by norm_num), agree233_2 2 (by norm_num), agree233_8 2 (by norm_num)]; decide
private theorem coeff_bZ_233_48_0 : coeff 0 bZ_233_48 = 1 := by
  rw [bZ_233_48, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_13 0 (by norm_num)]; decide
private theorem coeff_bZ_233_48_1 : coeff 1 bZ_233_48 = 2 := by
  rw [bZ_233_48, coeff_mul_one, agree233_2 0 (by norm_num), agree233_13 0 (by norm_num), agree233_2 1 (by norm_num), agree233_13 1 (by norm_num)]; decide
private theorem coeff_bZ_233_48_2 : coeff 2 bZ_233_48 = 2 := by
  rw [bZ_233_48, coeff_mul_two, agree233_2 0 (by norm_num), agree233_13 0 (by norm_num), agree233_2 1 (by norm_num), agree233_13 1 (by norm_num), agree233_2 2 (by norm_num), agree233_13 2 (by norm_num)]; decide
private theorem coeff_bZ_233_49_0 : coeff 0 bZ_233_49 = 1 := by
  rw [bZ_233_49, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_14 0 (by norm_num)]; decide
private theorem coeff_bZ_233_49_1 : coeff 1 bZ_233_49 = 0 := by
  rw [bZ_233_49, coeff_mul_one, agree233_2 0 (by norm_num), agree233_14 0 (by norm_num), agree233_2 1 (by norm_num), agree233_14 1 (by norm_num)]; decide
private theorem coeff_bZ_233_49_2 : coeff 2 bZ_233_49 = 4 := by
  rw [bZ_233_49, coeff_mul_two, agree233_2 0 (by norm_num), agree233_14 0 (by norm_num), agree233_2 1 (by norm_num), agree233_14 1 (by norm_num), agree233_2 2 (by norm_num), agree233_14 2 (by norm_num)]; decide
private theorem coeff_bZ_233_50_0 : coeff 0 bZ_233_50 = 1 := by
  rw [bZ_233_50, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_15 0 (by norm_num)]; decide
private theorem coeff_bZ_233_50_1 : coeff 1 bZ_233_50 = 0 := by
  rw [bZ_233_50, coeff_mul_one, agree233_2 0 (by norm_num), agree233_15 0 (by norm_num), agree233_2 1 (by norm_num), agree233_15 1 (by norm_num)]; decide
private theorem coeff_bZ_233_50_2 : coeff 2 bZ_233_50 = 4 := by
  rw [bZ_233_50, coeff_mul_two, agree233_2 0 (by norm_num), agree233_15 0 (by norm_num), agree233_2 1 (by norm_num), agree233_15 1 (by norm_num), agree233_2 2 (by norm_num), agree233_15 2 (by norm_num)]; decide
private theorem coeff_bZ_233_51_0 : coeff 0 bZ_233_51 = 1 := by
  rw [bZ_233_51, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_16 0 (by norm_num)]; decide
private theorem coeff_bZ_233_51_1 : coeff 1 bZ_233_51 = 0 := by
  rw [bZ_233_51, coeff_mul_one, agree233_2 0 (by norm_num), agree233_16 0 (by norm_num), agree233_2 1 (by norm_num), agree233_16 1 (by norm_num)]; decide
private theorem coeff_bZ_233_51_2 : coeff 2 bZ_233_51 = 2 := by
  rw [bZ_233_51, coeff_mul_two, agree233_2 0 (by norm_num), agree233_16 0 (by norm_num), agree233_2 1 (by norm_num), agree233_16 1 (by norm_num), agree233_2 2 (by norm_num), agree233_16 2 (by norm_num)]; decide
private theorem coeff_bZ_233_52_0 : coeff 0 bZ_233_52 = 1 := by
  rw [bZ_233_52, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_17 0 (by norm_num)]; decide
private theorem coeff_bZ_233_52_1 : coeff 1 bZ_233_52 = 0 := by
  rw [bZ_233_52, coeff_mul_one, agree233_2 0 (by norm_num), agree233_17 0 (by norm_num), agree233_2 1 (by norm_num), agree233_17 1 (by norm_num)]; decide
private theorem coeff_bZ_233_52_2 : coeff 2 bZ_233_52 = 2 := by
  rw [bZ_233_52, coeff_mul_two, agree233_2 0 (by norm_num), agree233_17 0 (by norm_num), agree233_2 1 (by norm_num), agree233_17 1 (by norm_num), agree233_2 2 (by norm_num), agree233_17 2 (by norm_num)]; decide
private theorem coeff_bZ_233_53_0 : coeff 0 bZ_233_53 = 1 := by
  rw [bZ_233_53, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_18 0 (by norm_num)]; decide
private theorem coeff_bZ_233_53_1 : coeff 1 bZ_233_53 = 0 := by
  rw [bZ_233_53, coeff_mul_one, agree233_2 0 (by norm_num), agree233_18 0 (by norm_num), agree233_2 1 (by norm_num), agree233_18 1 (by norm_num)]; decide
private theorem coeff_bZ_233_53_2 : coeff 2 bZ_233_53 = 2 := by
  rw [bZ_233_53, coeff_mul_two, agree233_2 0 (by norm_num), agree233_18 0 (by norm_num), agree233_2 1 (by norm_num), agree233_18 1 (by norm_num), agree233_2 2 (by norm_num), agree233_18 2 (by norm_num)]; decide
private theorem coeff_bZ_233_54_0 : coeff 0 bZ_233_54 = 1 := by
  rw [bZ_233_54, coeff_mul_zero, agree233_2 0 (by norm_num), agree233_19 0 (by norm_num)]; decide
private theorem coeff_bZ_233_54_1 : coeff 1 bZ_233_54 = 0 := by
  rw [bZ_233_54, coeff_mul_one, agree233_2 0 (by norm_num), agree233_19 0 (by norm_num), agree233_2 1 (by norm_num), agree233_19 1 (by norm_num)]; decide
private theorem coeff_bZ_233_54_2 : coeff 2 bZ_233_54 = 2 := by
  rw [bZ_233_54, coeff_mul_two, agree233_2 0 (by norm_num), agree233_19 0 (by norm_num), agree233_2 1 (by norm_num), agree233_19 1 (by norm_num), agree233_2 2 (by norm_num), agree233_19 2 (by norm_num)]; decide
private theorem coeff_bZ_233_55_0 : coeff 0 bZ_233_55 = 1 := by
  rw [bZ_233_55, coeff_mul_zero, agree233_3 0 (by norm_num), agree233_13 0 (by norm_num)]; decide
private theorem coeff_bZ_233_55_1 : coeff 1 bZ_233_55 = 2 := by
  rw [bZ_233_55, coeff_mul_one, agree233_3 0 (by norm_num), agree233_13 0 (by norm_num), agree233_3 1 (by norm_num), agree233_13 1 (by norm_num)]; decide
private theorem coeff_bZ_233_55_2 : coeff 2 bZ_233_55 = 0 := by
  rw [bZ_233_55, coeff_mul_two, agree233_3 0 (by norm_num), agree233_13 0 (by norm_num), agree233_3 1 (by norm_num), agree233_13 1 (by norm_num), agree233_3 2 (by norm_num), agree233_13 2 (by norm_num)]; decide
private theorem coeff_bZ_233_56_0 : coeff 0 bZ_233_56 = 1 := by
  rw [bZ_233_56, coeff_mul_zero, agree233_3 0 (by norm_num), agree233_14 0 (by norm_num)]; decide
private theorem coeff_bZ_233_56_1 : coeff 1 bZ_233_56 = 0 := by
  rw [bZ_233_56, coeff_mul_one, agree233_3 0 (by norm_num), agree233_14 0 (by norm_num), agree233_3 1 (by norm_num), agree233_14 1 (by norm_num)]; decide
private theorem coeff_bZ_233_56_2 : coeff 2 bZ_233_56 = 2 := by
  rw [bZ_233_56, coeff_mul_two, agree233_3 0 (by norm_num), agree233_14 0 (by norm_num), agree233_3 1 (by norm_num), agree233_14 1 (by norm_num), agree233_3 2 (by norm_num), agree233_14 2 (by norm_num)]; decide
private theorem coeff_bZ_233_57_0 : coeff 0 bZ_233_57 = 1 := by
  rw [bZ_233_57, coeff_mul_zero, agree233_3 0 (by norm_num), agree233_15 0 (by norm_num)]; decide
private theorem coeff_bZ_233_57_1 : coeff 1 bZ_233_57 = 0 := by
  rw [bZ_233_57, coeff_mul_one, agree233_3 0 (by norm_num), agree233_15 0 (by norm_num), agree233_3 1 (by norm_num), agree233_15 1 (by norm_num)]; decide
private theorem coeff_bZ_233_57_2 : coeff 2 bZ_233_57 = 2 := by
  rw [bZ_233_57, coeff_mul_two, agree233_3 0 (by norm_num), agree233_15 0 (by norm_num), agree233_3 1 (by norm_num), agree233_15 1 (by norm_num), agree233_3 2 (by norm_num), agree233_15 2 (by norm_num)]; decide
private theorem coeff_bZ_233_58_0 : coeff 0 bZ_233_58 = 1 := by
  rw [bZ_233_58, coeff_mul_zero, agree233_3 0 (by norm_num), agree233_16 0 (by norm_num)]; decide
private theorem coeff_bZ_233_58_1 : coeff 1 bZ_233_58 = 0 := by
  rw [bZ_233_58, coeff_mul_one, agree233_3 0 (by norm_num), agree233_16 0 (by norm_num), agree233_3 1 (by norm_num), agree233_16 1 (by norm_num)]; decide
private theorem coeff_bZ_233_58_2 : coeff 2 bZ_233_58 = 0 := by
  rw [bZ_233_58, coeff_mul_two, agree233_3 0 (by norm_num), agree233_16 0 (by norm_num), agree233_3 1 (by norm_num), agree233_16 1 (by norm_num), agree233_3 2 (by norm_num), agree233_16 2 (by norm_num)]; decide

theorem coeff_F233_zero : coeff 0 F233 = 0 := by
  rw [F233]
  simp only [map_add, coeff_C_mul, coeff_bZ_233_0_0, coeff_bZ_233_1_0, coeff_bZ_233_2_0, coeff_bZ_233_3_0, coeff_bZ_233_4_0, coeff_bZ_233_5_0, coeff_bZ_233_6_0, coeff_bZ_233_7_0, coeff_bZ_233_8_0, coeff_bZ_233_9_0, coeff_bZ_233_10_0, coeff_bZ_233_11_0, coeff_bZ_233_12_0, coeff_bZ_233_13_0, coeff_bZ_233_14_0, coeff_bZ_233_15_0, coeff_bZ_233_16_0, coeff_bZ_233_17_0, coeff_bZ_233_18_0, coeff_bZ_233_19_0, coeff_bZ_233_20_0, coeff_bZ_233_21_0, coeff_bZ_233_22_0, coeff_bZ_233_23_0, coeff_bZ_233_24_0, coeff_bZ_233_25_0, coeff_bZ_233_26_0, coeff_bZ_233_27_0, coeff_bZ_233_28_0, coeff_bZ_233_29_0, coeff_bZ_233_30_0, coeff_bZ_233_31_0, coeff_bZ_233_32_0, coeff_bZ_233_33_0, coeff_bZ_233_34_0, coeff_bZ_233_35_0, coeff_bZ_233_36_0, coeff_bZ_233_37_0, coeff_bZ_233_38_0, coeff_bZ_233_39_0, coeff_bZ_233_40_0, coeff_bZ_233_41_0, coeff_bZ_233_42_0, coeff_bZ_233_43_0, coeff_bZ_233_44_0, coeff_bZ_233_45_0, coeff_bZ_233_46_0, coeff_bZ_233_47_0, coeff_bZ_233_48_0, coeff_bZ_233_49_0, coeff_bZ_233_50_0, coeff_bZ_233_51_0, coeff_bZ_233_52_0, coeff_bZ_233_53_0, coeff_bZ_233_54_0, coeff_bZ_233_55_0, coeff_bZ_233_56_0, coeff_bZ_233_57_0, coeff_bZ_233_58_0]
  norm_num

theorem coeff_F233_one : coeff 1 F233 = 0 := by
  rw [F233]
  simp only [map_add, coeff_C_mul, coeff_bZ_233_0_1, coeff_bZ_233_1_1, coeff_bZ_233_2_1, coeff_bZ_233_3_1, coeff_bZ_233_4_1, coeff_bZ_233_5_1, coeff_bZ_233_6_1, coeff_bZ_233_7_1, coeff_bZ_233_8_1, coeff_bZ_233_9_1, coeff_bZ_233_10_1, coeff_bZ_233_11_1, coeff_bZ_233_12_1, coeff_bZ_233_13_1, coeff_bZ_233_14_1, coeff_bZ_233_15_1, coeff_bZ_233_16_1, coeff_bZ_233_17_1, coeff_bZ_233_18_1, coeff_bZ_233_19_1, coeff_bZ_233_20_1, coeff_bZ_233_21_1, coeff_bZ_233_22_1, coeff_bZ_233_23_1, coeff_bZ_233_24_1, coeff_bZ_233_25_1, coeff_bZ_233_26_1, coeff_bZ_233_27_1, coeff_bZ_233_28_1, coeff_bZ_233_29_1, coeff_bZ_233_30_1, coeff_bZ_233_31_1, coeff_bZ_233_32_1, coeff_bZ_233_33_1, coeff_bZ_233_34_1, coeff_bZ_233_35_1, coeff_bZ_233_36_1, coeff_bZ_233_37_1, coeff_bZ_233_38_1, coeff_bZ_233_39_1, coeff_bZ_233_40_1, coeff_bZ_233_41_1, coeff_bZ_233_42_1, coeff_bZ_233_43_1, coeff_bZ_233_44_1, coeff_bZ_233_45_1, coeff_bZ_233_46_1, coeff_bZ_233_47_1, coeff_bZ_233_48_1, coeff_bZ_233_49_1, coeff_bZ_233_50_1, coeff_bZ_233_51_1, coeff_bZ_233_52_1, coeff_bZ_233_53_1, coeff_bZ_233_54_1, coeff_bZ_233_55_1, coeff_bZ_233_56_1, coeff_bZ_233_57_1, coeff_bZ_233_58_1]
  norm_num

theorem coeff_F233_two : coeff 2 F233 = 162456840 := by
  rw [F233]
  simp only [map_add, coeff_C_mul, coeff_bZ_233_0_2, coeff_bZ_233_1_2, coeff_bZ_233_2_2, coeff_bZ_233_3_2, coeff_bZ_233_4_2, coeff_bZ_233_5_2, coeff_bZ_233_6_2, coeff_bZ_233_7_2, coeff_bZ_233_8_2, coeff_bZ_233_9_2, coeff_bZ_233_10_2, coeff_bZ_233_11_2, coeff_bZ_233_12_2, coeff_bZ_233_13_2, coeff_bZ_233_14_2, coeff_bZ_233_15_2, coeff_bZ_233_16_2, coeff_bZ_233_17_2, coeff_bZ_233_18_2, coeff_bZ_233_19_2, coeff_bZ_233_20_2, coeff_bZ_233_21_2, coeff_bZ_233_22_2, coeff_bZ_233_23_2, coeff_bZ_233_24_2, coeff_bZ_233_25_2, coeff_bZ_233_26_2, coeff_bZ_233_27_2, coeff_bZ_233_28_2, coeff_bZ_233_29_2, coeff_bZ_233_30_2, coeff_bZ_233_31_2, coeff_bZ_233_32_2, coeff_bZ_233_33_2, coeff_bZ_233_34_2, coeff_bZ_233_35_2, coeff_bZ_233_36_2, coeff_bZ_233_37_2, coeff_bZ_233_38_2, coeff_bZ_233_39_2, coeff_bZ_233_40_2, coeff_bZ_233_41_2, coeff_bZ_233_42_2, coeff_bZ_233_43_2, coeff_bZ_233_44_2, coeff_bZ_233_45_2, coeff_bZ_233_46_2, coeff_bZ_233_47_2, coeff_bZ_233_48_2, coeff_bZ_233_49_2, coeff_bZ_233_50_2, coeff_bZ_233_51_2, coeff_bZ_233_52_2, coeff_bZ_233_53_2, coeff_bZ_233_54_2, coeff_bZ_233_55_2, coeff_bZ_233_56_2, coeff_bZ_233_57_2, coeff_bZ_233_58_2]
  norm_num

theorem coeff_G233_zero : coeff 0 G233 = 162456840 := by
  rw [G233]
  simp only [map_add, coeff_C_mul, coeff_bZ_233_0_0, coeff_bZ_233_1_0, coeff_bZ_233_2_0, coeff_bZ_233_3_0, coeff_bZ_233_4_0, coeff_bZ_233_5_0, coeff_bZ_233_6_0, coeff_bZ_233_7_0, coeff_bZ_233_8_0, coeff_bZ_233_9_0, coeff_bZ_233_10_0, coeff_bZ_233_11_0, coeff_bZ_233_12_0, coeff_bZ_233_13_0, coeff_bZ_233_14_0, coeff_bZ_233_15_0, coeff_bZ_233_16_0, coeff_bZ_233_17_0, coeff_bZ_233_18_0, coeff_bZ_233_19_0, coeff_bZ_233_20_0, coeff_bZ_233_21_0, coeff_bZ_233_22_0, coeff_bZ_233_23_0, coeff_bZ_233_24_0, coeff_bZ_233_25_0, coeff_bZ_233_26_0, coeff_bZ_233_27_0, coeff_bZ_233_28_0, coeff_bZ_233_29_0, coeff_bZ_233_30_0, coeff_bZ_233_31_0, coeff_bZ_233_32_0, coeff_bZ_233_33_0, coeff_bZ_233_34_0, coeff_bZ_233_35_0, coeff_bZ_233_36_0, coeff_bZ_233_37_0, coeff_bZ_233_38_0, coeff_bZ_233_39_0, coeff_bZ_233_40_0, coeff_bZ_233_41_0, coeff_bZ_233_42_0, coeff_bZ_233_43_0, coeff_bZ_233_44_0, coeff_bZ_233_45_0, coeff_bZ_233_46_0, coeff_bZ_233_47_0, coeff_bZ_233_48_0, coeff_bZ_233_49_0, coeff_bZ_233_50_0, coeff_bZ_233_51_0, coeff_bZ_233_52_0, coeff_bZ_233_53_0, coeff_bZ_233_54_0, coeff_bZ_233_55_0, coeff_bZ_233_56_0, coeff_bZ_233_57_0, coeff_bZ_233_58_0]
  norm_num

theorem coeff_h233_two : coeff 2 h233 = -52784449725571200 := by
  rw [h233, map_sub, coeff_mul_two, coeff_mul_two,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_F233_zero, coeff_F233_one, coeff_F233_two, coeff_G233_zero]
  norm_num

theorem coeff_phi233_eq (m : ℕ) :
    ((coeff m phi233 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp233).coeff m := by
  rw [phi233]
  simp only [map_add, coeff_C_mul, coeff_thetaZ]
  rw [qExpansion_cusp233_coeff]
  push_cast
  ring

end TauTrack.Level233
