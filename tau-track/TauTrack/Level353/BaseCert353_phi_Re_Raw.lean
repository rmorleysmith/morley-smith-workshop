/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.PolyTruncPure
import TauTrack.PrimeLevel.PolyTruncExtraPure
import TauTrack.Level353.BaseCert353_phi_Tabs_Raw
import TauTrack.Level353.BaseCert353_phi_A10_Raw
import TauTrack.Level353.BaseCert353_phi_A11_Raw
import TauTrack.Level353.BaseCert353_phi_A20_Raw
import TauTrack.Level353.BaseCert353_phi_ARest_Raw

open TauTrack.HeegnerDenom.PolyTruncPure
open TauTrack.PrimeLevel.PolyTruncExtraPure

namespace TauTrack.Level353

set_option maxRecDepth 200000 in
theorem cm_353_phi_re_zero : allZeroT 415 (subT 415 (scaleT Dcm353_phi 415 (mulT 415 phiS353_tab cmE4_3_353_tab)) (addT 415 (addT 415 (addT 415 (scaleT c0cm353_phi 415 cmE42E6_353_tab) (subT 415 (mulT 415 cmA10_353_phi_tab (subT 415 e4Tab353 (scaleT (-105791) 415 e4NTab353))) (scaleT (-93120) 415 (mulT 415 cmA11_353_phi_tab e4NTab353)))) (subT 415 (mulT 415 cmA20_353_phi_tab (subT 415 e6Tab353 (scaleT (-32610527) 415 e6NTab353))) (scaleT 41747040 415 (mulT 415 cmA21_353_phi_tab e6NTab353)))) (mulT 415 cmA30_353_phi_tab cmZDel_353_tab))) = true :=
  allZeroT_of_eqTruncT_congr
    (eqTruncT_subT_congr (eqTruncT_refl 415 _)
      (eqTruncT_addT_congr
        (eqTruncT_addT_congr
          (eqTruncT_addT_congr (eqTruncT_refl 415 _)
            (eqTruncT_subT_congr
              (eqTruncT_mulT_left cmA10_353_phi_lit_ok (eqTruncT_refl 415 _))
              (eqTruncT_scaleT_congr (eqTruncT_mulT_left cmA11_353_phi_lit_ok (eqTruncT_refl 415 _)) (eqTruncT_refl 415 _))
              (eqTruncT_refl 415 _))
            (eqTruncT_refl 415 _))
          (eqTruncT_subT_congr
            (eqTruncT_mulT_left cmA20_353_phi_lit_ok (eqTruncT_refl 415 _))
            (eqTruncT_scaleT_congr (eqTruncT_mulT_left cmA21_353_phi_lit_ok (eqTruncT_refl 415 _)) (eqTruncT_refl 415 _))
            (eqTruncT_refl 415 _))
          (eqTruncT_refl 415 _))
        (eqTruncT_mulT_left cmA30_353_phi_lit_ok (eqTruncT_refl 415 _))
        (eqTruncT_refl 415 _))
      (eqTruncT_refl 415 _))
    (checkPolyZeroKron_sound (PolyExpr.sub (PolyExpr.scale Dcm353_phi (PolyExpr.mul (PolyExpr.leaf phiS353_tab) (PolyExpr.leaf cmE4_3_353_tab))) (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.scale c0cm353_phi (PolyExpr.leaf cmE42E6_353_tab)) (PolyExpr.sub (PolyExpr.mul (PolyExpr.leaf cmA10_353_phi_lit) (PolyExpr.sub (PolyExpr.leaf e4Tab353) (PolyExpr.scale (-105791) (PolyExpr.leaf e4NTab353)))) (PolyExpr.scale (-93120) (PolyExpr.mul (PolyExpr.leaf cmA11_353_phi_lit) (PolyExpr.leaf e4NTab353))))) (PolyExpr.sub (PolyExpr.mul (PolyExpr.leaf cmA20_353_phi_lit) (PolyExpr.sub (PolyExpr.leaf e6Tab353) (PolyExpr.scale (-32610527) (PolyExpr.leaf e6NTab353)))) (PolyExpr.scale 41747040 (PolyExpr.mul (PolyExpr.leaf cmA21_353_phi_lit) (PolyExpr.leaf e6NTab353))))) (PolyExpr.mul (PolyExpr.leaf cmA30_353_phi_lit) (PolyExpr.leaf cmZDel_353_tab)))) (by decide +kernel))

end TauTrack.Level353
