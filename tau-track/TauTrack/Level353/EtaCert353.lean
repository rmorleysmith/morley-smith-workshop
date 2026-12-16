/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.EtaCert353_Raw
import TauTrack.PrimeLevel.PolyTruncExtraBridge

open PowerSeries
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN
open TauTrack.HeegnerDenom.PolyTruncBridge TauTrack.PrimeLevel.PolyTruncExtraBridge

namespace TauTrack.Level353

theorem tcert_pent353 : TCert 414 (pentagonalSeries ℤ) pentTab353 :=
  tcert_pent_of_checkPentP (by decide) pentTab353_ok

theorem tcert_pentN353 : TCert 414 (PowerSeries.expand 353 (by norm_num) (pentagonalSeries ℤ)) pentNTab353 :=
  tcert_expand_of_eqTruncT (by norm_num) tcert_pent353 pentNTab353_ok

theorem tcert_e4_353 : TCert 591 e4Z e4Tab353 :=
  tcert_e4_of_checkEisP e4Tab353_ok

theorem tcert_e4N_353 : TCert 591 (e4NZ 353) e4NTab353 :=
  tcert_expand_of_eqTruncT (by norm_num) tcert_e4_353 e4NTab353_ok

theorem tcert_e6_353 : TCert 414 e6Z e6Tab353 :=
  tcert_e6_of_checkEisP e6Tab353_ok

theorem tcert_e6N_353 : TCert 414 (e6NZ 353) e6NTab353 :=
  tcert_expand_of_eqTruncT (by norm_num) tcert_e6_353 e6NTab353_ok

theorem agreeZ_pent353 : AgreeTo 414 (pentagonalSeries ℤ) (zT pentTab353) := agreeTo_zT_of_tcert tcert_pent353
theorem agreeZ_pentN353 : AgreeTo 414 (PowerSeries.expand 353 (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab353) := agreeTo_zT_of_tcert tcert_pentN353
theorem agreeZ_e4_353 : AgreeTo 591 e4Z (zT e4Tab353) := agreeTo_zT_of_tcert tcert_e4_353
theorem agreeZ_e4N_353 : AgreeTo 591 (e4NZ 353) (zT e4NTab353) := agreeTo_zT_of_tcert tcert_e4N_353
theorem agreeZ_e6_353 : AgreeTo 414 e6Z (zT e6Tab353) := agreeTo_zT_of_tcert tcert_e6_353
theorem agreeZ_e6N_353 : AgreeTo 414 (e6NZ 353) (zT e6NTab353) := agreeTo_zT_of_tcert tcert_e6N_353

end TauTrack.Level353
