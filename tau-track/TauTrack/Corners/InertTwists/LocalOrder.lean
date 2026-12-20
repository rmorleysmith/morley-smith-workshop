/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwoClasses

/-!
# Singular divisibility at a Kolyvagin place
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] {m n : ℕ}

def singularAt (r : KolyvaginPlacePow K W p n)
    (x : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n))) :=
  singDiv p n (unramifiedAtPow W p n r) (locAtPow W p n r x)

end TauTrack.Corners.InertTwists
