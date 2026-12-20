/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftTerm

/-!
# The two surviving terms after coefficient descent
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



variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m b k : ℕ}
    {B : Set (HeightOneSpectrum (𝓞 ℚ))}

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000



open private pairing_eq from TauTrack.Corners.InertTwists.OldPrimes
open private term_left from TauTrack.Corners.InertTwists.ExchangeTerm


theorem lift_sum (hb : b ≤ m) (pos : 0 < b) {F : Finset P} {i j : P}
    (hi : i ∉ F) (hj : j ∉ insert i F) {a c : UpperH K W p b}
    (aa : AwayAt (insert i F) a) (ac : AwayAt (insert j F) c)
    (ha : BoundedAt 0 F a) (hc : BoundedAt 0 F c)
    (ne : crossTerm a c j ≠ 0) : crossTerm a c i ≠ 0 := by
  let S : Finset P := insert j (insert i F)
  have ac' : AwayAt S c := by
    simpa only [one_smul] using ac.mono (show insert j F ⊆ S from
      Finset.insert_subset_insert _ (Finset.subset_insert _ _)) 1
  have aa' : AwayAt S a := by
    simpa only [one_smul] using aa.mono (show insert i F ⊆ S from Finset.subset_insert _ _) 1
  have e := sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway (E := W⁄K)
    (pow_ne_zero (b+1) hp.out.ne_zero) (fun v => localization v)
    (S.image (fun l : P => l.1.w)) (a := c) (b := a) ac' aa'
  rw [Finset.sum_image (fun l _ r _ h => Subtype.ext (KolyvaginPlacePow.w_injective h))] at e
  have total : ∑ l ∈ S, crossTerm a c l = 0 :=
    (Finset.sum_congr rfl fun l _ => pairing_eq W l.1 a c).trans e
  have old (l : P) (hl : l ∈ F) : crossTerm a c l = 0 := by
    have h : p^b • locAtPow W p (b+1) l.1 c = 0 :=
      (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := b+1) _) _).mpr ((ordExp_le_of_pow_nsmul (hc l hl)).trans pos)
    simpa only [pow_zero,one_smul] using term_left hb l (x := a) (y := c) (ha l hl) h
  intro hz
  unfold S at total
  rw [Finset.sum_insert hj,Finset.sum_insert hi,Finset.sum_eq_zero old,hz,zero_add,add_zero] at total
  exact ne total

omit [W.IsElliptic] in
theorem lift_bound (hb : b ≤ m) {F : Finset P} {a : UpperH K W p b} {x : UpperH K W p m}
    (ea : h1PowIncl (W⁄K) (Nat.succ_le_succ hb) a = x) (h : BoundedAt 0 F x) :
    BoundedAt 0 F a := by
  intro l hl
  apply h1PowIncl_local_injective (Nat.succ_le_succ hb) l.1
  rw [map_nsmul,← lower_loc hb ea l,map_zero]
  exact h l hl

end TauTrack.Corners.InertTwists
