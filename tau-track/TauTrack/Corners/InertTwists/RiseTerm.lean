/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SignedRise

/-!
# A full cross localization at a new maximum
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

/-- On a nested support a nonzero fresh term forces a full localization
of y somewhere on w. The local order of x there reaches the bound. -/
theorem rise_term (hb : b ≤ m) {w : Finset P} {r : P} (hr : r ∉ w)
    {x y : UpperH K W p b} (hax : AwayAt w x) (hay : AwayAt (insert r w) y)
    (hx : BoundedAt k w x) (hne : crossTerm (p^k • x) y r ≠ 0) :
    ∃ i ∈ w, p^k • locAtPow W p (b+1) i.1 x ≠ 0 ∧
      p^b • locAtPow W p (b+1) i.1 y ≠ 0 := by
  let u := insert r w
  have ax := hax.mono (show w ⊆ u from Finset.subset_insert _ _) (p^k)
  have e := sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway (E := W⁄K)
    (pow_ne_zero (b+1) hp.out.ne_zero) (fun v => localization v)
    (u.image (fun u => u.1.w)) (a := y) (b := p^k • x) hay ax
  rw [Finset.sum_image (fun a _ d _ h => Subtype.ext (KolyvaginPlacePow.w_injective h))] at e
  have E : ∑ u ∈ u, crossTerm (p^k • x) y u = 0 :=
    (Finset.sum_congr rfl fun u _ => pairing_eq W u.1 (p^k • x) y).trans e
  unfold u at E
  rw [Finset.sum_insert hr] at E
  have h : ∃ i ∈ w, crossTerm (p^k • x) y i ≠ 0 := by
    by_contra! hz
    rw [Finset.sum_eq_zero hz, add_zero] at E
    exact hne E
  obtain ⟨i,hi,hc⟩ := h
  refine ⟨i,hi,?_,fun h => hc (term_left hb i (hx i hi) h)⟩
  intro h
  apply hc
  unfold crossTerm
  rw [map_nsmul,h,map_zero,LinearMap.zero_apply]

variable [IsGalois ℚ K] {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

theorem rise_local (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (hb : b ≤ m) {w : Finset P} {r : P} (hr : r ∉ w)
    (gr : HasGoodReductionAt W r.1.v) {δ : ℤ} (hd : δ*δ = 1)
    {x y : UpperH K W p m} (ox : ordExp p x ≤ b+1) (oy : ordExp p y ≤ b+1)
    (fx : galoisConj ℚ K σ W (p^(m+1)) g x = δ • x)
    (fy : galoisConj ℚ K σ W (p^(m+1)) g y = δ • y)
    (ax : AwayAt w x) (ay : AwayAt (insert r w) y)
    (hx : BoundedAt k w x)
    (ho : ordExp p (locAtPow W p (m+1) r.1 x) = b+1)
    (hs : p^k • locAtPow W p (m+1) r.1 y ∉ unramifiedAtPow W p (m+1) r.1) :
    ∃ i ∈ w, k+1 ≤ ordExp p (locAtPow W p (m+1) i.1 x) ∧
      b+1 ≤ ordExp p (locAtPow W p (m+1) i.1 y) := by
  have he : b+1 ≤ m+1 := Nat.succ_le_succ hb
  have hy : BoundedAt b (insert r w) y := by
    intro i _
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)]
    exact (local_le_global i y).trans oy
  obtain ⟨u,eu,fu,au,bu⟩ := lower_signed hK h2 hρ hb ox fx ax hx
  obtain ⟨v,ev,fv,av,-⟩ := lower_signed hK h2 hρ hb oy fy ay hy
  rw [lower_order hb eu r] at ho
  have hu := au.unramified hr gr hb
  have hn : crossTerm (p^k • u) v r ≠ 0 := by
    apply signed_cross_ne hK h2 hg hb hd r fu fv hu ho
    intro h
    apply hs
    rw [lower_loc hb ev r, ← map_nsmul]
    exact (h1PowIncl_local_mem_unramified_iff (Nat.succ_le_succ hb) r.1 _).mp h
  obtain ⟨i,hi,h1,h2'⟩ := rise_term hb hr au av bu hn
  refine ⟨i,hi,full_local_of_ne (i := i) ?_,full_local_of_ne (i := i) ?_⟩
  · rw [lower_loc hb eu i, ← map_nsmul]
    exact fun h => h1 (h1PowIncl_local_injective he i.1 (h.trans (map_zero _).symm))
  · rw [lower_loc hb ev i, ← map_nsmul]
    exact fun h => h2' (h1PowIncl_local_injective he i.1 (h.trans (map_zero _).symm))

end TauTrack.Corners.InertTwists
