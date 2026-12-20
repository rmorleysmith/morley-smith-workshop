/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExchangeTerm

/-!
# Transport the exchange test through coefficient descent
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


open private forward_ne fixed_deeper from TauTrack.Corners.InertTwists.CrossFull

variable [IsGalois ℚ K] {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

/-- An odd derivative of larger order forces either the desired increase
or a simultaneous full-order test at an old prime outside its support. -/
theorem exchange_at_prime (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (hb : b ≤ m) {s t : Finset P} {r : P} (hr : r ∉ s ∪ t)
    (gr : HasGoodReductionAt W r.1.v)
    {x y : UpperH K W p m} (ox : ordExp p x ≤ b+1) (oy : ordExp p y ≤ b)
    (fx : galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (fy : galoisConj ℚ K σ W (p^(m+1)) g y = y)
    (ax : AwayAt t x) (ay : AwayAt (insert r s) y)
    (hx : BoundedAt k t x) (hy : BoundedAt k (insert r s) y)
    (ho : ordExp p (locAtPow W p (m+1) r.1 x) = b+1)
    (hs : p^k • locAtPow W p (m+1) r.1 y ∉ unramifiedAtPow W p (m+1) r.1) :
    ∃ i ∈ s, i ∉ t ∧ p^b • locAtPow W p (m+1) i.1 x ≠ 0 ∧
      p^k • locAtPow W p (m+1) i.1 y ≠ 0 := by
  obtain ⟨u,eu,fu,au,bu⟩ := lower_branch hK h2 hρ hb ox fx ax hx
  obtain ⟨v,ev,fv,av,bv⟩ := lower_branch hK h2 hρ hb (oy.trans (Nat.le_succ _)) fy ay hy
  have he : b+1 ≤ m+1 := Nat.succ_le_succ hb
  have hv : p^b • v = 0 := by
    apply h1PowIncl_injective_of_torsion_eq_zero (W⁄K) he (torsion_over_K_eq_zero hK h2 hρ)
    rw [map_nsmul, ev, map_zero]
    exact (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) y) _).mpr oy
  rw [lower_order hb eu r] at ho
  have hu := au.unramified (t := r) (fun h => hr (Finset.mem_union_right _ h)) gr hb
  have hn : crossTerm (p^k • u) v r ≠ 0 := by
    apply forward_ne (n := b+1) (N := m+1) (k := k) h2 (Nat.succ_pos b) he r.1 (x := u) (y := v)
      hu (fixed_deeper hK hg r.1 fu) (fixed_deeper hK hg r.1 fv) ho
    intro h
    apply hs
    rw [lower_loc hb ev r, ← map_nsmul]
    exact (h1PowIncl_local_mem_unramified_iff he r.1 _).mp h
  obtain ⟨i,hi,hit,h1,h2'⟩ := exchange_term hb hr au av bu bv hv hn
  refine ⟨i,hi,hit,?_,?_⟩
  · rw [lower_loc hb eu i, ← map_nsmul]
    exact fun h => h1 (h1PowIncl_local_injective he i.1 (h.trans (map_zero _).symm))
  · rw [lower_loc hb ev i, ← map_nsmul]
    exact fun h => h2' (h1PowIncl_local_injective he i.1 (h.trans (map_zero _).symm))

end TauTrack.Corners.InertTwists
