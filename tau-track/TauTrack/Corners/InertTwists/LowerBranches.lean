/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CrossFull

/-!
# Lower a pair to its actual order before using reciprocity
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

variable [IsGalois ℚ K] {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

omit [IsGalois ℚ K] [W.IsElliptic] in
theorem lower_loc (hb : b ≤ m) {x : UpperH K W p m} {u : UpperH K W p b}
    (e : h1PowIncl (W⁄K) ((show b+1 ≤ m+1 from Nat.succ_le_succ hb)) u = x) (r : P) :
    locAtPow W p (m+1) r.1 x =
      h1PowIncl ((W⁄K)⁄(r.1.w.adicCompletion K)) ((show b+1 ≤ m+1 from Nat.succ_le_succ hb))
        (locAtPow W p (b+1) r.1 u) := by
  rw [← e]
  exact torsionRes_h1PowIncl (W⁄K) (localization r.1.w) ((show b+1 ≤ m+1 from Nat.succ_le_succ hb)) u

omit [IsGalois ℚ K] [W.IsElliptic] in
theorem lower_order (hb : b ≤ m) {x : UpperH K W p m} {u : UpperH K W p b}
    (e : h1PowIncl (W⁄K) ((show b+1 ≤ m+1 from Nat.succ_le_succ hb)) u = x) (r : P) :
    ordExp p (locAtPow W p (m+1) r.1 x) = ordExp p (locAtPow W p (b+1) r.1 u) := by
  rw [lower_loc hb e r]
  exact ordExp_map_eq_of_injective (h1PowIncl_local_injective ((show b+1 ≤ m+1 from Nat.succ_le_succ hb)) r.1)
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := b+1) _)

theorem lower_branch (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hb : b ≤ m)
    {x : UpperH K W p m} {s : Finset P} (ho : ordExp p x ≤ b+1)
    (hf : galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (ha : AwayAt s x) (hx : BoundedAt k s x) :
    ∃ u : UpperH K W p b, h1PowIncl (W⁄K) ((show b+1 ≤ m+1 from Nat.succ_le_succ hb)) u = x ∧
      galoisConj ℚ K σ W (p^(b+1)) g u = u ∧ AwayAt s u ∧ BoundedAt k s u := by
  have ht := torsion_over_K_eq_zero hK h2 hρ
  have hz := (pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x) (b+1)).mpr ho
  have he := (show b+1 ≤ m+1 from Nat.succ_le_succ hb)
  obtain ⟨u,hu⟩ := h1PowIncl_surj_of_pow_nsmul_eq_zero (W⁄K) he
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit ht hz
  refine ⟨u,hu,?_,?_,?_⟩
  · apply h1PowIncl_injective_of_torsion_eq_zero (W⁄K) he ht
    rw [← galoisConj_h1PowIncl σ W he g, hu, hf]
  · exact isSelmerAway_pow_of_h1PowIncl he _ (hu.symm ▸ ha)
  · intro t ht'
    apply h1PowIncl_local_injective he t.1
    rw [map_nsmul, ← lower_loc hb hu t, map_zero]
    exact hx t ht'

theorem second_order (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (hb : b ≤ m) (hk : k < b)
    {s : Finset P} {ℓ r : P} (hl : ℓ ∉ s) (hr : r ∉ insert ℓ s)
    (gl : HasGoodReductionAt W ℓ.1.v) (gr : HasGoodReductionAt W r.1.v)
    {x y : UpperH K W p m} (ox : ordExp p x ≤ b+1) (oy : ordExp p y ≤ b+1)
    (fx : galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (fy : galoisConj ℚ K σ W (p^(m+1)) g y = y)
    (ax : AwayAt (insert ℓ s) x) (ay : AwayAt (insert r s) y)
    (hx : BoundedAt k (insert ℓ s) x) (hy : BoundedAt k (insert r s) y)
    (ho : ordExp p (locAtPow W p (m+1) r.1 x) = b+1)
    (hs : p^k • locAtPow W p (m+1) r.1 y ∉ unramifiedAtPow W p (m+1) r.1) :
    ordExp p (locAtPow W p (m+1) ℓ.1 y) = b+1 := by
  obtain ⟨u,eu,fu,au,bu⟩ := lower_branch hK h2 hρ hb ox fx ax hx
  obtain ⟨v,ev,fv,av,bv⟩ := lower_branch hK h2 hρ hb oy fy ay hy
  rw [lower_order hb ev ℓ]
  rw [lower_order hb eu r] at ho
  apply cross_full hK h2 hg hb hk hl hr gl gr fu fv au av bu bv ho
  intro h
  apply hs
  rw [lower_loc hb ev r, ← map_nsmul]
  exact (h1PowIncl_local_mem_unramified_iff ((show b+1 ≤ m+1 from Nat.succ_le_succ hb)) r.1 _).mp h

end TauTrack.Corners.InertTwists
