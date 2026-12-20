/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedExchange

/-!
# Missed thresholds force joint detection on fixed Selmer classes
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)


local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


/-- One common exceptional set, with all its local orders bounded by
the parent order. The global classes form an additive subgroup. -/
def FixedBound (σ : K →ₐ[ℚ] SeparableClosure ℚ) (k : ℕ) (t : Finset P)
    (x : UpperH K W p m) : Prop :=
  (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
    galoisConj ℚ K σ W (p^(m+1)) g x = x) ∧ AwayAt t x ∧ BoundedAt k t x

omit [IsTotallyComplex K] [W.IsElliptic] in
theorem FixedBound.sub {t : Finset P} {x y : UpperH K W p m}
    (hx : FixedBound σ k t x) (hy : FixedBound σ k t y) : FixedBound σ k t (x-y) := by
  refine ⟨fun g hg => ?_,fun v hv => ?_,fun i hi => ?_⟩
  · rw [map_sub,hx.1 g hg,hy.1 g hg]
  · have h := hx.2.1 v hv
    have e := hy.2.1 v hv
    unfold toPointH1 at h e ⊢
    rw [map_sub,map_sub,h,e,sub_zero]
  · rw [map_sub,nsmul_sub,hx.2.2 i hi,hy.2.2 i hi,sub_zero]

omit [IsTotallyComplex K] [W.IsElliptic] in
/-- The scaled classes are in the fixed Selmer group. -/
theorem fixed_scaled {t : Finset P} {x : UpperH K W p m}
    (hb : k+1 ≤ b) (hx : FixedBound σ k t x)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v) :
    p^b • x ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) ∧
    ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g (p^b • x) = p^b • x := by
  refine ⟨?_,fun g hg => by rw [map_nsmul,hx.1 g hg]⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hb
  rw [hd,add_comm (k+1) d,pow_add p d (k+1),mul_smul]
  exact AddSubgroup.nsmul_mem _ (branch_selmer hgood hx.2.1 hx.2.2) _

/-- A missed threshold forces joint detection on each fixed bounded
family, including differences of classes with the same exceptional set. -/
theorem detect_of_miss (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s t : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : ordExp p (κ s) = k+1) (fail : ¬ Attains pts h2 hρ s (b+1))
    {x y : UpperH K W p m} (hx : FixedBound σ k t x) (hy : FixedBound σ k t y)
    (same : ∀ i ∈ s, locAtPow W p (m+1) i.1 (p^b • x) =
      locAtPow W p (m+1) i.1 (p^b • y)) : p^b • x = p^b • y := by
  by_contra hn
  have hl : b < ordExp p (x-y) := by
    by_contra! hh
    have h := (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (x-y)) b).mpr hh
    rw [nsmul_sub,sub_eq_zero] at h
    exact hn h
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (x-y) ≠ 0)
  have hz : ∀ i ∈ s, p^a • locAtPow W p (m+1) i.1 (x-y) = 0 := by
    intro i hi
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ a)
    rw [hc,add_comm b c,pow_add p c b,mul_smul,← map_nsmul,nsmul_sub,map_sub,same i hi,sub_self,smul_zero]
  obtain ⟨fx,ax,bx⟩ := hx.sub hy
  obtain ⟨r,hr,ho⟩ := attain_of_fixed pts h2 hρ hB hv hs hm he fx ax bx ha hz ∅
  exact fail ⟨r,fun hr' => hr (Finset.mem_union_left _ (Finset.mem_union_left _ hr')),by omega⟩


/-- At a strict threshold the converse is witnessed by the child
derivative itself and zero, with the child's support as exceptional set. -/
theorem miss_iff_detect (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : ordExp p (κ s) = k+1) (hb : k+1 ≤ b) :
    (¬ Attains pts h2 hρ s (b+1)) ↔
      ∀ (t : Finset P) (x y : UpperH K W p m), FixedBound σ k t x → FixedBound σ k t y →
        (∀ i ∈ s, locAtPow W p (m+1) i.1 (p^b • x) = locAtPow W p (m+1) i.1 (p^b • y)) →
        p^b • x = p^b • y := by
  refine ⟨fun fail _ _ _ => detect_of_miss pts h2 hρ hB hv hs hm he fail,?_⟩
  rintro det ⟨r,hr,ho⟩
  have bx := max_support pts h2 hρ hm r hr
  rw [he] at bx
  have fx : FixedBound σ k (insert r s) (κ (insert r s)) :=
    ⟨fun _ hg => child_fixed pts h2 hρ hg hs hr,ring_away pts h2 hρ hv _,bx⟩
  have fz : FixedBound σ k (insert r s) 0 := by
    refine ⟨fun _ _ => map_zero _,fun _ _ => ?_,fun _ _ => by rw [map_zero,smul_zero]⟩
    unfold toPointH1
    rw [map_zero,map_zero]
  have hx := det _ _ _ fx fz (by
    intro i hi
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hb
    rw [smul_zero,map_zero,map_nsmul,hc,add_comm (k+1) c,pow_add p c (k+1),
      mul_smul,bx i (Finset.mem_insert_of_mem hi),smul_zero])
  rw [smul_zero] at hx
  exact (Nat.not_succ_le_self b) (ho.trans ((pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _) b).mp hx))

/-- A single pair agreeing locally and differing globally suffices at
a strict rise. The same test is necessary, even allowing swaps. -/
theorem exterior_iff_collision (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : ordExp p (κ s) = k+1) (hb : k+1 ≤ b)
    (hn : peak (m := m) pts h2 hρ (s.card+2) = b+1) :
    ExteriorFull pts h2 hρ s ↔
      ∃ (t : Finset P) (x y : UpperH K W p m), FixedBound σ k t x ∧ FixedBound σ k t y ∧
        (∀ i ∈ s, locAtPow W p (m+1) i.1 (p^b • x) = locAtPow W p (m+1) i.1 (p^b • y)) ∧
        p^b • x ≠ p^b • y := by
  rw [exterior_iff pts h2 hρ hB hv hs hm (by omega),reaches_iff_peak pts h2 hρ hB,hn]
  have h := miss_iff_detect pts h2 hρ hB hv hs hm he hb
  rw [← not_iff_not, h]
  push Not
  rfl

end TauTrack.Corners.InertTwists
